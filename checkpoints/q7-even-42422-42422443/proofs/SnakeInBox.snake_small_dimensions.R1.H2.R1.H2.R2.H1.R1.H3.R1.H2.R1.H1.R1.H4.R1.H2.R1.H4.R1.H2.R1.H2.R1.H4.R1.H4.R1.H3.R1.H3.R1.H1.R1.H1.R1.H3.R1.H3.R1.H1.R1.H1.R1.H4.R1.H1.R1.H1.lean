import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s39847 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 999913476820959258) (lf 155653)) (node (lf 7046766631) (lf 117654187327516) (lf 7046766631) (lf 7046766631)) (node (lf 5167996995) (lf 9371981919621785370682) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 1044959922079203408) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 139646903238700) (lf 972891879459455056) (lf 1138699)) (node (lf 7583703057) (lf 1144026463994478636) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 1035944469373648980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753059381432) (lf 8560145011103226118156) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 10403111059) (lf 1135020364721520718) (lf 999903582692556848) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 927840485727911988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 1044959917515800588) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 738678309751390228) (lf 3277077) (lf 3277077))) (node (node (lf 1279055281468375052) (lf 138546786959388) (lf 990906279982137406) (lf 1279055281468375052)) (node (lf 14161584323) (lf 1035945568885194806) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1022431475628900388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 140748227002390) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597575) (lf 2953019397) (lf 792724804620124198) (lf 1597575)) (node (lf 15637881001) (lf 125351842578460) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 8412679180088710447180) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2089199) (lf 990869992742436876) (lf 2089199) (lf 2089199))) (node (node (lf 42334217805837) (lf 112159112134710) (lf 6936768495413189017636) (lf 42334217805837)) (node (lf 33538930286629) (lf 1144031961552699436) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199944) (lf 9371972927815693402198) (lf 114912791199944) (lf 114912791199944)) (node (lf 141304224522429) (lf 999880490666328078) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 810731505810817156) (lf 1135024762768031830) (lf 7010609525898806263864) (lf 810731505810817156)) (node (lf 4094124077) (lf 98963563429940) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348761) (lf 1022418280415428628) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260709) (lf 7674584206371291693076) (lf 3260709) (lf 3260709))) (node (node (lf 14966841499) (lf 112155286749212) (lf 1153035867104346182) (lf 14966841499)) (node (lf 125908377247941) (lf 1144039658134208566) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1022424879364341808) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 8560136009401529499670) (lf 3490135) (lf 3490135)))) (node (node (node (lf 122887) (lf 9060433948) (lf 936849888300892216) (lf 122887)) (node (lf 33538124849165) (lf 1026919677798285356) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 828750301762093068) (lf 974899) (lf 974899))) (node (node (lf 1187983) (lf 927843786745823290) (lf 990906278237306916) (lf 1187983)) (node (lf 101716973625493) (lf 1144040757645852716) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 125351842578528) (lf 1744981) (lf 1744981)) (node (lf 1153061709118554302) (lf 7305658328797149446158) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1677910037) (lf 138546787385349) (lf 1153035866164822072) (lf 1677910037)) (node (lf 68723570810925) (lf 963872580610506806) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297895628) (lf 124809469149206) (lf 138553297895628) (lf 138553297895628)) (node (lf 3473717) (lf 7969840197942238478356) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 102261024309276) (lf 140753059414120) (lf 11476967587)) (node (lf 118211393151171) (lf 927843784262795322) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 1130507972691607612) (lf 909387) (lf 909387)) (node (lf 3473761) (lf 792721505682587674) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79791760605869320014184452) (lf 112155286667271) (lf 972881983854805054) (lf 79791760605869320014184452)) (node (lf 12819161231) (lf 963872580610506796) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945547) (lf 1026933971449806926) (lf 122609573945547) (lf 122609573945547)) (node (lf 7852564533) (lf 999895883695128588) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940559) (lf 927853682484691020) (lf 140752387883046) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 837768492777685044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 1144052852273938544) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 990900779202691086) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 138547391594608) (lf 1153029269363392572) (lf 1269787)) (node (lf 17114325179) (lf 1144026463994478646) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 124807724400708) (lf 827491) (lf 827491)) (node (lf 3408193) (lf 122060555845652) (lf 3408193) (lf 3408193))) (node (node (lf 8412526037914533249156) (lf 113255738097692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 9298122885732774887482) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1044959920871243838) (lf 1859787) (lf 1859787)) (node (lf 3457387) (lf 990893083426488346) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 1044956070164627482) (lf 286731)) (node (lf 3825606697) (lf 1144031961552699420) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 7896134317226884448332) (lf 6107521091) (lf 6107521091)) (node (lf 138554371768524) (lf 1044959922616074328) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 2885804043) (lf 927840488210939956) (lf 140751448309840) (lf 2885804043)) (node (lf 3691421747) (lf 1026933971449659436) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 9371972926716181774420) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007675) (lf 7969930265536739541004) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 116557158809684) (lf 990899681972748336) (lf 14161240211)) (node (lf 105016045559963) (lf 7896161325630509187124) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631495) (lf 1022401787338113038) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 846764700808478740) (lf 3211543) (lf 3211543))) (node (node (lf 14966595739) (lf 918833285130780700) (lf 999917877283455038) (lf 14966595739)) (node (lf 8338874188302428700867) (lf 6443188278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 140752723410980) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359055) (lf 6936768487716607623190) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335443) (lf 98964972404764) (lf 140748629737510) (lf 1335443)) (node (lf 1400995) (lf 1135033558256893980) (lf 1400995) (lf 1400995)) (node (lf 121510062301387) (lf 112156629221452) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129722695761) (lf 6936642381429482881036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112709673787531) (lf 8926216246) (lf 1153018272636338212) (lf 112709673787531)) (node (lf 64324987297813) (lf 7516930092) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912656949392) (lf 125351037239386) (lf 114912656949392) (lf 114912656949392)) (node (lf 1153060609606779068) (lf 6936651389728249266190) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 954862087250813060) (lf 125353251864666) (lf 990895284463042616) (lf 954862087250813060)) (node (lf 33539064504349) (lf 1135006070466150452) (lf 33539064504349) (lf 33539064504349)) (node (lf 12691792317210438467608) (lf 124809334915092) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227943) (lf 7010555462912068419604) (lf 3227943) (lf 3227943))) (node (node (lf 14966841487) (lf 6040240156) (lf 140752388145222) (lf 14966841487)) (node (lf 8412670172895966150788) (lf 139646433361974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960348811304) (lf 124809469362224) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277145) (lf 1153025968278323222) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1171591) (lf 9060614172) (lf 1044936279357980728) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1144013269854748716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 954876378217087054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111830139851395718072385586) (lf 120957017620492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13892706443) (lf 963872583764852794) (lf 6936768496512700645414) (lf 13892706443)) (node (lf 828761849185206420) (lf 927840484519755828) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327403610133) (lf 1135033558256894048) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249067261) (lf 1153018271159943182) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972893717) (lf 139647037456480) (lf 1044957171689521208) (lf 5972893717)) (node (lf 12685099188) (lf 1035930175722176566) (lf 12685099188) (lf 12685099188)) (node (lf 138553297895628) (lf 1022431474957811738) (lf 138553297895628) (lf 138553297895628)) (node (lf 3424567) (lf 1153024868632461332) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 1135009369000722460) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 9371873833230728282170) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007659) (lf 1130517868296405052) (lf 1007659) (lf 1007659)) (node (lf 3391845) (lf 120957017735194) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646727) (lf 117656670355500) (lf 891820489096872004) (lf 1646727)) (node (lf 855780697633505422) (lf 1035930175722176556) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858267791) (lf 1026933972255146062) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800631) (lf 990893082486964236) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 1026932874152804428) (lf 1153022671488221232) (lf 11879587985)) (node (lf 31339772813353) (lf 9371783757939645825076) (lf 31339772813353) (lf 31339772813353)) (node (lf 972894631594852500) (lf 1022401787203895308) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178765) (lf 1153035863346249742) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 98959536521244) (lf 990906279847919676) (lf 50031738707987)) (node (lf 4228325425) (lf 113256140750902) (lf 4228325425) (lf 4228325425)) (node (lf 1892579) (lf 15235514528) (lf 1892579) (lf 1892579)) (node (lf 3424579) (lf 1153049057888632852) (lf 3424579) (lf 3424579))) (node (node (lf 56628540153895) (lf 113257214492700) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 102262098313274) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 124809335308356) (lf 1663147) (lf 1663147)) (node (lf 3441009) (lf 7674692296060883664922) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 792723705108496420) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 138546787336220) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 8486430127586663841868) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 17181728988) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 98964972765236) (lf 14899970208) (lf 11476770955)) (node (lf 3691405331) (lf 116554273030188) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 1144030862041284692) (lf 53331750395977) (lf 53331750395977)) (node (lf 2072701) (lf 990910674673270796) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 1135023663256404052) (lf 999913478297354288) (lf 46732801187861)) (node (lf 102816351084699) (lf 9371900851529957670964) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917878962176150) (lf 1022421578547707918) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326231) (lf 120957017686036) (lf 3326231) (lf 3326231))) (node (node (lf 12819112079) (lf 98962086723612) (lf 140752388079678) (lf 12819112079)) (node (lf 97926681079912863791333380) (lf 139646433181750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490127) (lf 7674674279463350894614) (lf 3490127) (lf 3490127)))) (node (node (node (lf 106501) (lf 102263507337244) (lf 936845490254381104) (lf 106501)) (node (lf 12550758539) (lf 1144052852273938460) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 1026932871938179148) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 720660612170072076) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112159850864772) (lf 126452763508790) (lf 7010609514903689986084) (lf 112159850864772)) (node (lf 103916265447603) (lf 7516979244) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107619411) (lf 139646433230938) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 792721504877281294) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777027746147745798) (lf 7516930055) (lf 990896383974686776) (lf 10256777027746147745798)) (node (lf 68723570860061) (lf 1035926877858742324) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564368585) (lf 1022401787874983958) (lf 14564368585) (lf 14564368585)) (node (lf 3457325) (lf 1153018271562596372) (lf 3457325) (lf 3457325))) (node (node (lf 999903581619568782) (lf 7516635164) (lf 122060556337232) (lf 999903581619568782)) (node (lf 56630687899719) (lf 7896125300132025040954) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 1022420481854636088) (lf 15638241481) (lf 15638241481)) (node (lf 3440987) (lf 999913476552523798) (lf 3440987) (lf 3440987)))) (node (node (node (lf 204805) (lf 139646903238684) (lf 891816091050360892) (lf 204805)) (node (lf 12819243179) (lf 6442893356) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898083468) (lf 8486466157483194499150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 6936714439023520940044) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 102262098051077) (lf 7674674288259443916838) (lf 3288473615)) (node (lf 34638441930791) (lf 98962489393204) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237843) (lf 1144052852273938528) (lf 121510599237843) (lf 121510599237843)) (node (lf 3252619) (lf 7010609502809062080526) (lf 3252619) (lf 3252619))) (node (node (lf 12416393367) (lf 1135032459349426276) (lf 7674701321951836094524) (lf 12416393367)) (node (lf 16912982196) (lf 927853678659469366) (lf 16912982196) (lf 16912982196)) (node (lf 17114587351) (lf 1044959918455324698) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 1153025968144105492) (lf 3359035) (lf 3359035))) (node (node (lf 55528894308389) (lf 112156226453532) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 8486457139288823463994) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 124809335242812) (lf 1941731) (lf 1941731)) (node (lf 3539301) (lf 6936714446720102334490) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646725) (lf 125351036813317) (lf 1044942876427747396) (lf 1646725)) (node (lf 1071961176731336846) (lf 927853678659469356) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609439695047) (lf 1144027563506401358) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248887001) (lf 7674692288364302270476) (lf 17248887001) (lf 17248887001))) (node (node (lf 1204243) (lf 963883578881130574) (lf 7674692308155511570480) (lf 1204243)) (node (lf 11511025036863824265240) (lf 918833286070501428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106587159) (lf 1022418279878557708) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162383) (lf 140752387686414) (lf 3162383) (lf 3162383))) (node (node (lf 12550627467) (lf 113254932512796) (lf 1153040264479834172) (lf 12550627467)) (node (lf 175926021685296) (lf 1144027563506122806) (lf 175926021685296) (lf 175926021685296)) (node (lf 64328477483045) (lf 127558583844968) (lf 64328477483045) (lf 64328477483045)) (node (lf 3260741) (lf 828750302433181718) (lf 3260741) (lf 3260741))) (node (node (lf 11342766243) (lf 116554273030172) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 1035930175722487866) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 124809335324742) (lf 8389533805) (lf 8389533805)) (node (lf 3539313) (lf 1153024869035114522) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 936838893184614436) (lf 1597573)) (node (lf 12416524453) (lf 7516979228) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 7896161338824648720460) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 17181925598) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 1144013270325116980) (lf 17181687968) (lf 11476885643)) (node (lf 12550824099) (lf 117653784674348) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192721) (lf 1035945568885276758) (lf 62128917192721) (lf 62128917192721)) (node (lf 1711436586065690684) (lf 140752387670028) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 83418980840616371656237060) (lf 117656804655190) (lf 122060556075056) (lf 83418980840616371656237060)) (node (lf 9224218816401005428890) (lf 9298122882434240004148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 140752723230734) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077))) (node (node (lf 12819062935) (lf 98963563118620) (lf 122060556238916) (lf 12819062935)) (node (lf 125907840311491) (lf 138546787385398) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071984270166999238) (lf 846773493613166640) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3424597) (lf 7305757412386998288406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155205) (lf 113258623778844) (lf 140749300826160) (lf 1155205)) (node (lf 24741897609229) (lf 954862082686615596) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960662733) (lf 9371972922318135263308) (lf 130306960662733) (lf 130306960662733)) (node (lf 958547) (lf 1153006176397639692) (lf 958547) (lf 958547))) (node (node (lf 1216014781417381894) (lf 138547391594550) (lf 8560136017098110894116) (lf 1216014781417381894)) (node (lf 103915996995733) (lf 125351842578476) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916691) (lf 1144040757645852762) (lf 14295916691) (lf 14295916691)) (node (lf 141304358887647) (lf 936836692953399310) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429659287) (lf 139646433181703) (lf 999906881764360248) (lf 14429659287)) (node (lf 4094009373) (lf 1144013269855240244) (lf 4094009373) (lf 4094009373)) (node (lf 1558312547387064346) (lf 1130506870629826582) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3309873) (lf 8560117993903508357140) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 927843783054671900) (lf 140752254074968) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 918836586081779770) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 124809335210040) (lf 893027) (lf 893027)) (node (lf 3318163) (lf 140752253534230) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598033) (lf 8925921324) (lf 122058408460348) (lf 598033)) (node (lf 16040468647) (lf 139646432886828) (lf 16040468647) (lf 16040468647)) (node (lf 12322920481182758551566) (lf 113256140849230) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389566565) (lf 6936768482219049484300) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 1135009369605242938) (lf 999907980068044838) (lf 5436219409)) (node (lf 34638307680295) (lf 7527109350565335220276) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785941) (lf 1144039658134306916) (lf 121510330785941) (lf 121510330785941)) (node (lf 3547567) (lf 7674701296663068655630) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 126452763590758) (lf 1153025970828460092) (lf 14563877013)) (node (lf 8523341879) (lf 112156629106742) (lf 8523341879) (lf 8523341879)) (node (lf 23623114840) (lf 124806919094328) (lf 23623114840) (lf 23623114840)) (node (lf 3506491) (lf 990906277163565076) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436579) (lf 1135019264605519900) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 963872581281824826) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 140750105632828) (lf 1958115) (lf 1958115)) (node (lf 3457383) (lf 990888685379911706) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384601) (lf 126452763508780) (lf 120959567921222) (lf 1384601)) (node (lf 62125695672361) (lf 112156629106732) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405532684431) (lf 116554675732564) (lf 131405532684431) (lf 131405532684431)) (node (lf 17181769944) (lf 1153024868095590412) (lf 17181769944) (lf 17181769944))) (node (node (lf 10134659219) (lf 1026933973664432206) (lf 8560136023695180660784) (lf 10134659219)) (node (lf 1531963) (lf 9371864822732938641460) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788950) (lf 1022431474018287628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326223) (lf 1153003977911222292) (lf 3326223) (lf 3326223))) (node (node (lf 33537051025421) (lf 6442811420) (lf 140752388063292) (lf 33537051025421)) (node (lf 4765294659) (lf 1144030862041055286) (lf 4765294659) (lf 4765294659)) (node (lf 107598382910851810972958756) (lf 1022418281489170468) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227975) (lf 972865490509299734) (lf 3227975) (lf 3227975))) (node (node (lf 1384489) (lf 116555749425180) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1026922977138868282) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1022435876628267088) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 1153025968546758682) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 1153035864151556122) (lf 90119)) (node (lf 3288670245) (lf 1026938369496236060) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 1135009369001164858) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 140752723771472) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 139647037456428) (lf 120960239009872) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 963883575726948396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125265038) (lf 116555749523540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1024123) (lf 1153025967607234572) (lf 1024123) (lf 1024123))) (node (node (lf 12013723795) (lf 1135020364855738446) (lf 8560145030894435418160) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 927840486801653812) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881991) (lf 140752723214348) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293461) (lf 747685509006147604) (lf 3293461) (lf 3293461))) (node (node (lf 10805797015) (lf 139646432804892) (lf 999913479236878398) (lf 10805797015)) (node (lf 13624729795) (lf 117655261069366) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 124809335046180) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440973) (lf 7674593214670058078230) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204363) (lf 8925839388) (lf 846768000148668454) (lf 1204363)) (node (lf 1400875) (lf 1135032458745249820) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 963882477960216652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958095) (lf 1152999579327774732) (lf 1958095) (lf 1958095))) (node (node (lf 80999653353768227677749252) (lf 113258623778870) (lf 990888686051000356) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 6443188268) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 1135024762163953750) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104127525053) (lf 1153002877996924942) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 954846693886673028) (lf 1144031962022789206) (lf 7231970454783723536440) (lf 954846693886673028)) (node (lf 4094124061) (lf 1135006070466101300) (lf 4094124061) (lf 4094124061)) (node (lf 53332287332425) (lf 846758100450377748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309861) (lf 990882087907393556) (lf 3309861) (lf 3309861))) (node (node (lf 12819030159) (lf 113254932594716) (lf 999917877820325958) (lf 12819030159)) (node (lf 7822338331541218279556) (lf 126451354222646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 1022431476434206768) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178841) (lf 1153024868766679062) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 9060483100) (lf 972878685319921720) (lf 188423)) (node (lf 59926403915789) (lf 1035926877187244076) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 7896161339924160348238) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 846764700271607820) (lf 811091) (lf 811091))) (node (node (lf 13892722831) (lf 927843786880041018) (lf 1153035864822644772) (lf 13892722831)) (node (lf 103915996881045) (lf 138546787516460) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369429) (lf 1135032458745249888) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153061709118423230) (lf 999890386271125518) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 3825410071) (lf 138547391594592) (lf 999917876880801848) (lf 3825410071)) (node (lf 68723570810909) (lf 102260621656118) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832795852) (lf 124805308432410) (lf 14832795852) (lf 14832795852)) (node (lf 3506485) (lf 990895282047123476) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 1026922976333217820) (lf 140753059430504) (lf 12013838499)) (node (lf 127007486173379) (lf 8486430117691059191866) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 1022424880169648188) (lf 909355) (lf 909355)) (node (lf 3490145) (lf 828750302701617178) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187975) (lf 113258757996588) (lf 120959031050302) (lf 1187975)) (node (lf 16040583335) (lf 102260621656108) (lf 16040583335) (lf 16040583335)) (node (lf 114912858300559) (lf 113257214640206) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852433461) (lf 1153018271025725452) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805715085) (lf 963882479369502796) (lf 6936804530807277813808) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 837768493180338228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 127558583541864) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 999907978457432078) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 139646903238768) (lf 7674737350748855124028) (lf 32437539397651)) (node (lf 2089151) (lf 954876376337989686) (lf 2089151) (lf 2089151)) (node (lf 843875) (lf 124807858618438) (lf 843875) (lf 843875)) (node (lf 3473729) (lf 1044956069761974292) (lf 3473729) (lf 3473729))) (node (node (lf 1026919682161262724) (lf 113256140750876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 9371909862027747311674) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755)) (node (lf 3285391) (lf 999900282681229338) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 140752253567002) (lf 548875)) (node (lf 7046832169) (lf 6443188252) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 927853679464792140) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 140752723837016) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 954862085975212084) (lf 120960775880792) (lf 2885902347)) (node (lf 3959857203) (lf 113257214492716) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 1035944470044786772) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072827) (lf 990906276626694156) (lf 2072827) (lf 2072827))) (node (node (lf 7748434236364146507923) (lf 116557293027412) (lf 1153029268558086192) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 954862083089530932) (lf 103916399648939) (lf 103916399648939)) (node (lf 118211661586583) (lf 124805308334094) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227927) (lf 855771900063236116) (lf 3227927) (lf 3227927))) (node (node (lf 10805764239) (lf 927840484519739420) (lf 122060556189758) (lf 10805764239)) (node (lf 1613893) (lf 125351037190198) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022418281623388198) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 999895884366217238) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597587) (lf 98965106622492) (lf 828759099197292592) (lf 1597587)) (node (lf 1532075) (lf 1144040757645852700) (lf 1532075) (lf 1532075)) (node (lf 114912724082829) (lf 1026932871938129996) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 7231790286609372577804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174300680324) (lf 9060433974) (lf 7231952429390097743908) (lf 79174300680324)) (node (lf 93091568025198314593337380) (lf 138546787336236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 126450683084890) (lf 1728595) (lf 1728595)) (node (lf 1139548160517701820) (lf 999881590177972238) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1237015) (lf 125353386082394) (lf 8560136028093227171896) (lf 1237015)) (node (lf 68723570860085) (lf 1144013269855109172) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384981) (lf 124809469132820) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 7674638249566820237332) (lf 3260711) (lf 3260711))) (node (node (lf 855771900466610318) (lf 6442893340) (lf 1153049061244076102) (lf 855771900466610318)) (node (lf 8412670172896167501956) (lf 1144052852273938486) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282160193960214593576) (lf 1044959919931719728) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3342681) (lf 990900779739562006) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1237127) (lf 138547391594524) (lf 140749837697080) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 102258474139692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 9371900865823608832078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 122056529248268) (lf 2056419) (lf 2056419))) (node (node (lf 1695887) (lf 102263507599418) (lf 999895885439959078) (lf 1695887)) (node (lf 846776247694688404) (lf 954862082686631988) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12544308436063486623812) (lf 1144040757645852768) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249059068) (lf 6936804512115580141582) (lf 17249059068) (lf 17249059068))) (node (node (lf 5973155865) (lf 1035953267547095140) (lf 140752388030520) (lf 5973155865)) (node (lf 138551150198964) (lf 102262098051126) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553297895628) (lf 1022435873004388378) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178809) (lf 7674701299961603538964) (lf 3178809) (lf 3178809))) (node (node (lf 8338730055520019054755) (lf 1144016568389681180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 7896161328929044070458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1022435875286089788) (lf 614443) (lf 614443)) (node (lf 3424613) (lf 122056529362970) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1187973) (lf 6040158213) (lf 936856485370658884) (lf 1187973)) (node (lf 1071961176731369638) (lf 102262098051116) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131406606508239) (lf 1035941171509903438) (lf 131406606508239) (lf 131406606508239)) (node (lf 7986798679) (lf 999900281741705228) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 112159112429644) (lf 7010609521500759752752) (lf 14027071633)) (node (lf 3825655849) (lf 7600977391653600460852) (lf 3825655849) (lf 3825655849)) (node (lf 990909030104334484) (lf 124805308317708) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195149) (lf 999917874062229518) (lf 3195149) (lf 3195149))) (node (node (lf 10404224881745549475850) (lf 3624239132) (lf 999913479102660668) (lf 10404224881745549475850)) (node (lf 4094107697) (lf 1026933971449659446) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 16846127264) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 6936669408524805292054) (lf 3178821) (lf 3178821))) (node (node (lf 10846928731713944436742) (lf 1135020364117164060) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14027399367) (lf 1135009369000984634) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 124809469526084) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457393) (lf 7969840201240773361690) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 828752502127525924) (lf 1138821)) (node (lf 12416524455) (lf 139646433181724) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 927853680941187148) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 17181925596) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 1026919680013271092) (lf 127558114082920) (lf 13624254603)) (node (lf 12550840499) (lf 116554675683372) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 117654187360342) (lf 62128917192781) (lf 62128917192781)) (node (lf 1711436586065756268) (lf 122060555780108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83417800140907063963435012) (lf 1144030862511161428) (lf 1153035865627951152) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 963869282344288308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 972895731106496662) (lf 1022424877082640398) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162395) (lf 122056529313812) (lf 3162395) (lf 3162395))) (node (node (lf 14966595727) (lf 98962489376796) (lf 990900782826569796) (lf 14966595727)) (node (lf 97926681115941660810297348) (lf 125351037239350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 124809335062566) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244369) (lf 999900282412793878) (lf 3244369) (lf 3244369)))) (node (node (node (lf 172037) (lf 102263641554972) (lf 120958091526192) (lf 172037)) (node (lf 26941055131685) (lf 837768490630152236) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 112157703012428) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488242360368) (lf 6936669403027247153164) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 126452897726518) (lf 7674692301558441803812) (lf 1171471)) (node (lf 101716973740197) (lf 138546787385388) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151171) (lf 125351842578522) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884832141374) (lf 828750301896310798) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 84023517546404981246148614) (lf 9060614234) (lf 8560145035292481929272) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 9298194940028278063156) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 124805308399638) (lf 14564368537) (lf 14564368537)) (node (lf 3506477) (lf 6936804515414115024916) (lf 3506477) (lf 3506477))) (node (node (lf 999903581619536014) (lf 138546787041308) (lf 140752254009424) (lf 999903581619536014)) (node (lf 56630687883331) (lf 918836584605384762) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638241449) (lf 1130506872911527992) (lf 15638241449) (lf 15638241449)) (node (lf 3473755) (lf 1153035863883120662) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598021) (lf 139646432673799) (lf 936852087324147772) (lf 598021)) (node (lf 11879669903) (lf 125351036895276) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 963883577471844430) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7674584201973245181964) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 102263507779642) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 34638441930775) (lf 98963563135028) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530437) (lf 1035953266137808996) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 990895281644470286) (lf 3260675) (lf 3260675))) (node (node (lf 14563877015) (lf 1144039658604183652) (lf 7969849227131725791292) (lf 14563877015)) (node (lf 1564735) (lf 954875276826345526) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 124805576917028) (lf 17114587343) (lf 17114587343)) (node (lf 3391803) (lf 999906879348441108) (lf 3391803) (lf 3391803))) (node (node (lf 55528894341157) (lf 112156629106716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 954865383100809274) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 138003474776124) (lf 2056429) (lf 2056429)) (node (lf 3359079) (lf 6936768489915630878746) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253521) (lf 125353251864620) (lf 140750643003460) (lf 1253521)) (node (lf 1071961176328683662) (lf 954875276826345516) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 113813078204559) (lf 9372081009808703979598) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248886969) (lf 7969840193544191967244) (lf 17248886969) (lf 17248886969))) (node (node (lf 1543675923) (lf 963883579015348302) (lf 7969840213335401267248) (lf 1543675923)) (node (lf 12416622761) (lf 918833286473154612) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 1022420478901846028) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 1153049057485979662) (lf 3211535) (lf 3211535))) (node (node (lf 102264984453258) (lf 116553870049308) (lf 122060556173372) (lf 102264984453258)) (node (lf 175926021652528) (lf 116554273030198) (lf 175926021652528) (lf 175926021652528)) (node (lf 57731139018789) (lf 17181728928) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 846764700942696470) (lf 3342661) (lf 3342661))) (node (node (lf 15503532199) (lf 116554675683356) (lf 15503532199) (lf 15503532199)) (node (lf 14564270277) (lf 102262098362426) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 124809469542470) (lf 7584194637) (lf 7584194637)) (node (lf 3359091) (lf 7674701303260138422298) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 120957286219812) (lf 1138823)) (node (lf 15637749925) (lf 138546787385372) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 954875277229064268) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 140753059471464) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 1144013270459334708) (lf 140753058922600) (lf 13624369291)) (node (lf 12550824083) (lf 117654187327532) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 117655261151318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14020088513050675347516) (lf 1153049057351761932) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117108257235091) (lf 1026938371710943318) (lf 140752253747248) (lf 117108257235091)) (node (lf 9224227823600260169882) (lf 9371909858729212428340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348821) (lf 124805308383252) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 6789140490831622602772) (lf 3522845) (lf 3522845))) (node (node (lf 14966546583) (lf 1135006070465789980) (lf 140752253911108) (lf 14966546583)) (node (lf 125908377182403) (lf 139646433230902) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071984270166999206) (lf 1022420481317765168) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490133) (lf 7674692293861860409366) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1220741) (lf 113254932381703) (lf 846777895753318456) (lf 1220741)) (node (lf 33538393350181) (lf 963869282075574316) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 1035940071998275660) (lf 121510062301325) (lf 121510062301325)) (node (lf 958515) (lf 738678309214519308) (lf 958515) (lf 958515))) (node (node (lf 1216014781350232070) (lf 139646903238710) (lf 1153024869706203172) (lf 1216014781350232070)) (node (lf 99517816152213) (lf 1135032458745249836) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 138546787516506) (lf 14430134467) (lf 14430134467)) (node (lf 141304358887615) (lf 120957017636878) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14429642899) (lf 139647037456474) (lf 999907981276004408) (lf 14429642899)) (node (lf 8389107757) (lf 9372080995515052818484) (lf 8389107757) (lf 8389107757)) (node (lf 1558312547386998810) (lf 1022424877619511318) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3375413) (lf 1153022669609173012) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 954865381221548060) (lf 140752388292696) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 9298077849736501100602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 1044959920468590648) (lf 893003) (lf 893003)) (node (lf 3375457) (lf 140752387751958) (lf 3375457) (lf 3375457)))) (node (node (node (lf 335897) (lf 102263507337260) (lf 1044938478381236284) (lf 335897)) (node (lf 12819243151) (lf 918836583665713196) (lf 12819243151) (lf 12819243151)) (node (lf 12322920481182758518798) (lf 113257214591054) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389566549) (lf 7010555458514021908492) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956877) (lf 1144016568860000314) (lf 999913477626265638) (lf 9731956877)) (node (lf 30239992635415) (lf 7600896326860307644468) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1135033558256975974) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 999903580410855438) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 126451354222599) (lf 7674728343549600366652) (lf 12416458905)) (node (lf 69823216705591) (lf 1026932871938015286) (lf 69823216705591) (lf 69823216705591)) (node (lf 23623114832) (lf 124807187529788) (lf 23623114832) (lf 23623114832)) (node (lf 3522875) (lf 999913476418306068) (lf 3522875) (lf 3522875))) (node (node (lf 125906229469349) (lf 1144026463994478620) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 8412679170193105797178) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 140752723607612) (lf 2056431) (lf 2056431)) (node (lf 3309929) (lf 999895884634652698) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1646745) (lf 8926396460) (lf 122059079548998) (lf 1646745)) (node (lf 3288702993) (lf 1035940071326973996) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 116555749474388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17181769912) (lf 7231979437793722482700) (lf 17181769912) (lf 17181769912))) (node (node (lf 10403094675) (lf 1035941173053407310) (lf 1153024870511509552) (lf 10403094675)) (node (lf 32439015923739) (lf 7822347327737772490804) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104419007622332438) (lf 1022435872064864268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178773) (lf 720660612706942996) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 125351036813340) (lf 1153049060572987452) (lf 33537050976269)) (node (lf 97322144410151951708749891) (lf 117653784674358) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 1022420480512458788) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 120957017702422) (lf 3260743) (lf 3260743))) (node (node (lf 2751782949) (lf 1135023662652096540) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 9371972912422530613306) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 120960238510160) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 1153030366593335322) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 990910675612794906) (lf 548871)) (node (lf 3825541157) (lf 117655261069340) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1144016568390123578) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 124809335472216) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812045835) (lf 98964972421172) (lf 122059750637648) (lf 1812045835)) (node (lf 11879645328) (lf 113255738097708) (lf 11879645328) (lf 11879645328)) (node (lf 8781650092016033906830) (lf 1135023662652194900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1040507) (lf 990900779068473356) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 1144027563976278094) (lf 1153025970023153712) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 9298086853637220974644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881943) (lf 1022398488803180558) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326229) (lf 792721505279934484) (lf 3326229) (lf 3326229))) (node (node (lf 10805797007) (lf 98959670804508) (lf 8560226103384309628990) (lf 10805797007)) (node (lf 14161600707) (lf 1135024762163740726) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 124809469263908) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457357) (lf 990883187553255446) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 2953019399) (lf 120957420437542) (lf 1335435)) (node (lf 3959791659) (lf 1144039658134208540) (lf 3959791659) (lf 3959791659)) (node (lf 12249124496039062568972) (lf 9298122895628379537484) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913489) (lf 720657313635139596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000833945388945089052676) (lf 116557158711350) (lf 999895885305741348) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 125351037190188) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791199888) (lf 1144031961552912470) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153060609606910172) (lf 720658413281001486) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 7822230218758660702340) (lf 8926265434) (lf 7674692312553558081592) (lf 7822230218758660702340)) (node (lf 8389107771) (lf 1144013269855060020) (lf 8389107771) (lf 8389107771)) (node (lf 103971162662587912732344344) (lf 1022420479438716948) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326245) (lf 6789194534027151147028) (lf 3326245) (lf 3326245))) (node (node (lf 14966513807) (lf 116553870131228) (lf 122060556255302) (lf 14966513807)) (node (lf 8412634141899923931268) (lf 1144040757645852726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 1022435874480783408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211609) (lf 7674701301061115166742) (lf 3211609) (lf 3211609)))) (node (node (node (lf 319495) (lf 125353251864604) (lf 120958628397112) (lf 319495)) (node (lf 90671650296583557193433100) (lf 98963563118636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 954876376740692046) (lf 130306960629901) (lf 130306960629901)) (node (lf 811059) (lf 855771899526365196) (lf 811059) (lf 811059))) (node (node (lf 13892722831) (lf 954865384510095418) (lf 140752387866660) (lf 13892722831)) (node (lf 846777897163571364) (lf 139646433361964) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 46734814781461) (lf 1144039658134208608) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445881521099197104318) (lf 6936768483318561112078) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972893719) (lf 138547525812320) (lf 122060556140600) (lf 5972893719)) (node (lf 68723570745373) (lf 102261024309302) (lf 68723570745373) (lf 68723570745373)) (node (lf 16913244372) (lf 1022424877887946778) (lf 16913244372) (lf 16913244372)) (node (lf 3522869) (lf 999902481301864468) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 1035930175722176540) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 927843785336537146) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 1130511271226540092) (lf 811083) (lf 811083)) (node (lf 3514795) (lf 846764701211131930) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 116553870049285) (lf 122058542678078) (lf 1253511)) (node (lf 16040386703) (lf 102261024309292) (lf 16040386703) (lf 16040386703)) (node (lf 122609573945543) (lf 1135020364117311566) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523800679) (lf 6936804511016068513804) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 112159112249420) (lf 999900284157624368) (lf 11879456909)) (node (lf 1515577) (lf 837768494254080052) (lf 1515577) (lf 1515577)) (node (lf 990910679573217476) (lf 1022395190134030348) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293449) (lf 990906276760911886) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442067) (lf 139647037456496) (lf 999907981544439868) (lf 50029725442067)) (node (lf 4228358201) (lf 963883575726948406) (lf 4228358201) (lf 4228358201)) (node (lf 811043) (lf 124808529707088) (lf 811043) (lf 811043)) (node (lf 3522881) (lf 140752253517844) (lf 3522881) (lf 3522881))) (node (node (lf 1026919682362613892) (lf 1026933971449659420) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047094345) (lf 102261024571450) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 1022431477776384068) (lf 2056395) (lf 2056395)) (node (lf 3375473) (lf 1153022670011826202) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 140752387784730) (lf 286739)) (node (lf 7046897705) (lf 125351037190172) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 927853679867445324) (lf 13893214411) (lf 13893214411)) (node (lf 7584211047) (lf 15235530972) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 963869285229969460) (lf 122060287508568) (lf 9597722763)) (node (lf 3959873587) (lf 1144027563506122796) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192783) (lf 9371981933915436531796) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089211) (lf 999913475881435148) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 1026937272199315540) (lf 1153030368069730352) (lf 1220629)) (node (lf 103916399648923) (lf 954862083492184116) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976533143) (lf 1022413881966198798) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 936836693356052500) (lf 3277079) (lf 3277079))) (node (node (lf 12819112087) (lf 954862082686615580) (lf 140752253861950) (lf 12819112087)) (node (lf 55531042086981) (lf 7516930102) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1022420480646676518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440975) (lf 1153018271696814102) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597603) (lf 8925921308) (lf 846773497706807344) (lf 1597603)) (node (lf 1400971) (lf 138546787516444) (lf 1400971) (lf 1400971)) (node (lf 121509793849541) (lf 112157702963276) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 8559955859918876213260) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 9060483126) (lf 7674674287159932289060) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 139646433181740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 7516979290) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 990876589946519566) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 7516930053) (lf 1153024871048380472) (lf 47832447000599)) (node (lf 33539064438813) (lf 1026919678603984948) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564384969) (lf 1044959918052671508) (lf 14564384969) (lf 14564384969)) (node (lf 3309863) (lf 7969786154746709934100) (lf 3309863) (lf 3309863))) (node (node (lf 999887088542466190) (lf 125351036895260) (lf 990910679236673616) (lf 999887088542466190)) (node (lf 1630279) (lf 7600977394952135344186) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 140752723509296) (lf 15638257893) (lf 15638257893)) (node (lf 3359067) (lf 999907978994302998) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 138547525812252) (lf 855787294031331388) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 112155286749228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 963883576398102606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 1044923083876270092) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 102263641817146) (lf 8560081975002093977638) (lf 1187857)) (node (lf 846777897163456660) (lf 963869282075590708) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544308436063486623764) (lf 138546787516512) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 7674674275065304383502) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 1035953267681312868) (lf 7231979464182001549372) (lf 10268893333)) (node (lf 16912982202) (lf 1135009369000722486) (lf 16912982202) (lf 16912982202)) (node (lf 140202699579599) (lf 124809334964250) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277113) (lf 7969849205141493235732) (lf 3277113) (lf 3277113))) (node (node (lf 1351717) (lf 927853678659469340) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 954865381624414266) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1130522266342981692) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457381) (lf 1044923084815794202) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253509) (lf 8926216236) (lf 972885282389688388) (lf 1253509)) (node (lf 1071953479747289230) (lf 1135009369000722476) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945487) (lf 9371981930616901648462) (lf 122609573945487) (lf 122609573945487)) (node (lf 7986798647) (lf 1153022669072302092) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1144026464464650316) (lf 7231970450385677025328) (lf 14027202705)) (node (lf 3825655833) (lf 7822338320538517733428) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573102740) (lf 1022407284762116108) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3244301) (lf 122060555796494) (lf 3244301) (lf 3244301))) (node (node (lf 10404368996933625331722) (lf 102258474057756) (lf 1153035866433257532) (lf 10404368996933625331722)) (node (lf 1441185969646010416) (lf 113257214492726) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859747) (lf 15235530912) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 1153006177068728342) (lf 3195205) (lf 3195205))) (node (node (lf 10847144904496058220550) (lf 1144027563506122780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 1144016568389943354) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1044959921273897028) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 990895282449776666) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 846766900637040676) (lf 1204357)) (node (lf 15637749927) (lf 125351037239324) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 9298086866831360507980) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 127558584352872) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 98964972896308) (lf 17181671584) (lf 10403045515)) (node (lf 12148170915) (lf 116555749425196) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395921) (lf 117655261102166) (lf 53331750395921) (lf 53331750395921)) (node (lf 14020088513050675347516) (lf 1044956069225103372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980732527781374738436) (lf 1144030862645379156) (lf 999917876343930928) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 963869282746941492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 999917878962077846) (lf 1022431474152505358) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277083) (lf 1044923084413141012) (lf 3277083) (lf 3277083))) (node (node (lf 14966841505) (lf 1026919677798285340) (lf 999913479639531588) (lf 14966841505)) (node (lf 97926681115943860034904068) (lf 126450683084854) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 140752723427366) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 7010609507207108591638) (lf 3342673) (lf 3342673)))) (node (node (node (lf 303109) (lf 112159112134684) (lf 122057603153968) (lf 303109)) (node (lf 26941055131661) (lf 918833285130780716) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1135019264605683788) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 7674539165976971395084) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1215980696489771014) (lf 8926396470) (lf 990895283120865316) (lf 1215980696489771014)) (node (lf 101716973740181) (lf 139646433230892) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1144039658134208602) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884832075838) (lf 846764700405825550) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10256777044238889312262) (lf 138547391594586) (lf 1153025970560024632) (lf 10256777044238889312262)) (node (lf 4094074909) (lf 9371981916323250487348) (lf 4094074909) (lf 4094074909)) (node (lf 977398781112287384) (lf 1022413882503069718) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3522861) (lf 7674674278363839266836) (lf 3522861) (lf 3522861))) (node (node (lf 999903581216882830) (lf 139646432886812) (lf 140752388227152) (lf 999903581216882830)) (node (lf 56630687948871) (lf 918836585008037946) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 1022424879901212728) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490139) (lf 999917874599100438) (lf 3490139) (lf 3490139)))) (node (node (node (lf 204817) (lf 139647037456412) (lf 972880884343177276) (lf 204817)) (node (lf 12819243175) (lf 7516635180) (lf 12819243175) (lf 12819243175)) (node (lf 44535523106831) (lf 9298122896727891165262) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 999889286625263628) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 102262098051079) (lf 1153024869840420902) (lf 3288473613)) (node (lf 31339772698647) (lf 1135006070465806388) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 9371981942711529554020) (lf 119311307530389) (lf 119311307530389)) (node (lf 3416479) (lf 999902480899211278) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 1144039658738401380) (lf 990896384243122236) (lf 10805780629)) (node (lf 4228341815) (lf 963882476215304246) (lf 4228341815) (lf 4228341815)) (node (lf 139652943757518) (lf 124805711134758) (lf 139652943757518) (lf 139652943757518)) (node (lf 3440955) (lf 1153030366190682132) (lf 3440955) (lf 3440955))) (node (node (lf 88253503491431971867082756) (lf 1026932871938015260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 9371900854828492554298) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 138003608993852) (lf 1941707) (lf 1941707)) (node (lf 3408231) (lf 7010555466210603302938) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384593) (lf 125351036813319) (lf 936857584882286662) (lf 1384593)) (node (lf 1450033) (lf 963882476215304236) (lf 1450033) (lf 1450033)) (node (lf 131406606491847) (lf 963886874932985940) (lf 131406606491847) (lf 131406606491847)) (node (lf 17248755897) (lf 990895281510252556) (lf 17248755897) (lf 17248755897))) (node (node (lf 1812111379) (lf 113258623877198) (lf 990895283926171696) (lf 1812111379)) (node (lf 12416622745) (lf 8412634130898297126964) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254295) (lf 1022424876948422668) (lf 65426915254295) (lf 65426915254295)) (node (lf 3244303) (lf 720658413683654676) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 117653515894812) (lf 140752253845564) (lf 15944730714125)) (node (lf 175925887434800) (lf 116554675683382) (lf 175925887434800) (lf 175925887434800)) (node (lf 107598678076773038304280644) (lf 17181925536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 891800697216483350) (lf 3162439) (lf 3162439))) (node (node (lf 15503515811) (lf 1026937269984591900) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1135009369001033786) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1044959921408114758) (lf 7584194605) (lf 7584194605)) (node (lf 3391859) (lf 7969849208440028119066) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1044925284241702948) (lf 1204359)) (node (lf 12416589993) (lf 139646433230876) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 963882476483821644) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 720654015100207116) (lf 1958119) (lf 1958119))) (node (node (lf 7453250302387237781643) (lf 102263507337270) (lf 1153012775078117412) (lf 7453250302387237781643)) (node (lf 837768498751226002) (lf 1026938369496236076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553901283135817486237712) (lf 1135024762163822678) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141304224653533) (lf 720657313769357326) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117110136283283) (lf 117656670568534) (lf 140752387964976) (lf 117110136283283)) (node (lf 1548349) (lf 98962489688116) (lf 1548349) (lf 1548349)) (node (lf 48934106603593) (lf 1022407285298987028) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 6936714443421567451156) (lf 3195173) (lf 3195173))) (node (node (lf 12819062927) (lf 1144013269854748700) (lf 140752388128836) (lf 12819062927)) (node (lf 117111747322053) (lf 125351842578486) (lf 117111747322053) (lf 117111747322053)) (node (lf 1044962122311188646) (lf 846773495223779376) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408215) (lf 7969840199041750106134) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1351813) (lf 113258757996572) (lf 855785095008075832) (lf 1351813)) (node (lf 26941055082509) (lf 98962086723628) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1135019264605814860) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 747685508469276684) (lf 974947) (lf 974947))) (node (node (lf 9731956875) (lf 139647037456438) (lf 990896382632509476) (lf 9731956875)) (node (lf 103916265447589) (lf 1144039658134208556) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 139646433362010) (lf 14430134419) (lf 14430134419)) (node (lf 141304358756543) (lf 122056529264654) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 963853893275631750) (lf 125353251864672) (lf 990906279579484216) (lf 963853893275631750)) (node (lf 8389107741) (lf 918836583665713206) (lf 8389107741) (lf 8389107741)) (node (lf 12765696388194831515674) (lf 1022425977131155478) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391797) (lf 7010609506107596963860) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 963872580610506780) (lf 127558248792168) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 9371864826031473524794) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 140752723574840) (lf 892971) (lf 892971)) (node (lf 3408225) (lf 1153049058022850582) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598041) (lf 112155286667269) (lf 140750106132540) (lf 598041)) (node (lf 16040583345) (lf 927843783054671916) (lf 16040583345) (lf 16040583345)) (node (lf 12322920480632667160590) (lf 1135020364117262414) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566517) (lf 7969786150348663422988) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715087) (lf 1144016568994218042) (lf 999917875672842278) (lf 10805715087)) (node (lf 34638307581975) (lf 7822257255745224917044) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 1144040757645934694) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 1153025967741452302) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 126452897808486) (lf 7969876248729490063420) (lf 14563942553)) (node (lf 1564859) (lf 112157702848566) (lf 1564859) (lf 1564859)) (node (lf 193520556769360) (lf 138001327063100) (lf 193520556769360) (lf 193520556769360)) (node (lf 3350935) (lf 1153035863748902932) (lf 3350935) (lf 3350935))) (node (node (lf 810740302977712260) (lf 954876376337989660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 8486466146488078221370) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 140754334220348) (lf 1958091) (lf 1958091)) (node (lf 3359083) (lf 1153018271965249562) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646761) (lf 7516553223) (lf 1044943975939375174) (lf 1646761)) (node (lf 7583703085) (lf 112157702848556) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 1135023662652145748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17181638840) (lf 7674701295563557027852) (lf 17181638840) (lf 17181638840))) (node (node (lf 12013707411) (lf 113258624057422) (lf 7969849220534656024624) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 7896134304032744914996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110882003) (lf 124809334849548) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195157) (lf 8559982885914686996500) (lf 3195157) (lf 3195157))) (node (node (lf 1279055281468424212) (lf 126450682658844) (lf 990899682912272446) (lf 1279055281468424212)) (node (lf 13356277955) (lf 117654187327542) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 1022424878559035428) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 122056529330198) (lf 3342663) (lf 3342663))) (node (node (lf 3288670247) (lf 1144030862041055260) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1035930176393625658) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 124809335406672) (lf 8389501005) (lf 8389501005)) (node (lf 3252619) (lf 7969930273233320935450) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 122060555894810) (lf 155659)) (node (lf 7046766629) (lf 1135024762163740700) (lf 7046766629) (lf 7046766629)) (node (lf 5302214667) (lf 9372080998813587701818) (lf 5302214667) (lf 5302214667)) (node (lf 16980484301) (lf 124809469689944) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812062219) (lf 918833288956182580) (lf 1044949473497514064) (lf 1812062219)) (node (lf 1466419) (lf 113256140750892) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1144030862041153620) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 1153030365653811212) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 1144027564110495822) (lf 7674728336952530599984) (lf 12013756563)) (node (lf 105016045559987) (lf 9371873829932193398836) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 828750302298963988) (lf 3162391) (lf 3162391))) (node (node (lf 12819112091) (lf 837768490630152220) (lf 1153035866567475262) (lf 12819112091)) (node (lf 14161633475) (lf 1144031961552699446) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 1044959919126413348) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490125) (lf 999890386807996438) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 9060057116) (lf 122056932065318) (lf 1597579)) (node (lf 3959775267) (lf 126451354222620) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082885) (lf 9371909871923351961676) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017446539126980612) (lf 117656670355510) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 126450683035692) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791167120) (lf 9372081014206750490710) (lf 114912791167120) (lf 114912791167120)) (node (lf 1153060609606910140) (lf 6124994650483552600078) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 954862087049461892) (lf 9060483162) (lf 7969840217733447778360) (lf 954862087049461892)) (node (lf 33539064504365) (lf 98963563479092) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691760790363645214744) (lf 1022424877485293588) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162407) (lf 6936768486617095995412) (lf 3162407) (lf 3162407))) (node (node (lf 14966841495) (lf 117653515976732) (lf 140752253927494) (lf 14966841495)) (node (lf 8412670170696942895236) (lf 138546787516470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 124809335144496) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227993) (lf 999903580947726358) (lf 3227993) (lf 3227993)))) (node (node (node (lf 581639) (lf 7516422149) (lf 122058140024888) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1135006070465789996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 954876377143345230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 936836692819181580) (lf 679987) (lf 679987))) (node (node (lf 1171595) (lf 954865384644313146) (lf 6789194543922755797030) (lf 1171595)) (node (lf 846777897163571348) (lf 1144052852273938476) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48933972254741) (lf 126451354222688) (lf 48933972254741) (lf 48933972254741)) (node (lf 1148555359906676926) (lf 7674638246268285353998) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3825410069) (lf 139646903238752) (lf 140752253812792) (lf 3825410069)) (node (lf 139100906021045) (lf 1026922976333217846) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913244364) (lf 1022425977399590938) (lf 16913244364) (lf 16913244364)) (node (lf 3359031) (lf 8560136008302017871892) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 102262098051100) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 9298086856935755857978) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 1022431477239513148) (lf 811051) (lf 811051)) (node (lf 3375461) (lf 936836693758705690) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384583) (lf 116557158711340) (lf 140750240350270) (lf 1384583)) (node (lf 16040583311) (lf 1026922976333217836) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967751) (lf 1144027563506270286) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523800663) (lf 7674674273965792755724) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 112159112298572) (lf 8560118009296671146032) (lf 14026940557)) (node (lf 3825655861) (lf 9297996781644673400884) (lf 3825655861) (lf 3825655861)) (node (lf 990910679573217428) (lf 1022398488668962828) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3326217) (lf 999913476015652878) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 1144052852743716988) (lf 1153030368875036732) (lf 50031738724379)) (node (lf 4228358193) (lf 113255738097718) (lf 4228358193) (lf 4228358193)) (node (lf 1876195) (lf 124809066578008) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 140752387735572) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1035941170838618140) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1035930175722438714) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1022435875822960708) (lf 2056363) (lf 2056363)) (node (lf 3408241) (lf 7010609509406131847194) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 1153049058291286042) (lf 548883)) (node (lf 11342766245) (lf 7516930076) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 8412643151291691417676) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 127558584336488) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 98964972716084) (lf 140751985180760) (lf 10403029131)) (node (lf 3691405347) (lf 963886874261880876) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434513) (lf 1135023662652325972) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056379) (lf 1153035863212032012) (lf 2056379) (lf 2056379))) (node (node (lf 29139004465171) (lf 116557158940756) (lf 990906279042613296) (lf 29139004465171)) (node (lf 103916399583387) (lf 954862084565925940) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878962176198) (lf 1022418280012775438) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293463) (lf 972865490375082004) (lf 3293463) (lf 3293463))) (node (node (lf 14966595735) (lf 963869282075574300) (lf 1044957172092174398) (lf 14966595735)) (node (lf 97926090784102505085681668) (lf 138546787336246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1130506871703568422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457359) (lf 6936804516513626652694) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 9060139036) (lf 855780696961564720) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 139646433361948) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1144026463994593356) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 6936651388628737638412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112159649513604) (lf 125353251864630) (lf 8560118002699601379364) (lf 112159649513604)) (node (lf 93091568025196665124454420) (lf 125351037239340) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107603027) (lf 138546787385434) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884832141422) (lf 1153006176531857422) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10256632912558071889926) (lf 8926396506) (lf 7674701319752812838968) (lf 10256632912558071889926)) (node (lf 68723570860077) (lf 9371972909123995729972) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564384921) (lf 140752723279892) (lf 14564384921) (lf 14564384921)) (node (lf 3375405) (lf 990888684977258516) (lf 3375405) (lf 3375405))) (node (node (lf 999903581619568790) (lf 126450682740764) (lf 999917878491414608) (lf 999903581619568790)) (node (lf 47834058006599) (lf 7822338323837052616762) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257833) (lf 140754334122032) (lf 15638257833) (lf 15638257833)) (node (lf 3391835) (lf 990906277297782806) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 139646432673797) (lf 882808891795603516) (lf 1630343)) (node (lf 11879669927) (lf 6040240172) (lf 11879669927) (lf 11879669927)) (node (lf 8707854107422429315212) (lf 8412679181188222074958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 140748226920460) (lf 2056371) (lf 2056371))) (node (node (lf 1140973581) (lf 1026922978548154426) (lf 6936804525309719674918) (lf 1140973581)) (node (lf 31339772796951) (lf 98962086740020) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308434414017740820) (lf 139646433362016) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 999900281875922958) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 125353251962980) (lf 7305766440476973973564) (lf 10805780631)) (node (lf 138551150198964) (lf 1144016568389681206) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967038159) (lf 124809469181978) (lf 14967038159) (lf 14967038159)) (node (lf 3309881) (lf 990896381558767636) (lf 3309881) (lf 3309881))) (node (node (lf 55528357437477) (lf 963882476215304220) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 954865382027067450) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 120958896332860) (lf 1958125) (lf 1958125)) (node (lf 3506533) (lf 140748227035162) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384581) (lf 6040158215) (lf 120959433703492) (lf 1384581)) (node (lf 1071961176731369614) (lf 1144016568389681196) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967695) (lf 1135020364117442638) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986667575) (lf 7010609501709550452748) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252850316) (lf 954876379626373198) (lf 7305757426680649449520) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 7896125296833490157620) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 1022413881831981068) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 140752253468686) (lf 3260685) (lf 3260685))) (node (node (lf 12550627475) (lf 112155286667292) (lf 990910677894496316) (lf 12550627475)) (node (lf 175926021685304) (lf 1135020364117164086) (lf 175926021685304) (lf 175926021685304)) (node (lf 1876069) (lf 16846143648) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 792721505414152214) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120682653817520134) (lf 963886874261880860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 1026922976333529146) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 140752723673156) (lf 7584194661) (lf 7584194661)) (node (lf 3506545) (lf 999902481704517658) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 855774099891798052) (lf 1335429)) (node (lf 11879653541) (lf 126450683084828) (lf 11879653541) (lf 11879653541)) (node (lf 927853687049044106) (lf 9371873843126332932172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 17181687907) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 1135006071070359604) (lf 127558248300648) (lf 13624270987)) (node (lf 12148170899) (lf 1144030862041055276) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1144031961552732246) (lf 62128917192777) (lf 62128917192777)) (node (lf 1711436586065756220) (lf 140752253452300) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 83418980840614172431630340) (lf 117656670437462) (lf 1153040263674527792) (lf 83418980840614172431630340)) (node (lf 9224227824150619963546) (lf 963869283820683316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917328870719638) (lf 124809469083662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3375389) (lf 140748226986004) (lf 3375389) (lf 3375389))) (node (node (lf 10403111055) (lf 1035926877187244060) (lf 8560226106682844512324) (lf 10403111055)) (node (lf 117111747289283) (lf 7516979254) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 1022418282294476848) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 7231970436092025864214) (lf 3375445) (lf 3375445)))) (node (node (node (lf 565253) (lf 113254932381701) (lf 1044931881311469616) (lf 565253)) (node (lf 33538124898341) (lf 927840484519739436) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724033677) (lf 1144026463994642508) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 8559982881516640485388) (lf 974965) (lf 974965))) (node (node (lf 9961593089371192508422) (lf 9060614198) (lf 999902482375606308) (lf 9961593089371192508422)) (node (lf 103915996995749) (lf 1035953265466703916) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295916739) (lf 126451354222682) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 891800696679612430) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118207768879251) (lf 139646903238746) (lf 990899682509619256) (lf 118207768879251)) (node (lf 8389107765) (lf 1135006070466281524) (lf 8389107765) (lf 8389107765)) (node (lf 1558312547387064394) (lf 1022420479572934678) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244337) (lf 990893083023835156) (lf 3244337) (lf 3244337))) (node (node (lf 10805772432) (lf 918836583665713180) (lf 1153049061915164752) (lf 10805772432)) (node (lf 98530627489893313900199942) (lf 8486421110491804434490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 1022425979412856888) (lf 909421) (lf 909421)) (node (lf 3539291) (lf 122060555862038) (lf 3539291) (lf 3539291)))) (node (node (node (lf 335889) (lf 98964972404780) (lf 120958896832572) (lf 335889)) (node (lf 11879637135) (lf 138546787041324) (lf 11879637135) (lf 11879637135)) (node (lf 12322920481182758551622) (lf 9371909873022863589454) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 137454121795762) (lf 1153011673955860492) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 5435957261) (lf 102263641997370) (lf 7674701309857208188966) (lf 5435957261)) (node (lf 65424767508503) (lf 1144013269854765108) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330785989) (lf 1135032458745348196) (lf 121510330785989) (lf 121510330785989)) (node (lf 3514795) (lf 1153024868229808142) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 126451354222597) (lf 8560145037491505184828) (lf 12416393365)) (node (lf 8523341883) (lf 112156226453558) (lf 8523341883) (lf 8523341883)) (node (lf 193520556769360) (lf 124806382223408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473723) (lf 7969930269934786052116) (lf 3473723) (lf 3473723))) (node (node (lf 88255274378863047984037892) (lf 112157702848540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 963872580879171642) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1044959920737026108) (lf 1941675) (lf 1941675)) (node (lf 3424615) (lf 7674638252865355120666) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646737) (lf 125353386082348) (lf 972886381901316166) (lf 1646737)) (node (lf 3288703017) (lf 112156226453548) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 963886876006727764) (lf 122609439662223) (lf 122609439662223)) (node (lf 15638143161) (lf 999902480764993548) (lf 15638143161) (lf 15638143161))) (node (node (lf 1812127763) (lf 113258758094926) (lf 999902483180912688) (lf 1812127763)) (node (lf 101716906541208) (lf 918833287546896436) (lf 101716906541208) (lf 101716906541208)) (node (lf 12618104419557713788998) (lf 1022425976460066828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260687) (lf 6936651393026784149524) (lf 3260687) (lf 3260687))) (node (node (lf 33537051025429) (lf 6040158236) (lf 1044957171957956668) (lf 33537051025429)) (node (lf 1597507) (lf 116555749425206) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1022413883442593828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 936836693490270230) (lf 3211591) (lf 3211591))) (node (node (lf 1035920284480454790) (lf 1035944469373550620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 1144016568389992506) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 140752723689542) (lf 8389501029) (lf 8389501029)) (node (lf 3424627) (lf 990896381961420826) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 140748495519780) (lf 1335431)) (node (lf 15637815465) (lf 1035953265466703900) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 963882476886474828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 6936615359831718608908) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 102263641554998) (lf 6789194542823244169252) (lf 1155085)) (node (lf 1482805) (lf 117655261069356) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1144031961552781398) (lf 114912858316945) (lf 114912858316945)) (node (lf 141304224653501) (lf 990873291411587086) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 117110136316053) (lf 117656804786262) (lf 1153049059767681072) (lf 117110136316053)) (node (lf 4094124085) (lf 1026919677798596660) (lf 4094124085) (lf 4094124085)) (node (lf 53332287348809) (lf 1022413882368851988) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227941) (lf 7231862348601457147924) (lf 3227941) (lf 3227941))) (node (node (lf 14966546575) (lf 102258474139676) (lf 999913479773749318) (lf 14966546575)) (node (lf 125907840344261) (lf 1135032458745249846) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 1130506872374657072) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424599) (lf 990895282181341206) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1613957) (lf 117656670355484) (lf 882806692772347960) (lf 1613957)) (node (lf 33538393350157) (lf 98962489376812) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629957) (lf 1144026463994773580) (lf 130306960629957) (lf 130306960629957)) (node (lf 974931) (lf 792721504743063564) (lf 974931) (lf 974931))) (node (node (lf 9731956875) (lf 918836587491065914) (lf 1153025969217847332) (lf 9731956875)) (node (lf 103916265447573) (lf 126451354222636) (lf 103916265447573) (lf 103916265447573)) (node (lf 963886882651390098) (lf 1144052852273938522) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1153061709118554334) (lf 140748226936846) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1253401) (lf 9060614240) (lf 999913478834225208) (lf 1253401)) (node (lf 33538661785629) (lf 954865381221548086) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053717709) (lf 124809334931478) (lf 139103053717709) (lf 139103053717709)) (node (lf 3424565) (lf 7674692292762348781588) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 102260621656092) (lf 17181688028) (lf 11208532131)) (node (lf 118211393167559) (lf 7896134307331279798330) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 1022421581634715708) (lf 909411) (lf 909411)) (node (lf 3440993) (lf 738678310154043418) (lf 3440993) (lf 3440993)))) (node (node (node (lf 598057) (lf 112159112134700) (lf 936853186835775550) (lf 598057)) (node (lf 16040468623) (lf 954865381221548076) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300615) (lf 1144027563506221134) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852564565) (lf 990888684440387596) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456911) (lf 927853682350473292) (lf 122060555993126) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 7896044232040197341236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237781) (lf 9372081023002843512934) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211529) (lf 999906878945787918) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 1144040758115811430) (lf 990899682778054716) (lf 14564139161)) (node (lf 17114325179) (lf 1135019264605519926) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 124807321747518) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 990910675210141716) (lf 3375425) (lf 3375425))) (node (node (lf 1026913085091496068) (lf 963883575726948380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 963872582355566650) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1022424880303865918) (lf 1958059) (lf 1958059)) (node (lf 3391851) (lf 6936804518712649908250) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7379454317793767374980) (lf 138547391594540) (lf 140750777221190) (lf 7379454317793767374980)) (node (lf 7583703081) (lf 1135019264605519916) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 1144030862041104468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15571026104) (lf 990896381021896716) (lf 15571026104) (lf 15571026104))) (node (node (lf 14161191059) (lf 113258758275150) (lf 990896383437815856) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 927840485325258804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 124809469067276) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227925) (lf 1153006176934510612) (lf 3227925) (lf 3227925))) (node (node (lf 1279055281468424204) (lf 7516553244) (lf 999907981678657598) (lf 1279055281468424204)) (node (lf 13624713411) (lf 1026938369496236086) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 1022425978070679588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375437) (lf 1044923084547358742) (lf 3375437) (lf 3375437))) (node (node (lf 3825541159) (lf 117653784674332) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 9298194943326812946490) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 124809469624400) (lf 8389500973) (lf 8389500973)) (node (lf 3449251) (lf 990906277566218266) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p39847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac432082fca5c31a241aa924ca5bf12c429b52dd81da12a403e8284a5b7194c2f552d98bea497a96bc8090f794b564028789902a1e22929c56324a54b4e33286130d5d49ce1da858e8f871f0c93952d1881a111a967c3f500fd1c4e40087128dc71b8c030474f8f721d3a966c4b109f11b6e36d872ea597183c95e52c98f5e1aba3f0c60f0d5d17363f085cca49f1a0c33386b28dab1b5440347af8d0e204c40b86db0daa20143d7924f0b761a62963c22b0bd54b160658480a5870e8422352bd8d0e1f0c95e9272a583195427352bf8d1e0d7c31086c6a57b1eb435786db0c6e201434952bb902a1eb2939c6870a7614e42e09272a5731a8484c52b78d0a1ad295ac7bd0ab54ace30b86b4a4131a3c90452b186e24abe40388090ec14ab64ab8788a55719a435947c38d06204c40b86db0daa20143d792aa8daf1b5c3e152ab8a7614e42dd86390d254aa630792a78cd21aba952c7ad0db64a8e3dd855aa543151c8df528f8bfe4a3c357529f896e12e4017529d8d1e0d84363529b8bfa4a5294cc7ad0db61f9431841f183e209ca94bc415082600ba94ac6850d264954949c6850cca184c35845938ac6164a948c5690c360f1c2cf528fa4aa1a62946c35f0d814a2e10a820f0b09477e8ef86ae8fbb1b6c3ee85cca513159c8ee91fd042a1612943c6d70f694a162fe92838d0a49fc3499281900a1b6c3d68813240949fe20286170d0a18dc31c86af094a14da93ec8090f5d49ee208840f005d49e635784a5894a1eba1c3c09b070e0424017527784fa18ba93ac7d7103149ce31f86aea4e315ac2b6802ea4df12348c3526d8cce1aba3c2c7ed0f0949ae40388090fcd49a68eb87e4a4cf100c34288170daa1ebc40986db100a1a4c31c8536a4cb183c931c6850d614986243925f84fa18c292ec6050bd5496e2b386030b094966065822b06ba09ba92bc22b04dd495692388128faf1ffc3eb47df8fbe1732929c3b50b2549462e687b30fda1f82927c6870a6e18e434b524d851a0bf2357c6850d5d492e29b84230eff1eb440a877ea4931eb4923c8151009491630e81f6a48718748fe46e38fc61b8a920c37d079548fe01e820f037e078291ec0e9036d48ee07f80fd0cad48e61498312a46f1954287513ba27607fc86c523589fa195a83bd23520ee0f5c840523587b20f8c83a52338076055c03f52318b2e0fbc90e522f837e077a916c04f070610341e451c98ace15ac1d25071a39241c41ee9086a0d341a41eb83d520d541a683a83dd20d148ae30285b4a453358c1eb8d64a44f489c83e83d520e1489e1ed83e120d147261f283e120d511c623891c8a44b186c911c40d0bd54876026921ca44303ec090521f81f6055c090521d83ee00b41e6521b8a12195a90cc3eb08ca129a90bc04f07de01fa90ac5ad03c1484e84d862b211148462b4868d0cad480e16582f6815700e4055471d90061c728fec20f009a06fc0fb477590021dd234dc6db100a1a6a8fdc6830ea21d6436d86d7100a1ed429c853b0c7216ec34d51f18d16180c35351e987f201fa8f1d1e30d36201436d87510fe60bf42e38648a3c716e42de864905fa47563fb87ff0ea9474e039853499170eb461dc4ad0a3613da0bec17d196d2e8e3118484944f20543a8495ba3fe155a4abc8150f75129636a88168943128403b84a48ea70f040174737a29a39bc20e915082fb289c66e91d30db61d7c0be816102ce2ff4347835d1746478a0beccdd144e474c36d87bb0ebe1c5c61d817d17f91b4634287530eb21b5436b88170f6a1abc2e0853a82fb255c4ad832306ae156c2ac817d02fe0dc41b783e30292035c10480610dc21b4439b87930506035c3429203014214ec202849c9877337451391d30db6201461d91d519b530ee66e8a2723a61b6c3e387bb0ebe1c5c8f485590a322e8c8f8831d068e1a840be817f157e2cc408681110142322c61d84ed07160e8466991e78ac219842fd91e6a3e31a3c34291e106a647c440b86d50f5e14e429d84af0806322c61d853f0c0e1aaa5d1c29316622e8c19a835905ce0dba8f7c111099947a63478a2723a61b6c38b91fb063a0d1c0bf8abf166202848f491ef187547ee51386a70d5247ec8fe51ef8c0e1a928e9c8130f5a1a148f786b30d5e0d4c2e091d30a76059c5fe520f85260b2a906c1af04b606b2905c51b0aad480e11287b50dae1d643d786d5102e0c841ab92028b07159c2c15209862e175c35552078e161ff437a52058d0a185c20286af0c7e14da901c68505fa19043594765903e0dc436cc6d90ec948061f98678a3ff475c3dd51fd944e2564303869d18762afc82e80a11cf2038c05851fb86722afa8fcc6990b7a0bf28fbc399005d475634291d5157d47d62b383a10b1147ce32e85ff06821a528f8c6850d6647be3348ba2a3db205c8f5c8090ea547a60be817f02220284645853f1875479e0e9857aa3cb1a143d687af0db61b5440288170d2616dc35751d38d1e1a1435791d30b8214ec0b091e384560c6a8f0c68f04560c4a8efc5cd102e1f7e40487dea3bb0a640fb51db8d0e12bc29b51d98ebe475e40a8812a3ab17fc34c8345144d474e5d186690532257435986af06a6182c30b8c6b0456032c139826f042207da8e8c6d71039473e19c80a11c85473619c91cb814205fa8e4c38307a1471e1ff83b508ad471603980790509) (q (ReplayFast.packedGroup 6 0x4aaa3e4c0e505090c0634483008aeb15842ba41138066044a2c7c5630b1d075e01a81d683ab00d40ea4391806e0e421c7c037071d0e4e01b8392814f00c405340a38062028a052c031014904ce02181328263010c0984135808604d2097c043025d045e0198116816b010405a40bb808202ea05cc041017107b602281ec83df01140f741eb808a07aa08cc03302310e5601b8394822b00cc08a43b9808e0ee21ddc04707750ede02383b6877b011c1de46b38d0a1aca2c8c5630b211e0640487808f8b20243e446e5902a1b923bdc8150fa51d1e40a874680231f8c00847718fc61dc2395c7e30e551c863f187208ddf1f8c37746f78fc61bda3bcc7e30ef51dbe3fe876e8e531ff4394470b8ffa1c2a37fc7fd0dfd1d9e3fe87788e8b1d9c3a247358ece1cd238dc7670e351e863e287a08f371f143cd47878f8a1e1a38cc7c50e3117363f685cc8f731fb43f5437b8ffe0dea39fc7ff0e7d1e663ff87988ee71ffc3e5475d8eba1dca3d5c75d0f551e563ae87948efb1d743be476d8f721f6a39cc7b90e711cb63dc872c8e471ee439146cf90061b3a3b4c8030ed91b3640086cc8e4f200439346498ff61922373c7f90c911b963f9864886f71da41bd40618dce018236fc6e500c11b7636f80608da71b7403040118da60042367c6cf00211d6e3ad8767103e498a959c68525650bf634482fc860b1a2418242ff8d120bfa181c68906051a4e34186928d331a0c34c453b8d0e14ea29bc6870a6d14e634385388a7b1a1c29e45778ac215da2bcc5610af115ee2b0857aa717013c9c5538d809e4e32922c04d24894e7e07280aaa517159c9455241809e490292cc62324b14e7630b926ca4731a3c91c4471809e11c2917c20f245d487e01d921ea46308549185221807648829cdc08f015507de02681f6879b013c1e643d1809e0f421e5c04f07950f2602783c8879f013c1e746c38d1a1b0a360c68d0d811b1634686c48d7f1a3435f46c78d1a1b1a0efc03d03bd477602691dc86371a3c18d46a98d161aa2057c039015d02b601c80ac839715b40e543898ad60e22093c03b024d048e01d8122824300ec090459f8ad2167a09ec04b027902c601c80b0824b00ec0924129807604a22c2c5670b09161e2b385868b3b15a42ce459b8ad2166a2ccc5690b31077601e81dc83cb00f40f241e1807a07820f1c03d03c50e9601f83a4874700fc1d143a9807e0ea21d3c03f074d0eae01f83aa86271a3c18943158d1e0c5218bc68f062d0c663478318a3e71a0c8f945898ace1622355c68b0d551a9e34586a68d4b1a2c35253858d064e128e4c03f2391395e11f823b1cad1b363668010812f025c2f5539980c2044c37e86dea72f0f342b583850cad4e5632b810b271d4e4e2f18231045e195c9c8c4bb097a00ba9c7c5e30bc2027493851d1a192438c16a8f888f23184c2c846b78d0a185c22c86b723a21e429c6c45f27170e0c1e553898092013413653878bf6074c12353858d0e1a1465f537ba6f64e0e0278514a7030ffc2448458a6ff14ac33e537da0de15cc80d537b8a2a14441c283caa6f312d42745377882a4dd6064809ca6e705740db537182a6054433e536f8a5e144a96bc6790cf6057c17b524789ae195a8bfc52f0a293b6e76d918308aa45fa34dc6830d35201e96b88068ea31a0c92346db8db61d429b6c6590bee1a563418694a6d70d641ab889ca6d30cec192885aa6cf0aac12387410e631fb4398536586b221629b1d0bb1e920a948965361880a476a9afc1751a854d7601d803d241d478e33791e2a6b73f0478281751c7d4d668ec836e8d2f1a0c34b53579e2e393c0ba8fcea6ab12c429c52478d2a204e9238812a6a74d4c8ab478f8fda1e3a9a9c57322994d4672181751f891a6e34d8750a69f13fc32b534d83ce09aa9a3c1d3268d4d2e036806b036d4d2614e8656a68f17ec2b0866106660a24173857705561f363e687ed0e814d16112832125c14d0e14482e705bd47568ea8648a683074c6bd533f84a6096c18d533d944e1d7a99dc03b007e13a428c85568f5b1eb440a87bb0aad4ce63bf841ea66f14ac28753358fda1f3205bc041016d4cce309858e8dc31ff43708060a6074c0c030530f80c24c3c0ea53318f961ffc405532f8a06141c0d9532da62e4c5433e532b8f461c1e4008706a6531f643d9531582b64c523fac8090fea1922993c455264b13cc47946fd90061bf2991c0f302614c86332866d17554c7e17088190e931ffc3a4531d866a4c6e19c8a46a63319843fbc7ff0fee192239ec8090e791e9e3fe87a68de3200437846eb90061baa98bc15d262b03a403f531387ee19e2988c0eb00fd24ae37588030e1124a6495892900fd4c3e38e86dea61b1f643a0530b82b64c2607581b6a6074c0c370530781d24c160ad81b6a6071ff43c95301809209ca38fc7fd0e3d4bfe4a9895500fd4bf6070807ea5f747641b652f982be01fa97bc52b0a891ed633384b10a721ed43e28759103a0c042e186b6a5eb050c0a584f8a5e7476c32d85bb0d254bc61c2837d09c94bbe2ff833b0d314bb614d829924f54a36346862125194bae3ad87670f6d4ba634686190d814b9e344835b2555255e4ab87ac8d6b1a1c1ab86b48f3f1ffc3cf52e58f8a1e428efc60f0cce477a971c7670eb51f663f687d8a49b1a241ad924c9027204c3a886b18d0a) (ReplayFast.packedGroup 6 0x7460e88392a4570fbc2cb922b24460f2a241c4c706f20e3a23ec47d09051ce630c86c685071b7c39c8282a6270fe4989556381da12a2ab0c0e7094d0036097800d03d554be043952f29f5557e1f783ceaabb01dc0db555b8b9e1774226555981d6129caabc07b036d5556513875f06dd470e31591c2aaa701f403a84a6aaa3038c9b9554f89be553691d8122aa970f6c37055498be2197419b8694aa8f1ee43b1443d885610f42f55545840a00d402181430dc5550e0a480f309e604caaa0c4d30cad54fe2c083a6aa7b041c32b553b81e60452a9cc1c303c154de15d8120aa6b13bc29a553381f6048aa98c0f502ea0452a97d527014d54b604780ac83df0b540dd81eeaa570df493385ad074d54a604180b7014a549e37586f2aa4b044ca668130894701cc25155238dd60292a90c37d0a2d547e04180b6aa3b040c09e551b89be048a358d1d7144e1ac2a8cc7610ebe47ac8eb86b0aa2f1a24a8a85cd0eae206c35855158c7a1914a89d2632a2347b417e4753a72253d4287813b0ea5543e10b81e0aa1b4a5ca65550b8432077aa84c2892a0f0b9c15552cf807e4b3aa82c321148d540e25884ad18f9540694f84e8a9ff16dc93146418c820bf2a7ec0d1206153ee04380b6a9f3034c758519787be0f9c1f19196a9ef12c42568c7ea9eb4e4428854098cba5022a79c665252649d43fc54f18caa1442a77c10b005d499e1f49266a9db06ec0ea54eb863e0ccc19a896ca9d30cec19283371465539e9d492b6a5b71a3c115862325b60c62a72c5ff0d31538e3478293063253862f18656a9bf0cd419c8a44a9bb056409454dba4aa1a62a6cc0a10301535e14d8318a9ab146c08894d3895a1332955d2ab04dd534607180b0a99f044ca66c6fd0e11532e30d85eaa9931cfc15654c7868e0a4c35385d70631531633194c385ce0a2408882aca9830a24a3854bf8912308aa5ec2a51c8152ee172836ea9730d14a5bc65b2791522e2fc948aa96b0c8c19c8a6aa96708ac18d54b18222133aa55c6e3295552be95d8716a95b2c9c66081d3156152ae3d485268f7f1efc2ac54a9a7260c4aa53c6c9251952962fe8698a9472f142448bb8a9431464a0d549f80e6048aa4ec61b078e1662a4dc111145d52660e986610aed525e14487f6a92b172c18254938cb61a5aa48c1d3055551ce2fe9472a91f17dc2ff8ab8a91b12bc29c548b871a15eaa44caf709122c0aa43c293272648e2a42c30d0cad520e19e905ca9031a4c92a86b2a8bf0cc40b3945ea8ff4e4c18c547d8b8a14daa3dc5fd186551e6046802e8f6b059c3da53f58cba4fd2a3bc5ff068a091aa3ac293063151ce2ff8a7ca8e3158c33687f6a8df0a4c18a546d84620c5aa35c34328d3197434b54678dca2012321c6430b99519637086f4a8c74bac29d5461851a0bfaa2fd1fb05fd5176071844aa8b718140ef54598e8a1922a2bc5cf0d81515603b83a4a8a712d42735451867a1a62a27c0730951513614982c6a897188436354498dfa1b72a23c605074d51161a386aaa8870c841128300a883188c2f5543f8cce146c35991ffa3fe1562a1ec2930cad50ee32d851b0d2e50e64038558a6074c0c24e5437878e144aa1ac8170daa1a4aa19c5f70cb21a4aa18c22f285f08c494f542d812202aaa0fc4af283d50ae0ad807ea85316b49db542787020e8aa12c5ff06761a528f2d1e50a6e16ec2e0869324aa1abaa11c6630fed507e32d880923ca14dc40b941ea843475c29b941f8b821abaa0ec6790b3214641d684f6a837168433c5419804a0a72a0bc5a1282b0eb42cc54138b5a5032a08d2870a71503e92a8694a81b18742cc540b83860772a04c1110686133c34a94078f36203aa02c37d0791500e9dc848927574eac4075401896a139205fc22d017e09ba9ffd08920fe115475f53fda4764fee15a8120a7f3131c7b353f7a4fa14da9fac3430d294fce32d93b8a7e30e3c3ae8060a7df180c35253ed87da0fbc33c53eba11e41fc2798f80873f18141cf8582a7d31fd440b53e7845609ca373d2870dcd4f963018582a7c70e3496f53e1844216d29efd1c527bb087417b53db8dbe4f6639681eaa7af09bc138822903ed4f5627b879f0f614f4e10086e0a7a3055c09053cfa4760482947c5f9251d4b7e96f924aa79b205c93e924aa797492434a53c98bfe1a52404d27d0daa20229e3c38d0a3612b432f84ca8d9f1b3c37953c582664f0e38386d2a78314bc33e52c38c0a4b0a9dfc6070d491afe31086bea77b146c2ac53bb8a861a929dcc5fd0d254ede30283a10b051ffe24487fea76b17f49d293b3a4921a4a9d8c78f0f654ebe30386a6a75b181c29f86a4a7571b5c2ab53a9903a4e9e36b855aa74b12c49d1c4030a6d4e8629f83a6a6ab4d8499fd2bb26671eec2ac5323842e079298ac21f0b694bce0888b76a5df101429b52df89961e643d852ab81ba01fa947c38d0ae94a2630f86be8f1b1e34939c79f09ed11f62ee847ca4cf0df41e647df8fbe1f52366c6cd0da5492e20191daa3bf1a148ef52158d0e492a8fcc683251d471e10c9214902b1a0c8fc47b58d121ed2404c68325e5200e3359272900317c493347ff8c2a471a3c8c5630f211ff6347933e8ff7010c99147f98ac64cca3f9c21d26291fb634293548fd71a1c96f47e38d064bba3edc04d25111f4e0a882f683e308a40f847cb8d0a))) (q (ReplayFast.packedGroup 6 0x541f89310addb038c05556eb9b36367c08156e9883210740568e58adcf07dc86456e58982131c1d190ecadc70df41f483a2adc30fcc29a56df81ae107405256dd810a0292b6dc22100fd5a463a7870ead0f0504b489686adb3084c17b56d78baa1212b6ac083019e02dab69c3ed07915b46080813cad9f023406d80acad9b03e409e46c58c3e1b12b65c0fb2a35552e023954aad930a4c91a56c7802a007403f56c583860a72b61c013003601fab60c2b30cad1f563fa87d50b255afe023837927e15af615981e0ad77049415a8656ad73186c2cd56b7821205cab5ac2bf243d5ace04880930bd55ac61fb81530a0a14d2b57c581074954fe1fa953ead5b083cafd56ab88aa02dab40c0332d015aa6019814907c65a02b53c0db015511be01c80e300fd118e231846f0bd55a961fb84a8ad470f541bc83b7071e1da43bb56a18c3e1b1ab4fc54d257d1ac61ab82250d615a762a69288ad3719a41ac82e725f6498a129c25304be17aab4cc4f30261093611e80a6848b09142de824ca7b306ec9ec551b82b2546ab4bc4770791474e03b91d2ad2b088410c8584ad2712d429584e8ad23533408a568f87d211dca0251e981da47a2b46c03707be1b8ab33c3f10866138c1d15637810e02d2a79ca01142e278c1da94f2ac47025493854f3943a285450b963729e53486b3396229a3b34746bc8db1054e3482b45c62b1ac927d6328838b098e13a44fa568982825a1e079812ead0b0fdcab156838f721ecab35d66b1bda0f7470056818dc61c0408a550f8ace15b4a87567f80f65572b3ec1b71ab14e869d083a4acf7053407c8122acf305540db5677832609ca68ed6771a4a0a8468e567785460a946bd567582aa59ce07181b6ace335646ad836b1aad59be21d80acacdb00dc01a8d7cacd70f941f08de4a61f06ec987566989c611041d456678036018c0565635858258d2b22c3ed2c8959966fe96638c56369ab30c1550251597e07d8126acbb033c3715609829a5822b1ac5670ada58d2b2dc5731ac11dc63b8870c9a7b011c0218d3cacb30544b2bc6510ad215ac289851108ca0f2ab2ac0c30901594e2b4856d03ed59462b3856d04360782705cdef098e382ab27cd61098e359ab26c1672c9712c429c51c98ace15ac1d393ad239159262b3856b09ba0e9ab23c76d0dbd59162b4856b0a060f32414c829105601fab21c43307e20e92b20c2d51a65589601d9624ac7f055c09449f58ace15a44fa89f893ef01843ae839493eb27dc2d189f4ac7b58b44c64c8d87e2039c21b84a89913159c2b48c891922168c64642ff902e47ac17f563bac4219fab14c3572c5158e66bc85731b6958de50b85a3143158d610c81e0ac6710ecb18c0e7095158be2b3856927c158b66ac8d53054a346ab15c5670ad216d26a0cdf31c0e13cc6a0562986b22d12b13c22105ed589607d9623811e49c2b10c5670ad2587e03d80790b69587603a81b6ac37137ca6e56198d4235cab0bc7b725c60bfab0ac4050a75584e1fc961181da129a99ec355268a4cf41b8560f8b9e175c137560d8a4e1de43d4560b838e0a72b04c0f90241581e1be83a6ac0b1dc43d456038a16195ab00c21303ed57fe07c814d027957f62cb8678abf706fc0ee523f83c248fc10d859aabf30a641178312abef05540904fd18b12086c2c14f1d9fa239440ba8f1cabeb18141cc8588abe7056491050b79cee42dc11e90f6abe30394076844aa8bb03aca2e55ef81c61132af6c04b009206d2af5c0e926e557a6258853c8f9f0e343e755e78cd2498aaf2c4e90882139aaf1c3470d4d578625a8656abbf199c25891e4abbb12c4aec48038ac6200aaedc2e72095576634995d7a4924bbaaeac61f0aa64a72ae9d42524d649daae8c2890cde1b92ae7d4c10f615736818905f06d241023bdc77b1009572e1e3850eab9314fc35553f9811e0c5a912c569244946768ce93f92375571e2d1860d24ed571614b923b0595570e93185c305f9570613e8246ab7f042425f52778bea49da17dc5c705f61fd2aded50905125162addd3350f651f3e2ba841f0f0e1f3a900c3ab07ea4802adcc21b03c956de1fa83a4ab6b183c1ab9516ab6716b433f55b1876a4e7440d878f08ad0b8609582e0ab5f0e2c20f55ada5de56ae943880f0d3156a69248538ab4f1e1c3f755a584fa0db2ad1c60f0be6124c31655a186ae567e11282fcab3b168413a862ea3bf100c8ef542f8caa55bca178318ab370e5c1c455898b42498c13e95891035566616184ecab2f0a4c90782c502ae048aacac5f128a1564e2c084e88f8b1f143f3559187f2129aac7d1d724c5200630788010d5d56363028447089e160c07385b30b6201faac5c3310d3156263dc862eab0f49a43575585874213aaac1c3250d31521e3479486ab03196c349557f82fa331aabec4a10952038424241378052008c09b94f4aadb48ecab654cb879a0f2491694ca820b04f4081c1050206195a007c00f000e115405b83b72af71df437c5579845207d430e826aaaef131cabac0f3022d55ce2e785dd089511462cf85b4889311442ea8448aae3111421885eaaadf0a641178318aadb055409141ed8b1a07b2911c3a707461814911457d8062035c36944358afa10d41d244798b2a11e41e5556b8bae17a42265569805200940b952cf82b60374967556787f212a2ab2c2c10249) (q (ReplayFast.packedGroup 6 0x1bacb88808302ea54c408980a52dbe04c40b68663095a4b7a1bdcf2702825af20e8c3f72df50316793801d03a203140a4837a8487053c0ad91d0818b0744793802b018a130412190f3098e43b487a83f508820e8a121c01d048503160e8801d018a0dee8798243ae265c1a062c37b21da0744b85970d1e4e016c07880c52d52323487840c5818a5c3428c824303a10dee79380c52e1a03c408a85190e020744b85805b2d1a090eb8280cd1e4e4284011801d002a00a487182cd054a2634056929f2bc907467938d9b1b3e07440a0971483a33964967970d1e4e03c400e8015022a090c066805901ae033c81690f11d8a0fe4b7d807f21e6053c0e8837b21dd07467c487050f5607421bdc01d002a00ac23483c9032604da121ce59259e5c340788f27022a1c0437786fb0e0e5c2c06290a10066016c011801d002a00a40158d991b36367cb4083d32e021064b8496a907be0f6487690ef07464a7c08186571f12041c7e99703010a432405181bb04860044200841f0f060dec2598130ae133c9cb868e59259e5c0420c970b01e2016cb4083d3005643ccb8490ed0746137487a570987a60f74b84570181e2045438086ef1b36367c05280852e214b3eb85970d018a4284793803300b603c400e802b09825c048798149098e43b487a83f50746106421990f101ae0f8c37186dd0e021bac08980a5054a020c8718ec5259e40b2b80d70d018a42847938d9b1b3e5c04b8ac1031f115c061fd805b01e200a409581410cee19c487182a502261c04381874f05e25c048e8905d2e065514b7d90ef07ae43c2b89c3fb238d5c368168f271b36367cb8697119fa654f6084953cae1f10cc254570d804605d4b768e58ae1700a4023804521de5c0c86440c5818a5af6b758f888eeb366c6cf8656818b366c6cf877521de0fbcb5e90ed018a0f7c1ee90f32e1343c481696fb82ba03acb6340c580525bec33b80c503b95bfe23484a6adf700a487981dd1e4e367c6cd877521de5af48768141008600cc02d8015053e0a5cabb82c70e021b8c066921702b640b2a80c023003a00540149500ad7b008c00e8015005200aca9f8581253e078414b86568eeb3c9c0a080430066016c0788023003a0054014802b2d7a1dd4879876b21da0fd4a9f85812d5e130494f81e1053e045c27395e50e0210cc72c86e301ae43c23b5c14101e200a41bc84c72dfa55dc14f81e10ade0e4cb7d876aadfb03c437d96fb8e0e5a623bad6bd0eea00a4b7d812b005216b40fb867723a15af61ec83d521e65bf487647759e4e0504021803300b61dd487983fb2dfa43b41bc96ff2e0201843ae96bd0ade0e4c260853502ba5c1e338905cad7b00a4b5e81e0ae03007400a80cd00fe057481656ff87f6010c02d80f1003a005427781330e1a1b8c066852f00fd5af614b8f270eea5af487956fd80521604b7dc1e1052e5af633b82c68eeb050407880290056550c38486fd0eea43b4a9f85810982078414f81168eeb550c38486fd02821dc4abb856f053e078202dcd9b1b3e48ec02d90e303fe43240fc80290eea07daac9d207025d1dc626383792a861dc41c9477580b6438c10290a1041a43e401481f90eea16b40f051c782ba11ba3bac05b018b0a5c163405b80b643e410390a1005207e40ee802900b643e410390a1003a005401180c5253e366c6cf96c080b7007400a80290046031494f81f91b36367c91d8f2700b643bcb8190c903f64284b6086772b26078202dc01d002a00a401180c5253e5bac7c4810d0cee43cc27984e90cee43cc086801d002a00a401180c5253e130402f805b01e2366c6cf852709ce195c3d281070dfa3f4c08a96f3205907462798526818b5bac7c4802b018a43bc0e8829f052e1dd4b5e8f27059654fc87691c70cee43cab7ac58b03ed5af60e882971b36367c07f8656a38f13cc02f805b2aee131c3bbc7050f56149a3bac0c50052471a1ddc0230155074606281f90052074487c82070402428486481e1282607da0e8c0c521de5bac7c4805f03f200a40158d9b1b3e19dc87984f303a215bca0981f7219207ec850953f21da0de491d8f27098e0e4c3b587750e0e0eec0f4954283a35bac7c481f9005200ac6cd8d9f03c242840fd90c903ee162c91d8f272df60de402f84f307761ddc37e876903a1471e0fc90f90402432423bc1f7248a1662062c1f9005211dc87c82072142366c6cf923b03ba3c9c23b90f9040e4284b808d9b1b3e0a7cb6084bd02123f4c06296f521e50316b758f8900b6015c06283e921da55dc37d86f1205a43dc0c996371d890316b758f8900b6015c0fc80f100565b1c1e48453018a3b14a7d86f50dfe55dc08b811321da5b940ba90f50882396223bd6eb1f12017c02d81f9002a00a40158d9b1b3e0fbc33b9703247643cc8648f2703f64284a9f90ed098e11dc2d691c72d7a0a7cabb86fb0e0a1bc43d596ff0a4d11de87996eb00be016c02b8023003a0054014802b1b36367c1e583cd08a613bc9c885110a4e195c23b87a3020e3b1437896fcae035c04b82c67321f55c0e2cb81f6ae030bd40fc802921f2081c0ee90a0adff015c0158d9b1b3e13bc1e490f708a65a5c32b8ec502125bf6a7d8fd283a3017c02d9577098e0742b6ec1752db95bee87696f987ea0e9ab7bc3ef07995bd633a90faade705d472c80e32de3110405656ef803a) (ReplayFast.packedGroup 6 0x554a99560787d2581ab24c3f32c91572630395c8a80b0fa4a02538d87d64e32920c3e9248148be01e922eade7188c0658272addf0d6c3ad924cadd708941ad82fca86b50d4af35311852e4c42b74d40f2bcd5b9e64185f515255b961ae8316ad7b289c17e569782ce14eab48d2eb0605544e2db85bd2a254be610e92f8ad1b085c1425687842e0772b02d6050a4d59be0ab954c86f70e8c1bd83a6accf0f8c06c86d2ac3b039c058559389b6195aaa5c043028a1b82aa1c58303bd50f603e80770509075e10085730376075a3b3c54f0a291ba622a80d30dda1ba43b386f1016f0edc00580b684cb08b4132809680a7165c1e540518baa1202000c00100a2014c995c527265604c29ccc62308fd4b7e106926b82961b821ddc3bb0245001601b876f0dc200141c74fa181ca4e6a7cdc5df0bd2121208cc2a502313e6603984a69a73039c21d952c884f109c7cb83e11f420f7c69c424382b2090c0914427884e3e641ed8fa107b234e69cc8f9c8e0b03ac9b9442787a60df47cd842709824b7c1d144279f364b7c93583d306fa3e6c21a94471a7234dc2138e2f01ce5acc38244279f364b7c2138f6b010a3e6c1be805d00b2550c22984691d5202dc37a86ff2a6250f477b51e9843e47a2aa1c4a11f3554ee04d80990bd550f6b338f9e884f3e6c2138fa107ce3e747cf843309ba5b8a213d43d084e34e41e9837d1f36511c69b84350bd600fc0278099005e08bc0e496b70cad117e07584a8884f3e6c1be842708be547e04d8416a88f165423383caa87b34e469b953ca5174a2c0fb4f9b9f360f8c7ce83e51f424e663388fa2a6230a5401752df88663e7a935d26b2dc613747cf52cf805a077a935cf9d07ce3e82916c14f262147d6347943ca3a318841b186c0a3470a5414b9296a1e70ffc20f50ef84fa5094864d26b0c6136769fa828928cd36661f583ca84e353ec07b959284d309c42ef82688fab158c30687dc8f27180c3554783a4721dde2eb86aa8eeb205c8f594608edb511c226476ba4e20df432b8299005d1c462b58567074d1bbe071939a8b573bac8d784552345169e0e990a0899303ccb4344c3828254ea259c47d24ce5b8c916861b0901126e1789691025d11de1e496b907990e56041839480b7016c81644018c0a47d202dc05b077b01e4b0e4395819e02921bdc6050b090b3e0dd81ea8487007400a815907ee01fa0f0c3ed00fd031604396aa80b7031402d411388a613bc1e440c581fe03f43ba405b80b643dc0c7902c80b7031487c811321e60f9c1bd8f2700b603c40158f890086078412190ed098e5a0416784ef09e643dc87786ef07d60e5487842cf87ce0ef2121c1e11f12031487c811321e60f9c1bd8f27059e090c81642d78dc61ea429442cf808600cc02d80f1005613bc27990f721de0fa41e486ef08a61194370968121e21e4c28d96e50832126a121c0230486396407184b28487090c87783e903c23e2402180c521f2044c87983e706f63c9c019805b01e200ac16790e302b65b1c06680dd0dba5a0476286eb08010b3e87783e907ce00cc02d80f1005636746cc83bd0982132426196e5074e15bc16790f1086643d2167c04301ae15f436f87070eda04cc2d385ab059e0b5416b860d0fa90ef63bb8114848707847c48043018a43e408990f307ce0dec793805b01e2008c015876b0486550c38487070dfa045487a96f11cb215f487883f108665b92121cf27018a43e41bd811321e63e2402181e10ed60f9c019805b00521e0c1218e5908ee3b1438890f108aa034c1de877d00c11c46011870488ef3e2423b90c905ba06448754477818a0eb401484768487031487c8f89022643cc1bd8f2704861c4406b80cf21e23b14b77826102b6367e87582d321c51c4602183e70066016c388424383c23e2402180c521f2044c87983e706f63c9c019805b01e2474412196ef05ee43c414f80d727311e0e2c5858d2dcd1dae1f3803300b603c40158077019a038c06e954b2d02396476286ed08035b940418419014907867c480c521f2044c879837b1e4e00cc02d81e121de13cc816876b21da100406680e301ba03acaa58e591d8a43c437a84552a3d1dae08990f3018a43e41f3837b1e4e1dacb7e90a12aee0a7c15290e30e27056c17b4401880243c41f8970f21e91c1621b80ac8803031487c811321e60dec2008f2689675bc487a440180860f9c02d802321ea5bc472c87050af907867c48023080201dc1f583e921e243b4b7490f703c20e56259902c83c3044c8798f27098e010c06290f907ce0dec019805b00521b8c36e87010ed255dc1ca829f0ade15cc0f090a08e231b4c382c7070ff512ce06981931d8910060898023003a00540148401205a53d420084ef1f12031487c811321e60f9c1bd8f2701e2008c09887110f56149c26390ed21ea5bcc25946ef87921194b4b90f101a63b12200c02b0792114c7c48043018a43e408990f307ce0dec793803300b643dc232969721e23b1406986d30de202e2089c11320590746073966e82270dec06290f91e4e00cc02d81d121e2044c877840121ed12ce0c48fd2880306240c98fd31d8a034c04384552a9605b637a80b682275bac7c48043018a43e40e890f107ca057428c837b1e4e00cc02d80f1003a00546cd8d9f07da11bc03f8e59019a03742be86e30dba3b1438387130e02)))) (q (q (ReplayFast.packedGroup 6 0x60c601e803b05954f369e686b2b04f609c559833d12f149e693c924ab05f032c134582da50e492ac15c33d06462fd2c14c0e32609603ec078ae2b04f0cec19c8a1ab04b47b4bce58238fee49f4a3e46498d0a1922b85d5132e15563eac78804b0430cf434b581f850e1aac18e82fcb03b12949774649aa2a19243fb92e31032570aa8ac5c72a29606e3508fc4b033031c04e580db01a2ca41998ab2b02f45c48b084c71e91605604180cf014d604e1f78514af4b144428a864d0ca212f425d804f2f4960463468621258d1b0e2a886c2b01f0c7c1918992b01b0cf419b8992b0172c749b08b00a53b154494e5809885217aac03c4ad23c55e96bd285eab00b103422543ab87e20eaac01c1672fe960060d586bd0359533e0798141299d5ffe9e18130affb0d8cb50c5532d415f6e1a397daaff7471491e57f9aa765e2abfbc17b1c615fd699f948c8e6b3ca439a87b6afe70c8c1908978afe30d843c157ef86be4782bf6c6190b315fae1f983aaafc31884bf057e98f721f02bf3c6030b115f962a886c6afc7154c39c57e18aa25f52befc4890f5a492abeec03f007a1622bedc35f2e395f662d0949cafaf1884beac3630d8d4f8e25793e2afa7018c01757d19c86414c20e904eaf9f158c30a84050b995f363a28810af97044478457c9809e4e44b01810aaf8f5acc05751e3864a1a0c1aa828d23c519163228302a31f18ac8c7559d83ea5672be2c31b062e0a4c1a857c38c0a112a1c8c57307215f061f286e0af7f05d472457bd82222262bddc6230901530ea6188baadcb08acb7257b985265c8abdbcabd0b462b02bdac04d009e167abd9c1eb0e571cac38655a5852652ca957d425255e5692bd8c36920c55ebe3028582a99f533c09757ad806600dc26757ab867a2712ad2c33b2b495ea62d0867eaf0b158cbc257a7a476049a2bdc57b2a114d26015802d26915e961168229005d5e8e24590f2ab4f569c20f575b8cbe17ccbad928e8c4b0e3432f8561080617cc99a87850b9a4a3c312841eaf3f17ec99a87312f3e09241c5809f08915e86263908aaf3f17ec2ba51cb8646472abcec35528c15e6e008870caf33079c2c857978452105c2f5457b8f9a15ea180d2eb06010e6601683992e495e562e58300af0f1844bc35793811e05cabc8c3a708915e3e0b39766af1b0dac82d578baa7a05cabc4d0f52ea639d2bc3c48b0c595c3e18f970eaf0b19ac3fb57838c32166abc0c3f307455dfe257976eaefb09f499e577b84fa0dc2aaad55528c15de611481f50395106e20d8630aeeb1624bba8584aeef0c8c1908980aeeb0fd41d15523aa461b72322c6450b993f5689e841d1cd13ca605086010491396e7948fd502ea396abb9c17b20ad5dc60ab9532aedf101429e576d86be5dae1158316aed33cbc7ec81751cbd10be21784430bd552ce1af94b2aeaf197c1c697572ecf12bcbb2c4030a795d8ea9396d4aec35acc056575faa1226d2baec6f12ccd5d6e3e2862eaeb31b943e35757ab7615eabaac2e50cfd5d4e07280b0aea3173c2ee8446ae9f0fcc1d347778eee0c62ba4d74906720cd4524574d86ba5c72ba5cfc102f238faba4c99d0666260aba3c5ad282616142c383e906fa18141d1473d86de1cf43b057459e6e3f840ba8e68824b05640925743809e0f14017574184fa169e19985a6ae7f039c9cd573da45e09acb9dc2732e73085cb9357378bde168cae387c529315cd610f8284ab7318740fa81cb2b72166ab99c4af0a795cc6025804903655cbe0768284a937526c59c572d8bea0922b95c449089a00fc93d57298d0e12bc3fa572781be0a128fbc6050b0616140ec91f6ae4b16247e881dca58b188c962572384560d7418d53f7a4da12c49fb8816ae43023c05747dda4ee1f743f2571f86420c8c4b955978526565c07d920f2a160b1aacbc2932b2e077c03c821902460b1a5bcd71f06ae0d545bc571f97aa0d6459f559d8c3a09acace859aae3b08ac91c571b818611f2b8cc66923ae289c93185c325c15c5e2fb86590aed5c565e989f902ce31eab86c31f0bde5c3436d959eae23183c199827d2d355c3e173835522415c360e982252b815c2e1928695100a289c1ab866925c2170ca0756bd900a170cb5e570987de0f22b83c0a1067e39429fcc0af01224fe2a07d40f24c5567e14583272b3d27d628c89f4a4570854915550d8ad254323a9c54f0ea551fe347947ea9531a3ca5454358be250d2b74c5f12dd14f6610293d8addf591432b56bf87aa5afa24dc14309355aee0ab96baa7271a3c9c95397809e4e5a90ac40324295b2633496eea5bf0f9c96f50ef8be243ba358c3210d6156c634796c88ee30f643b8552f819e54ba007c0d3001d04de03681368b93185cad842fb8b920beaa8ac5bf2a294f8e32f93e2add70a34b7555e78c1e579a08cc147023148b6025922c818b034c062424d81aa0932b55c0d32d555a660a296989a4300e46905529819e54a2241c3d9090555de0a2957683db08040f6552b87ea54aab82c0e52d19014e1f78052886b0fe421a544787de511a3c1c3470f05540608e9500ad5f0fd4b575703842a5c0aa76c1fb29d955960ab956488f30fbc23c48038c2a200ab80c21703bd53f606994fca9f30364a7c54738be251caa47c5f1291d1e4633287908ff705043fd47f98cca1fe2b7ec21d0f915a9e04696a6adf7) (q (ReplayFast.packedGroup 6 0x3a0a8e6c4030a7652bc8e6587fa3ae4aec258987f24d9641e11e8ceaa4a7185492959058cc6044415754d7824e597ca6b59038bfa4fd2c80c73f2a115af6047802ea81f191c31f8639064a0d5ca89940f2d7a1a52c7fc1af012a06cac51d8a313960cf460358fd807a00ec1645655893e5952c7dc2c52cde0b2a608c4931821551eaa38370b1f301140fd58f78c8e14e2c7ac6470a7908ce1f783ca837b080c11981bd03a963ce2f48446b1df63bc2ad58f1875a5fb2c77c807286563b612580d5048d63ae2ad80d901ae0922a10d2bb284163a69b084a52429639e99a928eb1bb0f0423d58d5865a295ac54c3590f95608e92a92b6a9a7146ca6942398b9608e2320d2b70d66170c32044738bd211cc1395353a7964d82267c4af071a133a926d35321611c86390874ca3ab1a1414691d524994ce62f7838d0806492c2499338adb719a4c11569d8cce507aac0c60f256d482e2469581100e482ab23c28d28e1522e2d198a8a51319a4b855261a492608290ac6170d5d2d262028b48980349a49314239847210922d4d6470b512ffe92595bb29152ff6364969c97e311ec5f3c3ed07992f761c584e497a303a41424bc38cb250925dbc3f92db527164e28bf09693185c9fb4a698c02028490a49c597fa2f9c5348bb7178627145a48bdd274a4a1c40e98531802154c3649288976f29a44e28b4917ba12245f393a50f664a1c95d87b9103a1eec9ce85571802146436486790b422ff42f998aa94d32edc53492bb17fa2d245ee91d730a630044e286c9275a1afc5f38bd10aa64d845e14a69938a2edc5ff875f2b920c749d686c918022ff4534827d31ba0dc28f7c66323dd2ffe5a48bdd17a2146c99949c597fe49846008b4917ba271419e8be70cce4b243078bfcaf5712342f88557100e1a4a930cbff17fa17c4beb8b4917ba154c5e18be709625eacad64b4997e24984bf08c0131aa2d2433486af17fa207436b98e5891a156a930cbfd178649842068bb716925f84600866931aa2fc424993a90d5d49865e1854f17fa5f8460098d514d22d2433486af10361ee42fa92612589638e14486630fe963862a28446b1bf057403f83ed07ee11f2c24c0cb0c4603ac0749848b1bb0d645a458db863a5722c6cc4b50a561442c6bc6c90d7d63565fe860f2fc23002987c53b094a1f2a394c0cb08fd07ee0fd930e801b1c2c394800cb1a7020c05a58d187e600fc02480df25f1633e2808656b19b445c79884c72215632e839908f098e3c5aa24c14901ea5122c0cc701022d1d0eba994d120651c561159818899b13343a146e7804601cc090416b8d0e4e9425886e68023004438a816ab0d747cc1a081d330d6202aa20c22b2881632625892eeae2f5c5c9989432b18f059cb0a559988020e84acc58c5832209b2c61c3230642260ac60c0f32d01478e25891e2b17f496cb56859ab07b194cc1e439187c20e421ccc60507315dde19297768dd30f5c37458bd81a258da007c3d7001d04de0328136b177159c8fa548b8cbe522a2c9c6650b254a3e32f928ea93317eca4c5217a42e01fc024847cb17301149ed4d9d8cba36723b5c04f0ed562ce2fc98b286530ca41968a488b7312bca3e86950b7216ec3fb87b123b562de93e87eab16b180cbee58b3871a62b2c58c6db05f962be0658ba2b15b122487958ab8c22123431658a98c1a18b2c53c38b0b424f92c52d2bb26c154960799524b1470c8c1928a30b1434cc4349587b864661eac4fc323063e266ac4ec37d074952568f5927d2929626e37f84c2acef0654b3b5899891a18c2c4bc4930be618c2c4ac60f0c59624e2f98a7e987b123461e589182ce286a247c48f08ad0b8e022804305c5622627284e7073a6222a4ad4950a79623e2ee844eab97153cae5588d8d1208942fa85ccb0470a3434484af3045303e2468493181d622e2498aeab0e30cb44ca581db03a61c2c44c11f00fd621e1c584eab10b6214522832912fd6216193832d1331620e9039636b1034b8c40f8759250e12c4931987f8b8214f2c3ec5e904d95126a248116b0f7059ca3058799552059c4bf587782ce5d92c3ac3c70a2d61ce2468556b0df0894c3758718c2e498ab85c28d06b65c2ac37c60f2d9161b630e859a8acb05e4727428f8aca0a3c37257f18a865fc2a07d513281d53fe25794feab1f1a6c17e54ffa9fe16e42df958f0d255ba630796e8b0d71cfc1555869ae86167ac33c5f10d25519e2b09467286561960888f60b0c70f041c458618c1e185c631585f809601240d554c9a992202ac2ec5832dc65032c2dc2252d910ab608886e50559505e1ff862d282e115a060c07501824f5aa3ec80b100a1fdc95d947cab3b08a4ace475b8eb60c12a1ac60f28690b8617282e0b0474b9cc1188190b7e1fdac2cc3472472175caf142ad8e760ab2a7fc6830fea1fdc40b880b29fd13363cd84ccb0af1fb4c2ac4a524d9521e1a39486b0a7183c93658518c465fe2c27d53b02e5608e34386af1032608c40b4645865a08942fa8644b09b1fdc3d88536b097032c3119849a58a611e2f4826eb08b02cc139584390063322c20c6950b765cca939d273103153fea7f86928b27184c2c953b3a7664d82c1fc5ef0b9960f62b3922f058960ee61a8c6509163332c1bd83715e560e60e186568e671e6c3995837964e122c58058358d621cbac19c2b70cad) (ReplayFast.packedGroup 6 0x593e2b483391455589617381d31af1565e29594dc9b1b5894031939a9a6f34dc16a8d8ca39365ac6d5457b80f601f417b42379b2a08dcccb86510ace15acacb857b07d2581c8e483a527425724b278cd50cea354c6b884e732d234b4bdb827d043a355ab27c5672c0e15ac1f498a08af7565c11b8d1f332e19442b3856b2c9e472438883a5274257242bd8df72fa233560ad82f700ea4c122bdc2370e22159c2b583a52b920c741c58569174a335456085fb328e2cd433081d30af5651e11b87110ace15acc50c3a52b924e848e486512fa30afc33a84e6ac9f08dc68f99970ad201dc03e83f1050a4c146fb968b19b937de6fb8d62ab2f08dcacb96492c871b2c7085597b32e542e3658678a7db159c2b596429bef35542c68d709b5b06841394c399872386a6cac2190ada159c0ef4d8787c20f9c6f34d2d82ae651a68fc5690ada5802644d9970cf130e66ca858d1bed25566d29722846f15b42b3950b046d1f7610e972e846f2554365895519121f746d682373142159cae497b7067209f46bd8dc31b3615cc10e828501da5d4c61c80e92fa132264aa8dad046e19d4c508c892f6e0ce413e8d1f1b36087414280e91ab5347e6f78d1f043a0a140748d01ac9e346a11bc955332e37b468082371a5a1b2cccb8d8725ff375c704c6a11c1d361e19c8a969a5b08dcccb89550fba375c69695c90672159c2b48abd156a2b04ca48a809a5b1b2c4aa47dd8fba338e35086ca8fbb194433a84e4846f2554ccb8ded1a02361c328856713fa08dc36586a132fe13ac15f899c846f2554ccb8ded1a0227f46c38ce31b5a375c3658567144a17bc2b48a2b0c1a157cae4898313b6284c11b84030fb93406ccb8d870bc6194c2b3856d098234b46eb8d0132fe630c4ce89cb2b2e0c62696c4c11bde34b426386751c1137be15f963e9a03665c26086cb1c1e19d43508e091bae131c69697711aa235c40bc96751a0136b64aa99970ace1b2c33a8ac51b5a37bc6488d871bda3824cb484c705e60bd46969947331e28ba6f7c56719b237a4ccb856719b2596c4aa86cb0d422b142b38cd9145e4c1419c80e901c635ec97f99829b5b2b142b38cd90ca2139427486a10a7e30fc51780a1067233ccb3a965a9b13386c6f785731b1125566d685690ada08740fb99970bc2159c2b58e1b1bde36246ca85730cf233542c68df727da25541e596452589596eb2d8d709b5b665c2b38e1b1bde36246d6857319b2666e13e8abc9b4b05bc0b892709a3f347c6d2596999b265a459c599983420c62ccbc6731ae66656b1780772609664e0729991ad8602aacc7c3391bad4bfe2b992feb31b57941d24e0b99e6370c20e8dc69a5f382c697598b8ef6200acc4cceb1aae08f46a957d38ada15ac03597d2b20f641c6a9535fa6be346acc3cd971af208f46785985840a08246bb4db7871613a26c5cd8b0b1a36dacc1cd770ae63682cc0c437074959662b4856b0a0e0f329cbc4e132e14bfe11e8cf492ab159c4aa895301da0874329864b0ad20fac97f92f92cb24e5ab2dd65b1aa565fe4c181d3144962862b385691456168c5124575b14215d2cbec60d0c2231b2155c28b06560aaa68fcd1f098e3682b31d6631c1d340e6c48dad047a340acbdc1b71aad65e632886530c9606340c39394b2ef159c2b4995f80ee657acbac60d2ba508ce2b4856b046565ce1088284af6f159c2b497b6b2e30fcc388596f8c5636b2cb6c6cb0cf565ae2b3856d2e015996b328e0ead1735c4b458d56b2d3074c5624de99b0615cc6f459678bc219442b385d10ad60fc41f9844d09ce0ea2cb2c67d07f64c52b11c1012c45658e2b38cd90ca6354c2b98d610e221384164962d16714aae2ec85e3255565861fd85b4b2bf01d42da595d85460a9485a595b87ee129abded7bd10a1526ea4d8c90b2b3151484a52fd87ee4bf2862d0c5223a08f474c59578be24a0acaad01b206608f47245953a03e393c11e9038b2a30d4418a40518b9e0142ca7c27d206565361f093c2a993532434a594b8a5619e2ca4cac5092617e42d1860d0c5a4e9e9d387eeb26b64d48135947857e0bdab6bc5cf2dad46968d88eed08aa4692ca2d1b52352115477859438c3e1034242594180c601a4254593fa5a62712c9ed27d0daa4e8c31c93b8b2770ffc2e459399d1e400c0ba8f5cb26f1864bda5935a12e163483d59338cd20d649a159318096013c28b529b921e196c94d48fd91fe23f4017529b91d64a6c4ac592f86b24a4ac96c4f31f75078602781e0b257103421b837d08fd61160f39844a2bf457c7a184c722dd64a640b9927a3d6567e1ab959eb103199cc4042ad8d0e12bc33182acb24b079c3ec9252a7631014c6493b108b90c162589881292a0c1440b85c324c5648e258976eaf771034bdd52538cd6494ac90c4ad0cce1922a11c4af2845582e2b483c70c3661d432b859f0206582ac8fc41501921212c8ec3570cce12c419181670a7a6204bca583f8ac260fac58c5f531625702c8dc8050d311a6e34d8302b2334b8c4088698b22f039cab358218cb66082a88d33529311d461ab8751322e18eca885917a4c618dc3a855e786b6579ac8ac5f10d29570e40e8759051a19a4ae15913865e17fc1128759101e059c34a863b06056446943881d0f6e4b8cc87c3570c81643610d81deb2170a64117831ab2135acc9cf54afa73e))) (q (ReplayFast.packedGroup 6 0xf8c68d814901a600cc2be8d1b0066159c2b493150b6a4f8410a821b1aaa354cb16998931f115f60418d6508aa0f8c06980411ae21694b45996b1aa6081c2be86f12d5516962b3856918d216946354dc38b4616962d293029b7336e41ce8dbd9ae636ee35085449b7335cc6dac6a10a8d368602c80fb1b42138c6d88db49b2335946b380b30bb21784025804f1b2234cc23f93271ac536d607d8da109c638326d8c1891ad13686388807b0245028ea9380a28a530f8c2944d918ca2012c02785129ac303dc0984d27809251e202ccd611bd60164693803b02aa06dc0ca80771b1701d403180e92555361e26f85449afb137c6f74d45853e582269dd45d036d34d6073843b0161344e0aa930899eb0124bdb41eb9536028460f40599ac201646d081eb1b6a33d40ca8dea99eb0da46ef4cdd8bb2178c3a5c187030a09ba02cc1eb00b236d2393c56d0ad600e4b5e41eb9ac24c2c6b0874b1a3e07ac2ec85e304d507ae68f8d910e9636840fe8727008a07ac01981871a8a06340c88d3b1a260504a3298bc8e974c1c6b047279bca036406980d71b42344c69a8cf483d707ac6f24721819e634a0f5c3e32cd619dc6f34059a60201646c841d585e21c840ea405d82ba19fa02cc05902963584af58de680b307ac02e805903fe159c2b69701008a35f4b3681bb27b501766de8d6080b307fc2b3856907a61c9c69d82d5262a1c9c69d805d00b20f4c6f6966b07b603b46f184a708a611a468980b9001a1bd2393c5670ad20f4c39393151bd91c9e1e98d8707b659646f141eb83fe36c46be81bb1b1636843a58d610e4e33746dd81ea9b1703441b48d8a8e971d2c6d88d7d00aa07fc6b08db91a26033c67a939f004636f4178829f054a57dc6934dbd85aa36ee1688d3b031a377a6dcc0490e9636c46be805503fe178c329825b1bbe0b441b282f11b860a7c1528d272f6e0c6c1a44db1b2d6368406880d51a265a9c67a4d8b9ac2377c0c88d129a6b02349cf4cdd83fe0b540f54ad78bb2226e2f18273260209ba441c5d90bc61ff6024804d04e508de44d8ad719ba1ff4441823706aa2ba4603833705ce0d2c6d84cdd91360d4c3fe88830bc6194c1a883128ffb220c44d83530bb2178c2b487fd23fa09ac36599068ffb08dc32982c9058a220c44d83530bb2178c3fe804d260209bcbdb831b06991ff611b865305920b14441889b06a617642f1826b04e601243fe488391360d4c11b86530ace15a466e8db9110663f41a389c517f629bc69a8d8b32d64e226c5c5e30ad236f49808b352de636ec6c592412c7136f62ec85e332c609ba69accdd1b72220c44d8ad706a617642f1836905a662841378d350316355a441ccdd046e194c44194ef12aa2ba2441c56d0ace078c66e8dbd0bc6194c44d835306362b5c11b8e092c4a220c4408da49c13159c4a989549b7b2b5c11b856717f658945374db995ae226c1a982370bc6194c2b3856d06262fec5378db903c658945744db98bb2178c329983d058a65ac1354cdd91360d5456bcad719ba1b2a3fed7b70ffa0d3256bd90715ad337656b8b3519ba226c11b8dbb06ca4bfc70d4cdd8ad22e942b38e0917412b5e2ec8569113615b41a985e304d607dc03c807532f608dc44d85690bb20d4c2f1826b0ada07dc03c807506d259f244dc237113635cc56b867d32ee4dca56bcdb91137159c44d8ba115ae2eac66e85a114b219642b48ba532ea2ea256bccdd166a226c52c8ad70d4236f46d34ad799ba226c2b38ba1046e194c2b68a59321a0b1456b9749268133762b4889b174a159c5d08cdd1c13168c5d44cdd913633745d58e09046e36ec3298dd72e920dac8e482c499bb1a44365489b9136641c66e59498bc21744af8844b2d864e7ac83c2370ace15a4cb2867aa60315a42b6821103ed25564aa804d0bb2178c1ae930112a9226e44d86ca99bb226c2ec85e3320e3374cb4826d03226522cb4c5690ada07dc6df807500f206dc6b85963ad4e661aca4c6cb1ae5651e2a28d6892ab194c4aa5907913616843658db8b18b4e5c33f54efb1fa22629c4c5e30bb24e2432886530ad215b42b591fd058609b413580c703460674a7757b7807615b42b5809501f600ba6f0c309069533762ec85e304d636fc6f0489b99ba226c11b86530ace15a42b698a12f6e07dc8fe8dbf00fa01d4164867f272e4dcc6b88d572cb6666ccb157b78bb2178c135826d032235cc35097b6b1430d1c18e82370ca665ac1648b3504ea08dc2b3867f272e57acc50933d2cb62af2c50c5672cb62feabdbc5d90bc609ac13681911ad136f613a85d90bc6159c2b6990d1b7e09ac13696a70322641a6dcc2370cf5226e66e889b046e36f411b86a11b712cd6cbb97349137159c2f186530ad25edc1738b3511362264ca38da506355ede2b497b705ce2cd2bdbc56705ce0d74ca34dbf8ad215b469bc21503ed337666e97b71b7e34dcc5082370bb2178c3298567328e0b14c1e996b318a59c2ca3cae914922cbc9a2875716721ee4ae34d37af6e08dc6d88d370bc6194c18c994705ce22646d259478ca6178c18c8db11a6e63f46d258a1846e0b9c6d84d378096013469b57b7af6e5d22be8c06703bd5ede32985e30ad208dc16291fd0bb265acb38826d032209aab27cd592c8359046aa4cdd8ad22b0411b86532c9e36c41738b35058a3374cb5827d1b35) (q (ReplayFast.packedGroup 6 0xf9401f85690a5614cc933807f1ac6083c0238df70b51352628c867e9a7f3654c624d199b2a592433f4119820204646b94cfb85865942441c5670ada6434cc4411980b2220c67d83f5023133ee441867899ef0e94673c5e10ba203acaf7488382ba4c24b2493971a8e00fc2f085d1089a15b42b58d190092023401786510ca6062c0c2810a8f4f08f40ea41cfa5f219ea08cd62f0cf9040602c81010232073c02c87a72cfe1c423d3c0590bc2159c2e8856b0f4e220c0aa84e319ce0e94b39844c99cf220c9cb83f500ee31aa634c6510ca6192c03180e32729220e329856908a649046d88189032a19440c780b3007e192c6348883272931a63288c691b22139a634d6490bc217442b3856b07e60e94aa8844c8f4f016468993ed01d61e9a4f3c1412a491e9e328937309cd073e2b48453248200fc2b3856b1ac611546b28d6d07e24fb46348711074a33ac2608419072a1bb437f87a7039e4e5c6b383d913ce34cc27981450a4d279e059804b01f2066c9c741cf898217643288d1b09ce130c69985050336350ca988555028e069c6ac86750d81046608080590232073c6b189e70ace15ac1f483a52c0e15a49339241016617642f084810a1a34cc6738cf1888235a2673c419098217842e88ceb089a0e5427186ed3136346a4f3c5670ad6358c1f48d48839f01642b3856b039e0fc463483a50832279ca948cf693cf0fc42b4924124ce1c4463480b31bce060c2959656839f159c02c81cf07ea15a42da80b30bb2178c10f8c4e839f02cc2ec85e10ace15a40e7847f13ce37d20e7c5d90bc215a46f24119820202cc02c85d90bc2159c2b483ad039e352c08c8ce708fe38044f3c9e71a7e2792673c5670ad60fc41d284192a52339a676c1413181339e63493ed19f904661d683f50232033c0688ce718d215f4677411982321bd405c4ce78ace15ac1fa83a5016617642f08ce68233159c2b583f5074a10641d68041016617642f095290232339e23f8cf9088236e441e846f043e354208ccc690dfe15ac2b396f909820fd42b485b527c207e410d8cf119da00d408c8d4f19ce4e5c67d4d518ace15ac1fa83a50bb217842f1847f19f2110441e8db9189e11ba6a7c3d924d5352e2b3856b1aca0fc46a4cc69074a33ac20c9528839f0eb408080b30bb21784243847f039e01646b485670ad627946a485a107ea4e842ba89ea9a9315a44f3856713ca35c469fc5a313d1073e02c8ddf039d34ae6dc81b693bf1104b3f83a4839f016408085e1075a1764059848708fe073c69596490312194428781831a82277a695c1891c19073e2f083ad0bb202cc243847f00b220f401f85d1271e34fc0e7844d1a8d073e02c83ad0bc21764059848708fe20f401f938f1a7e352432886530c964e5407880d3008259240e7818f1c0d073e260818f12e2159c4f2856d1a565aa40fc81cf03be36126a4c0b30ca220f4329803f0c964e542b3856b075265c44ee8419031e143c4ef8d490a36278a69fc3ad0ca2159c2b5939701f2144c4ef8d3f09c60ea44ee89e30832146c6a4d52919f534fe70284f31a7d351e32885670ad60ea41d283f309cd313e10a826c820301640808c4f1a8e35a42b3856b08820e9403b80b09a8f350c2b3856b19d64d7c0bc93971ad2356c2718def2df219fa627c10100b2378c6f58c4f19d3138c38880772cf1314670d996f1c05313e02c80b31bd6314462785e10bc6027401f86510ca6192c674810b272a5f4c698c065036d33a6059803f0096053c6748deb0bc6194c2b3856b32f20c6c0db807727420d32674cce902ee05d46794ce999ce05e46924c51a7da00fc2ec85e10ca2194c2b38569009e49049339607271e1204271850d0215313e67480cf006201646f593ed1a9259246a58041016600fc2ec85e10ca2194c325847f1a8e11546278c510a264e549928d3098a3063c6a74c4f9a8e4fb46a496491a960f8c32885670ad215ac27183a92df259ec20c8d510a2634c40a284f3189e370c6284deb9b7255742f085670ba215ac1d2844d01d64dcc328871109ce17442f085670ad60e94689844c9b7300fc32885670ad601ec03c806500e605743888db90749379e2f185e1013a00fc32886530c9615a42b6804f24ce4e3c09d8753272e4e526f2d24124ce153c2404de380b2377e07185670ad6377c22095570749377e071937301c653440db803f0ca201ec03c80650e2236e6c448651073a139c0aa96c7024136860c785129b23038c22080b098d74c1433f4c698ace15ac1f89980820336840808c6b1b2201646348e0c9b2301642f086510ace17442b58d9132ce1c441d284e70e0a11326c8c0b300b217642f0856927da12049208d911b6337fc22a8df29b230164b2485692482194428781831a82159c6278c511b22168c6294d9180b2592432885692482143c2b38c4f0ad638541fa93a118aa15d632c85f70ae931ae0808d6c98d3159c2b5808f08825154b784727a7da35a2080c05902024fb46d84101831204022bec5670ad24c52080c059020259246b44101816601642ec85e10ad2040423f854f24cd04066b28d671b42364402c86510ad249046b184550afa1c9c08085131a6613cc62885a51bee347c33f45a58ca2159c2b583f5331a5be22bec56900b249046b18d671b42346c2b3856b19d605ec6ad8d691b720e9420c8ceb1aca) (ReplayFast.packedGroup 6 0x12c429c888d82c25f12444c889111a237e25895ac919301b4035803b007a01bc038831d067a0cdc90788289183230446988c90be212c49b495ac907300f41928d2711be100441c9287101e50ccac185f1129d20e641c88f1318e20fa41cc4b1319214e40b3883891bf237c47188eb1a7f12c42f895ac9a4f17f42019583100a203c95d86d7274a14dc48b891d0956349a695c5f10d31349e249933a9a33404c153903a9a2b19542754d11864a627a687c65509d123be29c853b0962100c471475d91de1d72683c65b300d2426b0b853891df01b403580711a0e4744bfe86c911de129c48481b7121e151424690829a1317c49054d0780da01ac0db8d071a121514686c6c923a1342601d803f1131341e03680712fc214d2682c54512273c44bdf8fc8913341bcbd08f108ebb1d74682888112265ef4c5a8953113201b4035803b007a074c0db8f009a0b21443ae891312ce22641a1949310161cfc33194c299ef4df48494cf1889e1124674c40d094d258e190977c8ebb22ec489875d12ce220449b896311b6339e1a3935c92c712bc9a28759250e14e40b388508ebb22ec489865b0eba254ca1988052576289c4b1829311b60c9497085cb23b624da4b1c8bb053e53bcc1882e5063a24dc32d948d23b605842e592e111b6258c115831b11020d4c9574ce5919e62d446c4c69915e62d445c495f8106033c05198d28ebb00f401f98b52e8e259c4b1895f0b0e18342d095d311011c961c691e68e3f17c494a4391809a01242f481d78bba09ca053c0d5047a075c392871f0eba1bb41c8800b014d0ede1bc80612d7e1df42609535076d277e10a83ef0b2e16d2130cf7d00823aac06e80451f0e09847d382571f160da49828f9291070fa4c4e487d82de0a6cb9147cf87d65bfa396c03100825972395c68b0d1e0d2a393c4d50cad0b3ea0f89be83db19a44cf405d854a3d1a02bc5f90f9d015602b80551a6603340f6405780aa34cc066937300aa34cc0668c6a80ab01540669373019a015c02a963b036d015e02a80cd2609015602e805500ae359406980d91a16355c3818cf519e1015e02e80551a7235a202ac05d00aa015c06685670ada350c07b87270e06342c0688d572e02354cb7e828504223554b27812f0e560b3a393c72700ba008c0e88d688e4f01746b280d32d4e342a381c0390ada15ac693405d80ba1c0c06a80cf1a1a355c0c98da88e071c0c3ee87268e071c9c12687030cfd16a632885a90a251c9e02e80cf01ae359468a81931bfd1c0e02e870301ae359406a95eb1b451c0e066937307ee017406780cd1a1635b423684a68b530facb2b405d99fe33ac02e819319c9017667580cd01a6034467c8cef036e09340ad805c8b4b11a4264457d8cd20a3418244c98ad215ac6cc424d87f215f2107c379076d07eebd9812e83df1c1c09a410183f2082c1038100837719c46b9411987b61b8a080c5670ada077c6bb40f581ea5a0202cc0590376040408c80dd1a5504660dd810102320164b2480dd18d5040602c8101037604640fd81ef0ace15ac4ef810100b206ec08c820f1a0a33940ba8d090312345a0fdc1ef2c92083c682803f0ca2159c2b5967f0e220e9426095e503f63444126814f02b6341c687828385a61322126cd8b036d07be10781ef036e194403d815d09ce1c42107d39719d231ac0f7c5670ad601dc67b4119837601642b3856b07ea5be41d2811909c6339cb3c411980b204640dd81ef0ce20fd42be803f0bb2178c2d2826f03f706340c3997918d234c20f7c1bb01ba07b6b1081b68377046408080591a1606ec1fa857d0ce61c9c02c81011a1607b42b381bb07ea15a42da8d591aae08246b280d91a36051c019856b0ace5be426083f5074a012401f85e10ba215b410a821b1aaa354cb16804503de359cb24844d011a00bc07881170e021c0c37193d924520b54b2c8d3283df01146ab80d91a3600cc28c83e30b4a220c0fd41ed8ad6159c0dd85a92df106ee3938d71041e354c1038035009200fc2b4856d1aca0f9414193971ace06ec6ab8d4901b207b438f954b1a6603e4938808d331258046aa8d4529d907b667a8d430dda35a42b3856b09c659a41d48ceb0832021412641bb850615ac6b281bb01ae33ac2b396691ad106ee1078d5304ae35540dd80df05064e5c6b38d711aca0f941038035009200fc2b6856b03da33ac046802f01f234cc0a2887c83db35540228d711aca0f946a98207006a159c2b58d3f0dbe1cb40f68d591a32027c6aa8d71040e17842b385d1089a138cb03967b1bee07bc69941ed9ae20f946a982071aaa011401a8d3f0dbe1cb40dd821d24660fa40f68d629a7f4e5c6b3814b028a3564699821d246634fc1ce967a9a7f159c2b58d19875216a62718d68850735c46b283e51a3616a467580d7050634640a381491ab263446b34d19841e354c12b8d55037601146b88207006a00fc2b3856b0dba1bac37e8d191a865b7469f95309a33095c6aa80492c4634cc43ed8b905ba096c6af42839aca16a467580d71a3635c41f2820f1aa6081c01a8049007e355cb45998910fa3464b118d3302820a0a69fc4c108320ea268ccceb26be25fa678c6510ca63e8408545a999e25b3a107cd71009217842e887271b2a35641068d191a7e346ccb58d470066051c22680db1a92359ccb883f31aca355c06c968b1ae2))))) (q (q (q (ReplayFast.packedGroup 6 0xc74262871f105a208c4b0482d86b209f497d92a89047005cc7e82e530620c74262871f19ce004c1ac8669105a5454411482d802a004c46584af06de50843af4823802619a400a822530b647543078791895e24ba38fc31d002e005400988b919ce227441688a9095e059cc888538898b131419d801311520d64b74892e898b509440687d90f721c7c19d8013098a22bc1ac96e9129d1c7e01e803f0f21131600a9425100a4aec00993612d3a20343dc84c5114e228c45a95c7106a5f6445844c5802a004ca1288110db20cec00b866906b253fc14394bb31f9118602182d68073005c00a801310b20d6401c887f0cb6118442d935d063a5ba443d44618cd20c94b854039802e339c42d885910da0a3400a98b510e6197c00983590cd212bc32483231045005e00a8013002e158432f803910ae2164334828910da5ca440b92a910f501b6307862e807300e4199801703a601c400a865f0ac2004c342806d007600f401f806f05ee22d433482e72b7a3c6c26290aa80e3004c356806b007a01bc13e82852152428467190a28073005c036806b007200f4037871f112e0a1444a827d107e221c3038071108a06dcca9407180d600e401f80710892113c2309118908b01b4035806f00e21a8441481b7067240b241fc895002a01ac01f807108320e3444884a90926441a38fc017112a005432f9425100a475c00992a91109005e00a8013007a00fc00b8893316a161c44b88950b42215c32d860f2ba5005e00b8873002a198c009803d007e62d42c385ad10f621e443f93650e3d005e009883f002e62d44b097111171005e41f89510026217c3f391eb2b3e233c93e801710d223a400a806d00d600ec01c81b7108a04440508e2490d3181c472485f907e0054009806d00d601bc038884b12a221a4345885f11d224a445f88cf002e2394943881d25a6252c91288f931d219a445748e580da01c4037806b12520054257868b007200f401f9361291a14dc47c816107fa188c96d844f0bd60a143508d02917f004c00a86632db622ba42fc83f1096180442f48698bda181c474885f8026253c307827d0c62124c49e484b802600f401f98b50b0e25842d08834907f00f401f91f3101a1f643dc883f0f2316243028790907f004c4a79711115d1e462eb85cf0d220054260801300d600f401f806f050a18242c385ad0b4220d494d895906a64d343c848358c1e49da230c461094d1d768f9933123cd0056036806b007600fc0378071002a212cb49883f10be62d448d89290eba23a42588013106a4e8a41fc03f00765a4c009803d115e229c200883e90bf212c00a885f10d2253a452c27524b121a6009803f00765a4c01e8587080216b448e88eb12b2184c476892e90bf21a442f887290d3004c43492a91143205c445c6d50fc521a62fa860f0cd200f401f89510b0e0d64ac4485f8026183c01f803b2d2600f4200886910be23b44364867808633b200bc017007e175c1159725119d212e00a8013007a00fc452890d121e161c2d088670c1e49dc93492a8802b24144458015002600fc01d9693114e50cc45c875d107f2284454840327ee183c45a4015807e00ecb498013002a245ca1989430eba239c4928403096214dc41ad287103a62a200ac06d002a00fc01d9693027a248c40b881d24fa1b5ca19884b0eba00fc01d969311ca22fc41a93a5107d22fe01f803b2d2623bc0b08167117e13a4480c5190ab122fe255865527465c8c45f48e58eba23942ad8493125d212e49a803f00765a4c490927d00da12c4c648539109624040b0816711b20d7492c80cb247a06aa462c6592771222e00988a5118a22944828819102e1cfc8f5886711162f0c488488ba68a222c0e982890cc20ccca834923b152004a482c9051246004c334880523ae0d643594923807e00ecb49880523ae004c45398531169241640291d700262294462c669121e0d64932488b911623149ae888b068e231247ac26f11e3491413448ed88064fda471c043278923260e99716917739ec2b98e8090a318fc3f0475d80d600e401f807111c5004e3ae8013126e01ac01c803f00e222ec42888ed1192259c471c53f0c0e33c246dcce9089d23263ae8013007a10044a9803f00765a4c49184b100d601bc32c85f72bb2478c48288db11030a1492c48518eba004c49b803f00765a4c4918947274a21442748519267d21463ae8013126e1a1c01f803b2d26248c25888bb0cde4e943d89287101e2144464806b007a195444084ed29de19dc982858719ee254a464c2893206259cc5a89531183158498c48818eba004c42889370832151c3ae8013316a254c2688655007e00ecb498923274a1edc38d806d007200f403788c124062204a7781d32e0d2306036806f0d4219f417b834711b622040b391ca911f08fc85240138c420d8c8e897fd2fae1b249a5801291134a949d24013807e00ecb4980131242250c49a890112c220e62468019a54a6322009c06b00e2129c009892511ea24bc2468019111e23c445488cb06aa417a00cc48d0c221974877886c8027006401f803b2d2620e4460822b119223c400940198bda17dc2f897dd129d004e00a8013002e0064444865d11c623f4aee891c91e308ac035806f05265c8c142819f04dd238e41c88c12a92201440792bb0dae238c48b88f1091a56b4255933a91c7) (q (ReplayFast.packedGroup 6 0x4aae402958299e3100c67852a58cc60a2cc904751867608943a8529f867239d294dc07b289d4a5e10d82210591497e300925ea52b17f4ad593a4a4f70a2c4605275857a07728ecc36f23b2481a938c35926b262a28d1c611091a468a2dfc5c10b7e6132919c5670cad48b6a08920a83f760b4905400d8d321a5c2db86372591002648294a127c5001e0fe800d0dea02d4003800903f548a60ac84e12dc1488e334920b250e1a1425785370b82171493198e3102d485e2d6867a92af255c29b520b903a481eac092930d5a55fc95b860b2f6a4a4cac086ad2afe4acc35987cb0cce2db44578b82a3ef0894307827d306a5cb2180c3012efd47a60b3832323c7606c7e451d5a40e5b528e4cda90a2d468e2ab97e90c5945f69d281672d2144260769613073e129a883c12100520772876c0af0162008ca4f4f238c0a1a3c2f58231073200ba78fc031006a00dc0198f231c4e110478f50ab8be2536cc2950a5806200d413e82449e37196c78d940730cd2056192835724c6205c8f586d50d2e18ec40a50a38d621cbc4a1506f86b26072210c031006e0ffc2f9848b08413eb6401927527393e9e8fe85849f1761f49cc4f87a476049216dc2db09f53d1e32383029e7305c40174f1b895e5eb23c6c66b076a185420284b10f1a115a009c01325f9255600989549b4b004c6d24e81802665e20f0c01303c139ee00998de9ca7004c90b4e1b802661a2704c013290d381e00997c89c0b004cbd24dff80265d0a6fbc01323ed37d6009922c9be7004c8d14ded80264c423b5c0130ed537ae00994309bcf004ca174de5802656326f1c0132a191d4e00987529bbf004ca3f4dc3802653d26dcc013295136a600993909b47004c9c94d9d80264e526ccc013271d0e1e00983869b2b004c9964d9180264c5a3f9c0130fe5362e00992ec9aab004c94b4d51802649ea6a7c013253d00be009802e80ff004c03f4d4b9cbe443c20e91089a9308fc11d8e529a8f39e411e90ba9a8b1944c4380588feb158433082890fe9349e2de85c330461a4a097c143025d05b604180cf02d933c61ac930e8b731a0c2dc4ced8d0e508a674c1592a990c163338304847316f411c4ce78cba61aa672c65b2765254e32c89529297252c02c48cba72e232a457c54f115d228e32688a2848f122c1234c698d1e51025e1c3f92c552ede1ad95c293eb1034b2a471582e21c52267c65f099d11ce31184728bf317e4bab420f87aa083a442c4151109259e25d986284c3010c1304961865a5dea322c6890c8925663418d9c92a71a0ca3349518d0e51f24a7c2292b71252e08689f4928f1c44911448f8c22123a4a1c5f52b8118963438624927b5ec4819484586b25c62376c0372d7d0296190933c80170d54c3d40058be65e8a001c41d000a1bb405280030016211226bc5810702135cb7c4937868a0d044ce48e7867a239a49ac607244924be33194d492531b2c84c4925881a4e6248bc4b5122d248e25a852b09cd24862e785d508fd24767249083083a41ba48dc0a11c8d245e027804b0a56144a488d3ef0ce24f922d5c4f30b55243e7d684551f6124360278049210a3af422a907a920b492cadd928e91f30564aa748ef869a0d4418682c88fdf4b943f748eb89626072474c013176d1c9e0ac87272a99239e19b833b12d102de37b8779016d2396079969891b30de41ea839291a7055c9fd48cf8062033c36948cb89c205641f985350cee48ecb5d956509760dea45fc4b5266d22e600986790cfa0884a1548b5802647148f448b18196188c1ae93e6915f004c31183c70b3e62bcc8f81f5252e4e4409d851691534ea4ac048a7806600c471248a382b21354aa642ab8c221ee43c7848b282d091e1ff861108ad03d619382250516074c33085fb101a202c40293350e621cfc51391e7048e63b412582ab055e0c0c1f0820902ea051c07a489d8026193c97692c68057009c0158172912f419c1b4904a871f0f7c1c74895812a05ca449c0130caa64c4c31802e91230a5c1654887828a04c2442c22d26e921fe249848b178121ee1a3920e90f3446cba98e9690e71d649719287102214f4436c5bb0d3121a6009807f25f2087c33d41cf802603b48f481ce90bf61ec975976490b7034c22a80b890b30b4cb444857a30239fc20e917c9097196c9e59732908b00dc20e83dd27e120fe2f4844a814f10740534831a1f6398c12090a890471984a48405d80ba44ac1538f388f231a84822477fb1661dfc9b0471f8b42639a324d51906e113160ba8fdc80e30a9c1528e6480bb0a8402e406f8cb650d201fc65b26a500f614488c080771f8492a98668073175c225401790361ee4c4a4015895e6072009c039002e0054009803b0cbe196c634803d007e3394673829312c263f4035c2e5105900fe00b803d002631a41ac985b2e32183c3f2884b129d00f618e832126ba339201dc039002e004c411829326d600ec19c8321106100ee41186490072208c143801705261314035803b007a00fc03782850f2209f4038883f18d21c7c87d82cd21da19cc2b990f8907f20fcc5a8015002619a4c2d92a9119e205c2b0972911951e4600b80130f22616c45a4649802e004c30787910c9222d23c8c29311a5192600986690c1e0a1c00a87910c9120fe262801311722364190985b0c1e2582411c0130072005cc7e82e53062) (ReplayFast.packedGroup 6 0xa1c32782b1056a5b048f889c3138e158413e8493283614ac70b8677137a12848db816b0ae2430aa0dc4930caa13a4a0d838b2b4e4b92a20c2e1052626fc94c89c91376510433e82b1216d51064e085191c2e26e49b092bb0f76155c24689c69c2f154c35f42e1852626fc4e08d3f1396482c943878705c2385c4dd84af0a6e1714a204e1785264a644e4896d0caa4eb44db8601274a26f42a7937f0a5626e415a84e9071662b2170c2931a7e267c4e587cb10321d2490592870cd24a644e48e17288226ec9d682e1136e4e944de54419a7e482c9438293133e1f2c40b866925322724419828703f64d84b9489b71372197c9d786070c46270c15b944085c30a1c9bf82e131b150961cb802ea5330a4c69f899f284a272c3e588170daa4a62a12c363052626fcb5097e1137226f420287eb250e203c94cc7e312d934fe1498d3f138e267c1a9835913965a84bf091d1137226fc4de89c109624a6436489c8a533123430885f12b5a4bbc1b392989a7f0d4ca1296a12fc25154a278355064a268c4d389b11a7e26a2a2acd0d2849513e1aa89b2a5ab1234308840508ae4b54c335441852a0a5c329864f1aa257d42f5822d1bd950d66a8844aa863268c4d589b1134e26a44d7848d0f1950961aa9424a85f0fc4254542b827a06aaa12c35713694f5625893d53191508ec5486690fea205aa0cc95518d1505e065862306c64f5aa03ca730a3629d29fdc5f30f721e1420f98a70c594fb633194b091d3056c07588e8913b194c44e53e7a91a4924a5b53db8d423f3a009c049002507260e48656a7b307040ee53cb8caa13929e2c14902963c1a9dcc5e10bb211fa1dcc455018a55ec1dc53b3812a026413753a98b0248ba9cbc3c9280a12dc274539582ba14d2006c33d28422014006539386ae50fa9c8d91132394e3e2e4862b1f594bd697a836ea713146c4ad9852a17b42f489882a51e9d1ca63118728860b059c182533d8c464cf214ec02505394df60e381f6a6eb1744352536b89122a2a9b4c9cb14d3124c534517d945e32f48be8ca4970319a4332866717014d960d581af019615529aec66912d54c3e249930e9ca75c6c729535981be01fa9a9c14305a609c28c2d53d23093d86749900702ea3d829a6c52b096a58249e798d90a26153c119534b871656dc02c934899034a4c6405341abda06d40d780dd00fd0a76011829c8c8b02842fa822508065e3c0b386278f661edc3c2873125c6108c79486270c894cf606593d6a677184cc2d8b8ca66f5164c8243aba2c20eac8b65331a6465c1a534c4b114d1070e0e181e2a65b54f432b9185a83205ca85bc6a91e174ebc2a14d499a92461272ac17b1e252cbeb498883117d223e32f8663165d090685b888f04760904730488f911e3952722ce45209a05ec7855327892612244f453199432274c24589e2a62f197c2bb5311852a643433d416b8cde05aa987c48b150d1f3641187cd23cd0c9e2af832730e14c0612092ff8ae6157a937c48d1315403e43f94a317e521fe43f8bb5091a2eb2801cfdd200618ac8075185a16608f473851338196583a665cb9506b6332a80bc60f11d93d1ec0986789a47175c2e787fc957b16b4c5f4abb8a56150a55cd03d202e0a947854ab782ce48b2557d6c32d8e05ca552c07d00f214d254ed1eb24fa059cb4b85390b963d1a544d90d05891dde14983470eed299e2dd86390a6d25ee24993a88abf157c533835d12f5294e32e832b2511290614a81de92f72ae45208a670abf25ec2af8abc948325ec55e8a530cd20d6493288170daa29045448abb0be2348c34c4a8985260d1c8f04a4192f62af4529866906b2499440c8749148264cc1738a9d03ce2abc4bd8abd0cd20d64932881b0f1e183c1158aa51512123489795532e5e09a455b80e12b2244ca54eca5312f62af4334835924ca20643a48a413266079c557881b0f1e183c54e867304562a9454492ff091a46149ef8ab783ce09a413580b30c3a116c2c68ab6953b294c4bd8abd0cd20d6493288190e922904c9981e7153a2a9611596f2953b2abc4bd8abd14a60d6454492ff24dd25ee552897b2fc22a724bdd1d10d922aec258930114ce08ac1af897b2f8a0cf40b08539250e203ca478698a6032a94bf08a9d23a21b2455d8325291e5f5c25895ad0aa62a2243ac65b3081157e552855f10ea2a922afca9d12f6157c55751d9b04a4aa243ac3570cce1acc40b927d260121c6145831f05f9157e987881724fa47ac2af8a6706ae1eae0b383232f2a5a5a2afca530abe0c7419a974d1481157e988930f103a1b5c2ad855907c6207c36c84ef10e221d43d791d906e22aec17582ed01b201843d5855f0a4d4c461ac8a52a61f62a45294797a8421e5a980d91d12f5348e19e897a900f156c403869890ef195c2728775871601623a3c7752bcd1ceec7d807904325534163455f895e157c18e83471482294c1ac866905120b9ca62981d055a1cec54485630e8e2adcc9981e72521157e34588771482294c19a8111098219a414482e7055a157cbd38d2290ef12bc43b8e090526377c1a9816124594bfe2bd9553094e4bf603982f6a5f7168ca4c52f9853605bc18a4b6197522d842498b9aa5db05ec72052e58be6124c31a47bf8f321efa20dc60f044a09f41ab83210d6247dca8b87e508354b6e1ac8669064a0a34963c8452a26))) (q (ReplayFast.packedGroup 6 0x613a630d5651f0650c2607cc0f18c2303c2458c30aa6f056491d95370e4d563604780fb02e55626816862b20a5560e78897731c913c561b081b29c9b416c78a817b1c9955ee34697f8aacb4c64993848d1399557678a8e4d02ea3f32aabc3ed079d553eaa08448aa7305649e74a43811e5ada51ed5252b9928ee10f9726946f28ec5218a3d0f1a28daa86c60f32f954166aa847ea9d3404c43f831f00bb0174850d0a121c60a947934c11891a30428abcac9178f1234568405b978e54341aa950500b618ac8ab4bc7a98653a45e3848d30195416a749504978f5c3c5e34d9f9b3e3e22a86cadb091a2b8aa7cc2e72e1e433ca74833314d9433e7c7912105ba433aa61c05b00bb18ac02e4389805e353c1c4512f92be39f279ad7e90c613c0611a895e9a3334647808f0705423c22790cf211e6a3cfc15290b2a1730a9489e5019a0323c32790cf3505460a84790405d80ba42e286bc5f10bea624a80cd041054a4062599cb0516662c8c3c68b18a15b1974c8a4f35a15a3cd415391249d83011c02280411d81434630197249c5700cc01b80311c55429e0ee95392a194126a059540a07f53e477a81431e0d404ec1b848d31153e96aa9972e9f2340fc81d904920264c047204e27a15e429a6d5d4c301b203547234d9b806600d40188e269aef0fdc46d4cef80b233bc6cd8dab260235da7c1cf83225e3e9416a90d69f0743447c882d11f05434616982dd21a154d67bf83caa693175cc794f7f8ad64d227b7cf6f0c563dfaa92d0330c56424a753c0431d4d5466315978d13ed54560e3802ea9ff40c4820836b20a552de240948788fa104c1e6447788ee11f420b50878c424f5a83ed4ff1e1941d6a5194b690cf219c83e90751eee3c34a439086aa1f080c1049012a0fb18ac83e54a381b2528aa27c07511b542be10582030412541c85750a7aa0e429a83ed44f07ae41f20e1c1c303c654362b68656aa0f07e4afd90c6a14f081410690a6847708ec2af54ff9e0a18ac78a49f7a05618ac82443e1806a15cc1f089f6919f233c37896d49d4f01140208ea6a03b0814106901ca97b543c10b983903b93a960218ea49c7752f471d4d199a320a8c1529014a9fb08ac1af827291c3124c24688e09d9b3b3428950218bae08a4aa14ea580823a92448d5431121219e7829021206e080443354f9828e05047b8439387ba0e4a9acc04926b153d6026807ea9df5a8436543dba9de46dc1ed91a0a9df0f941eb91aa9d8f033c06b8ec6a9db3b24a948e62a9ab085c10e82cca98738fc06b9030a97735545d14eb19d62033c71f4eb99d72035c0698e1c9d73391c0678eb890cf40c481b8f6f07ca219aa5bd4fd29f23b1a31ac217043a0b22319c6350b6e18ca600c60f312a2e0460043f587ea0df444185ad0795236e46d84a8a963174c2f2844ca95341741b5904a812f08b404b826ca8b3516479a54a381a23ae221bc4372d5d52869be91fd05951dd6a808775020551e60269478a5ff08f497f549f81a2035470e40a381465b52a48c0f30265521e1ed8866a8ff50141e4947d870a13aaa3ccded005e06fc165546d829205047bc54678ada174432995430591519634681048233011c08c545986d23d2aa2ac67f0a6614ac09e544f9e2a219c7bf4de59aa23792a20c7fb299a130aa0dc03727e14d460ae931781ba06da988ce1925cf1a3434586caa5332fb41aa8b90a45b350c68d85e3058e356c18c81771c2d45262e885e10895439615c8726a1a71154062957b041d433615d8656a18f4334863820b03fa434a863d0cd218e080487350cd83fe083410490cca18740940ff9044a1470834be04ecd8336143a733d46d005d395e872913f0c564522712c4af2459385ea758987064225a26a3c17702f23892480d3511e1122a68e993729063399c4af8ecc8f5b46cc74b841d23351b6e76484552219163e31086c08af33a8c22a8f548aef081410490a880070f7400144c59062395c6a342e3898a398a170c2e102d626c44bf934525c6207c97391d1145d0b860b586c9136225fc1718a2e825b05ac170812d076f26c44bf82e3a68a4b8c40f92e6825b0b840e6816b0db61eb440e86d710321e7c3a4881b0f721f6499a82e10c1e193c32986552d8207340b58d3f052a0a1c33482e31152643491781df0cfe01f403c81f90a320b7c410855f12f217bcc3989712d7225f42d1858f312a568c2bb8579262e5a8c24c84970c720edc09684f891531eb4170881b056e07340b58793120214fc16f86691a7e0a5414b882712f225cc4bb8d5131d225c44548487287e4b142a789749203183c480896f12f2124c9fd840312ed24060e682de8f5b0b840e6816b2bce1b6e307896b044a0c8485142e185c226c40e6816b1a7e0a1c4b58225064262c2170c64f0ca61954b6082b7039a05ac17086c923e24c42170ca2f13060b7e1128321268a1b6c4a1416b85264a644e4899f1a7e195432982870c9e05ac36489cb138e19a43e588190e920b843d685a10cfe0b94b6082df24b6079c4e185a330da27123d6c2931a7e267c3e5881b0f7220d44b642e1852634fc4cf89c1253227240b586c913961f2c40e86d7120105ae14989c1253227244df82e128824eb44db816b0cfa4dfc28c8e17137a26e49d284890f5905ae14989bf25322724a2093ad136e100c4b6860113820b844cf86550ca6) (q (ReplayFast.packedGroup 6 0x1db251bc26f2c1e20fa477c4110139226e191833d067229b2448d8ff02e606ba26ac0431f5500e634685310a66135401c84e109be2244ab096a72aa2225439395392476519444d82932d4e664405481733001226e03a939b300122562e885e1088d224601c84df09c21354346844932b6018c18a87272a7248ec14a8d51089e173cbea84d50072138426f84492aa614cc009995b00c60c54346953924761c9c14a8d51089e3e9435e960e89d70da48164439ad9a06b218ac5d10bc2113a188ca37058d070e47389810666266a02ec4dd2ab5016eac4905a80735f5c33884d5276e1b2433a85310d1a1af435c8039031223bc0e1939b2ac2023c7d0807500c60c44521831509ba11140b9802911220794820805d00b63dbc8ab43159486351427584432af50c4604795f91a9e0c546d295710622195a18acd4528fe54f442c41c38ce213549db86750d921af435c803911de070c166922f058e28dca6a944d052e0a9e44a8268838723bc0c481c3062a14c447781c303121a34153889b2b9a10e4b38957a91371a346a2953d2af62254b0742a7831257e41538d4528fe54f4820995b00c605c442ccd51284a0e22153c4d1054e538418942a78ca60c4482084393011070e0c4819b276e070c0cf9323054e21640cf81890d1a560c2688c611136195a630c65323090a9e9db93230832130411591e104e656e4bf694052da60ddc15388599a323a9a153cd9b090e3ae481f8e451a32455c8388ea51f2240741b282d327e23e5a0e1c4870312066c9db84c10d1a2164630844909a2070c1534c6189ba134cac1805c90b306240cd93b7098257e40f182a79c4e366c2438dab054e0f9442c907c91df06249db85310d1a0d34477830f245e5cec630939b2ac201d40ef856d2ae228f2630d3b711de48bc86397832aae0d3418683510312066c3468c6132b6067caa980cd03be15b432b954109a2489a630ca4109a213748a491f494833514aa743159f4a410201cca4109a20c5434686710cea1b2435e8c61007214cc820995b01c26004a8e922d0cad29063388d45062a1a3433a86c90d7a318401c85330d7a1a34820995b01c20414c004867abf24be4733431589aa1af435c937301ba1c14af580e31a8e290201cc6bd0d9219d43388cf700725a9cc00868d18c214cc723946480731af426a8cf730be121c34686710cea1b2463093b70a661464480924d09a2137401c831510ce0b1ca6a8a3690cf1af4243985f0072240434694bd1d4e347408298012092095cbc143158ce213549db86750a621a3402e82cd058e48bc32988672f060f3a01cc0390629493667b868d0ce219d436486bd18c2240424384d50d724edc29985310a323514224956b28fe134caa097c52fda219cb9e82cd1d4e0414824c2cd3002095ca7c943090cf19c424384d5276e14cc33a84c10d1a36ac02e82cd146e519491781f910cd01760e18e1700ba3a9e937899299ef135435e86b926e657ac67b8d4789ba0374137960f0bd2517201ccd8b00720c5a67bd37301c61354af580dd090e1af435c8a41aad609ba51bca410599135626a80af00465344b5397210a6628dc09e81ac946f1354057802329a25a9cb9086bd0a6650aa304c30906991356beb8a3709c21b2429986710d7a1ae46a384d524421af435c868d033e5c7444d957b2a6e161c30444d58cea1b2451b84df0d7a1ae46a384e109aa12847539041146e135427084df0ce21b2435e86b91a8e3a9c3468d692a6e161c67b8c0e9d4f1af425086750ce21a34af58ea71e4346048b4836522793a9eab296632a6e54e42c394e3181e403c191924d1c5744a46a4c36921e9351e346834d2772178cbe28cf5113528de1b18a3728952cce95f834c946f128436486750ce21af435c8a370312151c599834d061e0d4447782b70336062425085310d1a3514a3f95412fda067c8fe8ea71d725cec8638e2a946f1b242a38a3698c30d34a8c85e32f8928de34686710cea1b2435e8d452a32128451b95eb1667560c6a34a378d1a19c433a86c90d7a3514a8c84a1146e01d49b9955d29fd28de33886750d921af4ad3868d1a8a5464298947f2fda1ae4299851918c228dc59981e498c31ae435e84a10cea1464a50946518c2560c060937296671a346a295190a6251fcbf685192092175c51b96ad04d528de25094e91e4228dc5998d49067643c2824c58320921612ad3c68d1a8a5daca8cc34d06a20a4cc8597c523ea5504ad385d71bd6160cbe8509f82ee3f2281bcded058d0a9eae69519206d0a8e85082a70546427aaecc06900ca14d2ae1ce431c7e0dac720400785aa001aae0d5652105530e2a58d68a1cf0564a994f75808e010c7ba50af87e60e041bd4d779aee1122713ce27215e427c10390e69dcb3a2c4af8ee49edf3c8419a94c29c8f194c9164d47aaca410255ccf0d02f6391a480c9011a8e5fdc77d49f78be20c9446f4859a07e27dc7b7804301e61b8c380870d022e216455c535fa6be33aa9dcc727057254e282fd0571c9205e47e44fd7ac8a4ee2795cf2b02ee3f5a820d04120be0d9482952279d8238ae81f8e2b20c6489c37086f520660da472087211d6556f63388a3cab4f0b24ad355bba06656ec849555daaca40cc315955cab7718ac84155b984224df2ad5d2212b4f65441a555a39c8e05e47e350e5a1ca4f3a7c1d53d0612) (ReplayFast.packedGroup 6 0xe8c1fb831508be5a94250806301c2153c0d680f90a0e36649dc88a98bb6179424243158a5620c4454831514870564a6e812301fe4502454c52b0d1633a418ad971062920c629588a91486030c418852f036e4252521cd771152153c418845309de11f42838608915335dc41883a31c423a144188d7707464254296876d2962290cab584490a5e06dc7ff835100c606540c688a89d0b0e8c4188d771e4a1124710d1b3214255926bbc8310e0a4252418c3a31aee20c47108e8526a2153c23e850703693a166bb8e211062153c1d1819108fa13fc0c8847d009e4b9c0c68d9d060e0d24713cdf3258938863828d76906335dc9a88d772a3219c4418818f1c4d20c66bb8f9b2a3219c41d181b50a0620c474a8f631f563884797845502ea3a12418ced92aca20c48874ed9aad6556c137483184fa3b641b488309db344bc76c4fafae9e581c25d85169f3735dc0ca86712a32389a7acc0eb094d3a2e18585ea9c4f46c488c862b237935de6bb8e27019611a43388fd89c4f35dc2a781a908d256f26bbc3a311e228f46bb81ad1f361404283813b0d921a2c6cc86570d3e244c33881c72a4a19026bbc50509de4fba320c3070d160d4c18e8349306605ac2c28641281a3ab4a8686310c5a09f46cd46418fce1f948f591d70c82607c1128982947b5f8436548f1835614140d848a9a93e0b2432a95211bd9182674b8f651dde18247dc47a79d763c447bd8e490c1347543fd43a3874618240c3955c8c130e8c84a44a9a2261b6ca7643a38a560e8a234c0e132b50e8e1d1819f2fae0e8c36586710d3e14b40cb819f08d206140ce8a3c88d31a2c04a804901c2656c254973f08d235dc28b8711215e36a40e08462874718241d1852b2df50e8e295860903125f5c30493730ce24b9c03a81870d961a7c1d18653061a041cbfc8173004a23c21d1c07500ee5544382818919ba1e9c1648347005622a41d195692a85337623e9507269d1e9e0c3807700ea55443828189030609a466e865709fe503491391fd03ee06e471387a72026451488c836921791e9e88891451f5e43048c08f591d16051c16982a50f4d1826304852b21cd541e2f085d90901389ea838e26a90b153c23e46099a8e14ac3044ba38d1e5212304d5a72b12153c1fb8ba300ea57b423395ef0d921822af7c3090d961a2c34f973f11b61c44bfc4ba3ab1219c4ad3854f174657bc23396e306c60c24365868b0d3e5fe4a338348abdf56242a795a70612066428b864d0ca212f4af7861f323e05caaf7c6cb0d3e0c24c284ba38a5e127c20681e11745569eac4854f07ee4cbc338949d2b4e12a403a933cab9b1a3cae655ed87ee01d4ad384a8ab9b0c346d28656ab4f10345d1558989de4244b5883f72ac24fbe7888e491d763dec921d3ef0ff5489e134940d27ae49149219227005a0dea9f7c70d0dee1c828e1c61d1f053e1616982d11f0945068fa834c9f6746d48e1911c9ebb3bc4a948e9885073d748c3914105063eca792d3ef07e63c94bf553998c46611c9cc5587a322452c1b4911caabb46348a383692235543e02e89f4a33346c4749841d23314046a879011040a40aa8c7c0ab00ea077a8bbd04706d64162851d26524d201b25f8c56b0ad217842ec8bf0a12f460c8c79100a10b173c2eb826a9fb3425c81a862b21093f367e08fcd0c563f1a7cdc04b0359071e3118f9b2976071c1364e95abd64dcc3829551019a3d8c74a8e209ec73f647d54e95808253ec37a8fab1e5e05d474a8e689e5f3cbc3158f629d2b00cc0ba814721463a5287bd5511ec1427e788909f20ad402687b91770c5645aa096c2cd025a0b1a7eccfd90c56402271acfa12b05332eb1b87211c69304683190932106403c60785a31822332aaa7c04d038e2162a8ac04f2d720f0ca8a5539ab0e18c2756c5ef0bea157a6cdcd9b0abd3a7e18881e49c433a7c71081751d5954761618e9aaa3303accad54f981a6036476454e981aa035c8894ec781aa3b1aa70c67705e60af4857907ca93f60cc1c0949ea97b12bc48454a98be217cc4ec509d840a07fc84e54a18be24324c8a549faa7e19ea758d49f1d6142868058f6502ea3a5a150c2a1214151960b88299005d513632e95dca86301d49cd5425a0963e0416a9028a8170e0425f53f1a5d2421a937d971085d3c96224860727de113420783a69e335ddc4b6833b13913bce3158ef28b73196c2dc42a3912e40e2150c2a31e4a0a8478c524d82f638d2916c17502ee39d277ec17502ee39e271bcefd02f638da7decfbd1f1a18ac7d952278b9e623a909ce171a233444519d4eb067228ca02ec5dd0b9e03ac071805d28b9470603388689d3752a481c4e8f9cc63a6c3158e8e9ed33cc47b4862b1eb9455e15f867aa18f46cc88d862b238142e60ac8e1121c941f632b867b05624b5a838d0c121723d6282dc21b2815412606f8868a03b4a341a64fffaf8a0d3201cc03923a13eae7ac8e8b02ea3ffa7c8d2132071290652084d109ba452432b42b7856e502a7b7c121279e008c05583149d4f47d4a9c4e678896151a71fd02d1c7e05ec7824e47acca33a26cdc5a312f9351e33895ba99ef1034303844c80735ff401c4c618286001a454c44932e20fcca9e876d02e500e601c86c90a8a22a241fc5d7107d290ecb88894915300e433888a923a62a94142995b2b751db622480270822)))) (q (q (ReplayFast.packedGroup 6 0x633c25e844b1e5e06b2747c52f05ed11462a180df0d42023422886bf0a5e14b410f9993068e19dc60b868b21ca1a8caf58b33063a3a3c478932f2ff2182c12c8ec12112651477f8bc1150e2da4c2d8c669dff125c7278f172052412c75f81ff028e233a747c25d04a23a3c7c1842d262a06b42c485013065114622880df0d160234af5852f0a5a1a8477dcc171df306cc47897310a0257349964e8f9df2141c7474ef9a38606b2751cea308990e561ca8ee9aa4e1c8260bc0492091037e29580de9063188411595b904e5037e04680df0a965f8436587fdabd642522bcc5791062123460b40df811a1ff406f93732fc236462a28a3d8d9642523feca3d166602342a28ee90ffa3e84aa888f08ffb556c224956b0ffa09cc1f982111b226562774c35d06993a8e20797909d1f097412a859e9d17153c8574e278be24b2a599c08d07ee558cb08840d12561a2c3038253011a0fdcb089563081a389c49586071d16153c5994e8b8d160946128825d0bd5073e29781ce96671c140d9492b811a0fdcb08892b0d9615345994e878be243246954e27811a0fdcab19611081a141428398ae92571c1408cd2f7212902360468fd702310a8e68f867a823304641518c510e0a35ca151c1192c4265dc0db8d7282330464338852b054515e6249883087b71c2c3fd42a387b604641518187031219dcac344d7a13a24aa1edc08d0a860f6c151808d02ba15140db80dd00ea1a2c26b8e270af248d271cc299052a0d22713c2a3011a04640ae8545036e037426b83db00ea1a2c1fd93410a02195c2bcd37d04d1135e04682a30a8a04640ae83db036e657c38286a31dd206540c685790a2e05740db80dd32be19dc26b85e90bba10b42c491fd04d915e60ca806300ea1a2c27f8657060e0adc1a485891c4e490226bc65528ba135c164845186ba0d221edc08d0a860234151811902ba0f6c0db80dd019a554438286a30d1616bc33b92170b163ba41fd84ef1df611449a08503246a174cba7842d06ee3a2cc9c8ef30af23abc77f8f6d248638e22bcce871df23cec751857926a53a2e3458e8f1a7e187474583489d1f3d4476e8fa924863a0a228cefb07b60464151815d011a06dc03195510e0a1a2c2d78677242e0fec0ca8e8f0bba103c2088f1f09fe36a40fa84509e3f195c1838ded06913bee08c82a302ba106404681b701ba55443828677242e162c77485050a0e06342e9974f06ee65147ae993905c63bcc77d8e871d460ee47aa4efb86d23f92743c1751d0e388c1dcc3d707713bce7a88e8302ea3fe2171c2e31e6136ae7f98e7d02ea3d2a2e9d573146d11b62e985e5089511a60b38e2485470a8c28281190ce24262151c52b011a11a423682a309fa2e8c6d542a388da0234234852b1de611a408c86770ce206741514ef383660c246d5c08f0a8a1a2cbc5492b81e6126a471c3dd11c511b623481190cee0234b65867109de40e478b8e4f1f02225c921819d1d7d11a6295808d0a8604641fd808d08d258cc2958ee90cee19c427784450a8a3bcc3458503246a3bec78f8441207e422481c8f811eea41a480880d9278604c2234c08d0a56150c046852b02323ba433884ef1b5611a42368eb1083224aa234c1ad019611a26d5c4191b553da675f90891f9e41cc869907e9df7086c15b4ef38d1606bc0d680db04ce03e2098c7fb026203dc77d4dab8ce213bc6d5892a9dd335dc2a24e8f8a5615147d786a3089524ae78b8e4f1f9e24ac7c044a98d42152a1edc5450119046684d8705011a14ac2a1909b2aa204642838fd90a0a023484d9351328a106485c8f691d1e0f6c28384a903060b8a1edcee92a5205d40c190028233426c7ec81192aa23a3a08ccfd921363bcc1ed8fbd011a4d4485c8f6909de53a408c91130db6443476486e98ff602dc38641199fb253a484d8ef307b6023485c8f691f7a05040219351083200cc2778ee9023246dc8d5845502da1b8413c86e9302904667ec94e9011a42e47b48141006613bc315820b2342046438687fa9de73f642818fb29dd33bcc774509b9fb2426c2829098a13702347ec90b90a5a13bc7c88f812c662aec21988a70086393c78b909b207241cc0a087fb04160354ca650b9a2ae586a495c7fb12565b72857d32f08f93f660468fd78d424bda236c46d08d13c969d68f250891000e06b80029d0306447404f9b82de5192269c4d3215d3d8e34397ce9e5f026c0b9441b8be6106a469c0fd11a53b862f898aa9db30cd4a624e95828255d2742cfd72a0d391e0a0949092cf086493a44138826259a703c0291c0d073e1fb81ce9c43153cb054d47806651220eac20503a9290e32e94c88ed71a3c3b5483198ce122c61b44858e0e1fea231c47d19ba12040278df2874715a41e541c985ce395a07cd6b30155023604680f90e0a19d433b90c681f3023433a9094811b03e4aa8808d2129071e02380411dc102360468a3c83471544365408d811a03e4aa88d46811b03e4aa880f9191a0fdcb18842b2ac2259c2a7869f0d160e8c418804b0a02141c09d81a311e20234381802f0392118a0d1c04b0346071c24285d90cad20c607c83f72ac2153c1d196a703590c560ac83ba81f314ac41880f91c2642e207cc8310ce20c5407c96651485135602384d4862b1a2c418831526ea33a26bbc68b19d10c5634580f9106219c472340f99062) (q (ReplayFast.packedGroup 6 0x37c5e9876d1921037e0e780f501be19c40468469076d073e07a80df0ce2023423489c681eb0a8c13a808d158a30140528ba881bf14ac04680df0ffa324206fc7fd01be0a8c0468c050a5a2594297886901d22b1411281cf182e0c7465e80f51d1623c4638816106020d545d440f5811a32f429689650a5e2b140e78c05182e1a2c295851904ba2ea49a28759250e4d84638854f2f76118c18a40df8d9614ac04680df1922323c5e98c7b063a21b206fc08d063a037c65e8cbb17d2196c9448b8c81bf14ac046831d01be153c18e808d0a56037c25782a30a3211cc701865b123a479407a91bf1c321994243854108a2348c4044e0399c2300c1ab919088e702341a98e0308e62472701c353095e33846018ab71459037e06f8ce1180631bcc88936094cf49f436a8a668d870d8436142a3afc20a8a6bbc5fd0912201a533c69914ce1a5a693c65d16193376334906e982306cc18481ac90db503c1ab92073222205c29b86d510d9303e1ac8b42929b0bcc03f4505a4fe4a0434b44cda3ae4812151c52b011a0c7428c82a30d9619d43508d770a0a0d1c2668909a9362ce45d482e71e6d1416295808d063a141450c8bf3190624246674505854614ac338808d0a3214146088c0f08d3023418e8519129a0d5c2348aa919ba527499d957e99bb316c8ff92b2929b14644a64c118a321db44e34c0f97a61db62ac83570ed91416295808d0a3232445178c05300632f2151c505054614ac046831d0a321ff41a384cd899a2c3c5bb873d85ce49c2266c73d143232b45938b97095e198c08884cc8e7b2d6c6078b21171a3b6417383590e79303e9aa85590f76475cc54925916d92d6e50789991667105c4d847fd8a56023428c8b3319062de43fe4b33811a0c7428c8b3314322fcc484ccad172e0d5c0b384af051a2422599c94d06ae2ccc23483b6966724cc5548b8d30b6184c30b957f115e316a4a6cbe916961564257866928421eea495ca9d06ae111a282c08d197a02342958c91145e0a8c28c84af0a0a0d1ca4d8b391752198c266c4cd1db11416295808d192212bc517831d180a059c5d4828d06aa2422151c31d011a14ac48e82a3191e31ec5bb84d78f5e62a2151c31d011a14ac48e82a30a8a141426b95b1237d0a8e2a282a301be153c8df491d8a56023428c8ccf19c2324451794393041204e1ab959f23da481a404c8af2afd0c566488c05197a30fc59c8ac5095e198c40988090d120c543aa4813999e5f7c6384809a68a2ea23fec5590edb1b5c9054505a926201495d91d724b21414320d8a91719141632d84af23ca4d843348b6c89af33846478cbb166e2e9c20bc35924450c564b288af2afe591c5d440df81be32446248bd318f61014a0799110a6d037e20b84d701be0d5c25783151789135e20b865b08e62fa462d94930c2e349c4094417882e32f2239c809088f205c9034417895e31c418ad5d729250a8e6708c8f180632ec25799110a6e172c2e096c9174d03d69d5949281db203407a951081bf2fa41ad8b8c811b03b406f85d1011a14b4295852f062a105c15186c927750a8e04680df01da14b42978315082e5d4c2b38569262a57ac02c838b32d608dc15186a1088e3a1412d965b123a357c1ac8b5a888f01641c585671bfa596c607441780b20e2c2f085d1088e57c4ca486a123810c5606f808d0a5657ac07694c300b20e2c2f085d131c10a8e70180590716159c2b4852d0a5e305c98a8e851b12303a076c08d07ee58440768bfd125503b604683f701be09340768059071665ac32985d105461f7433d86a10a56236c18a82c912aa0d22151c24d00b20e2c3658d89049a159c2b482a3039e013c61c894c81bf105c2a780df082e1a2c599808d0196188c66e847d08c612041e395b906920c1c2394451881a094cbdd4417882e1544295845086ff3c9422684490ce20dfc1f9837a88a3037c345841709ae2ccc046852d246a1ff434f86710a0a496c747975301be0234599841709ae1a2c674852d0ffa19c491a850524b61a7c74795eb09fa19043b68ba308a11db6af58ce912265702282c217056d135e295841701be1a2c91a86a1011a57ac28284fd238a14b460b8c1106920ac433d80df0d16105c91a84fd0a0a0234af591c50a5a1a8460b8c1106920a5c14f8e390a864ee4351821f0cee0a1415b80631aa257c4128876d242e4a2c78b904b1f02509426b4c1197460c1c0d5476d87e610b41d38253005623c220bc52b01be635c20b4451a0c6420c2bc835710fd105e06f808d2bd61144345876d212a19c434f852d082e0d1c60882173066140425e94272a8600940b9920c9823037c20b8347011a2cccaf584510d1614bc872876d2ea6425433a86710d3e14b492d82c90c823a8c4898c111dff1874bfc4ea39a7e55948c046418caa5d4c345825104aa09747c1986d12264e2cab28640882f037c599808d2bd61144345852f21ca1db4ba9909506921a7c1ae8ef904a6031c20b84bb1746244cab291b08edb037c9df86710c0e14b43458b33011a3a3c92d82172e0a5a3415b876d00c63a8c0ec8da924653a8e599808d01be4efc338868b0a5a181c747925b2e0a556c1a4822b2d5a0d74b9d4e8f9d464e7cc8480272e9e5d42228c543011a57ac297852d01be1a8460b8b3308a219ecb7e821d0d4219ec351868b1d1e0d1c158907d29c2) (ReplayFast.packedGroup 6 0x2ac22beccaf193a2fd45cc81670af930c650d8a01138226ac50c8a0b142a12c4333828d30a6158432c93e898570abcbe6869498430514610443d81ce10f4b0e4c2182963dc221ed42d08793076b5693d92de5306e4e38a2d065e25fa231d56508c53066c428a6b067e2b925edc5f10bea26025e5d1090941005e00b9580961315e41bf494d94d60d04572477783ea09ca322d3d904d917e6588851b16350c7e0a18f78847307d413641eb83d61744355964283d728f418f8645129a1aac30381eb0f2632c46678c87198a30dc55a827d071a2c243bb81612ece17e43d9878504721892584cab5198a2cac1998e1883d7191435586070bae1e4c5d8974d1612535c307827d03d6427c57a41eb82c25c840f54b5b8cce19a45be4b09995a30cc6608c83295a2ffa4a6ca3d063e57244a68ccf156a09f450e845106725e224a6ca3d063e1914ae4868b163e25343bb8de709ce4f3c57a80730162417a4a6c31f147a57243228793163e0584b90894d0c1e09f40f5835d0f0507ae5ad8b09140207ac94f4b5b99522c746148a0b03a64cc4819494dab925c8458f8c33143202844a68e92963f2ac45518a9b202e29e2584c4b130fe49b4397881724fa14f42e5840318622bcc19993868c8b2d6c355860716122fdc6588ccf190e30dc55a83210c8a2872584cbb1175e2c7c0b08b08975f2f945ec8bb517e62ebc5e74bb195622a8c54d8a9314f22ebe307866724f12d6eae48baf123a2c245fb8ccf156a1144c618bda961324745848b5b06722ec45e58bf317b709f4bc44bcb8672059c8fb8cac9763027c82f4baf82c22474b908b5b17ee1144c618e7496b724745848b1f17ca2f645da901717e52c7e1ab944325c6207cac08c9b310232b2584ca6515462a6c1ab97f30f692bd650c89932e2226aa547d85b172d247648e89c094732fcc5f78ae32e82299248eca1d1432274c20d8978863f28f418f8a3921221aac30385d70f0e535c845891d2b065c8484f491d923a1e6c4fe4a39a122253635585d72b921e4c2aa894d0eee48246f3831903521394273829b1106048494d8920929b05c40b786ab2b9215540d0819f0f0657e40178d4f25e2139c490929b2441247628d898f12ea0ccc82b479b92e626944c6971113f11e1e3bb81a10f050c7e51e87930f0e0c7c48e8bed17c62fec5ea851b27c61e6c5de491d863e1e4c48e86ab0c0e25345ed8bcb17be4ce45d8494d929a28d628d908a929b2f4c80b8bae923b1aac3038d3a863f1e4c18f891d0d56181c4a68c2b1541253651a851b129a0c842af93e3150128d66158a96923b31fc48e8321155924764a68c96863f0c7c3cdc6070d550c7e1ab8793063e247490592870f3628d49258a8f083631da51acc191842197cb6d8b548f370d5c90587a10f364a1c14f8667323a4e94359881723d628d41909345129a2d4a51ac6670abe501c53992cd0cbe5b6ca6794d2923b0d5c5ad8d7f0cce1acc40c8799123a4f1c548841b18f5247653b8c2d064261bc5ab431f86ae1e4c18f920b250e247451a924b240e2a3cc948b08946b0d5c6c9491d86ae482c943866709624e943598819102e47ac51c8af515da28d428d832122dd0c7e60d8d7f06ae199c359881723d62c7c18f8c1d123a106c5904c1d86ae0a2cacf866132422a4218fc31f0642247260dcc1b15e2307428d831f20a91e1e51e95c90f0e3a2c5f68be3177a29bc9b48c049d1734ec74784031d46183c9fb8a611d1626f2751ca6b1d16271a747ca5b136e3a2e19c90569c33074c87a9323216934ee5f48bd71766298c3079853092649a492f4787947a1aac2f695c90f0e630c82b4c2b8642415a3c3c357185635fc90592870f0e34ec53a8c230642380e112860f0c9309f43244d3b88064e8c69d84ab09ca0e2c20f84931409364e53a8c2318425c345774d7f992a307420d8a9898570d5c33386b3102e207c93e91eb0db230ac9d2991d12de4d144d04c2b86ae30ac69d8a0f083625da69dc32320ad30ae6168a7712c227425adccb31856106c2af4af58d1249ea51cca3915e92c7e58f8a39ab3e157a4a6c51b22dd24f63079856923b291451c8a3509264e22484d95f2acd23c62bc8cce8ea317fc3a8489b85ea2532434c89b1e3120268bb9034894701ec25147fd8ffa0d9c1b2902a8ffb40f41b5902e8edb002c5cd43e180b20f843768d7e8e2311b4ab997f8800f3b9c888913f21b6001c7d84473a01a3a640ba8f6688d33d3c7fb81751cfd118e99389d688a330dc0508ab4876f3c4c72581751f950dfe61f848918e10c567468f5b02ea4002180c2a5047a28d2151c93d2089073e302972481eb2fcc1ab8cce81bf0f5c1ee9192814f073c07a80df26ea19c402c85670ada14bc15195eb2aa206dc38280752ca6077c7078da719fa37f46c980a71b050a8e0e78d6901bd073e29780df0ba21784296852b0e2203d42a18d3b2c3103d606f852b0a8a5f84b2140df854603d40e797e101be02343fe8cce81bf0a8c06f80f5039f57ac1a3852b0d1e33a4297852d011a5f841ae93dd039e1a8434f8909062a0c0402493592e725a9c12989132b9a12ec065955306fe547a180c68f06023be218acb5b13f1073e347852f0a5a305c0e7830191e20c3491a40f5afc20a8c36580f4839f14bc2968efa8233059c18040dfafc2037a07ad5eb0231037e295808d0a32))) (q (ReplayFast.packedGroup 6 0xd6445d4db18c1e0584c2b925917c9345e333860f0d5e205c40f927d0db26474494c35712c22a8a3f6c1611252326c6678ccd195a1fb49438d17068a2ac268bc81d101e33346678c9b0cce1abc2db8698925305844948c9f19a232c42588539250e203c55a83451a5524a6c138161076e24a2618d36d19512fc6943880f1a5524a63078c93193a17c495e43b78cce183cc2b86af1eda32ba1c1d7d703920e0c1db8a01141624a428c8a1d0cce2864307926d10321e7c966812b241924a61db84768f6b474c3da43b7876e474c1c187b5954a0a122f3cc9b199e03d66568bf301ea1ed21dbc5e70706072449483b701ca424429f80b092533e8484896cb0f1a42621dbd09109be0eda3e9c7d303590e0e4948382976308dc5d880b1331124a633a81c921221b2c35088088f1b42443508301860241622f3c1c9125111de50e8a0102c22864307985714150e0e0e4909886033954725424189be45d20e4c1c90cea47440e486770cea57ac382824106a606541808fb31936333c6318cad0cce23aa180c24126e603740ca870523a6072433b867500ea2fc4a87805125421a9c352868b09a241f2120d37323a6037403180752aa257ac38281c90cee19d412081890aaa3a1418043278caa3c62180d39904d2188c442826f0bce08a46a7865726fa4b5c83e951505665712120c24102ba07249b9807723a601d4347832702c219dc33a95eb0e0a037492b805d1f6630ca120c1c90cee19d4af5870530963ecc50c8c9b199e03d45f98cad30c2199c93184a532390726180835d2bd60c041b19373019a55443828301031a061c0ca8191039219c413091b5201a3eec74c8ef122964474b1b81430062318410486f521c21b8491883d72351072633d8301032206540c387052aa24dcc8e98c3100c601d403b92e704822fc4b8d8051258a22141c1948708ee07d46a78d550cae48ec14b878d19c63d8450c89ab0392264a467c041119d1e363658eb71d15090638292e726e6474c03a80772aa20904671878d0ad250349dc947e8f1b554438285192aae1e3487b92292772466468b8db118191e365058a0113c64c643c68a1684831b2c711940d2da6501401693e51d6e46640ef824114f1388eaab8ed51c46286472bc32317e5388e72b836b1c4644447ed817926313b568b5900922ca3e0c76a4c31a6e6474c3828187032a06441a997bb1df24eb46184ef98e0a5544792937323a64edc03b92e70d96572429f93b921ee51fca0694f298634edc7d98c31199a2fcc5cb8cad051a517a180c705060131860688c60864f3be42f1868f1df2194c18d430186024dccc2483269df304149a04327a6e6474c180832700721b1c6868a191936318c666805d067a1ff446f8cac986728646568c33239a2ac2715d245017d0c9e19383012bd6561a193d37323a6018c03a95512bd60c040ae92e70d963cf471581711b4a0c9c1a3830d0d424ee4aa08a41233230dc6198b5914f25c4457943278ce25724afc8d4f23ea488475b87931df20c9a75bd5c90d3a3ada79ed3730d9657ac33880dd060238ac79e86a100565b4c7a780f51cae0da488c4f3daad23cf27a7d0971db6318a79ec6cb26e6474cae4867101ba01d4aa895eb2c1e3a2c75bc4dd2a860c9e12083269c574dcc180807502ba01dc9a092e726e6037403a95eb02ba09a4b29810497032fd45fb8b8117c930662ed85e509010c06382830094733f9c79e81751cdd0c06180867126e601d4af5819327e24dcc1808671019a57ac7a781890326063c2aa8a3922661a9a51cc453304e45648968ff11f464d4c76b4301a6e6474c18080390aa634346568a1919363334631833d11be1ff42fb93b71981247671591548603064c0c48f4f2bd6155433d94ef24b24dcc8e995eb00ea55441804327963e2ad2180d5c92c1e188c745826f09be137448e822320424f941668301064e53ac60c85610bde2c7458a8af323be2caa180c2cd1e3a0c04a568f991d6e28e431583571eba3f4a193c32717dd3e66895836921f13e0e22a8c629eeb39fc0bc8ff69ea3399479981751fbd3d3e3828f4e9233249c4a28919127e25243d798529e9f3d3c7a88ce32bd6064c1348f4f0aaa4e647b8d2310cf530c69c28c3114393db62f894da9ebb32c40b38bf697032e049644f5b888a03e27a8cf4f2bd655447ad8f5d26e6474c9738555032609a4026818924b2188c9cc888504de3d441a481c50786353c6f696ee9ebb1554af581932c1e4964352834c9eb7064c7a795eb1eaa1554311826f0bce4ee27aace850aa93d465f3926728f93d3e2a98039032614647a795eb0d72495c686834c9e9f4ba464d8cad18c6331c33583b527a93d2e06782709e6f51b47874db78ca236dc02c4f2580b20e2c8a44f1f9a9e139a78ccdeb06353bee8228f11054a406a77cce9f2d82079275bd0f122a20da48924301860243aa714c033006238a2751c6530ca221da180ce6f22421cdc79e830121613a4e03d8f989ca30b9c86740719c5201c472847ddae5e1f74735c21f0cfd398682a906106ca410a711ce6b1cee0dac7304085810a021c71148ef845a23ba322d6ad0c893a3eab7831704622162745c6ab0d951ff62f8947a89d7011c0208eb6825f1ff482684eb2075028e169812e8107020c0514e198b5a37da6c9cab514a20d6c5324d7f91da30d269dca79261e) (q (ReplayFast.packedGroup 6 0xa3433783550ffa3d74658979d09621d5c3aa875910be1ee49438c372b9214fcacc8cc5156a158416f87f72bd215c42e092768ffb12945cd835516560b9c7ae9554894b58a42528b5b19362df4649926523da002a252c4a516b6499440b881f24fa1b64618478783ce494a319d36d0d2a17fc2af457d890e18ca121c24317ee33441988b9b1eba32c48fd800a84871e1c1218bf30c1e60ac5c042438f0e090c2be8ccd2afe0cc430992c9195915f63c3857d0486183c35788170daa0cc4695478781ea1e1c5f98bd917ea614c40b86d50ffa50cc5f7478781ea1e1c6668b9706624a2432c87fd19811e1e07a87fd0afa2d6c30787870d5d1ff62d6950a8f0f0cc43fe457d97320d6c2be46c58cb6349a23bc55329de1b121c1c555060103d607a8d0d07051096a31800a87070e0c07a8553007208de50c8c9b18c632b466698c9250e203c11b8c8329722ac211bc33d31924a1c407936d19821ecc3ec8477276e50a42d08803198d03d607a8a01046e2a948e98a1d070628644bc8285056e270492c8554856f09f4333860f0d5e207c36c8424846f03d411b8a01143a0e0c50c860f056e25e4450878715e9228650c8a1d0c1e199c357897904fa207c36c89c1084b0d5cbf98370856f14fc50588ed13a508de07a81c9940228644bc8a1b143a2284c2940f5839203d411b91d3154a2ad415b8ccf050a653a15bc425056e08dc5d88c3301ea2ad419c8aa523a61a2c1c181c9199e0a1413e935b016202aca168441087615543038e55004a48947c894c7039e65825d8c0f5046e109455a8aa523a60724667828504fa3d747e0423781ea0adc2128383039214cc55a8bb10aaa08dc3c3891919313646206941899332ad4667827d0e86244c39ac87d024108de64f8cb109622ad4667827d06721a2c11b8bf7044a3d7439a95c90c0e4ee448990330c4664225d8c68b193e14fc6588c3709624e8c3db871b17620d7427c4bb197ee3d748e542b783920adc6c84a3d8cde0a343fb42b7856e072451e42b7884a137c0e48c99120203d455a84dd09a2334411b8c9f0a8e32c42588bb10d1e36c420086051fa20adc32b4db1993e08dc5cd866f09622ad42ff8cc50ac225648fa8b2a993303d46688ab5193e0e0c2a384450862155465884b128322ec66588bf71eba5044c8948818d1e3a9a121c6670cca326207ac0f504860e0c55291d311021552121cdb10d160e0c2aa80f5154a474c21281c91762181c1218e57277e1aac48986750ce20d24a16862301f249bca334243954a474c914815904860eecc024e579b62072421280f507062ec430391d30d16155431180cb1cae3ade45d93569caf10ec0558e852d652ec655291d3050a1a2c2a180b1122648a40ac812319d2244401481df1761395633886a1117610ec02d4db181ea07246c84a8f97e62a3c5584d17804a49141374c3382b25374091834701fe538a45dc9130d42240207ac425117603d418e95c92dca395c307832317b2615449f4919881a181ca0c40f581ea22ec299842506ba1a2c0e484f992aa04149b240f591760e0c2aa84250a3203d49d68671276e13e41a986231232560440d8819102e207c3dc879f24fa1b646188bd917ca2fbc53286670962571c27b9415138930c64b08a9b323a2a8a27cc1c90a324d9409584f91233326c2528bf289f3183c48c8bd909f2299248cc3572b02206440f879f0db2258454d8aa30cce4b3207ac0f5163e24641a99581102e207c93e86d912c224fa48cc51901ea2c7c48c812b084a07249b2493f97b22ed49d28be481eb03d464d49198c1e13e460f841b17b113e633386af1032205c3cf91eb259a13e45f286472b4122eec1386cb084a072448c905d11760d747ff83510bc637ac8fa48bb83921b2c1a6905c8ffb205c3d786d518611db685692c9163911de3fe8698884b109423b45e78c1e15ce0b09856884b10948738aa523a605840e485190ae6327c6678c87196253dca4687b10f6e4a1c3cc92e3101e1db45fb85e719a22ad49cd828504fa38fc1a391ef165518be76c8b9a8bcf52e455a4573870615542128aa523a622042b9838303420724b1490628ae70e0c2aa84250a8a150c303840d283205842b983230b0f0ce453245738bce183c2b98be530ae2f622b9c2ff3222191c146853917110bfe1ab82ff256d11ae92487e2884b0e0c2aa87ed084a326c667846b06722ac2235c93f02c212945f98da518661a2cae4853f08d512969c88cac884b1fb41c18555094a327c65884b1084a0ce455a4425996205846d88bf7156a17d413e8d170b86172c29e87b324b222c43c287310f723e84108972f117618bc122c5a1156a30dc2288245084a07342b9838b0b0e331268bccb1046e1a2c0b087351a2e5724235c607081a0c3418785eb2a8211acba84db185f208dc3458161156a089413e86230e6a181cbfc47358e6a32c268bc53f0e6b14e439a8c36917714fc67b44a58fda129418e95c906722c7a3c1d857163912963f683830aaa066c0cf81a1039222ec6498d1717b249647d0845302c212943c195f30f4d129629f8c1f08062df429d84a52551345e3078357256e207c36c8961153522ee1c185550fda345c333860f02c21abc40d87310f7236c4c2b8fa104ea06845f28aa3106a168445d8783163a388eb888b88917714fc26e8c2927ca02845c48ca9048a) (ReplayFast.packedGroup 6 0x32bc6428c650c224d843d987b10f720aac39f8c350b0e0a4c8fa8ab30bea09f493b86310b42121cbf69405070a4d2425f816f063508de05283610ad21514aea85f1046e0a4c8fa98271a561d0c40688050cb61cc495d82b7291a492c9b091db02c2303454385cb07fa170418d827d21de09242eb8487013e113215bc0a506c21864c138d2b101a1ee432d85690a8a575434680f518b22a8c30882ab24ee43bc61485a1090e19fcbf6966f280a0e148af9349097e05bc7ff42378d8a603434982b70e86202c402873f25763b645c4936116d107260e780a52baa072411b4247a50e203c3f18ab08393073c05295d506c2072464e8b9918ca13e4664824716520a4c310822b257e52cc0b0819f0eda09ccc9287b2848f0294aea8c65193a0ed43378caf0d0e12c414492ef0f6615c43c78247186913e605295d518ca18444a283610ad213e414991f5156612e478c84b70bea05840b8802f0eda1ecc3dc959c89f3029430c8c9d173219bc6578687096257546328b2905124bbc3d98571055630d20e4d827039e0294aea836103920a4c27c862112aa08ac95f94b323ea05840cf84ab04e6079c695880d100a1f6495d8539192631649298caa89f302941b081c905261864c9b873924223c646f58171033e1ddc6a741c9814a57541b085c5045617c4695880d100a1e3c95d84f90be2324c62c8cab0f9a0ed42d181c88b8b0294aea83610c3208ac2f88d2b100a4aec2e284f989f23134202888d0a751716405873f101a2c7462c8b8905ce0aac1448c2928522a8c4118ca889f312c429b98c90b8a2c0427c8b688f9b324c58e8c591956662c9fa41cf839e2fd46578167014a2e640058759250e1f3234dc695100a4aec0b3853b0a72172c323869a839f0294c1581cf17b22fcc5f285f111be5ff45e041cfb056073c5cb8cad051a0d54a2f41cf814a5ff42f887ed06aa073a3f6c5f10d32201440892bb0db22584551816731ee517a3e6d7fd0ed91d0e63a8c7911be311a317d80b161911461738a42856f2c5458e95dd1601073e5c48b7d11be2da20e4c2470b4232a49db8c28814b073c0e484d7014a2874122caf512f1073e05289c11402287450c82b712f107260e480a5814a114426b81cf014a0914228874316560cd430380f50f9a36445958c871962327c63398c90f621cfc31747cd9656181c29f8b9b05120b9c55a8b2b06ba5c8cc8593cb094a0e2c3e68cc48e87073c052824508a22cac3038743190e597c6c88111066a1554c328f450d423d9a3a1c1cf014a09142288ab5199e09f430393ad0a7e36442e3c555223247147d09221247a1e32228c0a508a21fb4bdc4451839e334455a85ff048a327c0528b2b196212c49fa88052576632463385c708a2333a2e3c5c7173613e6337895888a310346688ab50bfe4fd44068731068a2294b96938728ee027c66281cd0c0a10042a28c87089e0e2ca044245839e327c05280f5196212c443c84d708a20914b72835d0485091666781610489114643c80a5039e333c64f8ab504fa114465884b10d1e09140b096e50d421d0c72f835d238a48f427c4245956a09f419c8c371962100c2f997650f661e1439887b91e52170c122927690f3073c6678547156a1144365827d10f12286202925131911db664e8caf324631922c3cb2917323b6464244a587425c920e7c0a5039e129426bc3472e99129625284d7164e2ac419f873d172d135e33381cf014a183c26b8587161a2c7493c93f715e60ff4202860728322c022c3c60f0eda161c258926d1036206439887b90f321cfc450833f2e2209f493b8b750b424fb49fb838b0b965ebc9c38b9291432a4c76c8a5089af183c33380f509ae28fc357833910361ee441a85a111422b4226bc4d7014a073c34780f50eda230629f878392aa0d74b9192c12c124f3c0aa93648edb183c58f971116b223b42c344d78c1e05843c18161014a073c307866709ae181c357881724fa161c258853d07fa1014a0c8a872e222da22c3ce231545135e0b0860f163e5c44c2b8b88876f0584b7241cf839e0edc64d8c9d18ea196c26b9866876f073c3b680a5076e161a3fac1612e451db66668c832d3a32b22c3d80d039e1514365835122e9073e0e78c9b193a2a6c1a28d2b09af20148eb92a916f9073e33381cf199a2ac42ff8345195a12c4a10991a839f02940e783b78526609cb918161076d073e0e784a599362c5454d971116f9073e365980d014a199c26b835d039e183c25245718f661ec43ec88c119864edca1485a13085073e307835d16b61a142b88b99165232bc35784b1102e1fd493e8cc3074210049db857f039e3f44c858c1d02c25dbc63245718c1e1abc92a876c89af333465684d7172d12962a384a5231a0d645c444a5a59235fa121c67d0cf20884696962726e2056c0d596cf26ad0296052824317ee15c45f98baf0b0e2f945fb8bd90c1e4fdc2028bc107fa16ec2e586670d5e206c3dc87310c0e299413e883512865cb431885a1039a027c243925b0896581c39440a5894a333c55a827d014a2e6a252c3230949015e32f8056927f1874155c5f3055515c62b880f504862fdc5ec866717e6183c357881b102e1ee493e893f2b920c7453288350b422d14450d7551059217e0b399228ffb12c4c3b4571864615c23aac3490d5115c6121868901ea129464f8ccf1736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee4307824b03e21a2c4aa835d065220e449e93f711da15640b083fd0a32146cb7285bf15d62bb41218c690d3a1e0a2dfc68b0c0e36444608afa86530d743078acf06b20ca492c8275312e246457843298aaa2bfc832848d2ab2460a125c33504960ca40f8824b066a1cf42df860f16f62d5426685f309262d9492c82750bf11c5e13e85f50bf1189e24985f88b7f181c125833503e21cf45bd84cd1b222d92125c33503e212b439e86270d6a092c0b08b8d16ba473452a42a9a5a605f2125c3350e7a199c342972316ba2e3452a828711da12c4a108601014216fc2e187170e5e0604154824a8d6b07c435a81610c0e36445b68b8d0c2e615a35ac66703e21a2c5c684b128421eec2ac851911822dda313c3350e7a12b435a87cd02c224f431347cdb0a6207436b81f10b3e156428c868b06ba5b945a987830d42090a35ad85310361ee430783350e7a07c435a8161127a181c527827d0bea3644318848d16cd1ad63039853103a1b5c19a873d095a07c434585590ab6146424688c10c1e2dcc9fb83fd12aa31a45b143298e7a2e0a0f8c1f10d6a2c6c5f18c97066a059c19446b583e21ad458b8bdf192a0cd449546b583e2183c3e68adf16260c8c54e88170d691f360f883350f9a2582266c48d0ab61ef43dd927d09991f3619a860f03e20a2c3e6816705fd29a694d930886530ca45c349618e7a2d02497ca9d25691efe25085550af246d23cbc49325451db6250855512c1189e2cf8b568bf33cd42ad433f895a31fc648883918950ca61aa82e72aa907c61a481f10652572419f8ae9164a2c442fc9802867f199c19f8ae115ba12c428d8343a8424cca19fc6e506ae50fc5854329867e2ce45748b2514922be41948626867f0cfc3728ae50b3e2b6219fcb210b3e2bc20f8c349067e57241a181f1095a2f520f8c335051612b463f81f1152d12b6497851b0f7d0d0e33383430eda2f4c5f4892f095a1e5a3b6c3350e7a614c40c8799125e2cfa1a1c3350dca0d5c5439581254a205cc938a90867f0cd419f83430eda30145378a6917d91db619a828b0eda2b14112917c8edb0cd424985f30ab61f043de87850f722a743b68aad0846170492f4343977a2a041a18c2e867f0cd439e833f0b3e2d2c543c6670dca0d5c55499290d65167e4bd9852867f0cd439e86670b3e29f45dc833f1859167ec29881f0db22cf437283570b3d07be0f787a293ef27dc604849318a527de24694be92c346c4350916a928b304c94a8c5a928316847704937926e24e62448c3c926f12842a391b0914315ec33f46d18962254219fc33f044a0a2c0b386d106052236365835121f521e634785690c365ed443c4743ae4253443a147eda52a2bda1a1c28b03e308940b3830325d6592a076c34317da32fc5568b25127232f414582250cba17c48f9958f10160d4c3cc892f18fe032c31180ed196a073c20081f118391db63f68aac86871db449b8343149121e6912830b1bd6195a42fc3510d9645e23fec5b1073d1f363e68c948dcf02bc37380b08fef009401181cf024d1cd68e287348feb244c18490628fdb028461747cd95322c4cb888b7a807b19bc01e45c58cc60cfc2e2445d8c2a0ed43c787d908ba6114929451d8d0e185428e47878bfe237a3bbc5a128191db659d833f158d1d0e05780b12d4e008c039942a8e73187413746278bea08940b387fd0806028431346e586464e42362c02b2b7d18be1738b908c53185c27c45c58ac2074c99b45af8b5a617227cc167080a13e22cfc96114ed08e611482388b373a5c8ba817b1ec907ce0f985af0b35161e44d867c82a30544082400d8cce12c40064571a52e658228ec3b50ac612c497793b111421ecc05982230fb21e1c13944f986466444c7a82fe894b0cf428240f581ea002a247c5a10b050b6e8f5800a85b318740fa859e81eb4bac42f40a5814a5ff40e48a01014a03d424789e305b60b6427c8a1685b30d8416c42db9432278c2528a17143617c4505840509621a1c1b08843304e33944f989ab05b6197432c8993142a0a4cc5d8f191bd605840b8853d1a9e1ecc0ec87d90f0e072a16dc3b50cd61a54406880b0fb21e7cbc282db24a512964f18a0b143628642f88ce513e618444d59827094a196450a942912f24c6413e8e86894b19bc2f88ce513e610142588687276a274ca148a150ac21a5440588050fee4aec143853d02c252ca247c1c913c6280405280f5094a285c24784f98d9219e450585a1048f091c40144a5814a0d8c05292e90d92123e0e48a0b143227044f18a0113ee286a1c2d10709d907260528d0d03910b6636492e8856f0aac3d94237a4c208da123d329319108de0b3869b0b7614ea0e7c6050949072605281cf2baa072411b8ccd195a320c631824726c108de05281cf0392575411b82b7193a25046578c852a063194664861126c2101433583b50f661ec49ea93b10f1e1f643cf851d08ae123c929880309f618a4100954b1ec61bd404480b4856f073c0e48237014a575407a85f1056e0a4cc1382d90e86339454387f527cd0b663418c9318f231646558b89154612b432d98210c22158c33595d3101a201437285a10fb219fc92982e505b24aba15bc5f1014a5754362980d0d2a202c402873f257618bc15b85f10e863b645be95dd16d10ade63c8ed9171108de05285452baa0d842b48619046e) (q (ReplayFast.packedGroup 6 0x1b2435c86bd03920d440c785bf0032110c2a2912922aa3e7c1698acd15aa50ec565444381421a340c4835103262b5c1a583bd17a201c4aa88317088a110c27640719ea201c41b48a388b7f15ec66a867501421b242df921f06a2066c05080190aa6189c3a1c339067a291a313d05520ae3dcc784854509823a5437d870711ca4e5c82845bf99aa028436486bd0032617c1a886270ad6356c43385be8c4f02843648cd506a21a340a886268e6b05d47a1471b9c823acc77498148d6b3cec7f281751cd9171e2e38ff089bb0da42344317ad665bb2150d7d70141085e03a92fc8033028400c97d6839f657cb0f81b680e33c9c72c81751fa5006605084f50d921af410b818906a2064c19a868d19aa2b5c1a580190a8a45548948f431fda0da4cae922d2e0a43d200cc0a109ea1af410b819300321b2435c818906fe0d4456b80a5062e33541a8868d06965fec19a826f04d208b411496ad2dda073c0388f1d054208f42af86b531de121c51b956b07161374bd485748d6b295cb878a6c869705549e7431783124be4afc831710ce3a3c6a885d704620e5cb76844b28ba486210bc0a109ea1b2419a82170a8a0d4482b4217842e028427a86bd0d721b2400c834b06a257e4bb697ef025e067c4189429247e1cd468c434b842e08ac43e80a109ea1af435c8553003219d49e8834b2eda5fbc0b8819f0caa09cc27494052a9d0d2e05084f50d920d4210bc0a109ea1b2419a834b1ab61af434686b5025e085c377d1c5279d085e68c9705042e2404ab481dc8d6b0284364834b0d7a1ae434681510d6a189e3138157279d1ad6bfc819f27be583a313c9012d4e60022e3cefd1e9113d68e880a089e330b42448c5a895b424435090588947420c3509052803302846868018876f1e4481d4019876e029425083350a8e128c00c834b22d227dc49c84ac803302941db84a309e2151c25080a106c200646128ca313ee31542f986112366420c2fc86b9032609d492b4019814a0edc25184f10a8e12842568939210606246fe80a10d1a0064173913d3052056c9e78faa89e3151c25084f113ee46c2278c937095b317463783291829128e052946b101e1b5c1db84a313ee156a251c0a528d6203c36b8805257619741db83350ab6128c246849318162d4425882890cde2542251c9451aee6324616447789464c2200ccb5f171e00645b743b7814203b61b18476814303b41db84ad01420d2c59d833d0d962ce482e8a4904fa5fec44644ad81420edc0768b1b16760cf45928b391a56201495d964b02c20d7411597c481db0edc050833501da325c653865d046e2f8c365835110be13c482e40ed81da028425683350d9641748bc84f1832a0624bb544ad81420d42076c0a1069602941db9385066a171ca35865d1016203c36b85590ab61484256845301da151c8b98dcf20ae064c0c4818f1da63fb47cf80d304e213d4278949681db028405283b706960cd42e3946b101e1b5c256855b0ab2103424392c50196114c290946b100a4aec1a586cb20ba376476b8189031e034c0768ff11f4612c43f5827109ea16ec4ac44ad866a1b2c25645c7997e301c0b386cb20ba45e40c48ff0876f189c1db80a116322c4c19e87af0b8d189e1db8627067a00348558b208c4f02841db862726362c8c5a48667096250843af8ad5160a0d6445283708c4f16fc3138b1312562b7a313c6b5001a189c57046b595ce1b9459146278cce0d5c40a924f0b6e205c36a958a8b8f62a456645bf86460cf457343b781420cd41a883b70a8e16fc82b845329a20cd473a90571ba2374c39e9173032606240c78ed31fda3e7c9168f4b1e8604fc9e743b781420d4419a873d0d6a189ca35865d100a4aec2e38b7b076e1f0a2e3d5df0b8d189e05083350e7a2e1405080a50d6a0cd439e8667171e12c43139421081a1eec2ac855b0a32121c92c88b10e5247149ee92310cfd1ad619a873d0d6a51ac40291d7144e643c5a1800d16811ad65c78b850dca2d32317c5210ab1189e5b78b49171d171e8558b8c8b7f15548b944ad8aaa45e2050c0a103910dfe0318d30867f05d47af401989120062121d8a906b21d920f8c323125502860f8824301422c6c59c8b2510720ca4583891915f1092e2e587ea8143090c0f8824b194a32f419f8c3f274a1edc95d871b0db21eec2ad837f187e0cd492c88b104ea5d4c10896ad158a0dd45e880a129b20b9471d433f8486092c65284ad192207c49d6853f048632f4652868b06ba24642aa8c712122632400c92bb090e1eec2ac85190f06171c377818504ea556c92b424b848607c4125835d067e496445889190422309c550874325ba2f44249891a867f0d7443e8c970aaa315c2468611080a156c3e087bd0f1e49f422c9615016605840d881b5029e04f2194c4931111092e19a824303e2092c19492591162084496e91c50e6a5ab45e893dd1a32406477d8b610d42576a194c5790eda1efa125c335048607c434589190aaa0cfc9d6853f049620e48488a8d04fa44642e395eb0f05092e48c8c5f155a1234308827d0bea18c43f886d90c5e0dd2121c1f10496090c58b8b130c1e133457e925904ea246457785f30c4d090e125824316420ca457b93a5250e2074c548ad28653090c1258b210cce12c4a1087bb0ab2146c0f886071b222c0c66e86b48487614c40e86d71036) (ReplayFast.packedGroup 6 0x4b144fa8e7b1bea381208dc335054101c63138ce300e104461ac8669263e4a9a038c7ed00e2016c31384ad2dca0cd4088407180b61fb403895510032572409b96e50eda0a82038c7ed2b921a74345801900b60c5cb72967f1eb2110c3138071066a046a038c3bd003204dc5e8967f06fe006466a867f00e206440c688ef0a2a4dec6e1859504710c5eb3f83bd06fe038c2379305027219fc28a937b0466165418b4443adca006409b8315003204dc1508627066a110c1918ada90bf3fac73981751e811fb631386ca8f5f239c98e47919e12052482a476b87c60f748ae471b82de1eba27cc4f9021d110e218848d088513e6795945902ee49321d1cab909450e4e9768f0685df059cc3c848d1509043e7f48f3f02ea39c202dc0190a9e189c36586a1021e016c0d0818905de597c90f92212b924a6c3f642ef80b600640c481a1021e189c36586a10a9e0bbc2a180a109421e4408884a285df016c0cf80190312068431386cb0d42153c20c839305de3a4caa98d391c8a0bdc19c83650e350bbe1c9862700321b2c35095c900b6066c0c481a102c2043c34e854f09de13e422083a3208219d47868f7720d61fec84082ef0e110e8e21883a3088612345838aff15f60d6471244f98c4e006436584190336067c0c481a10d16153c7228f252a7a0444afc817106720d9438d876b23c10e4e31380190d961a8402d81890342043c34e854f072610a474995531a7210cc72282f720760da471f95f12c26656c33f43938c4e006436595c9031206842a7904d20a610c41ac83a308861234583405b821e006431386cb0a9e016c0ca83930142128405686e7053a128a1c9c05b032a043c00c86270d961a84345854f2b921f0c45d844108760e4c1ae811087470e8c59544c982ee3c12221cb3916062c841298b0e88632b245e38ad28727189c00c86cb0d161f0c0ca81a703520e4a1d1cb01161a094c58e439389de3c247b99053209e0e4c0a081310a061c2482a82ef8dfa55da08dcb2b16022c74571986109f1016e08780190c4e1b2c350868b0a9e016cb04961b0f8612d4ae48513014212841d181ab2d9e02b6ad184a280b7189c00c86cb0d42016c2a187910159016e087862700321b2c350854f00b65b94088405b8c4e1b2c350869d0236110421d843105de016a129c66931d1016e31386cb0d16094cb72805a84a7356c129801909de06ac09c850d27ba41041c9cfc51d6a413c869905080b7189c36595c9025e19d43398f09209e4154263805a85df0ef40c984428237189c36586a1072622ea088c323301e2ba456d8ae5099a2b82087c6270d961a2c08d87c309920d7419a811b0a86189c365868b0f8613240ca81a1117610c421d84410d3a1a840ca81a90c4e0064365868b0f86356c1289075034e13bc088903f207653fc173810e8223065431386cb0d161f0c0d08d5b04a219cc784811100b73f1402d9714821f0bbc7848f73209e00cc08788e28f8758fc09494dd2c765e9a264c3350c4e1b2c35084c90236150c34e868b10be06240cf819b02e21f0c4aa822b2ae2187446088e52e0a3462472d1e104d250c48ee48c1842e02aa452cb7506b2321a3e1d2f92bf200642a791e10ed61f0c446d6871a311dae32a86750af6144c027876b1aa2227422588892c2209a242fc6270d961a84b7244c98236189c36586a109920cd40cf86270d961a2c42f808f02e62b5ca9e485f83123914313885e9113084c922485faf962de2264c11b0c4e1b2c35084c9066a189c784811116f24132264c33503260ef431386cb0d420e4c221cbd104d2038cb76942d1a2d0e4e1de8bd1088504d601583cb07d6490438884c91e49046e31386cb0d3a1a8409a839306ba0064313852b096a069c28986cb2b921a2c2a78f7f023520c658488f08727189c09a86cb06ba02b214ecfc702ee3c3209ac0190a9e189c36586a12b92245c29584b5098213bc14e8db92bf24be43c8960909c657dc9e881210a2619fc09f97032dca05c47cd8dff06ee587c2b7833509423944730904107c6149c3d187a50e0e1da409a83931f2d1e4697c89170a56572425a96930fe2219c3c8837d1b411fc629584b51d9a1ebe0b8876a8f234fe445d429d8032189c29586cb0d42572425a869d0d16153c7bf80ad2c12144c08dc7910cfe4d3411986570f5e014c08d829d0b2a5e5c70d47918ce64f443c88569247502b600c84b50d163dfc29586a12b92153cb498db7248e4cb414e80ad0cfe0fd4289818f015e22ea056c69d19aa15ec45d93a1015a5a5497e43a3acfe0d2c2b583a28fdb028482047cdac12586c28847c39c8a40ec1b48e3e826f04a409394dd026d1efe1b490448f5f0fbca9a47919efe19fc2bd83ca8f0757e4ab440a1814260da3b6c32314651d0eb499241117d189ebf080188b7f11a4ba283692ed113d628a937b07de19fa00cc01909e9111674a94cd2d110a867f78f4502ea39da00cc0190541110e66a80708143404ca4440198142154c0e480190d92111419e84430b7e201c2fe85f115ed16fe80989f70fda2c82221c019039202842a986c9088a0cf41a88442888b2c645918b3710722c12221c5bf01421af422181c9025e006435c85530d1a413482b8d5b20761114313819b1ee60b4c5668acf159220e4569462781421a343778900888b03947ad444381421b2400c87430142))) (q (ReplayFast.packedGroup 6 0x3a2c34585d1069503f6029800102aa048407e80192cc212d402d872b0a5621da029c00100b6189c0298193032a0ef408d8e8b0b9e175c5e8826e823700040298189032606541a483bd17a25c8c11582690e724df2029c05b0002189c02986cb1d1617543038a6929a2052496296e50eda043c08d80a08293189c02d800100a63a2c1de8bd10bae173c3a540d78a2a013c6e140538002335400c80a70cfe014c06b81490692144432a97228293035c1de81870a2a0f1c5e8933c81af59fc1de837f0e5604e40c1818b1bea11bc729950701ae580a029c00119aa006405386270d9619fc34f83bd06fe1cac02d8149088614542888569078a2304ad980530caa0694b918348834b144425e86552a76613c6e1830f03ca072a0a4d67f077a0dfc09c8183031a06dc237974501d21374bb440f99cea1cd47f640d7869238e418593770ea5000602d80190002035c07c814920be565c0739609034a14543e781ac834b039cb04854f243206920a4c0a72c1216a40a480e10f9e1d9c0d2ce93024212f42894149ac1206b42a78e930e564f3a07cc0d700b6006484f80a70002016c06b891301ce427c313872b0d961a7c07c8623029217842159760829350641a440f981ce5584ac888a081af000402d86270d961a2c06b8e8b12a21744303958325364f3a06bc0190c4e1b2c3458001014e035cb04965f0b5212d45d1932c81af189c365869f0002016c1a480191246029c345830f2e7e1f743fa903301ae16a45d184bb0f7e15ec10b88db094e251c233876681af40cc92c80192aa610c43df400180b6189c00080d70292417a06bc00101f2016c31386cb1d16254434585d10dde560a000c0f900b6189c00c84ef0d961a2c05381a5038e22ecb0487c3098212d4c6c8ea309ca144c2a793cf248204fc0ab95b30cfe277c000825b01ae420a242c8450fc9035e8458ebb07c6392486185270e5a1ea2000c05b2106016c83180190c4e03e4365868b014e06940e388bb0f86245c02d8ea324761a7cb0484b50a264bc49e7815731b2153c27292412b660fa41d2972b037219fc4ef9045027e1304277908b1f0a0f8c7bd8e49204a430c00080d73171071e00c8627014e1b2c345805b038e1f0c25a89171d46121443b41c781f24f7c0e34529a01e0d5c418450dae4e06ca218c13905ed071e0e381ef86120d220e3c01901f2029c0d2805b2106418c0e3854f0336067c02d90450032248c0f7801909de3dec1698f110f4e10c424692f283df00642778893208a422c7bd852905a607ba0e3c05b21210696b7e8e6b0f9103e602d8627003203e40d295832c12417caf9921f2cbe488425a98d926de153c272867f07ea572436541a58032029c0d2805b0032071c25a84e50716016428693d10e5648ea286c1c700b6006425a84e5071601640d296090a2663642a7891701f2189c33f83f5296248ec32b86cb1c721a7cb954485ab9a46120e3c1a50e561f0a0d2c019014e03e402d80192066420c48984ef211606943399093041642440cf819b114e3c44752946d1ef61214b3341a5922642440d082a281f3189c02d80f9128a052684f86cb026304c4093c1270252008c03980aa8263572437340f98032029c02d862700321cac365869f026258243e184b531b23a8c27285130a9e4f3c920807302ae19fc2ca80f88263251402d885b0ce640cc841801909de42448498f112116082c0a48131034e06940e341318262010c7bd41c7a1163c440a49091035614340e3485b928a016c42d495586fa014a42dd033208a08244499083003213bc84882a30352069c75281319e22422c7bd80332cce1c1c09841c7a106071c75d90791e22422c42d80332eb9251602d8627128a25463658e8b0c0e5c824a2c05b06920c249cd8217054524f675d90251ef641146309032927305e472549379efa40d4823902718c23af2495d46d1e6e051477a44c989923f0248dc29d20a523c61f183dd20d9224e9e2889291cb3d340bb8ff480e33fcc0bc8e7c80b7006402d807111ca150c25a98d9117e1f3409d969307d258cc05780b10126085c96283f528a9239600c88e500e2016c31386cb0a861a2c25a98d90a561f3409d96931b6e22ec3f8932c91cb01c402d86270032150c25a86cb077a1a2cc6c852b117e1f340a7818d02765a4c6db81b705ee220c92380e928aa56cc9be982f07e9224e82181471e1d13d601980371ea512b6ab48dc3027605ca221d37b0af613d2038c07100b612b420684431a724b12221c4ad0c4e1b2c350869d0d1601c422189190c465fe43b68d5a888712b431386cb0d3a1a8434580710032016c1bf8187030a060c221862315ae5fe2221c40d02de05c4afc8db9088610cc44944ad8c4e1b2c34e868b00e212b447285690c3a1c6c115957091cb006402d86270d961a2c25680710d42023c9cd807700c623941ae8199005655a41e591c891cb5a9c047939f15ae2394bc548e38a5e14b403f48c18a2a165433f47ed8b5a160a38dc5691dfd12b6313807100b6006436586a10d161a74256801900b61a84ae48137060112b61bf83bd2cfe061c0c281831eb23c94a9e84432ad25fe4922861d04d257ac9bd444382e257e46d48d510a2e1c6c225431780860104754407180b60064038840d0fda1a8434e95c9026e0c5c21d92c4862f103400c890106fe0ef4b3f86230196) (q (ReplayFast.packedGroup 6 0x143e2e886b526fe651a226d61b1ad104c62b88018800300040988d13117204c400080590716178432885670ba215a42b5844d0cfe58d4982807701ba038ca2e950700320f2c15f850f2bfe07246a089f719f238046c093011b8d113645c80590716178432585d1118219f400c844d0896224c75188a09127151c32985670ada224a450c8a11c192306cca8130917304c40c9819515ad228632985670ada152c449c6a11511113609896750001068e6a98d5b19d64c046b841319ada000409881a30cfe113442dc6530ace15b4c869621058a4882226c1a30cfe000433e81311b1a01641c585670ba215a422683f932ee5884253890911b654cc29f81a129dd11360d1867f000219f40988d8d01f601641c585e10c9617442258db51d46588409141a3800204c467a85d90bc615a42b696011b5904c6226867d026235a43e686a10bc61b2c35e8ffe826335a4226867f0cfa000432985670ada068c350990d058a04c23e1c4f321a51c0e21d9916889b00046b98d69089a1f3415f86a106a111366b980010bb2178c2b4856d03461a84b53813105e658043e4826c834700046b9844d0a8a047438187c3034657fa3e1d8010d951db60ab8653057e56ac35e8ce2824f174409382bf0d4d00062ec85e310b600043b6867f030e06146df82728edb00043b6885b1b6e01641c585e10ca217442b4856b260a01dc06e80eb28ba541c1e5850f030607246a0854313ee37f2000c0011b6e01641c585e10ca61744449867f00324a5c5e1844b0a861f0a449c76d0002216c6db8059071617842e8930528ba21de2a18f608edb216c0c4885b00021944329864b031e1db2000c85b0ca6159c2b698290cfa19fc0008867a52e077c164485b9ad236dc2b3856910b634d426485450d4219e433e931327c1216e6db86530ace15b46b9885b0a8a150c3508f25273601d4039997703be480c33f485b9ae636dc6dd87ce8feb36dc2a247f1829635623e9d9851b2d1f3e6ad8d4302ee346a3e6cd5b19d605e46a147c39a9a33f40ba8d288f7f188c7c547a9803a019409147a79d3a05ec70e476d86fe064c6ce474b80b20e2c2f085d11ccd1cd66ac81431a651cb6134804d0e7207d41168da90a26195c14b8dfe8ddf3a0c85f823d22091b9e01481228af755a4b9545658e1a221a293d5932a990cfe748833f2009041e3278107309d1436ba5902c81fb03f481d44dd8286052c7bc44c999d6356c0bd8d1a887f195421f84e8895b03ac90c4479a7d61bba221d05d08863c5a18fc5f1100d0c6e264902c84d7308418f90428467023401c421d8a4e41720f7cd4f072507969ec925d03c9006626e8cd50031052628a804f1e8e22e206bcda30635016e79c886680330064000805b01ae04e6053852b216d035e000909500324bdc02dc2330032137402d821d086204e4906819d0a19016e00c800109ba08cc0f78137089a04e4024805b0cf2088421885150a22194425d8149033a025406b84ad045e425423c868b0a8648ac1354149846611340a4405b9a0a065c02d909483df63642bd994a827300641198137089a13740008565027219e4110843131b206cc0f786e68273000400c84dd0e5a04e4b13994b32b11cb62b28019046604dc226805b03663784ac145099e0605ec71e444d8a12113426e45098466137400096a70a1115ee09c96268acb137411980010a131f4c11086788467137400080190466487c0c48509042e1cac9cd85650dce029c26e8217000219e42bd8221050915ee00c84dd042e15ec2a784a70466006428484dd042e4e6c0cf81891d62159434780010cf2589c0328da5243e1cac373830d2436066c27786efa0ee3c5c75f8f8127fe1ba483f46e79e16560a2b2c23309ba085c9cd8189243e00041a8842a8a130d24119818909ba487c000842b089b085c9cd4307aad209a438d9600846708cc00c800109ba0c1c347844d19aa4d5a226d63f02ae4d34ca543078466000418383490ac90c1e00c84dd000258fc0ab994b269a1a2c1a78d111bb908ce26e98290e5a00640008233014e14ac85b844c846700642a786ef0d1e1b9c000867909ba589c1108431042e02c49d796a703560c1c1198509277e110469a84ef1ed108ce9b782330cad1b9e00c872d00021b9a377c0190e5a0004377868b069242dc9d7867923e212d49a584e88ddf1cb400c834f213e113437785468e5b006426e800127a258fc0ab812700465bb4ca5934d0d1e0d3c688905c8e5705bc3f896928ddf12d4af246e7b2b24d5c84a84b50a5657942a341498002006484a814926ad15963b685c689bb1374000856500311ad618786a68c4f1ad41b48ef28acb4dfc33e80a7216d149e2b28fce89bb149c00084dd2bd619f22d4d9990625149e0008019061e137400c8527026e00049bf85450cfa55442cd4527800200649bf854509ba0654aae44dd800200649bf995888cf34e421540158cd20052226c545213d110e0bb8fce88574174727817b1e2d0e4e1d084e88697220c274425b84b6444a187c0a70cf90c2e0ba8f2c84b74434764910b21a63f72093c6e7275a049a0a4c1490f99072e71b817702f238b209bd60931b204da0e3d1291fc205e473441a5aad611346c5831a829312d409b40fd81fa390208dc393207503f60bc8fc280b763642a24053896a144a000c62700b6000402980fd0d96) (ReplayFast.packedGroup 6 0xcaf580410002040400180550ce201641c585d10ada0ef4aa1812680ab010402a800302ba19eccbb81b680030404020800300aa000432985670ada55441de81df058a0eecb0d812880ab000c98386770cea314400180010ace15b41de81df0261010602a80410cfd015632581591d463224339800300aa59fc3f9405580b20e2c44a800100a9056664480030ce6040402c838b0bc2159c2e89305260e0374071945d087233bc26481290a86056470a8cff260236120acc003020200042f18653031216a46cc811d1c2d04a608080030002178c3298e8106260f72080c1290202000a094c003025203ac635800302520ef45e141298252056433f93070005056659a8129808219fc33c80030252000402c838b112a192c751805482531a84c14874a8083000c2b38569039d000e6b4800302be056409480410ca6586ccb582c482bf01641c5812902b265ac0208d1d0ca60b240018d730ce200042b3965b1329056600186751c22178c020865300060564b6583192c6a174433a86a70cee000402c838b0ace376c6c484ea82b304a42b3856d0082194c0ac970105950566094800302be4f72098c0590716159c6c48a20825301040018d730cea59c2093c0590716159c6e88da71c1e360c6f4823a808301046b44055acca01642b389f914420e344eb404180aa000c020867b014e1a8418e85190002159c093803914322884516943926d9049e020805519c619ea02ac1bb000501062b4856b0006029c5f386770cea086400080590716159c68f8c391b12287a001c1270082015433f885b1ad2176402a867f00060934020812719ea178c6278bc2824f0154094867f0ca60b1cb288001024d04a602a867d089a35a2020cd690346010402a9670808312a402a867f0cfa04c402c85670ad21a840018bc3049a1c0c03381f912120c1c20c83510a1e130408e86ed1b3216946b1400380aa19fc59a80550cfa1a84254867f19f604c40008059071617842e881590082112c2a584c119d6000c6b2404180aa19f425486a106a20a7c33f8cfb02b20f54094813100b200dcb538d6d1a160104371874d1ab2355c17883691abe36fc0d396408a1f01546dd867c895312a402a96710347015459a867e824f194c1648db7024e58f202ac0550a1e5ad4b1a8d8d1ae619cc02c85670345143e6b480552c6a000402c838b0bc6194c2b38d730ce6596c6b6850f0632356c4e183210abd143e350876c89d7288c19289c280ab01546b442198ca2192c2b38219057a429a02ac0550ce635c46b38d1b0002252a264c0590ace33cc6bd92ff1bad01562e887f500aa1a9a183cd5701aa33aa02acdb7060e34d4000856d0d42259c33c824d00a90c1e6b483071ae619cc6db8d731b76194c2a18f25273610e403a8073240512a66db8dbc889b36dc6dd443980b20e2c2e8856d08710c1e6b986731b6e000402c838b0bc6194c2e8856d1b760c6418383dd08730864aa143dd8ca60b2c70b43d59aca03646ab43bb80b20e2c2f085d10896159c7058d7b13aa26240e9896e860f372c6eb894b1a4905663e99985040635e2098c7f11acd04a602c83dd07be37e2093c0590716340202ac059071634bc6818972800301540008101abd617642f1937300ea0374b29826c80ab000402c838b0ca617442b6812707ee04a402a8101089a1f34b6581310cea19c4162944f2a8504c6000812900aa04043e696cb212904060938d351ad10156000812902b2049c1fb80a70a6a113408e813d00b215a42b58001014e2f9c0948159024e0fdc29a84df060e37c41ea844d05860afc1c585e10ba2113c260803700aa34f439a81310ce25a14707810107760f8636e876911b10eee02c838b1bd10c1e094800102b2049c1fb80a70a6a137c07384c10ad215ac5f380590716192c09886750ce25a9c058999108323dbc0fc82c31c1e57fc02a873509d60f82098c1290002056409383f7014e224a094cd691ada04a49af81a1033e2b5a094cd35024f35a40008439014e0c1c29590e70f9a0564094813100b20e2c32985d10ada049c33a82c5077601d4aa14127800210e405383070a56439c3e681310cf6049c6c34439860e000421c84a90f9a5b2c6b444a980020c1c21c8059071617842e8844b02621134254915688730c1c09880010872132433a8d6900b20e2c32985d10ada137cb0d8aa52a860b12264c4c900020c1c098867b024e361c848443989920004183850f02b201641c585710f9e2254b6784388f9f137c6dd45718992000418381310cf635f470644c9860e35cc26485710f9a33d40d08ad68ae301641c585e10ba2112c00084a9060d143e02c838b01f65b2c45c44c980020c1c6b984c90d92361c6b444c9ad4e3d52254cd6909be12a2183cd6d003200042f186530c96174428780a709921f3c2d482c70342067c7d083068a1f00042ec88a126be143c0d0819f0ae1228600c80010bb2194c2b3856d1142023c0cf81a11d0a15543608675231e0b2245cc8951a41228600096450032194c2b3856d0f9e228433a82c9231e5a9c0ef802300f22a9409e8d453002338a450c7cf026201641c585670ad215b433d89672dfa58047c88c392cb6334a287c059071617842e884c91ad2112c6da4131800219dc1fd86710262056428788938a6a137c70841318002194c2b38569026115c674286c10aa9)))) (q (q (ReplayFast.packedGroup 6 0x19a44d54407b0c2101c5808a3f080a0d5c19082250bea545a203c3572b02205c8f5959f12f10d9e2a8854f1736319c658840519620be450e8f5d08490d2e1929361007e1edc2de92e325c102263148a1a80fb172c201840505fa311c60698db18c901be044816104fa01bc540836304ea0d2c2a980cb30965f8ca0b81b100fa117a1a5c27d00de2a04044816106ce296cbf0816d14e20d2c53f90d7064a237c53b4367af7200644b7408984fa01bc54097e102da0d8c31082750112296c92b925914ee02cc53884b10c22101429e87b30f1e11642468a78811302241a5c27d00de3434540408984fa293413e835514fe435c192889480df09f44b7827d00de296c1ab8323149a1d1c0b38a7680df02240b6827d12de0d2c00c8a7f0d1e0a4c526835900de159c539434b84fa25bc00c834704fa25bc18fd74d00310226044831789de0292044c08904fa09d44b7925914b61b9453b4089b0a6207436b827d14e212342ae827d14e21234140827f0c1e217443098530a42147c40d86d30f1e1ee4378808908b2116c2dd83ad076a62543bb8a7a81131e3c3078685016a101c044938f08ae60fc53d83ad2826157a177c1611c4909e6190977a82db307c4e78279184e4744bfe86c902da309461189f7063d09e653a8279139e481c19c881f0db209e4bbd8c2284f30d645aa416d867229d2089c4b50a56248c1ee851305725822087c5f12bb902ee1ab8c2e80e313c4249848d181500061778019032a0624a378a69077a063c0c994d117a2043c1a58071000202ec76381130a52114c0b690e31b3e3b147e98f8902863d2a0b6c16d084e3e3c7b58ea9041205d44678ef71f3e137c45c416d82da0da47ef416d806205d41b48f33038e3b2c26f84e32daa449c3b591230dea1be420e954b0f2a54bc13c849c822744941b490f0800306540c9818f00320624a3782ef077a2f44087807104d20d2ca688a6910d21a2c46c81130a52155427c84df00024df42b34113832a064c0c78189003251bc43483bd17a25344534837f121101c61a5810f003206540c4946f077a2f44a688a6906fe59fc0c78193022621a4038890911d5044e26083171cde3e547f38ed1147243ac8a89155224200c476380f70286137c271820922a61dac39b914d2cce1b84376941b0e0e05b48a783770226221a1a5d4d1032a06241a583670a8645521b3c5431ee90d2e00c8195031251bc1de8bd103260d2c434854311b10d2e0878189077a2f44a68854321ea0da40e3410f803206540c4946f077a2f44a6882ef14d2063c0c9850f123a14a4b07834b06ce37240af810e86cf21a4345815f06ce3caa1a5c94510d21f4c33a8673069615524a2cdc9021e0ad42e39168923b51bc48e82b5128a252c2b385549297057c4a2c68b10d2370248eca3911d636aa1a5c68b096a159c2b58513056a496c1a5450f832a063c0c483bd17a253441778a6906fe064c28786cb12131a2c00c960f04d24e6499e81f5110a1aac1e1802f0a8637b425c844d021523e615a85c789b20f72287c01928de23e46ee85c705820ad49cc933d2ef222141e1850f005d23e6434960f0fa50bbe00c81950312064c2a8855303920bbc68685469183195426c82c685df0ef45e894d128de230417782c11a1a21a407c42ef877a2f44a688a6928de343417748eb8646403a177c86922d23fb487a8e75216a403c11e82ee918351bc46088d9ac1e1aaa460c869123911de15a83dc817753447378e2f1c3e38cc73280f706d2021c0518e590e1a48f437b81552c6e02ec069845308ee043a45cc14b02863e72451c66724da12c493940b781a6115405b48a193960d544da4895b2325182449cd5531ba00ba088c12b022122061ab8c0e90db62a45b9485b867600fa3fad2a916851fce8f882bd2fcd04661aa81188fe30ac48f847d3863a1a9a233c96f13125c444d0444388ce110a396c3ff0f0a56ba000c0010e59041e000810683cb00040f245278002149a0a8c00102a11f3e00088808f9b0004866443d800210f2388c0010e21094600082508f4f00049dc476d80022e8a3b4c0012f8d041600081048e9b0004bfc474b800254da39dc0012af51cd60009832812f000404b47278002613a381c0010e751a6e0008f868cd70004791442f800210ba32bc0011145194e00087268ca3000447c464b800233a2321c00131f517ae000978a8bc7000470345e1800254ea2ecc0013021099600082648ba30004ac945a9800247d22d2c0012d6515c600093ce8adb0004a9e456b80025b022b4c0012a99159e00095e08a1f0004ae24509800255b2275c0012995040e000810289930004aa044a98002491a226c0012475112e000921a887300042f543dd8002195a1eac1612f710eee458997324b10c4e2f89894860f0d6c4d9424d930647cc4ce40d78526035a11dc3310d3508e631b986684331424811405babf2016a0f9d253196d07a6321880c839f00040ab93fd0cad06ee000868f23ea4f3a0acc1e90b2101d6058975300ea05620d1c357133d057e000966e82b35b3c05780b104d2009471541318f4e3ad2094c60f0c2e27a2041c0cf0105049e192886c8203187411c40598c3a07ca02ac6872845010671a909e800719ac475400180020dfc001400180060104382800080830104000867f178601e498480028083000c98580018082) (q (ReplayFast.packedGroup 6 0x1a45579800842b1844c4c40618d9219f2009c61b2f6a52741fd9291042a0184c3a815300fe19c4261852b2e36127c00992012afa22a4209841502060f7427e802f05323882030d49d07f64a4410a861b2f6a191c03f8671098619dc0538501096a1954326845309de018424f801301ce5b5c35a922f0a820b1434d86088c8f14048bf406180c211f2309c69101d9143e192833d133d140e43892e105e113f66f683dc89e3168c02b44c3878e504a23ac33d25625652218c16b0acd0dce172837287ef03ec39343f387e634444e443f39a220cdc192898687db18441ff848b08b10fae24686110e2d0fa63d9881b10a214da1edc4b50a210f4e2d288848773515c35242458d16159a088c0a51a1a09141dc800b275a12d450e868b0a56159c9bf994b050e0b940e7969307a6153c4f183f50c2e144c08889aa87a74dfcca582210d16159c29593ad096a144445f84310fe2220a1dcca1d0982091450c90b7011a286426082450cfa42dc172831d135620b44bc42458d92287412283b9142e19941e989e307b65b940b08a0b242a205c93e961487b70f4c4f18a190d9228741dc8a170cca27041ab9265102e49f41ed800b26c2282a1edca190d9228741dc8a170cca27041ab926510361e3c052807d07a6278c30982452b9222fc4e9931914160eb4201845687a7286405286c9143a091442189ab07a22704af3881f0db209e44bc43d18196153c1ae887d2bf2016c1e094ba877328643648843014a22bc5058a1d13c6187412283790556274cae4800b095e33744d543798f66206c9024245848a1b2450e424586f20d1c1224379938225e4112831d1432343450e860f2d9226aa17bc52b00710b8e364803484f30d5c13c425b87c6052c36f41e1814e474a062c04527a5021e2ca84752abd00d601a903880bb13443624035a23a064c0ca826903c213bc3238f8d223a06247ee80f7032a44140c98ec900861b9402693f1018a00b40dc990b020207140df826f267a42a41e88035221a13cc88b815d2a32021c03f9113272a017429440c5809a078427786471f1a44740c48fdd01ee065488281931d921b946d780c504b6445c0ae9395238e4dcc2608e630e421bd437f870b014643a492282f7017e0a7c6a78e9507ba234c798425b83c2191c7c684f3221a13bc37280a50a3e146c0a2911d032a064c76481891fba010c0fb97030e72447c11684ad2dda444c73194f900621c8437a86ff25be552ca9890e9040e3cc40ad850f2db103160f086471f1a44740c48fdd03263b240ca80430dca0f4c062911709e644341f583ef07d2444c88f910b29f200dcb1b86f525be552c8748207111242a4810826e818b44740c986e503123f7476483f707e60fb4889910b221a0de4b7a83b8810f021c1fb83f32226442c06283790d9d078688e81891fba064c76486471f1a03dc0f09117110e1c3437b825b222653e4b1b425ba23a06247ee81e105c6445a0f0d11d031206540c986e502ba13c40f080eb0de1078688e8189032613c40ae8fdd032a191c7c686e52226096c02781e10a06471c8e98e6307b6442c20e816d107e4eb4be28fff10d243ea1edc50309fa48a437a83db1e61096e88e8193222653e43238f8d03123f7407b8195220a3b246d7910d04b61b6c1eb84c30dd21c3479880a3119643a2278c3f707e60fb412d44c38dee1de4b6a80c5041e13c473142e38c8e3e3407b88870e121bf407581610a3259fc68982e31e62130c88d98cd086650ba378d4f504d11b6e36d819322391b961de903889e3444c646910a85c713c417146d3853e0062323c18f2239154e15a85668a1f0b0485444fdad1e501476494f908a653ea27cc56d2f2513c6b19911a854b03ccaa282a5303113564878eaa897b07fca5544a582ce2adc905863f0c8e4a1cb4b85cb0b821d6a177ce091bbe0d4c177449d8cd2520222dc5ff10b5109e19c833311ce266a092c0a70cfd037e69b96010cfd018628084ff097612f427e864d0a5a14bc60b80a70a5613bc229847b0baa17a420686a7128e15048d9911b234e466c7dc84d501be036410780370efa109c0fc80610282050c7b2914705e60492213c04911c6037484a44259f6244fc16a90da880f0d04411436780964e0a006c5510149002e005801913e5002e0058bcf09ae27cc63c8367190e3214b73890b001a1294a288c75188e20148eb88af114a32021b3c00b179e321414996e72fde52cc4f981610eda12ac63c95a928a1002e17d8c8716ea320c954881723d627cc0058c7885f75f840524089979e12bc5f2407d8a9e0d9c203842700fa318c3148a1880fb0d5cc30845b142a61841ab845b2b02205c8f5927d01121a4417d86390c76197c03e853685f717bc2b09861093a278c1ab958110361a2420285cd06ae560440b927d13e612bc29e842505f51276348868b0ac20d5cac0881723d6206cc3084c10ace0a1c03e988d12f102261ab9581102e1b5424e8089064a6452044c08918c9127631c863b0cb26244a4a445f8cb26452213c42706cd101e2038427995a0d5cac0881f0db2282c4948cac880f61842038357084e116e95b881724fa47ac3d5442788b62864c3089e3080a0d5cac0881b102e49f4213936113e5109e34584b50a56159c21384e705721e4a22dd86114361d444bc44078032101c50c44278a7e274c98c93fa884b) (ReplayFast.packedGroup 6 0xbae00c8a0e856f0adc8e882eb0d92300a175c2eb056e34345f597e106522f82175d1d1056e1b245fa42b785d60adcbf08bd885d71064175900f056e1244bf08bde89235f8415b8bbf0c222f5cc9e87e725b22982175c2b705d615345ef8bd709260fce2ad993d0f790bae31086c706a60adc2fe850f07e652944038805101e204424a849109264aec36b86d911aa23442ac836f05da0baca55924b17d10fce15b868d067a271c19e833b0d22124c2ad87bd0daa4fcc1f98a5f086226f2287c5fd1696124c2878806856f17f415b851d067a4a54403849317d1147615b89c7065226fa15bcbf30bfa18841b197fd17ca2f0428e98c9056e2712244c4890ffe4ab42ab408997822fdc5f2808919ba2d1231fc63f0a6d1dae9b0875bad0608523a9c60f0926539a3a8c95f27011cde4b98279137516ce24686ce8a03183c280448f875a5b8c24787f88b0b100c24993fa83b716cc0ed85848c931d1c63f8c7b1522183c39b8bcd06ae0c8411286488e6f1cdc63f8747affa31145488c7b07d6002a39bc9f100325d341a38a9118fa1f8c92a886c80270f1c0094717839a250a386c28d05f913f620c8493083e151c5ee4015802a13f2177c01505dd0f4600a83d08e130054449405b802a016a06bc01501ad161e00a85868df3005447446f7802a54122bdc0150af507be00a81ee834b00540d246f1802a238a374c0151c310c9e00a83268db7005478f46d1802a226a0f5c01503d51a6e00a972a8cd7005481b4389802a0e222d5c01510b1160e00a94ba89ab00546f244c3802a19aa252c015113911be00a88ae884b005445a4391802a38221c3c0151bed0dfe00a8df286e700546f64367802a11ba16ec0152e250a7600a8dea84a700546f341d1802a378a091c0150ea501fe00a8dde80d300546d44067802a0e1a032c0151b29018e00a8d54809f00546a8404d802a353a017c015005d012e00a807e80930054271811d2869008634685670a89007eb25853b080605b200ec66f0b55006e191833914b9005603280150d92005403186be802b006c00a8049009e0744031847d11e60dfc486401b8096012402781d100c611f4010801f0036007447e8067009a0054129404d8092013c0e8806308fa0134338859d06fe64d447d406780ca012402781d100c611f400a812303921a6c8da95d9275a2382025c06303a2013c024994500ce012c4b24067a73a205c93e804b319224ca025c063002a0744091804f009a012c0e4848d00d2467c33a8671076a10942ce88b280cb019403380150072094e024804f03a2018c23e837f0dd101a603181d1009e0124025848d06e61352033c0650092013c0e8806308fa0054091806711e6241c48190ab068a218a033c06303a2013c02486cb32890196024804f03a2018c23e88ff328a1b2c024804f03a2018c23e88ff0096135400a804d326e130c45b90d905ba0d8c76d406386fe019400a81d100c6013c026804900ce0d8c2aa82850f7d01960328015009a0e444588554802b048c024804b06fe245c3d48015003201a4129836718221bc433a90b732b1094e031804d0036012403380ab050a094c0d0826884a7048c480891319c64d5a034c01506fe01240258068802b1b6c48b837f03a2048c027801d00360124025948502e606ac1a98253002a259449984a511ad094e09189071186129447b401586a6007400d812302e61ea40e8801504a6059c2c1891b2106338c844425391ba233444f8253118d005600a88dd119a38944634015803a006c09181730f52074400a893b1156160c14e8746802b1b440058949002a22b2368c01d0036048c0b987a903a21b4424684a5051a0a74a5e89148db70dfc00e801b0092012c0b98551035901a62a88f1480cb019403180490096019c0348aaf0355074603181d1009a0124033828504d1110e221909483a3018cca08069094e103402781d1034262ba0e8c37f0036048c37c81d10db60d740318069094e650437b834d04391be636d806300d2129cca090950def013c02486cb0d7a650a36dc12300c6006c03386f73282181c36d93bf0d5602ac14288bb057e012c024804d12791b6e091801b03a214fc36d46f78032048a261c91f098623fa329c653058d1bc648b99310f52195416346e9809e012c83d8f7d211a243499246e5a7b63f1236dc7a91d6d1b46091889f117a129445546cf8c1e54e22f7c5ef29151a6e027804b0c8f46ecc9691a88c2f256c35746098cea20221c8c35f0721176622a8ffa87230e4469185d88b57552432e82890da1160e493848d126515063f298968a031ac43f2883489870ed44ae43738b56467a091c06500c606dc41784c310aa19a441386090a820d4c42492a904fa17d4b88881f214620ac36c85a104f205ac1b98501109a019400e801f00ce04b4162812303be1e4c30184e30b051826413882f0c1220cc2a0934525c6207c1b1882f10aa4aa442446098a821404426806500c6019c0348361068e2154417882710525c4442445418a82007400d837f02e6617a2a0c06500c606dc280884d30be05844208541294e21522a0c541107a185cb0a9287103a1abc334882e8a83013445845018a8220cc42088490be2140442a804d11624a0c41e45419092140442a860f0ea2209a280c06500c606dc261d1d1009a012431094fd00ca018c024804b00ce))) (q (ReplayFast.packedGroup 6 0x5592063d2a912d601b6063881700d9031e445805b018e074450340c7818e0cd412482791391092602d80a50bea09f433386cf0926614c40d873107a2123417788190f3e121c1ed8249275a032c4928c8b0e6d0926303868b081a17d418e86a119ee027c124822307db188c21c43db80b602942fa827d0cce1b3c249985307a21234177840d10321e7c24395c90e6e30ec1d6872887a309e44db4335866a016c05285f504fa199c36784930c1e0d7411583d107b615ccbe243db9232135c23343d180b60294c29881d0dae17d413e86670d9e1234356956513d6181c1e8944513165c444d143d18a7e4ef4287433580b602942fa827d0cce1b3c249848d018e0cd450889d11232278219ac279137d0bbe13c89b880db016c03640c780b61d7c8eb806da5520f6a035c29305dd016e063806d0b420cd440f86d900d6527413c805b137101ae1e88335103e1b6413c89c506ba01aa1e8c3d1066a207c36c881b0f7209e4332806d0b46183c96c80c70b42153c4f095651372268c4f293b72e2227744c5941f2e9a0d1c4f543d1866a207c36c881b0f72205c3ec827900da168c30792d9090e1b5493e80c707a25c441f689b913161a3c149974d2f72159c1a389e1063a05844ee887513d50fb606592c52f7611f402885e5075a164c0f388b11386261c218848e87a30cd440f86d910361ee413c806d0b46162c30792d9090e031c2d089a30196267c4d680511f4e22c219ac0c700da4aa419a83571346032c2a7846f133e26bc34788b124b20f442d182112b720a145e8972f182226b4919850b2e350cd694992a9018e13bc19a439b8526159a063c5f5018e0e6c4cf8321044a56d420289a8873717d413e860f254e206c40b87b923d608549a289c0818f0d7403685a100b601ac33285f504fa1ab41cd996d06ba031c13e85f500da168402d806b0cca0e6c1a8822b2f8a109c43e82e527a220b439589a91366116c24a439b8b660442063c68f00da16842fa82932e3a159c1c8831d024a0b9441689a9134a00fc4d9406b80da16844d79711132e5c7418e806b0249016e1ae887d04565034c3683c503ea016c0178171018e035c39c91c527ba0492036c5f504fa01b43f387e524fa475c954839b240a26a21cdc5f504fa01b43f291d725521fa43eb85010c1e0e6c1edd853134d0e6e4d1846f133e26bc45886652f310cd60eb89a308de26ba156c111143500f601e8a248497281412589bd140e0cd415689a68497092c6868a088497092c50243358be24aaa156ca27268a25d2126d2f900b5092e4de81d1140e4b6c4d341d7a552269a0e8c975134e4aa440f86d904f25c444de84d7131d06961ed960928a500f650981a5007a07440eb86071b220e6c3bc856f111e15841258019095e1a1c4da8a2b2b9e4d82125cb7118da27b414482e70cda0cd415641d7834a074401e856f0c0e1874252894f0d16181c30e822b087221f402741d183ae074201ec1d703a2092c2fb803d07361de41f6816109ca093454644e582c217dc0e9834123e6212c40584050e7e2dc4144990513d90fb61cd824b07da23242d09723050e339c172996c849b5dfc943880f0499092e00c8a30807b0e6c3bc84af0ade223c2b08687007a33845638bab0512092c66f92fb26425d62125cac7095e1584343824b0b4252643e395d108de329a125c289158e12bc343949d194e19bc2e28a30807b1a1c2b78779111e12bc1cd81a5007a47cc405880d266a139440292bb0e7e1cc446485a10682074c2739901174a52744a1824b170d139ea848ba889cb4beca608ba8807b36442f684af0ade223c3438a59049a202c01e94c1154211bc560424da7ea09321f6c01913050e6e00c899c83af00644ce8a2f1306074c16f89b483a300644e541a5834a198400c89fd13b6260c0e987250fa21d14199975e834b2cac5888af926722ce203ac4b905360f7202cc79501665b941a3801900b2529c517405986ba642c0d29723294e09f443e822b068e00644ce80590cc2289430190d107420e6c03a802f018e1c542ee8abd0fb609ca02cc34700322674143887d045601645159737144a180c86883a107361f6c03a802f018e075c38a4059868e00644da899d05ce21f411585f5063a1a2c02c861d157a28949a381d3104616849b3874125ae170c3dc869f25b215340e88578834b0d1c00c94a7130502ce3ca879b00325b9418e84e706ba13944bb896912d61ea41ac8669255209d440d881924b21e3c3a48971268610140f3908504d202ccb5383ed0d6e119c243853f034913963cd801909ce09f427293ad006a119c8e2811125ba48f4249908889cb139c13e879b003221f41ae83272e46642c307868b0d421a7c3d587d30ee60e2c68a87a709c91f4e18e87bf86b21d949544773845626144d6973723ce26bc3b9861d03a21fa4252956525b11eae00c811106ba642c43e860f21a20e841cd807508ce00bcc4b87150fca17748eb8abd25a64a9c4d747a98c1e25a4b4d896a89cf1e6c00c897f133226c41ac82e706ba21f4193990b0f521a84898867527a2139a3d4d3ad226a01d44b393df0ddd1e6e1a382530b511e56a53850e8efb424495c90588a1f143c3be45858c1e100c2c283e88efb135c3bcc01913f91536115887d06ba1874ace851d809e10e2287c491092a0d1c3cd4495ae9a1e6a248c4d70031) (q (ReplayFast.packedGroup 6 0x114406680dd1dae620c2108ff108a2033482e80dd1dae09048b883af1f4603dc443963720ba11440718e7907fe10847f880cd01d200d406e8ed7006209048b883e308b6114c22a9167280a458420e807707920ddc04286f50de61dbc375838f2dbe146c0e4445b875e3e8c07b94fb0dea1c2caa59699041607f48b38459a2f648c486a4451acf24172210c42120b90ffe82e83ff084306248bc43ff9fe20ffc1fac4c107e90ffe1ff9161075e3e8c07b824122e20f7c0a284ef265509061208420886b344c8b644219bba192a1ffd17509c641746ee850887eb45d41f4cf0b0a890f86a0292672a5657f4b5c43afa2f2063c82e42ada25a081415690ba869f47c42a54313809e5f0a156d12d03fe083486a93a922f509262bf990c83cb0f641ef916706fa458206dd3b704920e840f2864d09d20fec32785db0d1e08e429f86051fa2103433b96930a660bbc025980501b611fcb7b8399069a0b1a0f2c249047214fc3028401081a0ab403d807303ca07643688533072607bc46083130c3e10e4118834c86270794156807b00e61b4411c85330cfa14fc36541e58c0a0e847e88401081a0792156c60507423f44200840d055a079631181e4855b0e8430293b71fa20ab4177c3f9093e012a156c60507423f449db9805055a16c41b342ada76e16c41d08605300a10040ec8249047214fc7e893b7009602a40f7804d0ce21cd42d4886920b9092611c853f0c0a0e847e893b704920fe424f804b023e0554156868f069e484c6ae42ad88024edc1fc860507423f4424f804b023e416c2e342aba1ba3bac7da911518c2450a124c23909b218141d08fd108026014124910705760aac34683dc85570e8411c84010c0a3f44c028249220e4edc29f82ab01ca038c36582c12a390aae2d89990849301cc08f87f7015508e630283a11fa24edc206844f25a2039c05583f9332200942999725023e13b20e2c21b0b024b3ca9f411186fa511c21a97030b2e07149c6843881af0bec4d58a19143a183c06b89c1055a19a440a40d7814a25e450c82492d3e08e450581110556002c1568a190be2278ccab8405143a609c425816106c2035a11cca0b055a25e44c991f3101626ac14482ab0016196c34184af28e2285c11c8a1d0c324a72155c97902220ab425a85a913260bbc155969307161d7450a83a10a8d0aae15684b50b52264c088980d0d1e159c14389ab143217c415542ef855a12d42d48993022260343478567050e26ac50c85f112460aae086845084f312d449185a92c1109260368a1c847f1a3c25a852b1246500403a85a9037658249e883a1073a01e4a1b85b50cfd08e64bc806d143108d63bd93c883af04dc59741a5ab9214fc119959880a75d8cc0a400d8a7e0e844884005801a001402980c7034a0aac13c881724fa1b549f993611421069600282ab04f227ec94289f080a70aac12482790c2228c44fe865b21de260a002c00d04f2184412481a5000a1464295805303ae28049ce993b103624fc50b41d78c2e18dca0140538be6287450484890472468c51583ad0eed00160d2800d055609e41248005143a0ffc2f98239075a075c50484b500a608d42d4823f101a628c34c423f896a17cc3c284fc846b17cc20c899d2c12552411a872d101908e61ff86110be6115c3c587890f021b543f284230d3218c411f898283af0eb41da8a2b03ae203446294131449075e30885f30f7218b42d0950a800b0694260827907fe184412481d7273a64ec40d878f0f72115c18983ad0b420014a068a16800b17cc33386cf273a206c3dc831304160ffc308878f08b2034422b83af008e1e1421088170daa185c46280050a420f820ebc239140225ec0eb4239834a12d413c82ab250a0ffc2f98a0b09fa1e5c3c291d7101a08e43f041a58556003420c84a104f20ffc1248a31055a1a140d28dfb08b60fa450841a58832151a006c00d055609e43088249034a1e243f2925f130108d62a384ec834b003411a81a5055a0bdc33f868d055609e4308824905de28a43ff8a070ace15443a182b5026d0bbe1ff86190b320eb422b41a58be609e42d09787001a08d4155841905de15440d242ef940e1f9c93e93a51421003600697d6834b151c0d2400d849209e4155841909421a0c2a38dfb001a116c1fa423585560bbc15582790492106411a89fb09420ab424a85192fbe284224ac2ad235a146cbf08a06846b09e41248419094208d44f98747065246c42a889ee846b1a0c1ff86110be64fcc6fd880d100a1e143dc85cd2576108c318823526c225da247c06d12e5119ea00924100a5116e1ff86110be61e143c787b90b9a108c9c08f0104290aae348827907fe184412485f3055a0aac28c85570f821e143c787b908464e0492f895e85571a441568d0d04f20ffc30882490be60aac03680c710361e143c7875108450aae34882ad05561e141fa42ab8d220ab434585f321e60e2c22d8a25071a27f450984670b42168c515861d0cfe0aac3d993a514124de4469856688cf17cc9d398aa88b70ffc34882ad0c224fec1fac7c10ab50fce3088983018e206c3c787b908ae62541d685a10b32366a1edcbd1042259da1e8c977066b01b4509427984f227ac19a8d0d13d90cd60368970834b1a3417b8567117e500449181a507ea0ad433f42ef8832152213cc24913c20fcc4f142498832) (ReplayFast.packedGroup 6 0x81c4b5897f05120b9c2f882f7148604341b0824d2fde0e5c6874207804203dc0f188e703d2081c14491f310161cfc32e82e72a12101c0e684012baa5f8451089e5021e280a103c1e3004203dc8f9880d0f7217fc06b89b104fa0854bfe89a283c714fc1a8802111ce1b2c019402183d2008429f811514620d444c0842701ee035caea8361049a27acafc8399145a078c511827d091a169c0e98fa52165008629f8981022a28c40f482f901ae05ac0108a2d140e09f45ed95d513d61d6cc6441e9822a14fc0f48a31040e092c4e48981044a5ff44f598c90f6628b4202868717b61844c1f8f63144650a451442078a7e07a408a97e1146107a610397e1071e0c1c34381150a7e628c4c189ed0bfe08942028a2f0c2253940f495ac840f0e3c18380d70a7e106412584b1075e2034402880f0e621ee495d86d725de1fac4b885cb0b761704205832f106e20ec4b8862f31d627a413e894324ee4b64b968207092e548a1d7c86907575394695897e871f0c1c08a896d139626e4bf0824b08d66322183c115060e0d3ebfe8982860f0454183861313690c1e06d8115060e5ff45124307822a14fc434936d100a289c9a28129affa272a08ac115060e0d3c1c7812912da17fc94189b901b6270c32c8359093904a61c7834f01ae0c1c1d583af12e2036c094855e875f655c4bf43ab871e0c1c2ff92830756036c03689e88757035c183834f071e04a433483ab14060cec19643ab896a16a407b865d00762882094c6690d5a1964a1995df007620148eb92d30d5e05f4094846f14090e3e1a78669060e25dc1c7833b23f10e3e3078a0e869f25ac03689b0860f14fc4c0806d1459045629f811513020d3c1839207102e47acb7589b2860f14fc08a8306869f14fcbbb411585f214fc08a8869062f0d6c1468669258d045618b82f90a7e26a44d1896b022a539419688050496475c23792d3135d0cb633384b12842201434c85b70b764fda18bc53f25b626a417c81150a090bc628d86671876228c3ce85c1316d036ea1480da80270f1c009876681ef266407b899d00da25a207bc99101db474436480ed23a21b244cd80d713320bc44c697e1131e262c07b810f319219643d989950f7225049db42f1a3a2035cbf0898f0d9226644cd8d0901da262a174c5510d7d0ab629f92c284af27640028a2c822f045c12b9094854b26844b789db30de26da12bc195237d045e84a86a5277e0ee43548347022d093e0c2805e822f0ef45e88a69231a46cc8998528822b045408b42378d1228f2109c325321d033e0678c1a841f17841e941598cda0562106c6570f9d082e207959a80eb1a3c03a41fd8d1624d20fcc6070af5079619e8236838f013c261415b8046178a0a0c5310a66012a099cb4f065a296208bc99f13660cbc4b54115822a0cc4c6a411594960d145a64111acf64dfcaff40f7800a2622067c0cf06620cb456140cf94d60d146014085a60a0b1a02fd6a700be03dc7e4405f810a06a402f4085a122064402fc05f019e021408882131a5904460678257054603de07b808480bf0444067825700bd044682f80dd2609017e0e3805f02f235248aa40cf810a033c07bc155262d033e00c808520be409415f9045019e0b4483140cf810a006482f82c320360afc8228205057235ac0678f7b2cf6159caff40cf853e03dc24d4087896a15a2042c91303263d8202fce5f1cfe0da47344033a0ba00cc02f8ed7019e39e4069916d1a6a45d202fc19322f100ce088824122e200cc28d917920ba045c76b83af1f4602147a480f30312221cc418ff080670ebc7d180851e9203cc0a08115048245c41d78fa3026613cc8b384ef00be45b48bc83e3010a3d240a080330086377438086e302b644b415281ff0412083485d90d521f645ec0df8597010e0924238824f0871056e1d78fa3008602147a48033028209048b8805f22da0f8c38086e3026613cc8b384ef20ba4c1c01a820b03fa1162099c24122e20ebc7d180851e9203cc09986fb0e0e221a099c3af1f4602147a4814101e6045202fd17920ba017c256916680bf017c1209171075e3e8c0428f490282010c1ec84f302b6079482e80eb0266458425084192c0a120a0adc487048245c40428f490982605c263917508660d3c1d5405f87ea0ebc12091711f46056c8b384f308a602147a4805f20ba03ac0a0804303ca04cc8b0960d041d079601994aa82b711948bc405f822209048b880851e920ebc7d1851f0a46017ca204117822e45e2099c3f103f20ab40ad804a822f064c82e4111862e035c1209171075e3e8c0428f4901e6050402f8111026607e41fa85250f4a1bf408b829f0e264172099c0d700be09048b883af1f4602147a4814100661182088c0d700be09048b883af1f4602147a481410066010c16b912d048245c41d78fa3010a3d240a082ad22c2605c29287a30f4a1c1c37e8e4705d255da02fc24122e20ebc7d180851e9203cc0a0805f07c60f7c1f383d903ca45b48b0917b22ce110c37c912d022204cc387874f071e4d8c178438fad5e10dc219859a82230ebc7d18ddd05aa044486a4241848245e21bbc0d32c6d090682e824107ea0ebc7d180851e9203cc0a081931dae06247f896370dea1bfc08ac1150da6045a120d05d048245b406981931dad02de1eb80b684831c1482e4085a0ba10d482e84211fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x272c4b189b488a3188c3a64443889a5b141ee4437892641c221ace4912be3aea213c68b07b905ee0bd90230b1a4142210c4b51a1e2cbc44180011d9a246a038d00f00e220c40f88278883b6184c2d8b9708362d6220ac1552cf65bec9a04411951a09f4638440f9f561a84c9c42b1856219f200bc5a3002d0ed64f68a2b076a2822203d00f06420a3e69d828f14e2123453e43ff86421844246827d2a8e4b621faca0507570eac50443f3a5ba4b121f8c15302090fb603689b487b31aac30384a087a7220494c43c987920ce403643c984fa1efc11b43c78c1a1f542a042ff8d920bfa1e0d2dd00690efe30183bf2dc61fb21dfc5ad0b3a5ab492d43b986b65bac8f687ca876f168c94787c50bdd0ece1ac89a28763296c52e860725a10ebe1db904a875701b44ba43a786720ccc07b43a582d6284a1cbcfd5226d0e3e002834e8713123c4fc4385a3ae1fd21a7c9db00da25ba19ad86d281a07d46ff4319857a496a0ffc86903fd0c0e34b86990c7218ec2de887306050a960ef86e71d3d0326a5b847d183212041bf83dd082a27d4bfe805100ce018c02697b9089a474c25985432bfa3a2c18e8f6123320a944eb40859bea1c14a7880848187151c2a7931106320cd435385cf0baa014423d80c901860efc1e0801509fe161a19ac54f26222aec34e854331b2159c3ba829503490c6605385470d4219f42a183078562159a17fc1170ea90bf6310925680bf017c75d4267adda5344012945b0b49098e1f1954a83670ac41ee408f811e5a9c6088172835f0f641ef919f12aa46520cec1f5005d05de2a380110a89053600c85df21224264350814d02ee0a4c91c819d0631053600c90910d1606bcb3d95ff09b2138c45f85670f9a0a5415a867f029a5f9cb81859507de066498a8268835f1a2c84890990366177434e82510366098c3459091003206b449b8197856a171cbb84177829a03ec0ce81971121053684890990d420a440bb814d2d9e5724b3d8267035d053684890990d4205dc00c868b036206b412e861d029a05442a9967a82ef416478981771f95053684890990d4200641489059208e05341b5831a829b1a2caff967b029a021c33f95c909c61f34bf3995f01610b7633a865285ab50040f54021804225ca148d05912723f2a0e9c1d317fd0a3e249936a84f3118c06b426593a2001450741238276188c2c1826f0a0e08b4091423f82260bbc96142398c46083a11bcb9d046308dc1188ba10aa22dfcbfe8b6b172620e45c5423784625f5c5d04231935a08c48eb8019240e0d4c1ab8b472e3a5ee45c5834702c2389c5cf4231900a56545cf8b8b03e212445a3408581d6344c042422f8bd208c41178388842b0d5c4b6420786b226c20ffc34d0065068e45083590345078e26c81ce83a3006407b4097845a025c132826e834b188c107870882d30e9cae483a482b3018ca0c410f9d423aac7758edf1d863b3c77182d50ee1022eca2808a818f086c16e408d9f6e437c16a9144811746743238c4280ab08240ff90ca804325fc02a89830042035c063897102b2157c046838b021e022c4c0410f8abe19642ba92d50b4263c46cd408d92e2035c0108011011a260432c97ab021e1464a00897482b3031c4b880d700aa260c010801107424edc2d08113082205a40ac80731d2602ac224416993022f6c77091a30fce146493e9401319225d20acc3a10c0a3f4420095c9034a08cc1c24113a76e0e8430292c3089e0fe4ab040c780aa0d3a046c0551306022e36493ac80ab25fc010805513022f6c04580db250625c2045c55f00aa260432c897f26ba00ea02ac97f0c1e1ab4008868b0c0e572418e82070abe015431b863b0cc21abc07b881b102e51143dc91eb12da035c1ab82fd0446172c0458971081a0fb2045cead315612346cd861d07e50156008802112fe181c9d695c9040e022c2af856112fe5724303868b0042004406b80c710320154a2281e912da0744258815880ab25fc75686ad0042004407b834900aa25d411f8923022625c40f1844d27a219fc2ca8405091a0fca02ac55f004212c402a408b8abe0c743078519011a035c4ba98530962228c3388819011605a407b805580aa25aa0b4c55f0ac251144b68159846e25aa045c97530a6207c36c881723d620643cf881b0fb20eb433384b11d5a157c3078821104a18ec33080f7288a25b41ab82ff05fa4bd40458169044e50344b5897d1b3630040ac83b1076612643664207840e50a44be4207a76e16841d093ad002208e4338897128023eb44ba41e98ace0ae44914115887a113a010ca0f12ee0cd401093ad12ee045480e803283c709e4233402192ee283c008802113c20f4430882f70d92035c508811504fa1234a50865d0cb203dc50683a1080207642769501023e1352010c977141e17d406d8a0d02d6284c3648a11022a1964319880d0f72008406b416b941e01b44bb4115863a0cecae48a10802314fc0088a1112ee17fc08a8a1301ae1f8c40687b9141e00864bb827d042a5ff44f04011840e04544da8207022a07a417c81e302d61a3c01089830ace282433784b10bfe213c42986870fc60cec40288df257627b4b2587eb01b6102c2048a250cb2254c14782910021081e0f181e905f205ac01085a909565fbca59831d02c214e4943880f0755078e01081e90a7e03dc473835103c6) (q (ReplayFast.packedGroup 6 0x43140ca86ee80ff426483381a71f02279c78b40578012181c35395e300ae1ad43618cd5042e0d74053867904420a1401a827d02d6419a02bc003294e0fd2006cd9113d900260048a0f04fa002402b807f000602cc05d800d17ae2ff45f6860f312e0e143f2400d8012015c03f8003016602ec0068bfd0495003620d8493192e003465a8083172102ee0b68bb317fa0c8461780bb1c05041638b925a81670024132407f98522f94656841b1a1a32c202bd4a700120e92006c3b7197252742d0975b0b82015a004c10501ae02cc300800d001201fc0ac8a2f04fa28ac249860108061a1c30684f1078e18c411182250fce49f43c0976726c2108c20f8161013e0e2c090834728e904863458bfb17925f9c209888503b201a400a407f816613043648543022d002605984c100125fc4059800905260d1c082860101ae00342608159024201fc0b097670f621e645128bff099e0734086887a82b3000c5044009820a180406b80b3001a000c004815917c62e1c6528225268a1d5c04186251941056608280d701660024300800d09820484512877f267230145d48c71268a527438f87568243180c2d740098982100c25786c92776180c29b80090f6e08dc9719345056d0036001812102b212bc9d19287103a1ecc3c281fb001a074e35682a882b312bc9d19287103a4ce49548230801b0d4c201817d072205642d08357120a00320bec359170505661a986ad293a0e44294841f06ae0e340064121895e4e8c943881d0d5a1304301858525a616bc0be40b3820a12bc26080b327464a1c40e80f703a6105c11b92d3077e26ba059c0b31a1a28ba059c4c10166343401e40b38166180c13e86c90d4e00d411991c527ba0182059c0d7020a1804201827d01ee26d41d380b30ec60b9c1ba41059a1a1162059c7310f0a0a7c24993fb083e170c305860d07162af456097e706661c5a047c7b90afa5e7a041c321044a09f497082df0eae07343dc925b0b424b92006c55f07922fe2001c00306a613bc00680831a1a00d404792590aaa041484c408f811e09f4059410581ae561cc1493051d3203acc2480dd236a3bc4993839481071b240018083034502ce5178357138d023e10a898281071b24006800306a61a2c115925910fa020c30e957902d60e3c303851c8107003492c86c90006035c277816b07a254340478405091a020c4c183b525b21fbc22b40838d921724041408f876627b2041d57f00da25f2006c003010600340d180b30d3e023c7d28d9125b9023e3458083001a471400184ef034602cc1a3857127ba03dc350869f063a04140b5923d287a0d4c06b8121011e009414c939f02b219c42648a4127ca1164991843682b3471491e867f075e28ec17383ed0869048627787950a6a28d2047c075011e05641c7408f9b221a6c2aa96a7011e06c2059c1a3238a48f41a9868b2e3a57e407b93dd0ae22232041c6c9001b000c1a9800d0d82000c277808301664b743038d91034502ce27780830006032c8e2835301ae02cc490892508b2068cc2c887d0d4a4f7409e8543098205ac0908493050505ae1038a2e8167020c8e283530346616445893dd1ee1020e8e2923d008f155484c400da38a48f4001835309de188430e8623287a097c2aa8fa5079e65140d889e113da179c4f4400380060e94364816a8007020c36480d7000611649d2928724160ca4517400381ae003433386b3103e1b64001851b0712572418e8371001a035c001851b0712572418e84b12416106433386b308b61184010806d0a3e148440f86d9102e47ac3d08047016613bc13d82770dbe1d3c303868b06de07f42aa918a83fb10343118d910872271c111850280070034333808301ae1acc40f86d90962482c3d080470dae106405984ef09ee0eb40fe8021071201b4ae48461063a4bd4107827b04ee15741eb930308a6000c2aa957f231219c4a06420f8eca1aca0fed43f01ad003604180b309de28bc4c1827d068600340fe91c5247a1ed483041fda1fe43f4350867523a64dcc097400d945e181c34580112b92083c88090fd0aaa19c40069103144a168c515861b2d7221e42cc81fd245e0d2423283c32ad64d2426985a50029083e008820e8687260c517827d01ae02cc28d89fd002243fc107d1c5247a418a041c0d702d6020c28d820f275a0e244fe420f82d611640b580b301ae4e94943920b145e260c249827d0782461a041c0b302d613bc06b91910aaa032c76e84550106260c13e8035041e0d3c96e8493230d083e31184530d1610643039529041e52ba041c455016605ac27791910aaa032c76e862308a61a2c905860f00da4a1c4518083274a0eb47418343069d1156059816b09de46442aa80cb1dba188c22984b10d1628bc333920b250e1e849d284f72a52275c1d68e83068710f4492416b8b1e02ce06b816b08aa482c94393a5016650fc23140b388aa035ca1f834308aa05ac9059287274a01b44eb86070d560c7433386b3102e47ac2358467061202ca233c5cb00da119c4e3446b88aa05ac9059287274a01b44eb83430c0e1aac18e86670d66205c8f595e902c201644e3822508cf4b844d84463804225ba230c82100da211a023c047008613ea1a1c16b01ae115490592870962199c9d2834301ae146c22dc6ad0712004422cc34f13ad05ae0b5845586c628bc1ae83631306) (ReplayFast.packedGroup 6 0x2fcc13d827723c6017cb1b86f50d92301406a80fd86b22d2a06ad09120c6482c0d386d71ef61564131855a8177016c08b8003002e52d405d8aa90d9201ae0968cbc802f014c00b8fcf23c63f241b58d351f8619cc7e6401784fa014c34580b300d610f400b81630c46188452e84cd14dd005e00180e72c3a1a2c21e848704fa059c31186210c3a5584ac88aad154e0e7c1ab8ead002e157a035c27d0166014c03580d504fa000c0b3886f10d60c8c140827f00b6045c001805f2b76420c1bb86710ce6125c1d786f524d6422a06ac05b022e09f4b53868b2b76420c246849314ba296c1d886230c0e5eec492842f325616942a7952b04520dcc33885d10db501ae13e80b32d4e0354350869d00d6058c07e8a6f2ffa5f8452e883914c103f6b53868b099a297431180590ed257244fa80fd124901ae001827d0646059c251848d09262a1453b97fd2f76572403540b39546299417d80b281ab422413e80d502c62994246849314ba296cbfe97bb124a4eb453780fd8a9e0eb452f82f114c1035613e800302ce04142468493150a29dcbfe97bb275a01ae556854f0c924e4c54c405380a6000c191805b01fa0a7c9ab821d05860afc82585770242393c80f8fcf006203540b39879020a21bc0358aad149e183c5db96c90dae05ac2ac406b80b60afc035405381fa000c029821d0243016c00193570586654a029c16300b6000c5358a6526ae087472782bf112e0d8c5258a6f255213344bd909900a606a475f40fd80b6000c34588bb024205640b2905f01fa23e4345815e81fb04840b1815914d605940018a6501fa570c097836b06c6292c53792a9099a25ec3be805303523ad20b2c00314ca29ac45d805b0d420afc724805f05461c841b186f3149629bc37592a912f660520acc0031176016c0ac812104fa2fcc0b180030672478c0b288d511a209dc13d88bb00b61a2c72191cf047a2ee480a95c905825c54b3d864b01fa3dcc26e90550a36075a0b1ca6304fa2fa2090c6c900060c8c45d805b017604845548aad050209fc0b186a105860afc0ea81bd2035075634587a6837b4114554860f10de21ac02d829f211605acb648a4e82d7052c2de8227037a0754242814b0e3a1c8c36e825b07ce62520b1c3571552183c13f828110de21ac00183231176016c14f905f1f8a058c527828d0cd22114b6495130ebe1f941b782e505da05ac14b82bb2a36405433f9055037a1684391825b312905ae554827f050221bc4358003020a0c8c02d868b05ba41540b585670a7e2a642cf806e82d7000c19186492cf64e4c29197ff1ee504860018105064622ec02d868b04f609f413b8931125a32f4090816302d6390c8e7823d185a4054ae482c10c9259ec32580fd27263dcc26e905503af148cbff416b80b6056635082c332a904b61dc8b8c824338c47e2823d05863efa082caa304fa32b205dd1e9000502ce001816706462ac455a8083a3b2294203fc68b0a56192a035c2330cf9018e75c847880b7006400140598d1602c405586070b49015eba980e52e6a181c9d696fd0d021ad43da403d8d160fda004c68b060e1ad2001c03d0d9200f41748009000625d201ec009000625d4004897701ae00f4004868b00ae118c4b9856700b234fc3a982e080b300244b9802108c625fc00285850a9e075a02bc03d0012015c10a9207102e47ac4b684af24164a1c29b85cb10e203dc9b089710a9e17041fe81fb12de181c4b596db2d92197c18e855f0ffa076c96280852e5e127c368880880af00244b5841701ee0d1c035403d9306002601e800900061a2c02b89ef0c921e544dd89fd0d922ff485b89dd06920c3c0d989a509564d1497592ee80af343401e80090006282402d89cb00b200f40018a0900b6272c25a805701ee109c14c829b0a5628bc1c7806300fe572c515407f807a5cdc51286032831016e01e8003141212d4509868700ae035c34582f9044a0d24ae489db145e100c300827d071e0f1c7108a2a80af00f4001868b00ae282402d801103d2572202dc057007a1a2c0018a0900b60b842b3405b80ae00f44ed86011426100c0018a09096a1a1c06b827d071e016c11283c7145614acae5405b80ae00f434580030862282202bc00300ae5f6c12540578aa2635a01ec03d074e01b402b4059ab9212d43b6805880af03dc39e89b0807b00f4004800300ae092c4ff83472b9205b44d38cf102c2016202bc06d05c2091401ec0090f2a26ecb8f83b913490036112860f06421ac4280872f0b420412004c00d007a035c02b86c9074a000c1fa800900fe016c4e38321077226c203fca2f139617d413e822506421dac4f6840d0a9e068c4da870d0eae289c3dc875f06da0b9433f85a10afa4b12006c4d70006015c36483f5074a035c004860701ee01fc51785f504fa1dac006403d8006015c36483f5074a130434580a70c9619d409680f7007a01fe02d8b32807b000c02b86c907ea01fc34584c10c96029c33a812d074e03dc00486070d5619c4517803d136a09f41cc93e505ce0934216825121c501fe02b868b0982192c00186c907ea029c33a812d01ee198c1d386710a320e94257807f145e00f44e593e524b608941c581cd09961ccc4a1407f80b6204c4e340578006015c12597e10012181c3538349053e000c12581a30d6a0af417a84c10d16057c03f923d3052))) (q (ReplayFast.packedGroup 6 0xfa426c868b039e19f202ec017008203eca8d86a12d6a19f2020c0170d1613e40208017005655a4345806300e6032c311805d01060684044943d00f6027c011809904721bdcb79869d2bfa0f3204fc0170d1617aa044c623002e1a2c9d985ea80f701ec02d40838602000a03dd4d52e5d01ce1c1800280bb005c020805d00b61a2c001802b00c6005411c869d0855018e02086a30d42005c345856d02e61a2c11c804680c3188c02d82f32c024cf4139943d0bd20f34394405f802e1a2c38d4041802e016c345804100be1a8c350874d0cf219f400482210a86018421993130fe618742da40618d16016c02f80410d420ac400b856d02e6025427c90990336112c031405f80be010400b800300b61a2c2b68173012a020427c956900c2181c29f93af0e9a187409a80df1d9a195416386430e0619ccaa18e4d08663ae41d1830107ca066c4538131125602d437a80c50431018602f80410d16000c00b84f90016150c03884a10ace10841d191f080bf005c345856d02e6025479795690a9e017c2a183f331b20664091405f802e1a2c2b6817300af181c11c4041802e016c345856d02e655a4053852b027219c42a1869d0cea0b3402084332a8608e4aa9404180b6029c00b868b00061d3427c852b0a5a14642b68173012a002c01581610e2205a40ed86f101de097472283d32fea2de2005c003002e00acab4805b0d1607242b684f902e60254020800b0c0e1d3402b805f0d42003471f943d29aa097412c828504721874b978e45019a0f2c1d18d931d820ce481180610ce219d4726811b05a2390c784817b172901867148003039213bc02d8ecd20aa1e4432a83e3058e0b5c33982011c99003629f86a1002e016c34586070e9a13e42b6802b2a36065ca99967b0cfe01ec006871102d254fcad982c50caa53c4766854f0269017e303868b0ada1a6c03087dd2065015e001868b04720414059827d199e2fcc3148c62801b3a4ca2387668017010400b800300b61a2c0e4856d02e6025404c84f92ad2017c2a18061001619cc00695332cf6471402b8793321a587c1628739034253c202bc01700be000c006953300820724345805b09f2150c030800b00561a7c161874d2eea1874b0f400d8082017c001801703921a2c27c854300c2002c339856d02e600acab49583063a1a7c3a6860b00ae0354250908310620a3c807800d151d015e00181c900b61a2cc8682c90caa3b342ca83ef00ad018600180a700fe560a005c0170056018400585430d1619fc0af889880c3150c02d9781075219fc18c879280bf000c00b81c900b61a2c2958567096a3b3402f867f056a0acc9bc925b1105017e0018017039214ac015805b0d16017c0f494010f2656da02fc003002e072429584b51d9a0fbc020868b0ada05cc015869d0e9a165402bc239079501060018017039200ac02d868b022e04e433c867d00824eb42b381e30562343c8f895b68083016c0018017039204e433c85a1022e1a2c2b6817302c2150c303874d0c16015c02d811700060fa418e800b0082319c55a8cb117ee2e6c112811880af181c06a404180b6045c1f4831d151e016c08b83e9063a017c020808900b6045c1f4831d0a86181c02b805f8106299202bc68b0a0208e45e0404197ca2a8c2808cac802f005c02f80410006417c35586072ea5010600b805f00c247143458569002e017c03080730082015c34e943d00b6000c34595c909b25d4cab180ad052201c405d95ff26ca09441bf83dc80af000c02b821c80e7016c34586c905fe0fa426c84df08ee19f2020c01700be01848e2805b014a014c03f8041056a19f2030c05b00062404a6a87c88083010434e805f002e471402d80030d16021c029856900fe1f3415a867f2b92138c3ee85892e6a5d4ccaf80ad08de20c4807828f080e1072020c05f002e000c82f80730081017e02f801700b6000c345809f00c2045c489869f273e0394b7e82392e6a19fc09283f10aaa4832030c05f002e000c3508060813f017c00b80030d92018602b935680bf016c34582bf00be0bfc328806080bf005c02d82bf0d16017c35086510cf9017e02d82b9057e0b0c34581170d3e07541ee91c500a650f434580ff0cfe15a42e884b70b12424498a85552ef208e401740538d16021c2134017802e00d4029805e811320d43dc837880bf005c04f80030d16143418d805f00e6194400b80030a1a00d404f831b00be01ccb5380b10a7e59ec0e481ad0a9e01f404440b18d3a016c34580b121da1da426c88f909c6016c345867f0f9a162430e995e80e71aac3c985cf0c0e016405790ed00ee009c0b482d50a56029202fc0172066005c04f903500be155400b80030636143434580fd015e02ac29f80730ad103f600b80350d3a035202fc05f002e000c2868d352062123401a869d013e40d418d868b017614fc2b4807301560354001801b2059035634582388177153c038409f802e0b8a02fc05f00d752d4001405f802e40b400b803500a71a848194017802e000c02994b500be1b940b398791a1a01aa029c01700a63434602405380a6005c535800317e609dc5f488d511a25a9c02f8d35294652d404f805b053e02ec90592870dae1c645a585590ab60604334927107c6051c06a8d4702fd03569e69361260502ee00b80fc80bf000c00b94b500b6045c05d8a6b11a2) (q (ReplayFast.packedGroup 6 0x93a01ec00b002e06d4ab483bd17a21a2c013c56d02e6026447a401b8c4e000a00bc00300160ef4b3f814f06ce06dc003813b0306063c5e8805b002e006c0138427097600c40129479007a1a847b0403d802e002c00183bd2cfe053c1b38183031e11ca018ce2b00d1009e00d800b029e06dc003813b031e0ef45e8805b052a4df492280bf066a37fc91b801f8ce204e200dc00b077a062c5e88268802f001c00583bd2cfe053c0c5805b031e2f4403f841500a622fc14a82b50cfe5c0c134400780160ef4b3f801f000e053c0c183672bfe006a003c00700160ef45e88017030a009c1344017803e001c00b800b077a59fc0da93412d4e055400d4027800e002c1de8bd10d160614ab4960f248a1d3200fc01f000f005c005800d077a2f44b3f805b0322001c23e8623258a52dc00985e9020209b40649231260a4dcc33f400780161a2c01385090006002c1de967f004e05541b38d0d030e005c052800d00b600c4038800720023a3415f817922d500c602d8027007a1a2cae482b907b9001e0058d0d004e05540db80cd077a59fc1b3818d002e09840c88187014a00345e8868b00e244447d88ee71d1a44fc66591b10062050c10486f50ca2138c00386e1235e06bc8cb403d80160ef4b3f815506ce343400b80a5001a136426d844900e246c2013c00b030e003402d801b29a25bb40719551004a024c98280272bca0ab432a88670cfd009e00583bd2cfe061c00d8367027e038c98296ed004a004c0c8818d002e00345e89245004e444477380d1000d009e00583bd17a2005c0c68191030e006caa880e3260a5bb40128013248a0aac005818700365bb40128013077a009c922868b2cfe534430380e3285a13ac1b3813f260a06440c68017001a2f4401e9119234a401c7768fb7011a0364138403d87c6002c02d818700365bb4013802500260ef4922868b2cfe534430380e3285a13ac1b3813f260a0204aa8818d002e09840c8800d17a2110427a808b0d420c442b7810f01a602d437a86e100aa44ec7f18f930f8644e200dc0170006029400683151ec211cc35082a1003601aa00fc017001600341de8bd13095005e0058d0d2cfe06540c98555002e4e54006800b077a2f4402d868b0c464e64899826f012e4cf411483c3009a005200bc00b1a1a15540ca8193001a0ef45e8868b002e44cc2268623273209bc04b933d04520f0c0174017801634342aa868b002e534402b96ec802f002c6868555000606540c4800d077a2f4402d8017003e36ac2348e5b1de61a7435080012b9228e4c02806b0c56072c33981c50599007e02d800b032a34342aa8193001a0ef45e8868b0c464e64899826f012e4cf411483c3002a013400f8d0d07a6000c0528b790a3600f45c38be312c62a8201ec35903e22d0200fcd0d014a2de428d817d1949005e02d800b0006065468685550326062400683bd17a21a2c3118269273244cc1378097267a08a41e18015009a57f419f80170d4201ac42f4017801a000c0058189067e150c3038d0d0aaa601400b805b032a02941de8bd12cfe1a2c1be952b24ce0f84b03837b2b661a842b5855910be12ac3de88e5039649f41e9862b0a720c2c72e401b891a006a00bcffd1eae05d4744401381c60162006c00b01d64c145348607077a59fc6fa8d130e0a3d6402d868b001a005c2a7801329e214443b3867f010a16d416484bb288e1a842c0843d11b5005e005800d000603ac982967f1eb229a43038d130e0a121c1de8bd100b61a2c05280170ab61b5c9058353267a188cad9843d0e9a0c4435085be802f002cb3f8f592ffa02942438017003e30145378be317da09f42fa84b10bf2156c2e08956803f007c65e89631559007e001855b05b61ef200bc003001659fc7ac97fd014a121c0998b4f125e2e42006c00b01d64c14382867c8017343400b868b09f200f400f805b001a045c0058003002e55a4345958321061a7c02080710ada1a6a020c003001a005c02d8117003e55a4015803d2b061a7c02f878d033606848318f7b033e3ae475d868b08a6188c2a780b90e4e018437a80f1208a1c2c051403d80b6003408b8003003e005cb9f95830d3e010401e90331f4a5cbc31181070c6901060cf9090807b000c00b973f003e003402d81172b061a7c02f9569007a554c0fb827504d20684848403d80b6003408b8003003e005cb9f95830d3e1a2c228401f80b6003408b801701f605cc04c8095008200f4303869f003e4a6c96e953304de06840cc98d90c1207aa00fc01701f605cc02e80950082026c24081a1001a016c08b803d0d3e153c0f586070a32002c0b0906307a64cfc00f405d80b6003408b8017008200f434f860700160f6403890828083005c07d81730136563402d800d00561a2c2e786ab2d6a0ae41618623008242440fc855500be159c02981252eea587a020c05b0b9e1aac15c868b1d261284a9985d1089d003600b802b00b61a2c02080fb2a360174031869d032e00f433f800d00e6572403c8ecd0b2a0fbc1e59447018501e603c804100c6005c07d869d007a57fc44886230aa901e60208063002e1a7401e800301f6546c03c407380c6000c020801701f6546c34e803d00e601e60d0814c80e7005cab4804100c61a7401e953300f249148e280fb054d003600b84d90a860034362406380ba005c02080fb2a36) (ReplayFast.packedGroup 6 0x15207ac03d04560d7435680ad06b246442aa862324b20f6c833403d81ea018403d805d06b600f402b8305011903d6bfe807100ba01ec04880f500ad046e0758d2a823342cc8ad912522c60814376411792020242087c0db0aa9041e0758032820b0cc418b410181d6299c0938817327d03fe0758a67088d03f618682930942006413c801b22d103ee05185a9002503c600c809081df004c01940eb81d60cdc19e831d2e9a03da075c33d012103a6924830281cb16a414e808a812f00640014095805e04743354091801202b4028803b012a5ff404880d7011a0d541ff809680a30144bf0803b064a028c02880d704965ff40728039000a000c8b7851b08c609f487a91c5247a415a072c05100760c94bfe897f13d217fc46f8a0e80a3028c01d83250126068c028409380120d8c05640518006455201dc051007604a2028c03b1396271c04985f1137226fc0288639002a56b2028c5f12bba5f84125403b8126271c2f8803b13724a0c4df403b812600ec4e28665137e03ac4008050807700ec4e1860f01d250a42d689b7293a039412540eb81d2271c01d80db138500ee049865903da00ea074c093137607b416740e591da26fa06fc297052a0dcc1be85aa81b3006c84140d58026030c01940d188062fc4af44051967a014452d85ff01a22ef419d94db315103465dc8051176a17c44db9451101e1b5cc7297fd1759016650980ad155a034402c94830012425400980d50115034665e827d01a1035665e827d006a471434782930ace016419d87e308ea2044bdc86d917225b441ba82d31f01034e00d9094819f029c06791b881a35fec01a40418082083400a4041acf2474c26f804126221e9c8b94041808202b401c868d01a248a4b3c80e301d6474c26f84490f4e00044eb40d1acf201048e984df0cea48a407480e301d6352c1cb836901a2038c075819510ad0346b3c91d309be48a407180eb2331010606884df2cf2038c07584e1089203a410687ad1c261e9c3a58033098a25bc52d8331008103468e99678819f19e484a80b30256033c074821f0292153c0c9961300ca0fbc8d38eef001e46ca067c0b3028a13bc01a867d0df246cc06c91bf03260624777900b31063582059d0951f72063c8df40738cfa1be433c405b80ba2f145ef8be90cb217dcaee40318062022a01ec05d051a01e2018c6730cea02b40d080b30d72006c2a8868d033e058417982e5276e23e405280cf063a06cc05184ab006200f46958073102100f601880d10a72016c1f5803c81a31edc039c6d901a500c6068948f00e617ec01840d181a21d84069c37504ea0bf2068d27d0daa14e434c8056819f1e0c0ef920f059610fc3a640cb8b5212d404540c98116579400d40c580da025a001c00302ed030e00181c28183000c12b40bf800652a205dc0030f5d02e6001983a816f000c06740b580063ffa059c00329dd02c600197c4815b000c36540a380060d3204fc0031699026e0018ccc812f000c4c04095800626ca049c0031391024600189ea811b000c516408b80061512044c00319a102160018a308107000c5d540818006319203fc003194d01f60018c0680f7000c651407980062e9a039c00319ad01c60018c6e80d7000c639406380063102030c00319c1017e0018ac680bb000c601405b8006317202cc003197d015e0018cba80ab000c66d405380063052028c003177501060018a7e807b000c555403180062b0a013c003191d007e7b99051001f13cc007401b8006151a00bc003273e02447ff4015800621a2007c0b7001e1592009c00306a100360cf8dac8017273400289e88013000c0ff4007a91e5142001c05b09ae002c0048191030e06340ca8007001a0ef4b3f805b0d166364284800302ba554409c80a70cea19c416e82cd054a195414b82950c061e4c9f28517034a150c1be83cb11de1ba2001c00300160024003868b032a0634c6c85090322061c006967f00264dec02882392f765bb443b4013800e002c0018009032a063428884bb0d16636428481870a2a53c40ad8191077a2f44080861d005e004c47788768013002c1de8bd10d1600240c29569004d0026001800b077a59fc00a8007002e00245e898d9082a016c0da93412d4e037417a852f0b0e53c416386a12ed10056004800b077a2f4401a800900360054018401b800e000c2a8807d14ca2fdc5a2833904850026003801b001201f45f9827d14c9002602d800b0036001c001819303120ef45e8868b001209a400a81f726fa47f401285670c865bb428484690d423bca00ac0070016064c00b83bd17a2016c345826903ea1ce41168069084e005414b83c5066a007c289400980b6005c005801b000e064c1de8bd10d1609a4004803103ea1ce41168069084e005414b83c5066a19c428940318006002c1de8bd1032609a402d80070aa2153c0c4800d0d164f5c0fb937d23fa00942b386432dda14243508fab2ab601c2004c00300160ef45e8801b0326001c2a8805b04d2079c1e9960f0a9e0624006967f0d1604e42c386a70d6a0024158867901c606cc6f782bd0896168401897790182182c01e804102ce103c20885d91d5d0106602827d14dd00f601e89c50cca16443eb88190fc2074a01ec00303e20f4a00dc017000e002c02d803d2d4e03740c281b7260a4dcc0aa94f1058e006c00580030d42)))) (q (q (ReplayFast.packedGroup 6 0x362017c6212fc9001600197fd00325f9413280c1001602fc00288df02d900960cf802480435db431095f9006e00ec01786c70312008482b402fabf21a3c2d4923928de15b403385d70bbe0264017838101ca04549a4403bae3a0064afc97fd094200ecb72803704f23c8201dd7fd094200ec00c95f9042e4afcb72819f006e54b41d382791dc900eebfe976d01fa478201bc16f02e200bc04584b70b52025a013c8e701dd005e7d08016804b0d7c17e40218176030a006c64d010d001e075845e8007000cbf08003001a00940138007192200dc2828a671892205c9698054800f000c00384b50b5202b4004400780060064517801901ee14ac0108019096a001c0134021801a009c2db85bb0bfa17dc01e803f01d651a45338805102e4aec31f86ae800f1974006802725061a4c40291d725a655fcae589e88007009c001804b06c20034bfe80eb000e013c01d8699100a4aec0108161064e16a4006802701da2814a2689e88077009c01d948e809f00944fc4007804e03ac1b097fd001a009400c85a9000e31dc62487871529001e255800d004e0c9c0b08539250e203ca28803b000d000e006804b2ffa009c052802501220cf453387bd0ab6013c02d8bd30006403a027c1e502ce18e407485388007000c5fc404b801a009c0258a2f194a00640759295007e17dc32c94330476201460292bb07aa592a025c00d004e012c075832c80970034013817d01fd00fe0128c91187e000c66c403d804a00fc587400d806e015c5f4803d009e20343ec97fd18b6014464a80250c9208ac95f862105d616a4ad28171001a01340f381f503e500f65c68cbd06b232f40288c95004e00f4590865d009620148eb924e807b015c5f480ad0079015e5c6804f100a289c9a28aa880a301440128649096a16a41754051afc22fa45c68027197a0414507404b804a1924013936d0d2a32cc2fe804a809f0094324802726da5294659804b800630b201fcaf700062cb201dc00328e5009601280270cb600ec01f8cbd01d61a5c40291d7144e084a01fc027004a0be432d81e500a100eebfe802701d6524c40292bb0076013c5c6403b804e5ff40128d072fc232541a58c52804b009c075803f004e196c0128be92ffa1a5c5e298a51009009601f803b02c2009c32d94b32b4a009414386970b72202c402863d257612bc97797fd2fc22c0c25792ef19da314c3378b6c807f00ec0b080270cb61a5c40292bb007e012a02ac46f2afd00fe8eb92bb2f720064517887d06ba4b4cabf803f24b222c42378211238a2f4409e9364807f00fcc54804f895e4bbc5b6404b804e196c5f48c05095e4bbcaef8101178a11bc5ef403b804e196c01d8697100a475c012803f8c8232f2012c027004a5f84a1d8c948077009c32d8697100a4aeca464025804e035c55894b9100a475c1a285ff03920bec6678cad007e318c2378b97325e331a010c53b2c9610146294003a76e000c01d804b0bba100410d81dd004a00841d0809709da050402796a7273e1912027c44917960384322404b800600ec04b81128043008401dc0030c0a3644078403781d6009a010c0030982009c01b94df00420d0407b4037a76e50a401b85a100762aa455f8a8b048e2a7a01dc003276e50a401b85a100762c5c5908b31048e2c0a01dc03b08024edc001905b039a0434013865d0bfe1a3c1ee91f30956202c39f82af05122db4ad68b8c807750a40018037276e1684013803b009627145728bdf14d62f14401865d0469012ea14810d000600dc9db85a1080207340138683009617fc112804f162e2c845988b030ac6185440184050fbd013e2ff810d0802073432e828b1855012e0138a45157e2a2c54f865d05160abc986880280772534195832f1489000e01b84010076011405b800309b20b0c3e6868d021e3752001c0db006e4edca14955f000600dc346810f2621000e01d8003009610040ec93b704360e8402784e9041615ac39a814101520252027c7fd008a00ec20081d9009a02a436880a31181012e20081d907421814388831308da0a5c25c81030215000e022803b006e4edc30283f90876036c7ac8003009e1d34025404f8d1a043c6b74003a76e0fe402280db094e03847ac8037087610a401d80b7000610042ed804f09a219c439a8240809f177c20081d903de0274027855503421ae42c7404f81460c02025c0a3022d011620081d9276e086c1d08605008a561427684b9009e4b0c22780e70281011620081d9276e086c08e811f009e08fa01dd429006e4edc06d955f0d1e10040ec83a10c0a01d42d4804f045e10e401d82bd0226134433e80ad0d721aeca25403b88020764a148037276e036caaf80750b5616a40b88252806f00dc347839b006e1a3c25a83a12d26159c2b8813700ea073c14c93c1038e1ae40564037806e12d41d084012d26110c34680270032074401d89b114a628ba01bc4b50742100401b87cd2d2500de1d08605016e1fb420091fd09de10049db821b0742130429596930ffa047c16082c3009636cc6e28dcd1b1e033401b814b07be011425e402780ae02340138061015a07c402e801900f20d6401ec35d2f72419c0c49190804f5f8403c807b007a03d4030808d06c2026cbfe807100ae101400c98c90b521ecc95d87bb277a009c03a8327096e0a740b8802f0c424afc006845d03ea) (q (ReplayFast.packedGroup 5 0x471482b856909c6130408c8e61003e3ad2018c01b2106415c191887e805b003c013867f14760042013c68d05ee192a010c68d0cfa00843254011afae00042a880390cfa00bc09740018002003c0aa81b701ba48f400b8268800300640168001004e002a000c00f02aa0064b3f83bd06ce0ad4689868d000a057c00a852711f200442248000805b003c0aa81b701ba59fc1de83670032344c91e802d0d1a15a422683632fae421cb07800103ea012434d402d801e0554056867d008214ac2b4808b1c25003e0078019004f5d3400a400f80160014078868d001e00442a88039004e59fc1de818901f2038c98282cd0b0e1ae41334027a13e13e4ac14011afae002a007c00b2fae006c045800b000a03c400782c705960bcc019802f0d7219cc9db81df03825cf2007c00b01160bdc00d800501e219541c9800f059a19fc10d8310801f002c00280f10116006c17b8d0f01be0e7432a80c90da2474401880bd11dd001e001809106ba00dc003803d0122001401680eb04560eac06a80b102c20f44068834f0096260c9f389fd0022003c0228a24800f00f404880272e4605c40b0887d007e0c7401b85a1000a00b41d580d507a212c4068834f070e012c51280070b46202c51589b50f3e1874337941c809700f404880050756199c036941f08c5009e048802d0526009c01b403fa3c2024201ec091006e00b401e84b50b52009a01ec02d007a022c067403d806e00b40834037806e0314042402d805a0242012c729004a22c201dc039015900de0028090805f1af40564025804a4872016c005015900961e1819c80430bdc33e401786ba024a009c0eb214a3c6c432400f84fa03ac9b6880d0cb2023c2e195d2801702b4019400586be08ac95f8621000a003cbfe83db00150016007801306c200ec18e86212b4a0012009c025257d003e95f802f004a4afc017818900060d7c0108233251a188400b802d002619fcbf2819b0fba067c01884492ffa501475d9083211641e40078f7a805f08ac1af80b0805b10941af8021002e08ac310802f01f602d451d9735021209cc9188037005a0b640df84bf0802657a01bc171021200dc026940b089100762f8848d100d002e0178021063a000c01f804b0236201495d801d001609f40378a85252a2a0a00ecc59181a4e94626400b8006046c40292bb101a1ee401f802f00420074c4b800b0b822a143f58a82803b000c08d8805257600fc017816d1816592c0b097b9007a028400e8b508017000c08d880d0f721cc418e98970b863ca4005404b800600fc0298081092600f201fc02f00420c7401e8003051e123424580b918521e1c0b6403d8942) (ReplayFast.packedGroup 4 0x1942e94013a1323c5c7c081a1088a0d648334011a62206246ba400f801a1ab4056800b0002033c045872b0011003600080110002002c00780ad002a006402c800d063a34ac40292bb101a1cc427781610e5616a40b880cb095601a400980b31eca14f40dc804301e61fec20584092f35005600a808302c20c7400c830f05ca0dbc3b091eb2f3a01f418480cb23190056041835500fa006406580ce801f002c000800f000a02b4044807f002a01f4186801902de05c402c805f10720ca413e806b00c600d41dd840d0c6a5cbc03b8024802b003c002808300fe0584000831d2f3a1d64943964d00b10016002800c801f00040078011800a028a007c1c9000202b42f8831d0d32201451392bb02c2016400e964b170e315cbce8be302de05c44589259077608445e8972f00ee034c206802480170004b5a800b001a0014056867c801b028c000400bad960004053804100764252000c001001e0044005868f000a00340f1815e801b055c10681bb001a07aa005c00f0022000407882b5002a002c34683dd02be136482b40118002003c008800b015a044418f904b020e3a6c1918365013e419c12a942480235f5c0168005001e0084013867f2ffa0044b09868d0002154401786b92bfe06ac135873b2ad213e401582491d725c240188419002a))) (q (ReplayFast.packedGroup 3 0x423c78b98cb0086080c6a3400d8002002c00c800f000a02b400980110caa19ec33e83fb0cae13441649395001a4d5a009c655002619ec33e8657212a428406382c880270afc84a9829214100460078005000212d404580ad019d0036002800b00025a9c00b81b10356054c09e80290046463c05580af021e0782005c011001a1ab4056800b2129004600686ad015a002c0c491be8017022c00584d1001f03ec000400b801a1ab4056801900020ac4007800b0cf219f400d929705ea004403982ef008d00460078019001a1ab4056867d05ea5b44000800b056219e494b801b09820a7c00884a90026061c0c2967f3052) (q (ReplayFast.packedGroup 1 0x6414f800b000202b4009801b001a0afc15e8151002a60a4239808b032a0c9c0044015a6ae110421d96fd1f22422401a8677093223c47e78f81203e) (ReplayFast.packedGroup 0 0x3800300220294007864d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39847 : (runProg 6 (evenMask 217) (s39847,get4 s39847 0) p39847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  intro h16 h32 h46 h47 h64 h78 h79 h86 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39847 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R Z7385 u47 47),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R (R Z4869 u78 78) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1877 53),Z5580,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),Z6666,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z175,(R Z4186 u86 86),(R Z7474 u16 16),Z175⟩,⟨(R u32 Z1202 32),(R Z5137 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2027,(R Z5769 u112 112),Z2027,Z2027⟩,⟨(R u124 (R Z3103 u123 123) 124),Z6854,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4546,(R Z7657 u47 47),(R u65 Z424 65)⟩,⟨Z1471,(R Z5366 u112 112),Z1471,Z1471⟩,⟨Z2219,Z6022,Z2219,Z2219⟩,⟨Z3417,(R Z7068 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4766 u78 78) u86 86),(R Z7783 u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5476 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6378,Z2602,Z2602⟩,⟨Z3672,(R (R Z7201 u16 16) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3977 u78 78) u86 86),(R Z7411 u16 16),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R Z4890 u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,Z5674,Z1947,Z1947⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6727 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z248,(R Z4322 u91 91),Z7502,Z248⟩,⟨Z1299,(R Z5164 u86 86),Z1299,Z1299⟩,⟨(R (R Z2077 u112 112) u120 120),Z5806,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3200,(R Z6898 u47 47),Z3200,Z3200⟩⟩,⟨⟨(R Z487 u78 78),Z4614,Z7688,(R Z487 u78 78)⟩,⟨(R u32 Z1502 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2249,Z6126,Z2249,Z2249⟩,⟨Z3493,Z7089,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4801 u78 78) u91 91),(R Z7822 u64 64),(R u79 Z747 79)⟩,⟨Z1755,(R Z5498 u91 91),Z1755,Z1755⟩,⟨Z2666,Z6462,Z2666,Z2666⟩,⟨Z3722,Z7255,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4020 u78 78) u109 109),(R Z7438 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R Z5082 u86 86),Z1093,Z1093⟩,⟨Z1968,Z5707,Z1968,Z1968⟩,⟨(R u57 Z2922 57),(R Z6782 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4378,(R Z7553 u46 46),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1328,(R Z5186 u86 86),Z1328,Z1328⟩,⟨Z2136,(R (R Z5839 u112 112) u120 120),Z2136,Z2136⟩,⟨(R Z3259 u123 123),Z6964,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4665 u112 112),(R Z7722 u64 64),(R u4 Z548 4)⟩,⟨Z1518,(R Z5422 u91 91),Z1518,Z1518⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6222 u47 47),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3568,Z7132,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4819 u78 78) u112 112),(R (R Z7851 u46 46) u64 64),(R u65 Z843 65)⟩,⟨Z1802,(R Z5535 u112 112),Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z6536,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3761,(R Z7295 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4143 u86 86),(R Z7456 u16 16),(R u4 Z158 4)⟩,⟨(R u87 Z1172 87),(R Z5106 u86 86),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2005,(R Z5732 u112 112),Z2005,Z2005⟩,⟨(R u57 Z2955 57),(R Z6826 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4472,(R (R Z7631 u47 47) u64 64),(R u68 Z367 68)⟩,⟨Z1364,(R Z5332 u109 109),Z1364,Z1364⟩,⟨Z2177,(R Z5871 u120 120),Z2177,Z2177⟩,⟨Z3353,(R Z7018 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4714 u120 120),(R Z7747 u64 64),Z599⟩,⟨(R u79 Z1595 79),(R Z5453 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6318 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3615,(R (R Z7167 u46 46) u47 47),Z3615,Z3615⟩⟩,⟨⟨Z914,(R (R Z4851 u78 78) u109 109),Z914,Z914⟩,⟨(R u4 Z1834 4),Z5557,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6594,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3806,(R Z7349 u46 46),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7393 u46 46),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4875 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z5654,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6682,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z187 1),Z4270,(R (R Z7478 u16 16) u64 64),(R u1 Z187 1)⟩,⟨(R u57 Z1239 57),(R Z5142 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,Z5778,Z2032,Z2032⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6869,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4562 u112 112),(R Z7663 u46 46),(R u65 Z431 65)⟩,⟨Z1476,Z5373,Z1476,Z1476⟩,⟨Z2226,Z6038,Z2226,Z2226⟩,⟨Z3424,(R Z7072 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z735 79),(R Z4787 u78 78),(R Z7788 u47 47),(R u79 Z735 79)⟩,⟨Z1706,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1706,Z1706⟩,⟨(R Z2611 u122 122),(R Z6398 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3680,Z7228,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u78 78),(R (R Z7422 u16 16) u64 64),(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4896 u78 78),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1952,(R (R Z5680 u109 109) u112 112),Z1952,Z1952⟩,⟨Z2871,Z6738,Z2871,Z2871⟩⟩,⟨⟨Z258,(R (R Z4338 u91 91) u109 109),(R Z7511 u64 64),Z258⟩,⟨Z1308,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1308,Z1308⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5817 u109 109) u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3207 u122 122),Z6907,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4626 u109 109),(R Z7693 u46 46),(R Z492 u78 78)⟩,⟨Z1506,(R Z5401 u112 112),Z1506,Z1506⟩,⟨(R Z2267 u60 60),(R Z6154 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3501,Z7109,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z7831 u47 47) u64 64),(R u79 Z751 79)⟩,⟨Z1763,(R (R Z5505 u91 91) u120 120),Z1763,Z1763⟩,⟨(R Z2691 u60 60),(R Z6482 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3729,(R Z7264 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4036 u78 78) u120 120),(R Z7442 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R Z5087 u86 86),Z1100,Z1100⟩,⟨Z1972,(R Z5713 u120 120),Z1972,Z1972⟩,⟨(R u57 Z2929 57),(R (R Z6789 u16 16) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4386,Z7568,(R u79 Z322 79)⟩,⟨(R Z1338 u122 122),(R Z5316 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2152,(R Z5845 u112 112),Z2152,Z2152⟩,⟨(R u124 Z3291 124),(R Z6981 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4672 u112 112),(R Z7730 u47 47),(R u4 Z561 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5426 u91 91),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6270,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3575,(R Z7136 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R Z4824 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z5541,Z1813,Z1813⟩,⟨(R u53 Z2734 53),Z6548,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3776,(R (R Z7303 u16 16) u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4154 u86 86),(R Z7461 u16 16),(R u68 Z163 68)⟩,⟨(R u87 Z1176 87),(R Z5110 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2010,(R Z5739 u120 120),Z2010,Z2010⟩,⟨(R u57 Z3012 57),(R Z6835 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4490,(R Z7642 u64 64),(R u68 Z377 68)⟩,⟨Z1396,Z5339,Z1396,Z1396⟩,⟨(R Z2186 u122 122),Z5966,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3372,(R Z7026 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z4752 u78 78) u86 86),(R Z7755 u46 46),Z618⟩,⟨(R u32 Z1611 32),(R (R Z5457 u91 91) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6334 u16 16) u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3625,(R Z7172 u64 64),Z3625,Z3625⟩⟩,⟨⟨Z926,(R (R Z4855 u78 78) u120 120),Z926,Z926⟩,⟨(R u68 Z1848 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z6614 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3828,Z7356,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R Z7399 u16 16),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z5658,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4286 u112 112),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u65 Z207 65)⟩,⟨(R u57 Z1251 57),(R (R Z5149 u86 86) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2041,(R Z5785 u120 120),Z2041,Z2041⟩,⟨Z3158,(R Z6874 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z459,Z4582,(R Z7675 u47 47),Z459⟩,⟨Z1490,Z5381,Z1490,Z1490⟩,⟨(R Z2238 u123 123),Z6066,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3430,(R (R Z7078 u16 16) u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4791 u78 78) u109 109),(R (R Z7795 u47 47) u64 64),(R u79 Z739 79)⟩,⟨Z1735,(R (R Z5487 u91 91) u109 109),Z1735,Z1735⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3686,Z7242,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3994 u78 78),(R Z7428 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4903 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R Z5687 u112 112),Z1959,Z1959⟩,⟨(R Z2883 u64 64),(R Z6764 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4350 u91 91),Z7522,(R (R Z280 u78 78) u86 86)⟩,⟨Z1315,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1315,Z1315⟩,⟨(R u57 Z2095 57),(R (R Z5822 u109 109) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3233 u64 64),(R Z6934 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4635 u109 109) u120 120),(R Z7701 u46 46),(R Z515 u15 15)⟩,⟨Z1510,(R Z5408 u120 120),Z1510,Z1510⟩,⟨(R u124 Z2282 124),Z6170,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3531,(R Z7117 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R Z7837 u46 46) u47 47),(R u79 Z755 79)⟩,⟨Z1773,Z5523,Z1773,Z1773⟩,⟨(R u124 Z2706 124),Z6494,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3737,(R Z7280 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4046 u78 78),(R Z7446 u16 16),(R u4 Z149 4)⟩,⟨(R u87 Z1157 87),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1976,Z5720,Z1976,Z1976⟩,⟨(R u121 Z2942 121),Z6796,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4405 u120 120),Z7582,(R u4 Z340 4)⟩,⟨Z1346,(R (R Z5320 u91 91) u112 112),Z1346,Z1346⟩,⟨Z2163,(R Z5852 u112 112),Z2163,Z2163⟩,⟨Z3322,Z6992,Z3322,Z3322⟩⟩,⟨⟨(R u68 Z580 68),Z4686,Z7735,(R u68 Z580 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5443 u91 91),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u79 Z2446 79),Z6286,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3589,(R Z7144 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z879,(R (R Z4841 u78 78) u109 109),Z879,Z879⟩,⟨Z1817,Z5546,Z1817,Z1817⟩,⟨(R u117 Z2738 117),(R Z6554 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3783,Z7310,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4165 u86 86),(R Z7466 u16 16),(R u68 Z167 68)⟩,⟨(R u87 Z1180 87),(R Z5127 u86 86),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2014,(R Z5749 u120 120),Z2014,Z2014⟩,⟨(R u124 Z3095 124),Z6842,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z387,Z4518,Z7646,Z387⟩,⟨(R Z1418 u60 60),(R Z5355 u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2193,Z5986,Z2193,Z2193⟩,⟨Z3382,(R (R Z7035 u47 47) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4757 u78 78) u86 86),(R Z7762 u64 64),(R u79 Z639 79)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5463 u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2575,(R Z6342 u16 16),Z2575,Z2575⟩,⟨Z3637,(R Z7191 u16 16),Z3637,Z3637⟩⟩,⟨⟨(R u87 Z944 87),(R (R Z4860 u78 78) u109 109),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1857 68),(R Z5567 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z6638 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3832,(R Z7361 u64 64),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R Z7405 u16 16),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z5663,Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4310,(R (R (R Z7487 u16 16) u47 47) u64 64),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R Z5157 u86 86) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2050,(R Z5797 u112 112),Z2050,Z2050⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6882 u47 47) u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z466,(R Z4596 u112 112),(R (R Z7682 u46 46) u47 47),Z466⟩,⟨Z1498,Z5388,Z1498,Z1498⟩,⟨Z2242,(R Z6098 u64 64),Z2242,Z2242⟩,⟨Z3456,Z7083,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4795 u78 78) u120 120),(R (R Z7812 u46 46) u47 47),(R u79 Z743 79)⟩,⟨Z1744,(R (R Z5492 u91 91) u112 112),Z1744,Z1744⟩,⟨(R Z2660 u123 123),Z6453,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3710,Z7250,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4006 u78 78),(R (R Z7433 u16 16) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z5078 u86 86),Z1082,Z1082⟩,⟨Z1964,Z5697,Z1964,Z1964⟩,⟨(R u57 Z2917 57),(R Z6778 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4362 u91 91),Z7529,(R (R Z306 u15 15) u23 23)⟩,⟨Z1320,(R (R Z5179 u86 86) u120 120),Z1320,Z1320⟩,⟨(R u121 Z2119 121),(R Z5831 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3245,(R Z6940 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R u79 Z526 79),(R Z4647 u109 109),(R Z7709 u47 47),(R u79 Z526 79)⟩,⟨(R u32 Z1514 32),(R Z5414 u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6196,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3550,Z7126,Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z4815 u78 78),(R (R Z7845 u46 46) u64 64),Z811⟩,⟨Z1788,(R Z5528 u120 120),Z1788,Z1788⟩,⟨(R u53 Z2722 53),(R Z6518 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3756,(R (R Z7289 u46 46) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4130 u86 86) u91 91),(R (R Z7450 u16 16) u47 47),(R u4 Z154 4)⟩,⟨(R u87 Z1162 87),(R (R Z5101 u86 86) u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2001 u47 47),(R (R Z5725 u109 109) u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2951 57),Z6819,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4414,(R Z7615 u47 47),(R u4 Z353 4)⟩,⟨Z1352,Z5328,Z1352,Z1352⟩,⟨Z2169,(R Z5859 u120 120),Z2169,Z2169⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z587 68),(R Z4694 u120 120),(R Z7740 u64 64),(R u68 Z587 68)⟩,⟨(R u32 Z1560 32),(R (R Z5447 u91 91) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6306 u16 16),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3595,(R Z7159 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z899,(R Z4847 u78 78),Z899,Z899⟩,⟨(R u4 Z1827 4),(R Z5552 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z6565 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3789,(R Z7339 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4170 u86 86),(R (R Z7470 u16 16) u46 46),(R u68 Z171 68)⟩,⟨Z1195,(R (R Z5131 u86 86) u112 112),Z1195,Z1195⟩,⟨Z2022,(R (R Z5761 u109 109) u112 112),Z2022,Z2022⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z6847 u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4530,Z7650,(R u65 Z415 65)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨(R Z2212 u47 47),Z6006,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3390,(R Z7052 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z660,(R (R (R Z4761 u78 78) u86 86) u112 112),(R (R Z7767 u47 47) u64 64),Z660⟩,⟨(R u1 Z1663 1),(R Z5472 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2583,Z6358,Z2583,Z2583⟩,⟨Z3645,(R Z7197 u16 16),Z3645,Z3645⟩⟩,⟨⟨Z970,(R (R Z4864 u78 78) u120 120),Z970,Z970⟩,⟨(R u68 Z1863 68),(R Z5573 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),Z6654,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3840,(R Z7369 u64 64),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R Z7387 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4870 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R Z5582 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),(R Z6670 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4188 u86 86),(R (R Z7475 u16 16) u46 46),(R u1 Z176 1)⟩,⟨(R Z1205 u23 23),(R Z5139 u86 86),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2028,(R (R Z5770 u112 112) u120 120),Z2028,Z2028⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6855 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4548,Z7658,(R u65 Z427 65)⟩,⟨Z1472,(R Z5369 u120 120),Z1472,Z1472⟩,⟨Z2220,(R Z6026 u64 64),Z2220,Z2220⟩,⟨Z3418,(R Z7069 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4767 u78 78) u86 86),(R Z7784 u47 47),(R u79 Z732 79)⟩,⟨(R u65 Z1698 65),(R (R Z5477 u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),(R Z6386 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3674,Z7221,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3978 u78 78) u86 86),(R Z7413 u16 16),(R u65 Z28 65)⟩,⟨Z1023,(R Z4892 u78 78),Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R Z5676 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6730 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z249,(R Z4326 u91 91),(R Z7508 u46 46),Z249⟩,⟨Z1300,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1300,Z1300⟩,⟨(R Z2078 u112 112),(R Z5812 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3204,(R Z6900 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z488 u78 78),Z4618,Z7689,(R Z488 u78 78)⟩,⟨(R u32 Z1503 32),(R Z5395 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2253,Z6129,Z2253,Z2253⟩,⟨Z3495,(R Z7091 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4802 u78 78) u91 91),(R Z7824 u47 47),(R u79 Z748 79)⟩,⟨Z1760,(R (R Z5499 u91 91) u120 120),Z1760,Z1760⟩,⟨Z2667,Z6470,Z2667,Z2667⟩,⟨Z3725,(R Z7256 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4024 u78 78) u112 112),(R Z7439 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1095,(R Z5083 u86 86),Z1095,Z1095⟩,⟨Z1969,Z5708,Z1969,Z1969⟩,⟨(R u57 Z2926 57),(R Z6783 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4380,(R Z7556 u64 64),(R u79 Z316 79)⟩,⟨Z1331,(R (R Z5188 u86 86) u120 120),Z1331,Z1331⟩,⟨Z2140,(R Z5841 u112 112),Z2140,Z2140⟩,⟨(R Z3260 u123 123),(R Z6968 u47 47),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4666 u112 112),(R Z7724 u47 47),(R u4 Z554 4)⟩,⟨Z1519,(R (R Z5423 u91 91) u109 109),Z1519,Z1519⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6234 u16 16),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3569,(R Z7133 u46 46),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),(R Z4820 u78 78),(R (R Z7852 u47 47) u64 64),(R u65 Z845 65)⟩,⟨Z1803,Z5537,Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z6538,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3762,(R Z7296 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4148 u86 86),(R (R Z7457 u16 16) u46 46),(R u68 Z160 68)⟩,⟨(R u87 Z1173 87),(R (R Z5107 u86 86) u109 109),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2007,(R (R Z5734 u112 112) u120 120),Z2007,Z2007⟩,⟨(R u57 Z2956 57),(R Z6828 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4478,Z7633,(R u68 Z371 68)⟩,⟨Z1367,(R Z5333 u112 112),Z1367,Z1367⟩,⟨Z2180,Z5947,Z2180,Z2180⟩,⟨Z3355,(R Z7019 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z605,(R Z4718 u120 120),Z7748,Z605⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5454 u91 91),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6322 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3617,(R Z7168 u46 46),Z3617,Z3617⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4852 u78 78) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1836 4),Z5558,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3823,(R Z7350 u47 47),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R (R Z7394 u46 46) u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z5655 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,(R Z6686 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z192 1),Z4274,(R (R Z7479 u16 16) u46 46),(R u1 Z192 1)⟩,⟨(R u57 Z1242 57),(R (R Z5144 u86 86) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,(R Z5779 u120 120),Z2033,Z2033⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z436,(R Z4564 u112 112),(R Z7666 u64 64),Z436⟩,⟨Z1478,(R Z5374 u109 109),Z1478,Z1478⟩,⟨Z2230,(R Z6042 u16 16),Z2230,Z2230⟩,⟨Z3425,(R Z7073 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z736 79),(R Z4788 u78 78),(R (R Z7791 u46 46) u47 47),(R u79 Z736 79)⟩,⟨Z1712,(R (R Z5482 u91 91) u109 109),Z1712,Z1712⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3682,(R Z7235 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3988 u78 78),(R Z7423 u16 16),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4897 u78 78),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1954,(R Z5681 u109 109),Z1954,Z1954⟩,⟨Z2878,Z6740,Z2878,Z2878⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4340 u91 91) u109 109),Z7514,(R (R Z275 u78 78) u86 86)⟩,⟨Z1310,(R (R Z5170 u86 86) u109 109),Z1310,Z1310⟩,⟨Z2083,(R (R Z5818 u109 109) u112 112),Z2083,Z2083⟩,⟨(R Z3209 u122 122),(R Z6914 u47 47),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z493,(R Z4628 u109 109),Z7695,Z493⟩,⟨Z1507,(R Z5402 u112 112),Z1507,Z1507⟩,⟨(R u124 Z2271 124),(R Z6158 u47 47),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z7832 u64 64),(R u79 Z752 79)⟩,⟨Z1764,(R Z5508 u91 91),Z1764,Z1764⟩,⟨(R Z2692 u60 60),Z6486,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3732,(R Z7274 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4042 u78 78),(R (R Z7443 u16 16) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R Z5088 u86 86) u91 91),Z1101,Z1101⟩,⟨Z1973,Z5716,Z1973,Z1973⟩,⟨(R u121 Z2939 121),(R (R Z6790 u16 16) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4390 u109 109),(R Z7575 u47 47),(R u87 (R u79 Z327 79) 87)⟩,⟨(R Z1339 u122 122),(R Z5317 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2157 u46 46),(R Z5846 u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6982,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4674,(R (R Z7731 u47 47) u64 64),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5427 u91 91) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6274,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3581,Z7139,Z3581,Z3581⟩⟩,⟨⟨Z859,(R Z4825 u78 78),Z859,Z859⟩,⟨Z1814,Z5542,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6550,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3778,(R (R Z7304 u16 16) u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4157 u86 86) u109 109),(R Z7462 u16 16),(R u68 Z164 68)⟩,⟨(R u87 Z1177 87),(R (R Z5111 u86 86) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2011,(R Z5743 u120 120),Z2011,Z2011⟩,⟨(R u57 Z3013 57),(R Z6836 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4498 u120 120),Z7643,(R u68 Z378 68)⟩,⟨(R u32 Z1399 32),Z5352,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2187 u122 122),(R Z5970 u16 16),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3373,(R Z7028 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z7756 u47 47),(R Z620 u15 15)⟩,⟨(R u32 Z1617 32),(R Z5458 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6336 u16 16) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,Z7178,Z3632,Z3632⟩⟩,⟨⟨(R Z938 u23 23),(R Z4857 u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1851 68),(R Z5564 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R Z6618 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3829,Z7357,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7400 u16 16),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),(R Z5659 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4290,(R (R Z7484 u16 16) u46 46),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R (R Z5150 u86 86) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,(R (R Z5789 u109 109) u112 112),Z2044,Z2044⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6878 u46 46) u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z461,Z4586,(R Z7677 u64 64),Z461⟩,⟨Z1495,(R Z5382 u109 109),Z1495,Z1495⟩,⟨(R Z2239 u123 123),Z6070,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3441,(R (R Z7079 u16 16) u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4792 u78 78) u112 112),(R Z7799 u46 46),(R u79 Z740 79)⟩,⟨Z1736,(R (R Z5488 u91 91) u112 112),Z1736,Z1736⟩,⟨Z2639,(R Z6434 u46 46),Z2639,Z2639⟩,⟨Z3691,(R Z7245 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3996 u78 78),(R (R Z7430 u16 16) u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,(R Z5074 u86 86),Z1077,Z1077⟩,⟨Z1961,(R (R Z5689 u112 112) u120 120),Z1961,Z1961⟩,⟨(R Z2884 u64 64),Z6769,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z281,(R Z4352 u91 91),Z7525,Z281⟩,⟨Z1316,(R (R Z5176 u86 86) u112 112),Z1316,Z1316⟩,⟨(R u57 Z2097 57),(R (R Z5824 u109 109) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6935 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4636 u109 109) u120 120),Z7703,Z517⟩,⟨(R u32 Z1511 32),Z5410,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u124 Z2284 124),(R Z6174 u16 16),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3533,Z7118,Z3533,Z3533⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4811 u78 78) u91 91),(R (R Z7839 u46 46) u64 64),(R u79 Z756 79)⟩,⟨Z1779,(R Z5524 u109 109),Z1779,Z1779⟩,⟨(R u124 Z2707 124),Z6496,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3738,(R Z7282 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4047 u78 78),(R Z7447 u16 16),(R u4 Z151 4)⟩,⟨(R u87 Z1158 87),(R (R Z5096 u86 86) u91 91),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1977,(R Z5721 u120 120),Z1977,Z1977⟩,⟨(R u121 Z2943 121),Z6800,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4406 u120 120),Z7586,(R u4 Z341 4)⟩,⟨Z1347,(R (R Z5323 u91 91) u120 120),Z1347,Z1347⟩,⟨Z2164,(R Z5853 u120 120),Z2164,Z2164⟩,⟨Z3323,(R Z6997 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z581 68),Z4690,Z7736,(R u68 Z581 68)⟩,⟨Z1553,(R Z5444 u91 91),Z1553,Z1553⟩,⟨(R u79 Z2447 79),(R Z6294 u16 16),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3591,(R Z7149 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z882,(R (R Z4842 u78 78) u112 112),Z882,Z882⟩,⟨Z1818,(R Z5547 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z6556 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3784,Z7333,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4166 u86 86),(R (R Z7467 u16 16) u64 64),(R u68 Z168 68)⟩,⟨(R u87 Z1181 87),(R Z5128 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2016,Z5752,Z2016,Z2016⟩,⟨(R u124 Z3096 124),Z6843,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4520,Z7647,(R u1 Z389 1)⟩,⟨(R u124 Z1435 124),(R Z5356 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨Z3384,(R Z7036 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4758 u78 78) u86 86),(R (R Z7763 u46 46) u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5465 u91 91) u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2576,(R (R Z6346 u16 16) u64 64),Z2576,Z2576⟩,⟨Z3641,(R Z7192 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z4861 u78 78) u112 112),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1859 68),(R (R Z5568 u112 112) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z6642 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3833,Z7364,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R (R Z7407 u16 16) u46 46),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,(R Z5664 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2844 117),(R Z6710 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4312,(R (R Z7488 u16 16) u64 64),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R (R Z5158 u86 86) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R (R Z5798 u112 112) u120 120),Z2052,Z2052⟩,⟨(R Z3183 u46 46),(R Z6883 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z470,Z4598,(R (R Z7684 u46 46) u64 64),Z470⟩,⟨Z1499,Z5389,Z1499,Z1499⟩,⟨Z2243,(R Z6110 u16 16),Z2243,Z2243⟩,⟨Z3458,Z7084,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z4797 u78 78),(R (R Z7814 u46 46) u64 64),(R u79 Z744 79)⟩,⟨Z1746,(R (R Z5493 u91 91) u112 112),Z1746,Z1746⟩,⟨(R Z2661 u123 123),Z6454,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3713,Z7251,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4007 u78 78),(R Z7434 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R Z5079 u86 86),Z1087,Z1087⟩,⟨Z1965,(R Z5698 u120 120),Z1965,Z1965⟩,⟨(R u57 Z2918 57),(R Z6779 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4366 u91 91),(R Z7530 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨Z1322,(R Z5181 u86 86),Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R (R Z5833 u109 109) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3246,(R (R Z6942 u16 16) u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u79 Z532 79),(R Z4648 u109 109),(R Z7715 u47 47),(R u79 Z532 79)⟩,⟨(R u32 Z1515 32),Z5417,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6202,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3563,(R Z7127 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),(R Z4816 u78 78),(R (R Z7847 u47 47) u64 64),(R u1 Z814 1)⟩,⟨Z1789,Z5530,Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z6526,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3758,(R (R Z7291 u47 47) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4134 u86 86),(R Z7451 u16 16),(R u4 Z155 4)⟩,⟨(R u87 Z1163 87),(R Z5103 u86 86),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2002 u47 47),(R (R Z5728 u109 109) u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2952 57),Z6820,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4418,(R Z7620 u47 47),(R u68 Z361 68)⟩,⟨Z1355,Z5329,Z1355,Z1355⟩,⟨Z2171,(R Z5864 u120 120),Z2171,Z2171⟩,⟨Z3341,(R Z7006 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),(R Z4695 u120 120),Z7742,(R u68 Z589 68)⟩,⟨Z1566,(R Z5448 u91 91),Z1566,Z1566⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z6310 u16 16),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3596,(R Z7160 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z905,(R Z4848 u78 78),Z905,Z905⟩,⟨(R u4 Z1828 4),Z5553,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z6566 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3799,(R Z7340 u47 47),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4174 u86 86) u120 120),(R (R Z7471 u16 16) u47 47),(R u68 Z172 68)⟩,⟨(R u32 Z1196 32),(R Z5133 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2024,(R (R Z5764 u109 109) u120 120),Z2024,Z2024⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z6848,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R Z7651 u64 64),(R u65 Z418 65)⟩,⟨Z1464,Z5363,Z1464,Z1464⟩,⟨(R Z2215 u47 47),Z6010,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3412,(R Z7053 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z669,(R (R Z4762 u78 78) u86 86),(R Z7768 u64 64),Z669⟩,⟨Z1680,(R (R Z5473 u91 91) u109 109),Z1680,Z1680⟩,⟨Z2585,Z6362,Z2585,Z2585⟩,⟨Z3647,(R (R Z7198 u16 16) u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z973 4),(R Z4866 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z5576,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z6657 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3841,(R Z7382 u64 64),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R Z7388 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R Z4872 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R Z5583 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),(R Z6674 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4254 u91 91),(R (R Z7476 u16 16) u47 47),(R u1 Z180 1)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5140 u86 86) u109 109),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2029,(R Z5772 u112 112),Z2029,Z2029⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6865 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4550,(R Z7659 u64 64),(R u65 Z428 65)⟩,⟨Z1473,Z5371,Z1473,Z1473⟩,⟨Z2222,Z6030,Z2222,Z2222⟩,⟨Z3420,(R Z7070 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4784 u78 78) u91 91),Z7785,(R u79 Z733 79)⟩,⟨(R u65 Z1700 65),(R Z5479 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),(R Z6390 u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3675,(R Z7223 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3979 u78 78) u86 86),(R (R Z7419 u16 16) u46 46),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R Z4893 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1949 u46 46),Z5678,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2865,(R Z6733 u16 16),Z2865,Z2865⟩⟩,⟨⟨Z250,(R Z4330 u91 91),(R Z7509 u47 47),Z250⟩,⟨Z1302,(R (R Z5166 u86 86) u109 109),Z1302,Z1302⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5813 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3205 u122 122),(R Z6902 u16 16),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z490,(R (R Z4622 u109 109) u112 112),Z7691,Z490⟩,⟨(R u32 Z1504 32),(R Z5396 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2264,Z6130,Z2264,Z2264⟩,⟨Z3496,Z7107,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4803 u78 78) u91 91),(R (R Z7827 u46 46) u47 47),(R u79 Z749 79)⟩,⟨Z1761,(R Z5502 u91 91),Z1761,Z1761⟩,⟨Z2670,Z6474,Z2670,Z2670⟩,⟨Z3726,Z7259,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4026 u78 78),(R (R Z7440 u16 16) u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R (R Z5084 u86 86) u120 120),Z1097,Z1097⟩,⟨Z1970,(R Z5709 u109 109),Z1970,Z1970⟩,⟨(R u57 Z2927 57),(R Z6784 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u87 Z317 87),Z4382,(R (R Z7565 u47 47) u64 64),(R u87 Z317 87)⟩,⟨(R Z1336 u122 122),(R (R Z5189 u86 86) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2145,(R Z5842 u112 112),Z2145,Z2145⟩,⟨Z3261,Z6972,Z3261,Z3261⟩⟩,⟨⟨(R u4 Z555 4),(R Z4668 u112 112),(R (R Z7727 u46 46) u47 47),(R u4 Z555 4)⟩,⟨Z1520,(R (R Z5424 u91 91) u112 112),Z1520,Z1520⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6262,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3570,(R Z7134 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R Z4821 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5538 u120 120),Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z6540,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3763,(R Z7297 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4149 u86 86),(R (R Z7458 u16 16) u47 47),(R u68 Z161 68)⟩,⟨(R u87 Z1174 87),(R (R Z5108 u86 86) u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2008,(R Z5736 u112 112),Z2008,Z2008⟩,⟨(R u57 Z3010 57),Z6829,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4482 u109 109),(R Z7640 u47 47),(R u68 Z372 68)⟩,⟨Z1394,(R Z5336 u120 120),Z1394,Z1394⟩,⟨(R Z2183 u122 122),Z5954,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3357,(R Z7023 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z606,(R Z4720 u120 120),(R Z7751 u47 47),Z606⟩,⟨(R u32 Z1607 32),(R Z5455 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6326 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3619,(R (R Z7169 u46 46) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z916 u86 86),(R Z4853 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1837 4),(R (R Z5559 u109 109) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z6606,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3826,(R Z7352 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R (R Z7396 u47 47) u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z4877 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z5656 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2807 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4278,(R (R Z7480 u16 16) u47 47),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z5147 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2038,Z5782,Z2038,Z2038⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6871 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z440,Z4566,(R Z7672 u64 64),Z440⟩,⟨Z1479,(R Z5375 u112 112),Z1479,Z1479⟩,⟨Z2233,Z6054,Z2233,Z2233⟩,⟨Z3427,(R Z7076 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z737 79),(R Z4789 u78 78),(R (R Z7793 u46 46) u64 64),(R u79 Z737 79)⟩,⟨Z1729,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1729,Z1729⟩,⟨Z2623,Z6410,Z2623,Z2623⟩,⟨Z3683,(R Z7237 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3990 u78 78) u91 91),(R Z7424 u16 16),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4899 u78 78) u120 120),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1955,(R (R Z5683 u109 109) u120 120),Z1955,Z1955⟩,⟨(R Z2880 u64 64),Z6746,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4344 u91 91) u112 112),Z7516,(R Z276 u78 78)⟩,⟨Z1311,(R (R Z5171 u86 86) u109 109),Z1311,Z1311⟩,⟨(R u57 Z2086 57),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,(R Z6928 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z503,(R (R Z4633 u109 109) u120 120),(R Z7696 u64 64),Z503⟩,⟨Z1508,(R Z5404 u120 120),Z1508,Z1508⟩,⟨(R u124 Z2276 124),Z6162,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3505,Z7113,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4807 u78 78) u91 91),(R Z7833 u46 46),(R u79 Z753 79)⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R u124 Z2694 124),(R Z6490 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3733,(R Z7275 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4044 u78 78),(R Z7444 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R (R Z5090 u86 86) u91 91),Z1102,Z1102⟩,⟨Z1974,(R Z5718 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2940 121),(R Z6791 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z334,(R Z4392 u109 109),Z7576,Z334⟩,⟨(R Z1340 u122 122),(R Z5318 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2159 u46 46),(R (R Z5848 u112 112) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),Z4676,Z7733,(R u68 Z574 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5429 u91 91),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2444,(R Z6278 u46 46),Z2444,Z2444⟩,⟨Z3585,Z7140,Z3585,Z3585⟩⟩,⟨⟨Z864,(R Z4838 u78 78),Z864,Z864⟩,⟨Z1815,(R Z5543 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6552,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3780,(R Z7305 u16 16),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4158 u86 86) u109 109),(R Z7463 u16 16),(R u68 Z165 68)⟩,⟨(R u87 Z1178 87),(R Z5113 u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2012,Z5746,Z2012,Z2012⟩,⟨(R u57 Z3014 57),(R Z6838 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4510,Z7644,(R u68 Z379 68)⟩,⟨(R u32 Z1400 32),Z5353,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2188 u122 122),Z5974,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3375,(R (R Z7031 u46 46) u47 47),Z3375,Z3375⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4754 u78 78) u86 86),(R Z7758 u64 64),(R Z621 u15 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5460 u91 91) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6338 u16 16) u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R Z7187 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z940 u23 23),(R Z4858 u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1853 68),(R Z5565 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6622,Z2753,Z2753⟩,⟨Z3830,(R Z7358 u46 46),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7401 u16 16),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z5661,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R Z6702 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4298 u120 120),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),(R (R Z5153 u86 86) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2045,(R (R Z5792 u109 109) u120 120),Z2045,Z2045⟩,⟨(R Z3180 u64 64),(R Z6879 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z462,Z4588,(R Z7679 u47 47),Z462⟩,⟨Z1496,(R Z5383 u112 112),Z1496,Z1496⟩,⟨(R Z2240 u123 123),Z6078,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3446,(R Z7080 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z741 79),(R Z4793 u78 78),(R Z7805 u47 47),(R u79 Z741 79)⟩,⟨Z1738,(R (R Z5489 u91 91) u112 112),Z1738,Z1738⟩,⟨Z2645,(R Z6446 u64 64),Z2645,Z2645⟩,⟨Z3696,Z7248,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4002 u78 78),(R (R Z7431 u16 16) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R Z5076 u86 86),Z1079,Z1079⟩,⟨Z1962,(R Z5691 u112 112),Z1962,Z1962⟩,⟨(R Z2885 u64 64),Z6773,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4354 u91 91) u120 120),(R Z7527 u46 46),(R (R Z302 u15 15) u23 23)⟩,⟨Z1317,(R (R Z5177 u86 86) u112 112),Z1317,Z1317⟩,⟨(R u121 Z2112 121),(R Z5827 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6936 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4642 u109 109),(R Z7704 u64 64),(R Z518 u15 15)⟩,⟨(R u32 Z1512 32),Z5411,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2290 u112 112),Z6186,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3534,Z7122,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4812 u78 78) u91 91),(R (R Z7841 u47 47) u64 64),(R u79 Z757 79)⟩,⟨Z1782,(R Z5525 u112 112),Z1782,Z1782⟩,⟨(R Z2715 u120 120),Z6502,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3739,(R Z7284 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4048 u78 78),(R Z7448 u16 16),(R u4 Z152 4)⟩,⟨(R u87 Z1160 87),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨(R u121 Z2944 121),(R Z6803 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4407 u120 120),(R Z7596 u64 64),(R u4 Z346 4)⟩,⟨Z1349,(R Z5325 u91 91),Z1349,Z1349⟩,⟨Z2166,Z5856,Z2166,Z2166⟩,⟨Z3331,(R Z6998 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),Z4692,(R Z7737 u46 46),(R u68 Z583 68)⟩,⟨(R u32 Z1554 32),(R Z5445 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6298 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3593,(R Z7157 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z885,(R Z4843 u78 78),Z885,Z885⟩,⟨(R u4 Z1822 4),Z5550,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z6560 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3786,Z7334,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4167 u86 86),(R Z7468 u16 16),(R u68 Z169 68)⟩,⟨Z1182,(R Z5129 u86 86),Z1182,Z1182⟩,⟨Z2020,(R Z5754 u112 112),Z2020,Z2020⟩,⟨(R u124 Z3097 124),(R Z6844 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4522 u109 109),(R Z7648 u46 46),(R u1 Z392 1)⟩,⟨(R u124 Z1436 124),Z5357,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2199,Z5998,Z2199,Z2199⟩,⟨Z3385,(R Z7038 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z4759 u78 78) u86 86),(R (R Z7765 u46 46) u64 64),Z657⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5466 u91 91) u112 112),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2581,(R (R Z6348 u16 16) u64 64),Z2581,Z2581⟩,⟨Z3642,(R Z7195 u16 16),Z3642,Z3642⟩⟩,⟨⟨(R u87 Z956 87),(R Z4862 u78 78),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1860 68),(R Z5570 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6646,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3835,Z7365,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R Z7409 u16 16),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5672 u109 109),Z1937,Z1937⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6716 u16 16),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z225,(R Z4314 u91 91),(R Z7500 u64 64),Z225⟩,⟨(R Z1282 u91 91),(R Z5159 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2053,(R Z5800 u112 112),Z2053,Z2053⟩,⟨Z3198,(R Z6886 u16 16),Z3198,Z3198⟩⟩,⟨⟨Z476,(R Z4606 u120 120),(R (R Z7686 u47 47) u64 64),Z476⟩,⟨Z1500,(R (R Z5390 u109 109) u112 112),Z1500,Z1500⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨Z3489,Z7085,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z745 79),(R Z4798 u78 78),(R (R Z7816 u47 47) u64 64),(R u79 Z745 79)⟩,⟨Z1749,(R (R Z5495 u91 91) u120 120),Z1749,Z1749⟩,⟨(R Z2663 u123 123),Z6455,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3718,Z7252,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4008 u78 78),(R Z7435 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z5080 u86 86) u109 109),Z1088,Z1088⟩,⟨Z1966,(R Z5703 u120 120),Z1966,Z1966⟩,⟨(R u57 Z2920 57),(R Z6780 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4368 u91 91),(R Z7535 u46 46),(R u79 Z309 79)⟩,⟨Z1325,(R Z5182 u86 86),Z1325,Z1325⟩,⟨(R u121 Z2125 121),(R (R Z5834 u109 109) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3247,(R (R Z6943 u16 16) u47 47),Z3247,Z3247⟩⟩,⟨⟨(R Z543 u91 91),(R Z4650 u112 112),(R Z7719 u46 46),(R Z543 u91 91)⟩,⟨(R u32 Z1516 32),(R Z5419 u91 91),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2320 u46 46),Z6206,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3564,Z7128,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R Z4817 u78 78),(R (R Z7849 u46 46) u47 47),(R u1 Z817 1)⟩,⟨Z1790,Z5531,Z1790,Z1790⟩,⟨(R u53 Z2725 53),(R Z6530 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3759,(R Z7292 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4141 u86 86),(R (R Z7452 u16 16) u64 64),(R u4 Z156 4)⟩,⟨(R u87 Z1164 87),(R Z5104 u86 86),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2003 u47 47),(R Z5730 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2953 57),Z6824,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4420,(R Z7624 u47 47),(R u68 Z365 68)⟩,⟨Z1358,Z5330,Z1358,Z1358⟩,⟨Z2173,(R Z5865 u120 120),Z2173,Z2173⟩,⟨Z3351,(R Z7008 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),(R Z4696 u120 120),Z7743,(R u68 Z590 68)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R (R Z5450 u91 91) u120 120),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z6312 u16 16),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3613,(R Z7162 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z911 u86 86),(R Z4849 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),Z5554,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z6568 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3801,(R Z7342 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4175 u86 86) u120 120),(R Z7472 u16 16),(R u68 Z173 68)⟩,⟨(R u32 Z1197 32),(R (R Z5134 u86 86) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2025,(R Z5766 u109 109),Z2025,Z2025⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z6850,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4538 u120 120),Z7655,(R u65 Z421 65)⟩,⟨Z1469,Z5364,Z1469,Z1469⟩,⟨Z2216,(R Z6014 u46 46),Z2216,Z2216⟩,⟨Z3413,Z7066,Z3413,Z3413⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4763 u78 78) u86 86),(R Z7772 u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5474 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z6370,Z2598,Z2598⟩,⟨Z3651,(R (R Z7199 u16 16) u47 47),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z976 4),(R Z4867 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R Z5577 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z6658 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3854,Z7383,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R (R Z7392 u46 46) u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4874 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1887 53),Z5586,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2787 117),(R Z6678 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4266,(R Z7477 u16 16),(R u1 Z186 1)⟩,⟨Z1235,(R (R Z5141 u86 86) u112 112),Z1235,Z1235⟩,⟨Z2030,(R Z5773 u112 112),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4552,Z7661,(R u65 Z430 65)⟩,⟨Z1474,Z5372,Z1474,Z1474⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨Z3422,(R Z7071 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z734 79),(R Z4785 u78 78),(R Z7786 u64 64),(R u79 Z734 79)⟩,⟨(R u65 Z1703 65),(R Z5480 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),Z6394,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3677,(R Z7224 u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3980 u78 78) u86 86),(R (R Z7420 u16 16) u47 47),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R Z4894 u78 78) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1951,Z5679,Z1951,Z1951⟩,⟨Z2869,Z6734,Z2869,Z2869⟩⟩,⟨⟨Z251,(R Z4334 u91 91),Z7510,Z251⟩,⟨Z1305,(R (R Z5167 u86 86) u109 109),Z1305,Z1305⟩,⟨(R (R Z2081 u112 112) u120 120),Z5816,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3206 u122 122),Z6904,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4624 u109 109) u112 112),Z7692,(R Z491 u78 78)⟩,⟨Z1505,(R (R Z5399 u112 112) u120 120),Z1505,Z1505⟩,⟨(R Z2266 u60 60),Z6138,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3498,Z7108,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4804 u78 78) u91 91),(R (R Z7829 u46 46) u64 64),(R u79 Z750 79)⟩,⟨Z1762,(R (R Z5504 u91 91) u120 120),Z1762,Z1762⟩,⟨(R Z2690 u60 60),(R Z6478 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3727,(R Z7262 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4033 u78 78) u120 120),(R (R Z7441 u16 16) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R Z5086 u86 86),Z1098,Z1098⟩,⟨Z1971,(R Z5710 u112 112),Z1971,Z1971⟩,⟨(R u57 Z2928 57),(R Z6787 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4384,Z7567,(R u87 (R u79 Z321 79) 87)⟩,⟨(R Z1337 u122 122),(R Z5192 u86 86),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2151,(R (R Z5843 u112 112) u120 120),Z2151,Z2151⟩,⟨(R Z3263 u123 123),Z6976,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4670 u112 112),(R (R Z7729 u46 46) u64 64),(R u4 Z560 4)⟩,⟨Z1533,(R Z5425 u91 91),Z1533,Z1533⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6266,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3572,Z7135,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4822 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5540,Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6546,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3775,(R Z7301 u16 16),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4150 u86 86),(R (R Z7460 u16 16) u64 64),(R u68 Z162 68)⟩,⟨(R u87 Z1175 87),(R Z5109 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2009,(R Z5737 u112 112),Z2009,Z2009⟩,⟨(R u57 Z3011 57),Z6833,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4486 u112 112),Z7641,(R u68 Z373 68)⟩,⟨(R u32 Z1395 32),Z5338,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2185 u122 122),Z5958,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3359,(R Z7024 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z609,Z4730,(R Z7753 u64 64),Z609⟩,⟨(R u32 Z1608 32),(R (R Z5456 u91 91) u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6330 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R (R Z7171 u47 47) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z4854 u78 78),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z5561 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z6610,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3827,Z7353,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R Z7397 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5657,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2808 53),(R Z6694 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4282 u109 109),(R (R Z7482 u16 16) u64 64),(R u65 Z206 65)⟩,⟨(R u57 Z1250 57),(R Z5148 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2040,(R Z5784 u120 120),Z2040,Z2040⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z446,(R Z4574 u120 120),(R Z7674 u46 46),Z446⟩,⟨Z1481,(R Z5378 u120 120),Z1481,Z1481⟩,⟨(R Z2236 u123 123),Z6058,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3428,(R Z7077 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z738 79),(R Z4790 u78 78),(R Z7794 u47 47),(R u79 Z738 79)⟩,⟨Z1734,(R (R Z5486 u91 91) u109 109),Z1734,Z1734⟩,⟨Z2634,Z6412,Z2634,Z2634⟩,⟨Z3684,Z7238,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3992 u78 78) u91 91),(R Z7425 u16 16),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4900 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R Z5686 u109 109),Z1957,Z1957⟩,⟨(R Z2881 u64 64),Z6754,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4346 u91 91),Z7520,(R (R Z279 u78 78) u86 86)⟩,⟨Z1313,(R (R Z5172 u86 86) u112 112),Z1313,Z1313⟩,⟨(R u57 Z2089 57),(R (R Z5821 u109 109) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6931 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4634 u109 109) u120 120),Z7699,(R Z514 u15 15)⟩,⟨Z1509,Z5407,Z1509,Z1509⟩,⟨(R u124 Z2278 124),(R Z6166 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3527,(R Z7114 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4808 u78 78) u91 91),(R Z7834 u47 47),(R u79 Z754 79)⟩,⟨Z1770,Z5522,Z1770,Z1770⟩,⟨(R u124 Z2701 124),(R Z6492 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3735,(R Z7279 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4045 u78 78),(R Z7445 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1156 87),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,⟨(R u121 Z2941 121),(R (R Z6792 u16 16) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4398,Z7578,(R u4 Z335 4)⟩,⟨Z1344,(R (R Z5319 u91 91) u109 109),Z1344,Z1344⟩,⟨(R Z2161 u46 46),(R (R Z5849 u112 112) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,(R Z6989 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z577 68),(R Z4678 u120 120),Z7734,(R u68 Z577 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5430 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u79 Z2445 79),(R Z6282 u47 47),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3586,(R Z7141 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z877,(R Z4840 u78 78),Z877,Z877⟩,⟨Z1816,(R Z5544 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z6553 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3782,(R (R Z7306 u16 16) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4159 u86 86) u109 109),(R (R Z7464 u16 16) u46 46),(R u68 Z166 68)⟩,⟨(R u87 Z1179 87),(R Z5114 u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2013,(R Z5748 u120 120),Z2013,Z2013⟩,⟨(R u57 Z3015 57),Z6839,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z384,Z4514,Z7645,Z384⟩,⟨(R u32 Z1405 32),Z5354,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3376,(R (R Z7033 u46 46) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4756 u78 78) u86 86),(R Z7759 u46 46),(R u79 Z637 79)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5462 u91 91),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2560,(R (R Z6340 u16 16) u47 47),Z2560,Z2560⟩,⟨Z3635,(R Z7190 u16 16),Z3635,Z3635⟩⟩,⟨⟨Z941,(R Z4859 u78 78),Z941,Z941⟩,⟨(R u68 Z1854 68),(R Z5566 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R Z6626 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3831,(R Z7359 u47 47),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7402 u16 16),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1919 u109 109),Z5662,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2820 53),(R (R Z6705 u47 47) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4306,(R (R Z7486 u16 16) u47 47),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R Z5156 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,(R Z5795 u109 109),Z2047,Z2047⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6880 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z464,(R Z4594 u112 112),(R Z7681 u64 64),Z464⟩,⟨Z1497,(R Z5386 u120 120),Z1497,Z1497⟩,⟨(R Z2241 u123 123),(R Z6090 u47 47),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3451,(R (R Z7081 u16 16) u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R Z4794 u78 78),Z7806,(R u79 Z742 79)⟩,⟨Z1743,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1743,Z1743⟩,⟨Z2649,Z6450,Z2649,Z2649⟩,⟨Z3707,Z7249,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4005 u78 78),(R Z7432 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1081,(R Z5077 u86 86),Z1081,Z1081⟩,⟨Z1963,(R Z5692 u112 112),Z1963,Z1963⟩,⟨(R u57 Z2914 57),Z6777,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z4356 u91 91) u120 120),(R Z7528 u47 47),(R Z304 u23 23)⟩,⟨Z1319,(R Z5178 u86 86),Z1319,Z1319⟩,⟨(R u121 Z2117 121),(R (R Z5828 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3237 u47 47),(R Z6939 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z523,(R Z4646 u109 109),(R Z7708 u46 46),Z523⟩,⟨(R u32 Z1513 32),(R Z5413 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6194,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3547,(R Z7124 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4814 u78 78),(R Z7842 u64 64),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1787,Z5527,Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z6506,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3741,(R (R Z7287 u46 46) u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4126 u86 86),(R (R Z7449 u16 16) u46 46),(R u4 Z153 4)⟩,⟨(R u87 Z1161 87),(R (R Z5100 u86 86) u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z1998 u47 47),Z5724,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6805 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4408 u120 120),Z7599,(R u4 Z347 4)⟩,⟨Z1351,(R Z5326 u91 91),Z1351,Z1351⟩,⟨Z2167,(R Z5858 u120 120),Z2167,Z2167⟩,⟨Z3337,(R Z7000 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z586 68),(R Z4693 u120 120),Z7739,(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),(R (R Z5446 u91 91) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6302 u16 16),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3594,Z7158,Z3594,Z3594⟩⟩,⟨⟨Z887,(R (R Z4845 u78 78) u120 120),Z887,Z887⟩,⟨(R u4 Z1825 4),(R Z5551 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6562,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3787,Z7337,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4168 u86 86),(R Z7469 u16 16),(R u68 Z170 68)⟩,⟨(R u32 Z1193 32),(R (R Z5130 u86 86) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2021,(R Z5757 u120 120),Z2021,Z2021⟩,⟨(R u124 Z3098 124),(R Z6845 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4524 u109 109),(R Z7649 u47 47),(R u1 Z398 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5359 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2210 u47 47),Z6002,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3386,Z7043,Z3386,Z3386⟩⟩,⟨⟨Z658,(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z7766 u47 47),Z658⟩,⟨Z1659,(R (R Z5469 u91 91) u120 120),Z1659,Z1659⟩,⟨Z2582,Z6354,Z2582,Z2582⟩,⟨Z3644,(R Z7196 u16 16),Z3644,Z3644⟩⟩,⟨⟨(R Z967 u91 91),(R Z4863 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5571 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6650 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3837,(R Z7366 u46 46),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R (R Z7410 u16 16) u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z4889 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),(R Z5673 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2846 117),Z6721,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z228,(R Z4316 u91 91),Z7501,Z228⟩,⟨Z1288,(R (R Z5161 u86 86) u120 120),Z1288,Z1288⟩,⟨Z2060,(R Z5801 u112 112),Z2060,Z2060⟩,⟨Z3199,(R Z6897 u46 46),Z3199,Z3199⟩⟩,⟨⟨Z482,(R Z4608 u120 120),(R Z7687 u64 64),Z482⟩,⟨(R u32 Z1501 32),(R Z5391 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2247,Z6122,Z2247,Z2247⟩,⟨Z3491,Z7087,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4799 u78 78) u91 91),(R Z7820 u47 47),(R u79 Z746 79)⟩,⟨Z1750,(R Z5497 u91 91),Z1750,Z1750⟩,⟨(R Z2665 u123 123),Z6456,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3719,(R Z7253 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4014 u78 78),(R Z7436 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z5081 u86 86) u112 112),Z1090,Z1090⟩,⟨Z1967,(R Z5704 u120 120),Z1967,Z1967⟩,⟨(R u57 Z2921 57),(R Z6781 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u87 Z310 87),Z4374,(R Z7538 u64 64),(R u87 Z310 87)⟩,⟨Z1326,(R (R Z5183 u86 86) u120 120),Z1326,Z1326⟩,⟨(R Z2131 u109 109),(R Z5837 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3258 u123 123),(R (R Z6945 u16 16) u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z546,(R (R Z4660 u112 112) u120 120),(R Z7720 u47 47),Z546⟩,⟨Z1517,(R Z5421 u91 91),Z1517,Z1517⟩,⟨Z2391,(R Z6218 u46 46),Z2391,Z2391⟩,⟨Z3566,Z7131,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4818 u78 78) u109 109),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u65 Z840 65)⟩,⟨Z1796,Z5533,Z1796,Z1796⟩,⟨(R u53 Z2726 53),Z6534,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3760,(R Z7293 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4142 u86 86),(R Z7455 u16 16),(R u4 Z157 4)⟩,⟨(R u87 Z1165 87),(R Z5105 u86 86),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2004,(R Z5731 u109 109),Z2004,Z2004⟩,⟨(R u57 Z2954 57),(R Z6825 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4470,(R (R Z7627 u46 46) u47 47),(R u68 Z366 68)⟩,⟨Z1363,Z5331,Z1363,Z1363⟩,⟨Z2175,Z5868,Z2175,Z2175⟩,⟨Z3352,(R Z7013 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),Z4706,(R Z7744 u46 46),(R u68 Z592 68)⟩,⟨(R u87 Z1594 87),(R Z5452 u91 91),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2507,(R Z6314 u16 16),Z2507,Z2507⟩,⟨Z3614,(R Z7163 u46 46),Z3614,Z3614⟩⟩,⟨⟨(R Z913 u86 86),(R Z4850 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),(R Z5555 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6570,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3803,Z7343,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4182 u86 86),(R (R Z7473 u16 16) u64 64),(R u68 Z174 68)⟩,⟨(R u32 Z1200 32),(R Z5136 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2026,(R Z5767 u109 109),Z2026,Z2026⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z6852 u46 46),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4540 u120 120),(R Z7656 u46 46),(R u65 Z422 65)⟩,⟨Z1470,(R Z5365 u109 109),Z1470,Z1470⟩,⟨Z2217,(R Z6018 u47 47),Z2217,Z2217⟩,⟨Z3415,(R Z7067 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R (R Z4764 u78 78) u86 86) u120 120),(R Z7779 u47 47),(R (R Z676 u16 16) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5475 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z6374,Z2599,Z2599⟩,⟨Z3671,(R Z7200 u16 16),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4868 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z5579,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R Z6662 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3861,(R Z7384 u46 46),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39847 ok39847)
