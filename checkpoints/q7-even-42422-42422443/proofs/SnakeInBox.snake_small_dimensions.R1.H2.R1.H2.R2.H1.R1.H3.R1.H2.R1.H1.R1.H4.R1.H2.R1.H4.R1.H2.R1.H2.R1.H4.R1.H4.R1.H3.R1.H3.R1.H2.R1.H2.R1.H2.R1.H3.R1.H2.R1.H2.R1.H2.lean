import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s29559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16912908421) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 1080977172749746254) (lf 3825606697) (lf 3825606697)) (node (lf 122609573945543) (lf 1022425978070679588) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510795824) (lf 999906879482658838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812045835) (lf 1035947767908483077) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026295952) (lf 1144026463994642508) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110882003) (lf 138003609256028) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023641) (lf 7969822190140798730272) (lf 2023641) (lf 2023641))) (node (node (lf 12013723795) (lf 8855401021365870575662) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1135033564565127258) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612375) (lf 999881590177972238) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211543) (lf 7969930285327948841008) (lf 3211543) (lf 3211543))) (node (node (lf 14832377997) (lf 1144039661758300260) (lf 14832377997) (lf 14832377997)) (node (lf 7047159881) (lf 1130491477332590612) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 7969714097152671875092) (lf 909421) (lf 909421)) (lf 3473761))) (node (node (node (lf 1204363) (lf 125356808904804) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 119859250462810) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 1022418282294476848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8892402629997261095088) (lf 7305631313796454940698) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13758472331) (lf 139647037456480) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 1144027563506270286) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 999883789067042828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549869) (lf 8560172043696106668064) (lf 16980549869) (lf 16980549869))) (node (node (lf 84023517546404981246148614) (lf 100067638411318) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 1135039062794436708) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 8117288046444081840142) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 999917876880801848) (lf 3457327) (lf 3457327))) (node (node (lf 794657) (lf 918834385984782390) (lf 794657) (lf 794657)) (node (lf 13758980291) (lf 1022408384944848918) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 999913476418306068) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 122887) (lf 1080976069681348684) (lf 122887) (lf 122887)) (node (lf 105015240155307) (lf 138553901662310) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595473) (lf 1044959920468590648) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056419) (lf 1044939577490210842) (lf 2056419) (lf 2056419))) (node (node (lf 927837190347636870) (lf 139654889250942) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015777091735) (lf 16912220244) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 8117360102938608271372) (lf 1794139) (lf 1794139)) (node (lf 9408965512754617893054) (lf 855780697229885476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825475609) (lf 981896881033134156) (lf 3825475609) (lf 3825475609)) (node (lf 1026932878448541828) (lf 1022413881831981068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 122058542530574) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342663) (lf 7969930296323065118788) (lf 3342663) (lf 3342663))) (node (node (lf 125906229469349) (lf 1135024766056054838) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114947140) (lf 124807321698330) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980517101) (lf 7305631311597431685142) (lf 16980517101) (lf 16980517101)) (lf 3473791))) (node (node (node (lf 1253511) (lf 125353386082388) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 1144026463994544204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 124809469526084) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 8117315077937450762272) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1144016571611463726) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 1144031961552781398) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675210) (lf 5534689832924518449166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 855785096081768496) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 139650057355348) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 1022405085873045518) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 855766402504769556) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359063) (lf 1044957173837004888) (lf 3359063) (lf 3359063))) (node (node (lf 127005338427555) (lf 1135039059707428918) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 138001461280800) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 7674638250666331865110) (lf 7449731119) (lf 7449731119)) (lf 1080959577141149742)))) (node (node (node (node (lf 286731) (lf 139650057429118) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 12483035220) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967695) (lf 1044959919126413348) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194289) (lf 999913476552523798) (lf 16175194289) (lf 16175194289))) (node (node (lf 11476770955) (lf 138553095921754) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 1135039061183823948) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 7674485122781442850828) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007225) (lf 882809991307231264) (lf 2007225) (lf 2007225))) (node (node (lf 7748434236364146507923) (lf 1135026964542472238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833775) (lf 1144052858447970394) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610177982670) (lf 7231817309306648477710) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490079) (lf 999917876343930928) (lf 3490079) (lf 3490079))) (node (node (lf 120957017735316) (lf 138554572701808) (lf 120957017735316) (lf 120957017735316)) (node (lf 15638012103) (lf 124807321649172) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 7231862348601457147924) (lf 909387) (lf 909387)) (lf 3391845))) (node (node (node (lf 1597587) (lf 16912957573) (lf 1597587) (lf 1597587)) (node (lf 401451) (lf 138553096355930) (lf 401451) (lf 401451)) (node (lf 62128917192783) (lf 1022424879364341808) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 6493992588950267789338) (lf 974931) (lf 974931))) (node (node (lf 3154255887) (lf 1144039658738401380) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319140) (lf 1135039061318041678) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061472918) (lf 855771899526119436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 8117504229121800667168) (lf 2089087) (lf 2089087))) (node (node (lf 963853893275631750) (lf 113262181384270) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624729795) (lf 9372026979807314968678) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 999889286759481358) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 990899682912469060) (lf 3277113) (lf 3277113))) (node (node (lf 2886000675) (lf 1135019268497834038) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 1022425977131155478) (lf 14698537163) (lf 14698537163)) (node (lf 2056395) (lf 855768601662275606) (lf 2056395) (lf 2056395)) (lf 3391859))) (node (node (node (lf 1171591) (lf 1144026464598868044) (lf 1171591) (lf 1171591)) (node (lf 105015240155279) (lf 139654889685118) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 138002669486160) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 1044957169676255258) (lf 1859763) (lf 1859763))) (node (node (lf 3288473615) (lf 918833291707645998) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841255) (lf 138553900974164) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 7674674273965792755724) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072817) (lf 972881984123240484) (lf 2072817) (lf 2072817))) (node (node (lf 10805780631) (lf 1080976072835465292) (lf 10805780631) (lf 10805780631)) (node (lf 56630687883331) (lf 1022425976460066828) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 999906878945787918) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 8560262135479863541828) (lf 3359055) (lf 3359055))) (node (node (lf 1026919682161262724) (lf 9371927874227233570870) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 1022435873004388378) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 999887088273063958) (lf 16980484301) (lf 16980484301)) (lf 16912539653))) (node (node (node (lf 1253509) (lf 131950455947348) (lf 1253509) (lf 1253509)) (node (lf 401455) (lf 1135024767532449868) (lf 401455) (lf 401455)) (node (lf 51133264076869) (lf 124809469542470) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 855780696961450016) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 918829987938271278) (lf 14027071633) (lf 14027071633)) (node (lf 12416639145) (lf 1135039061854912598) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 7674512145478718750734) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 8560118009296671146032) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 119858847809626) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093574) (lf 1022418280012775438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282160193960214593576) (lf 8559964871516177481748) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3227993)) (node (node (lf 8486285992611741450374) (lf 112162668970060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8117504253868195217548) (lf 1022435873407041568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 855785094336938006) (lf 16175194287) (lf 16175194287)) (lf 112162266718284)))) (node (node (node (node (lf 548899) (lf 138550680002614) (lf 548899) (lf 548899)) (node (lf 12416524453) (lf 16912957524) (lf 12416524453) (lf 12416524453)) (node (lf 122609439662223) (lf 1130504672680280102) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856689) (lf 999920073622388758) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624270987) (lf 125353386082400) (lf 13624270987) (lf 13624270987)) (node (lf 12282388643) (lf 138552290213966) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 7674512144379207122956) (lf 135804250415255) (lf 135804250415255)) (node (lf 15638143161) (lf 990896382364319776) (lf 15638143161) (lf 15638143161))) (node (node (lf 12147925139) (lf 1144009971320225838) (lf 12147925139) (lf 12147925139)) (node (lf 139650796044462) (lf 1080990361923141728) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555800657) (lf 8559982882616152113166) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260709) (lf 122058542874680) (lf 3260709) (lf 3260709))) (node (node (lf 2214813719) (lf 102266795884598) (lf 2214813719) (lf 2214813719)) (node (lf 14564335817) (lf 1022431474555158548) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 7231952420594004721684) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178857))) (node (node (node (lf 172037) (lf 927853682484691020) (lf 172037) (lf 172037)) (node (lf 401421) (lf 131953878499424) (lf 401421) (lf 401421)) (node (lf 62128917192721) (lf 1022438073504071728) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056437) (lf 999895884634652698) (lf 2056437) (lf 2056437))) (node (node (lf 5301985295) (lf 138553901244518) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296204436) (lf 1080981565829988436) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287332425) (lf 8117288045344570212364) (lf 53332287332425) (lf 53332287332425)) (node (lf 210015244730478) (lf 999917875270189088) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 1253401) (lf 12483723360) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 1022398488668962828) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 7674638246268285353998) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 990906279982235728) (lf 3506497) (lf 3506497))) (node (node (lf 11476983971) (lf 981884780365381686) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 122055857823766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 999883789738131478) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 139269) (lf 113258758144078) (lf 139269) (lf 139269)) (node (lf 96218744414351) (lf 1135020369485873228) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823225868432) (lf 15235530942) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564565) (lf 7674584212968361459744) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435957261) (lf 918836590242529326) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 139654889193556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 990896381022142476) (lf 122610379350171) (lf 122610379350171)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023))) (node (node (lf 12416393365) (lf 113261778042958) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821732469624815622) (lf 1022438071088152588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 999913476015652878) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539279) (lf 999917877820325958) (lf 3539279) (lf 3539279))) (node (node (lf 56628003266595) (lf 138550679699510) (lf 56628003266595) (lf 56628003266595)) (node (lf 121509793849485) (lf 1022407286104293408) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 7969732112650693017622) (lf 8523751535) (lf 8523751535)) (lf 927837189810274350))) (node (node (node (lf 1384593) (lf 139647037456468) (lf 1384593) (lf 1384593)) (node (lf 925745) (lf 8486484170782192386124) (lf 925745) (lf 925745)) (node (lf 102762974726248130400632900) (lf 124809469624400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 7969786161343779700768) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 927837187193028654) (lf 1543675923) (lf 1543675923)) (node (lf 833265998702641304) (lf 1035947767908532314) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398294605) (lf 6493929531958414721038) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211535) (lf 990896383438061616) (lf 3211535) (lf 3211535))) (node (node (lf 10805797013) (lf 138553096306778) (lf 10805797013) (lf 10805797013)) (node (lf 5436416071) (lf 1022431474152505358) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 6051252713483388846100) (lf 15638257865) (lf 15638257865)) (lf 3440987)) (node (node (lf 1384489) (lf 1026932877709574220) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 124809469231136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 882809990636142614) (lf 17114718415) (lf 17114718415)) (lf 119858848112730)))) (node (node (node (node (lf 1138823) (lf 113262181015630) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1035945574522470486) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1022425978204897318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145169) (lf 6493974574551758274586) (lf 16175145169) (lf 16175145169))) (node (node (lf 1155085) (lf 131950455947360) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 8486484171881704013902) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 7231799293808627335180) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 7674728328156437577760) (lf 2072827) (lf 2072827))) (node (node (lf 5838675991) (lf 1135039059170557998) (lf 5838675991) (lf 5838675991)) (node (lf 401441) (lf 1144046255204073568) (lf 401441) (lf 401441)) (node (lf 1585320401323098192) (lf 855771899660337166) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 8117450199120411656248) (lf 3326247) (lf 3326247))) (node (node (lf 157232310468630) (lf 138550948839478) (lf 157232310468630) (lf 157232310468630)) (node (lf 5302231115) (lf 1044959918052671508) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 972881983049498644) (lf 1941707) (lf 1941707)) (lf 3391851))) (node (node (node (lf 1220741) (lf 112159246516300) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 1080989267377651812) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 1022424879901212728) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056439) (lf 936853186433122330) (lf 2056439) (lf 2056439))) (node (node (lf 783705509597364358) (lf 138554572333168) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091763) (lf 138553095569492) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210304249880) (lf 999889286625263628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114718431) (lf 6494001601647080685604) (lf 17114718431) (lf 17114718431))) (node (node (lf 5972893719) (lf 139650460450942) (lf 5972893719) (lf 5972893719)) (node (lf 125907840344261) (lf 1022405085738827788) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132901) (lf 882809990099271694) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 122060556189788) (lf 3162439) (lf 3162439))) (node (node (lf 6778298403) (lf 1144014369366638646) (lf 6778298403) (lf 6778298403)) (node (lf 44535388872717) (lf 1022405086678351898) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 6493974572352735019030) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 598041) (lf 138552290615374) (lf 598041) (lf 598041)) (node (lf 131404458745999) (lf 1026932871938080844) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 1022425980218163268) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 6494001599448057430048) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 981886985025830958) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 9371927891819419615318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 8560172032700990390284) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 122058542727206) (lf 3178761) (lf 3178761))) (node (node (lf 14564139161) (lf 12080382036) (lf 14564139161) (lf 14564139161)) (node (lf 127007486189767) (lf 1044959917515800588) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 5682272796012252938260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 8560262142076933308496) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120682653817520134) (lf 9371972910223507357750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960662733) (lf 1130500274231050272) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 999890386807996438) (lf 7449927759) (lf 7449927759)) (lf 1035923580867362862))) (node (node (node (lf 1646761) (lf 1080981567373705302) (lf 1646761) (lf 1646761)) (node (lf 97318457376912) (lf 1026932871938179148) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 124809469689944) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 855785095008026656) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 95663954755630) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 8855464095949909688410) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353243) (lf 7305586271203111387150) (lf 16980353243) (lf 16980353243)) (node (lf 3227925) (lf 8117450194722365145136) (lf 3227925) (lf 3227925))) (node (node (lf 14832328853) (lf 131953475846240) (lf 14832328853) (lf 14832328853)) (node (lf 5973286981) (lf 1044959917650018318) (lf 5973286981) (lf 5973286981)) (node (lf 15638241449) (lf 855771900062990356) (lf 15638241449) (lf 15638241449)) (lf 3318163)) (node (node (lf 7046766631) (lf 1144026468021420108) (lf 7046766631) (lf 7046766631)) (node (lf 12322920481182758551622) (lf 1022413883442593828) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856913489) (lf 122058542596118) (lf 62129856913489) (lf 62129856913489)) (lf 126455917625349))))) (node (node (node (node (node (lf 90119) (lf 16912908295) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 138552291049550) (lf 7046832169) (lf 7046832169)) (node (lf 114912858267791) (lf 1022431475628900388) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194345) (lf 8560172038198548529174) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812062219) (lf 1035947770123173978) (lf 1812062219) (lf 1812062219)) (node (lf 131953274978448) (lf 9371972922318135263308) (lf 131953274978448) (lf 131953274978448)) (node (lf 119311441748167) (lf 1044959922884509788) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023609) (lf 8117396142730743578656) (lf 2023609) (lf 2023609))) (node (node (lf 14161207443) (lf 1135024765519183918) (lf 14161207443) (lf 14161207443)) (node (lf 105015911309487) (lf 9371981937213971415130) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612367) (lf 6493947546356924235790) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 8117504237917893689392) (lf 3326231) (lf 3326231))) (node (node (lf 14832279693) (lf 1080990366486626406) (lf 14832279693) (lf 14832279693)) (node (lf 13490512069) (lf 1022407285298987028) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 8117288049742616723476) (lf 893003) (lf 893003)) (lf 3490145))) (node (node (node (lf 1335435) (lf 131953878671472) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1026940574290968666) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 1130504673351368752) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 8117288053041151606810) (lf 974965) (lf 974965))) (node (node (lf 13758505101) (lf 1035953267681312868) (lf 13758505101) (lf 13758505101)) (node (lf 134702591025317) (lf 1135032464248176718) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 6051252709085342334988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549853) (lf 8117459193125526880288) (lf 16980549853) (lf 16980549853))) (node (node (lf 118209782161559) (lf 100067638509622) (lf 118209782161559) (lf 118209782161559)) (node (lf 13356277955) (lf 9372026978707803340900) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 999887087736193038) (lf 843875) (lf 843875)) (node (lf 3506479) (lf 999920075904090168) (lf 3506479) (lf 3506479))) (node (node (lf 6509830161) (lf 8412634131997808754742) (lf 6509830161) (lf 6509830161)) (node (lf 14698520779) (lf 1022413882503069718) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 6051225692985136201750) (lf 1958059) (lf 1958059)) (lf 3457393))) (node (node (node (lf 188423) (lf 1080976068271767559) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 1144040761672581222) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 124807724646468) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056403) (lf 7969876230037792391194) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 139654889193479) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 139646433230932) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388745191374922) (lf 999895883695128588) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089213) (lf 7674638258362913259556) (lf 2089213) (lf 2089213))) (node (node (lf 5972959257) (lf 112162266415180) (lf 5972959257) (lf 5972959257)) (node (lf 1026932878649892996) (lf 1022418279878557708) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 1044939576684904462) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375437) (lf 8117504248913009967172) (lf 3375437) (lf 3375437))) (node (node (lf 810740302977712260) (lf 981884780768084022) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344237589254090412032012) (lf 1022424877887946778) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177933) (lf 7674566193072293806102) (lf 16175177933) (lf 16175177933)) (lf 3506559))) (node (node (node (lf 1384583) (lf 126450682986501) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715618958) (lf 8043744298613848326220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 1044959921273897028) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 999890387479085088) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 7600977388355065577518) (lf 11879456909) (lf 11879456909)) (node (lf 1405154423445192728) (lf 8486529212276024311894) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956933029675162) (lf 5682263785514463297550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 7674674293757002055728) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 117659824554070) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 1022407284896333838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 7674521155976508391444) (lf 62129454227529) (lf 62129454227529)) (lf 3424599)) (node (node (lf 127005875298467) (lf 9372026953419035902006) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 1022424878290599968) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 7969786155846221561878) (lf 16175194343) (lf 16175194343)) (lf 138550143148078)))) (node (node (node (node (lf 548875) (lf 102266796286006) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 125356808634452) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 1022413883576811558) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191877809) (lf 8560226081394077073430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624254603) (lf 138553095938138) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 9372026965513663807564) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 5903624713299868942348) (lf 122610110881943) (lf 122610110881943)) (node (lf 1908953) (lf 891817190561988640) (lf 1908953) (lf 1908953))) (node (node (lf 1220629) (lf 9371927869829187059758) (lf 1220629) (lf 1220629)) (node (lf 105015844192430) (lf 1080989262411497568) (lf 105015844192430) (lf 105015844192430)) (node (lf 139652943790294) (lf 7305604285601620901902) (lf 139652943790294) (lf 139652943790294)) (node (lf 3522847) (lf 999920075367219248) (lf 3522847) (lf 3522847))) (node (node (lf 120957017735308) (lf 1144046258828066928) (lf 120957017735308) (lf 120957017735308)) (node (lf 14027399365) (lf 138001461182484) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 855780696156143636) (lf 909355) (lf 909355)) (lf 3457381))) (node (node (node (lf 1597603) (lf 16912957447) (lf 1597603) (lf 1597603)) (node (lf 2885984269) (lf 1144034164602814554) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192781) (lf 1022425978875985968) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 7969732114849716273178) (lf 811091) (lf 811091))) (node (node (lf 5301739535) (lf 1080990361923141637) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 1144052857642664014) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 7231844329804901122060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884832141422) (lf 999913477223612448) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7896026202252887867526) (lf 12483723348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161600707) (lf 1144052859253276774) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 7674593210272011567118) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 122058945577028) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 927841585239539766) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 1022431474689376278) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 7231817313704694988822) (lf 2056363) (lf 2056363)) (lf 3424627))) (node (node (node (lf 1237127) (lf 113258758045774) (lf 1237127) (lf 1237127)) (node (lf 131404458762415) (lf 927853679062138956) (lf 131404458762415) (lf 131404458762415)) (node (lf 8855378520966094717072) (lf 124809066823768) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 5435957263) (lf 138550546120750) (lf 5435957263) (lf 5435957263)) (node (lf 105015642841239) (lf 1144040757645852756) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 8117396131735627300876) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17047716080) (lf 6789194543922755797030) (lf 17047716080) (lf 17047716080))) (node (node (lf 12416393367) (lf 138552156782668) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 1022431474018287628) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 7674737325460087685134) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408207) (lf 999920076709396548) (lf 3408207) (lf 3408207))) (node (node (lf 1026919682362613892) (lf 1026920777310273590) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724082829) (lf 1022438072027676698) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366860) (lf 8560009908611962896406) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 98967724531758))) (node (node (node (lf 1384581) (lf 16912523348) (lf 1384581) (lf 1384581)) (node (lf 7583703087) (lf 9371909871923351961676) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076821) (lf 1044959921408114758) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089207) (lf 7231916398394055458848) (lf 2089207) (lf 2089207))) (node (node (lf 14027202705) (lf 8486421103894734667822) (lf 14027202705) (lf 14027202705)) (node (lf 12416639129) (lf 9372026971011221946454) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 999880490666328078) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 882809992380973104) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 1026940573888315482) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466157489704943750) (lf 1022424877082640398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 5903651739295679725588) (lf 132506789404901) (lf 132506789404901)) (lf 3277145)) (node (node (lf 8486322021408760414342) (lf 963882482926272588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707800064226900869260) (lf 1130522264463933472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 7674674279463350894614) (lf 17114718439) (lf 17114718439)) (lf 113261778362446)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144014369970962486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 139650460008532) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 124807321796646) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177937) (lf 1044957169407819798) (lf 16175177937) (lf 16175177937))) (node (node (lf 11476885643) (lf 126450683084805) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 8855401038958056620110) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 7969660049559096819724) (lf 122609976631495) (lf 122609976631495)) (node (lf 1108019664322756792) (lf 122058542678048) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12147957909) (lf 8855464071760653877294) (lf 12147957909) (lf 12147957909)) (node (lf 139650796011694) (lf 138553900974176) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332555800609) (lf 6125039686479826386958) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162407) (lf 1044939579503476792) (lf 3162407) (lf 3162407))) (node (node (lf 2214813711) (lf 102266795982902) (lf 2214813711) (lf 2214813711)) (node (lf 15638077641) (lf 1022435872601735188) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 7969822183543728963604) (lf 1958125) (lf 1958125)) (lf 3228009))) (node (node (node (lf 303109) (lf 112159246417996) (lf 303109) (lf 303109)) (node (lf 303117) (lf 16912957536) (lf 303117) (lf 303117)) (node (lf 101553310987325458780586000) (lf 124809469362224) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 8560081968405024210970) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723237347941498886) (lf 1144040758115811430) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1499191) (lf 138552827101268) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 999887087601975308) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884832141422) (lf 999920074293477408) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1677910037) (lf 125356809289828) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 1130484879725854732) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 999895883829346318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 122059750883408) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 100062001266742) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 124809469149206) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 8559982887014198624278) (lf 7584194661) (lf 7584194661)) (lf 3187075))) (node (node (node (lf 204817) (lf 1026933973798649934) (lf 204817) (lf 204817)) (node (lf 105015105904783) (lf 963882476215369804) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 16846143678) (lf 1728595) (lf 1728595)) (node (lf 2072821) (lf 7969732118148251156512) (lf 2072821) (lf 2072821))) (node (node (lf 3288604689) (lf 927843789497286702) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 981902372954128470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 122058542514188) (lf 121510733439179) (lf 121510733439179)) (node (lf 3514795) (lf 999900283486535718) (lf 3514795) (lf 3514795))) (node (node (lf 14563877013) (lf 1035941176073306190) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821735768226848774) (lf 1130524462145044492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 999917874062229518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 999920076843614278) (lf 3244369) (lf 3244369))) (node (node (lf 56628540203047) (lf 8486529194683838267446) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301381) (lf 1022408385615937568) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 999889287296352278) (lf 7584211023) (lf 7584211023)) (lf 95666572001326))) (node (node (node (lf 1646737) (lf 981902375571374166) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 8855419052257054507084) (lf 7583703057) (lf 7583703057)) (node (lf 102762089264516544363790356) (lf 138003609157712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 8117360113933724549152) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111379) (lf 8855364992568851546158) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 1080983764853325914) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555767885) (lf 6789077437138304417806) (lf 53332555767885) (lf 53332555767885)) (node (lf 3244303) (lf 122058542809136) (lf 3244303) (lf 3244303))) (node (node (lf 10805797005) (lf 1144034164200161370) (lf 10805797005) (lf 10805797005)) (node (lf 5973286983) (lf 1022435872199081998) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 6125039689778361270292) (lf 15638257833) (lf 15638257833)) (lf 3473755)) (node (node (lf 2751782949) (lf 1035940076964331596) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 138003608764448) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 936853186164686870) (lf 17114718383) (lf 17114718383)) (lf 12080685152)))) (node (node (node (node (lf 1204359) (lf 12483338324) (lf 1204359) (lf 1204359)) (node (lf 385067) (lf 1080981570796257366) (lf 385067) (lf 385067)) (node (lf 8781587041621250719886) (lf 1022431475763118118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175145137) (lf 6789122479731647971354) (lf 16175145137) (lf 16175145137))) (node (node (lf 5167521805) (lf 16912523360) (lf 5167521805) (lf 5167521805)) (node (lf 101716973740197) (lf 9371927887421373104206) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 999881590043754508) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 7969876233336327274528) (lf 2089211) (lf 2089211))) (node (node (lf 3691175955) (lf 9372026949020989390894) (lf 3691175955) (lf 3691175955)) (node (lf 3825606689) (lf 139654889193568) (lf 3825606689) (lf 3825606689)) (node (lf 1585320401323098144) (lf 7231844330904412749838) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3457325) (lf 8117504242315940200504) (lf 3457325) (lf 3457325))) (node (node (lf 157232310468622) (lf 7600977392753112088630) (lf 157232310468622) (lf 157232310468622)) (node (lf 6107537483) (lf 1022401787874983958) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 990896381559013396) (lf 1941675) (lf 1941675)) (lf 3457387))) (node (node (node (lf 1351813) (lf 1026932871938015239) (lf 1351813) (lf 1351813)) (node (lf 11142328842871013457958) (lf 138553767444580) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132505178595533) (lf 1022431476971077688) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 972881983452151834) (lf 2023651) (lf 2023651))) (node (node (lf 927820697673220230) (lf 1144046255673950320) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107957927) (lf 1144034160575987796) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 855780695619272716) (lf 14564384969) (lf 14564384969)) (node (lf 17114718399) (lf 6789149506826970382372) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214797333) (lf 927853685504589900) (lf 2214797333) (lf 2214797333)) (node (lf 918844288368394372) (lf 1130491476795719692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644005) (lf 936853185627815950) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211591) (lf 127558248546408) (lf 3211591) (lf 3211591))) (node (node (lf 10773348921001831055364) (lf 963870382258569270) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140365) (lf 1022407285701640218) (lf 51132727140365) (lf 51132727140365)) (node (lf 893029) (lf 6789122477532624715798) (lf 893029) (lf 893029)) (lf 3383707))) (node (node (node (lf 598057) (lf 138552290631758) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 1035940071327039564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586579) (lf 1022431477776384068) (lf 6107586579) (lf 6107586579)) (node (lf 16980549813) (lf 6789149504627947126816) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715087) (lf 102266259111982) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 1026938369496318038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 999913475881435148) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 8117504232420335550502) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576596) (lf 125356405981268) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 118211393151171) (lf 1022398488803180558) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076843046387410583718) (lf 5903633724897170210836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 999920077514702928) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120685952419553286) (lf 8855473083357955145782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301325) (lf 1022418281220735008) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 6789194535126662774806) (lf 7449927727) (lf 7449927727)) (lf 1080959575597105157))) (node (node (node (lf 7379454317793767374980) (lf 138552827502678) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131953275027624) (lf 1035940071327137868) (lf 131953275027624) (lf 131953275027624)) (node (lf 48934106488855) (lf 138003609223256) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7231952427191074488352) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1080959575597416494) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 1135032465053483098) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353229) (lf 7674521152677973508110) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 999906881227489328) (lf 3277077) (lf 3277077))) (node (node (lf 14832328845) (lf 16912908384) (lf 14832328845) (lf 14832328845)) (node (lf 7047028805) (lf 1022399588717477908) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 7231844334202947633172) (lf 16175145161) (lf 16175145161)) (lf 3375457)) (node (node (lf 3288670245) (lf 963883582437900366) (lf 3288670245) (lf 3288670245)) (node (lf 12322920481182758551566) (lf 1022418281489170468) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 1044939577221775382) (lf 62129454063665) (lf 62129454063665)) (lf 126455917895782))))) (node (node (node (node (node (lf 155655) (lf 16912908423) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 117660227125332) (lf 7046897705) (lf 7046897705)) (node (lf 131406606508239) (lf 1022435873675477028) (lf 131406606508239) (lf 131406606508239)) (node (lf 132507192074449) (lf 999907978994302998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9597722763) (lf 1080983766262743130) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8855473095452583051340) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 5903597691702104670220) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007273) (lf 999900283083882528) (lf 2007273) (lf 2007273))) (node (node (lf 12013756563) (lf 981880382721572910) (lf 12013756563) (lf 12013756563)) (node (lf 140200551866551) (lf 1135039062123348058) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699579599) (lf 6789095451536813932558) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244315) (lf 999913478297354288) (lf 3244315) (lf 3244315))) (node (node (lf 87971266199692) (lf 138553901613158) (lf 87971266199692) (lf 87971266199692)) (node (lf 14027399367) (lf 1022408384810631188) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 999887088138846228) (lf 892971) (lf 892971)) (lf 3514795))) (node (node (node (lf 1597579) (lf 131953878687856) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 1035947773545726042) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 124807321878576) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 999887088541499418) (lf 958547) (lf 958547))) (node (node (lf 918813498284261508) (lf 1080989262411497479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 8855473096552094679118) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 6493974566855176880140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980484317) (lf 999907979665391648) (lf 16980484317) (lf 16980484317))) (node (node (lf 118209782145171) (lf 138550680387638) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 1144052859119059044) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 8560009904213916385294) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 1044957171689521208) (lf 3522863) (lf 3522863))) (node (node (lf 10805772432) (lf 8486421108292781178934) (lf 10805772432) (lf 10805772432)) (node (lf 13758980235) (lf 1022418280549646358) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 6493947550754970746902) (lf 1859787) (lf 1859787)) (lf 3482023))) (node (node (node (lf 319495) (lf 1080976069815566412) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 138554572750960) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579089) (lf 138001998397510) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 999913476820959258) (lf 2056371) (lf 2056371))) (node (node (lf 1140973581) (lf 139654889267326) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 1144039658134208596) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374874) (lf 855785093665849356) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114833137) (lf 999895885305741348) (lf 17114833137) (lf 17114833137))) (node (node (lf 5973155865) (lf 1026932877306921036) (lf 5973155865) (lf 5973155865)) (node (lf 1630279) (lf 124807321583628) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 7674728318260832927758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457357) (lf 999913479639531588) (lf 3457357) (lf 3457357))) (node (node (lf 1026913085091496068) (lf 8855419040162426601526) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939107644646129676) (lf 1022425977399590938) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 7969714098252183502870) (lf 16980484325) (lf 16980484325)) (lf 3539327))) (node (node (node (lf 1646727) (lf 126452897726548) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 963882476886474828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1022431477910601798) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 8560036935707285307424) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 918829987132964910) (lf 14026940557) (lf 14026940557)) (node (lf 101717107974297) (lf 1135032464785047638) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029609626) (lf 5903624714399380570126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 8117396151526836600880) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 1035945574119817302) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 1022408384407977998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 7969669061156398088212) (lf 62129454227497) (lf 62129454227497)) (lf 3490135)) (node (node (lf 127005875364007) (lf 1144052856032051254) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629901) (lf 1022425977802244128) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 8117360108436166410262) (lf 17114734831) (lf 17114734831)) (lf 1144009971924451374)))) (node (node (node (node (lf 286739) (lf 927841587856785462) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 126456320278612) (lf 15637749927) (lf 15637749927)) (node (lf 113813078204559) (lf 1130500274633703462) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177961) (lf 999917874599100438) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403045515) (lf 1144034161180262490) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 1144052857508446284) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 6051198665889813790732) (lf 135804250415303) (lf 135804250415303)) (node (lf 1908921) (lf 936853186835775520) (lf 1908921) (lf 1908921))) (node (node (lf 1243006692703223812) (lf 1080959575597514798) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1144019321196298414) (lf 138553766740064) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 139652943790286) (lf 8117261024846317568014) (lf 139652943790286) (lf 139652943790286)) (node (lf 3178789) (lf 1044957171152650288) (lf 3178789) (lf 3178789))) (node (node (lf 120956615032972) (lf 139654889635966) (lf 120956615032972) (lf 120956615032972)) (node (lf 14564270277) (lf 1022424877485293588) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 8117360107336654782484) (lf 811083) (lf 811083)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 16912957575) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401445) (lf 125356808634464) (lf 401445) (lf 401445)) (node (lf 53331750395921) (lf 1022431476434206768) (lf 53331750395921) (lf 53331750395921)) (node (lf 111830139851395718072385586) (lf 855780696558796826) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3154239499) (lf 138553900974085) (lf 3154239499) (lf 3154239499)) (node (lf 9002839869819446395028) (lf 117654187327572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 7674566187574735667212) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 8560226086891635212320) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 963870386017198214) (lf 117660227895382) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14161633475) (lf 1144052859924365424) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 999890386271125518) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 122059079794758) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 8855364996966898057270) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 1022435872735952918) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 7305604289999667413014) (lf 1663147) (lf 1663147)) (lf 3506547))) (node (node (node (lf 1368199) (lf 963883579015348302) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 7896134317226884448332) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823360118928) (lf 138003206357080) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9224480056518695862450) (lf 6789140497428692369440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 1144013273076580398) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 138554572144724) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350227) (lf 936853185493598220) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162371) (lf 855780697364103206) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 1144026467618766924) (lf 14563877015) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 1022435872064864268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 999907978457432078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457359) (lf 8117504250012521594950) (lf 3457359) (lf 3457359))) (node (node (lf 1368103) (lf 1035927976699232310) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 138003608715290) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 855774099220496406) (lf 1957999) (lf 1957999)) (lf 102266259415086))) (node (node (node (lf 1646725) (lf 16912539732) (lf 1646725) (lf 1646725)) (node (lf 7583703087) (lf 981896875395989580) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 1022435876628267088) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 7305703374689027883040) (lf 2023655) (lf 2023655))) (node (node (lf 7674638256168252850316) (lf 8855355985369596788782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 1144052858179534934) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 5682272792713718054926) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326221) (lf 936853187909517360) (lf 3326221) (lf 3326221))) (node (node (lf 120409073868939) (lf 1035947773143072858) (lf 120409073868939) (lf 120409073868939)) (node (lf 1646665) (lf 1022425976594284558) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 6051225691885624573972) (lf 15638257893) (lf 15638257893)) (lf 3359067)) (node (node (lf 8486322024707362447494) (lf 981896881435787340) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854109071898132620) (lf 1022438072430329888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 999900282412793878) (lf 16040911055) (lf 16040911055)) (lf 12080685140)))) (node (node (node (node (lf 1138821) (lf 112162669371468) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 117660227207254) (lf 12416589993) (lf 12416589993)) (node (lf 131406606491791) (lf 138001461329958) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177905) (lf 6051252716781923729434) (lf 16175177905) (lf 16175177905))) (node (node (lf 13624369291) (lf 126452897726560) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1135024767666667598) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 999880490532110348) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 1044939577892864032) (lf 1040507) (lf 1040507))) (node (node (lf 810731505810817156) (lf 8855473078959908634670) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466993) (lf 1144040757645852768) (lf 466993) (lf 466993)) (node (lf 53332555735073) (lf 6493974567954688507918) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 7674728341350577111096) (lf 3211559) (lf 3211559))) (node (node (lf 2214780943) (lf 1026922981836488758) (lf 2214780943) (lf 2214780943)) (node (lf 15638143177) (lf 1022438071625023508) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 8117396136133673811988) (lf 1941731) (lf 1941731)) (lf 3309929))) (node (node (node (lf 565253) (lf 963882479503720524) (lf 565253) (lf 565253)) (node (lf 11068532859376584917004) (lf 139650460008544) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 101553901283135817486237712) (lf 1044959919931719728) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 999900282681229338) (lf 2007251) (lf 2007251))) (node (node (lf 113811198713999) (lf 1144040758250029158) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772796951) (lf 119853210615892) (lf 31339772796951) (lf 31339772796951)) (node (lf 103971162662587912732344344) (lf 855774098549407756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783967) (lf 8560280130087163756576) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214797335) (lf 131953879056496) (lf 2214797335) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 1022399588180606988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 855785093800067086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 990910678028746840) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 1080963973643927606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 138003608682518) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 6051252714582900473878) (lf 7584194637) (lf 7584194637)) (lf 3219847))) (node (node (node (lf 335889) (lf 1035941173053407310) (lf 335889) (lf 335889)) (node (lf 105015105872015) (lf 981896874993287244) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 127558584090728) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8117306070738196004896) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 102266259013678) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 8855419057754612645974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 7674728317161321299980) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))) (node (node (lf 12416458905) (lf 1080977172347093070) (lf 12416458905) (lf 12416458905)) (node (lf 113812943986883) (lf 124809469067276) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 999920073085517838) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 1044957172629045318) (lf 3342673) (lf 3342673))) (node (node (lf 88858040197222780681601030) (lf 8855464076158700388406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 1130494776672829472) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 6494001593950499291158) (lf 7584210991) (lf 7584210991)) (lf 963865986829303854))) (node (node (node (lf 1384601) (lf 117656804655190) (lf 1384601) (lf 1384601)) (node (lf 132503030849705) (lf 1135026966555738188) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726246480931749908) (lf 1044959922079203408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 999895885037305888) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812127763) (lf 1135020367472607278) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 138553095618650) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103053766861) (lf 855766402102116366) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178773) (lf 1044939578966605872) (lf 3178773) (lf 3178773))) (node (node (lf 14832378011) (lf 125356405981280) (lf 14832378011) (lf 14832378011)) (node (lf 7047028807) (lf 1022438071222370318) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 6493974571253223391252) (lf 16175145189) (lf 16175145189)) (lf 3490139)) (node (node (lf 3288670247) (lf 1080976073238118476) (lf 3288670247) (lf 3288670247)) (node (lf 44535523139599) (lf 1044959918857977888) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040714415) (lf 972881983183716374) (lf 16040714415) (lf 16040714415)) (lf 125356406251620)))) (node (node (node (node (lf 1335431) (lf 119859250765914) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 138552827920470) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297806) (lf 1022435873809694758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132506789224625) (lf 855771900465643546) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887797105876965343236) (lf 16912539744) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740181) (lf 1035941170838765646) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 6493947545257412608012) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 8117450185926272122912) (lf 2056411) (lf 2056411))) (node (node (lf 5838659603) (lf 1144052855495180334) (lf 5838659603) (lf 5838659603)) (node (lf 175925618933792) (lf 8855473108646722584676) (lf 175925618933792) (lf 175925618933792)) (node (lf 1585320401323032608) (lf 7305631307199385174030) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3359023) (lf 999913478834225208) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 918834385179476022) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 1022405086409916438) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 122058542579732) (lf 1958115) (lf 1958115)) (lf 3285391))) (node (node (node (lf 1613957) (lf 1035940071326973957) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013457934) (lf 1144039662160953444) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912858316945) (lf 1022438074040942648) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 990896381961666586) (lf 2023635) (lf 2023635))) (node (node (lf 7600842263877932630150) (lf 1144046255808168048) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 125351037239380) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 7231916387398939181068) (lf 14564384921) (lf 14564384921)) (node (lf 17114587327) (lf 8560036937906308562980) (lf 17114587327) (lf 17114587327))) (node (node (lf 3825410069) (lf 112162266316876) (lf 3825410069) (lf 3825410069)) (node (lf 8412634141899923931268) (lf 1022407284762116108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 972881982646845454) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 8117459212916736180292) (lf 3227975) (lf 3227975))) (node (node (lf 99517145063587) (lf 8486466144289054965814) (lf 99517145063587) (lf 99517145063587)) (node (lf 59929625468997) (lf 1022408385213284378) (lf 59929625468997) (lf 59929625468997)) (node (lf 893005) (lf 855771900197208086) (lf 893005) (lf 893005)) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 1144027564110495822) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 1080976068271833164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1022435875822960708) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 855775199403229216) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456911) (lf 1080966176828162094) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 1080981565830070358) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 999917873928011788) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 999913477626265638) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 131953475846228) (lf 1269787) (lf 1269787)) (node (lf 127007486173379) (lf 1022399588314824718) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 6051207677487115059220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 1044957173300133968) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120685952352403462) (lf 1135033562149208118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 1130504672277626912) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 855780696290361366) (lf 8523735119) (lf 8523735119)) (lf 1080959577006932014))) (node (node (node (lf 1138699) (lf 1144031962157006934) (lf 1138699) (lf 1138699)) (node (lf 1080961229026295952) (lf 1080976068271931468) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788998) (lf 1044959922616074328) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577650871) (lf 7305739403486046912544) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 138550142730286) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 9371972930014716657754) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138553297944780) (lf 7969669057857863204878) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326229) (lf 8117459201921619902512) (lf 3326229) (lf 3326229))) (node (node (lf 10805747853) (lf 139650057355360) (lf 10805747853) (lf 10805747853)) (node (lf 5973352521) (lf 1022401787740766228) (lf 5973352521) (lf 5973352521)) (node (lf 16175145129) (lf 7305631310497920057364) (lf 16175145129) (lf 16175145129)) (lf 3408225)) (node (node (lf 3825541157) (lf 113262180696142) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945547) (lf 124807321780260) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510992464) (lf 7674728322658879438870) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 131953476018288))))) (node (node (node (node (node (lf 155659) (lf 139650057412734) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 119859250413652) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945487) (lf 1022438072698765348) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194321) (lf 8117504223624242528278) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403029131) (lf 1080983766396960858) (lf 10403029131) (lf 10403029131)) (node (lf 12282405043) (lf 1135033563625603148) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 7231763265011608305676) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007257) (lf 8560118000500578123808) (lf 2007257) (lf 2007257))) (node (node (lf 14161240211) (lf 8855419035764380090414) (lf 14161240211) (lf 14161240211)) (node (lf 140200551866543) (lf 9372026973210245202010) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915530088654) (lf 855768601125404686) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3408159) (lf 8117540266714912718896) (lf 3408159) (lf 3408159))) (node (node (lf 990879889287708812) (lf 1144040761269928038) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14564270279) (lf 1022413882368851988) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 8560009907512451268628) (lf 909411) (lf 909411)) (lf 3375461))) (node (node (node (lf 1335443) (lf 16912957445) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 1080983769819512922) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434573) (lf 138001461411888) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 8560009910810986151962) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 138553767026788) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 1135033563759820878) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076770979996205891734) (lf 6789122472035066576908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054703836) (lf 8560181050895361425440) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 819738705199775878) (lf 112162669756492) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161584323) (lf 1135039062928654438) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 855774098683625486) (lf 1892579) (lf 1892579)) (node (lf 3178809) (lf 972885284402954308) (lf 3178809) (lf 3178809))) (node (node (lf 2617548835) (lf 8855355989767643299894) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 1022424877619511318) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 6789095455934860443670) (lf 1859755) (lf 1859755)) (lf 3506545))) (node (node (node (lf 581639) (lf 138552156414028) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 1144046259230720112) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823360118984) (lf 124808529952848) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 999920073890824218) (lf 1859795) (lf 1859795))) (node (node (lf 2214731791) (lf 102266662404142) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669463) (lf 1080990361923141716) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191309338) (lf 7231952416195958210572) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089201) (lf 936853187104210980) (lf 2089201) (lf 2089201))) (node (node (lf 10268893333) (lf 1035940076561678412) (lf 10268893333) (lf 10268893333)) (node (lf 56630687899719) (lf 1022424876948422668) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 8117450176030667472910) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 8560226106682844512324) (lf 3490125) (lf 3490125))) (node (node (lf 8412526037914533249156) (lf 1135026965079343158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114897932) (lf 1022431474957811738) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 8117288050842128351254) (lf 15906676941) (lf 15906676941)) (lf 126452897726469))) (node (node (node (lf 1187973) (lf 131950321729620) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 8855401037858544992332) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 1022435875957178438) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798679) (lf 6789194540624220913696) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 7896125293534955274286) (lf 11879587985) (lf 11879587985)) (node (lf 12416639157) (lf 1135033564296691798) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 855765302590472206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 999900284157624368) (lf 3195149) (lf 3195149))) (node (node (lf 14698111115) (lf 138552827871318) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 1022413881966198798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960348811304) (lf 999881590580625428) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3211609)) (node (node (lf 6715398561535624495238) (lf 927853685907243084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898132676) (lf 1022431475360464928) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 999895884366217238) (lf 16175194319) (lf 16175194319)) (lf 100067638829110)))) (node (node (node (node (lf 548883) (lf 100064618610742) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 131953878499412) (lf 11879653541) (lf 11879653541)) (node (lf 122609439694991) (lf 1022418281623388198) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057856721) (lf 8560262110191096102934) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 125353251864672) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 1080977167783460942) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (node (lf 1777849) (lf 972881983854805024) (lf 1777849) (lf 1777849))) (node (node (lf 10182981044251920580612) (lf 138550142828590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650796044470) (lf 1144039658134208608) (lf 139650796044470) (lf 139650796044470)) (node (lf 139652943757518) (lf 999883789201260558) (lf 139652943757518) (lf 139652943757518)) (node (lf 3195173) (lf 936853188446388280) (lf 3195173) (lf 3195173))) (node (node (lf 120957017686156) (lf 918836590779400246) (lf 120957017686156) (lf 120957017686156)) (node (lf 15638012101) (lf 1022425976996937748) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 999895884231999508) (lf 614443) (lf 614443)) (lf 3457383))) (node (node (node (lf 106501) (lf 139650460065918) (lf 106501) (lf 106501)) (node (lf 3288637453) (lf 126456320278624) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192777) (lf 1022435874480783408) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 7231916395095520575514) (lf 2023669) (lf 2023669))) (node (node (lf 5301723147) (lf 138553901228134) (lf 5301723147) (lf 5301723147)) (node (lf 1098977826827436180) (lf 1026938369496236116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 7969714092754625363980) (lf 53332287348821) (lf 53332287348821)) (node (lf 210015244730486) (lf 8117540257918819696672) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 963870385950048390) (lf 119859251150938) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8338874188302428700867) (lf 1022395190134030348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328477483045) (lf 855780695753490446) (lf 64328477483045) (lf 64328477483045)) (node (lf 3473729) (lf 972891881472720976) (lf 3473729) (lf 3473729))) (node (node (lf 12013838499) (lf 1135020368009478198) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 1022438071759241238) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 8117261029244364079126) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3252619))) (node (node (node (lf 1630343) (lf 981897977524863054) (lf 1630343) (lf 1630343)) (node (lf 105015105904807) (lf 927853679867445324) (lf 105015105904807) (lf 105015105904807)) (node (lf 1080978823360086160) (lf 124809335259228) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007157) (lf 855774099891585056) (lf 2007157) (lf 2007157))) (node (node (lf 3288473613) (lf 8855256906177794457646) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 1144046255204073556) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350219) (lf 972881982512627724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3416479) (lf 999895885439959078) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 981897980544761934) (lf 10805780629) (lf 10805780629)) (node (lf 98531217785703672605851654) (lf 1130522263121756172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 8117504219226196017166) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490127) (lf 999913479773749318) (lf 3490127) (lf 3490127))) (node (node (lf 56628003282983) (lf 1080963973644025910) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 1044959918455324698) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 7674584207470803320854) (lf 7584211047) (lf 7584211047)) (lf 102266259431470))) (node (node (node (lf 1253521) (lf 139646903238740) (lf 1253521) (lf 1253521)) (node (lf 401449) (lf 8412697194487219961932) (lf 401449) (lf 401449)) (node (lf 51132995510293) (lf 1022438075651555408) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 7674638256163890004000) (lf 2023639) (lf 2023639))) (node (node (lf 1204243) (lf 1135019267960963118) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1026940568519573594) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817037) (lf 5903633721598635327502) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162383) (lf 972881984928546864) (lf 3162383) (lf 3162383))) (node (node (lf 981886983751221386) (lf 1080983769416859738) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4899528773) (lf 936826794463068174) (lf 4899528773) (lf 4899528773)) (node (lf 16175145191) (lf 855768601528057876) (lf 16175145191) (lf 16175145191)) (lf 3391835)) (node (node (lf 8486322024707295297670) (lf 112162669068364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 1130524463487221792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 8560117995003019984918) (lf 16040911023) (lf 16040911023)) (lf 12080701524)))) (node (node (node (node (lf 1204357) (lf 112162669387852) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 1026938375267713110) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297862) (lf 1022424878693253158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057660081) (lf 6125039693076896153626) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7453250302387237781643) (lf 131950321729632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 981897974907617358) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 855766401967898636) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 7305793446681575456800) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 1135033561612337198) (lf 1237015) (lf 1237015)) (node (lf 466977) (lf 138554572144736) (lf 466977) (lf 466977)) (node (lf 53332287299617) (lf 6789122473134578204686) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 7969876246530466807864) (lf 3309863) (lf 3309863))) (node (node (lf 1812127759) (lf 1080966177365033014) (lf 1812127759) (lf 1812127759)) (node (lf 1663051) (lf 138003608666132) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 882809990501924884) (lf 2056429) (lf 2056429)) (lf 3359083))) (node (node (node (lf 1155205) (lf 981896878013235276) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 1035953271103864932) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 124807321944120) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 882809990904578074) (lf 2007219) (lf 2007219))) (node (node (lf 113811198697611) (lf 138554572316784) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339772698647) (lf 1080983764853276756) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 7674584201973245181964) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783935) (lf 1044957170078908448) (lf 17114783935) (lf 17114783935))) (node (node (lf 3825410071) (lf 16912957620) (lf 3825410071) (lf 3825410071)) (node (lf 125907840311491) (lf 1022401787203895308) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 999900281875922958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 122060287754328) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 138550679601206) (lf 1351717) (lf 1351717)) (node (lf 51132727140421) (lf 1044959918186889238) (lf 51132727140421) (lf 51132727140421)) (node (lf 925805) (lf 6125039690877872898070) (lf 925805) (lf 925805)) (lf 3416479))) (node (node (node (lf 598033) (lf 1080977169327194190) (lf 598033) (lf 598033)) (node (lf 131403384938639) (lf 112156629172300) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107603027) (lf 138004280098920) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 999889287967440928) (lf 2007221) (lf 2007221))) (node (node (lf 5436219409) (lf 963872586516316206) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1135026967226826838) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 999906878811570188) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 990896382766972966) (lf 3383707) (lf 3383707))) (node (node (lf 14563942553) (lf 138552291000398) (lf 14563942553) (lf 14563942553)) (node (lf 118211393167559) (lf 138003608600588) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 1044957168870948878) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 999917878491414608) (lf 3375445) (lf 3375445))) (node (node (lf 88859811084653856798556166) (lf 1135032462637563958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1022413883174158368) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 7305658333195195957270) (lf 8523735143) (lf 8523735143)) (lf 95666572099630))) (node (node (node (lf 1646745) (lf 1035945571099918422) (lf 1646745) (lf 1646745)) (node (lf 132503030849681) (lf 9371927886321861476428) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400518164) (lf 1022438076188426328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783927) (lf 8560081971703559094304) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 981880382318870574) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 1144034160576036954) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 7231799294908138962958) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 7674728336952530599984) (lf 3195157) (lf 3195157))) (node (node (lf 10403094669) (lf 126455917625440) (lf 10403094669) (lf 10403094669)) (node (lf 5436416069) (lf 124809469083662) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 6789122476433113088020) (lf 15638241481) (lf 15638241481)) (lf 3539291)) (node (node (lf 3825541159) (lf 138552156831820) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1022408385884373028) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 990896381693231126) (lf 1974385) (lf 1974385)) (lf 125356406268004)))) (node (node (node (node (lf 1597575) (lf 12483354720) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 1144031965579558998) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125265038) (lf 1044959919260631078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16174948529) (lf 7231844337501482516506) (lf 16174948529) (lf 16174948529))) (node (node (lf 9731940491) (lf 139646433230853) (lf 9731940491) (lf 9731940491)) (node (lf 99517816152213) (lf 138552290312270) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 855768600991186956) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 999906880153747488) (lf 2056379) (lf 2056379))) (node (node (lf 5838921751) (lf 918834391621926966) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 1135033565236215908) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 7674566188674247294990) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408175) (lf 8117540271112959230008) (lf 3408175) (lf 3408175))) (node (node (lf 270361) (lf 8043699250522946633782) (lf 270361) (lf 270361)) (node (lf 13893214411) (lf 1022407285433204758) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 999907978860085268) (lf 2056431) (lf 2056431)) (lf 3375473))) (node (node (node (lf 1105927) (lf 1035940073541779532) (lf 1105927) (lf 1105927)) (node (lf 11142328842871013425166) (lf 1080990366889279590) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 132505178595529) (lf 138003608961080) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 122058542628890) (lf 2023603) (lf 2023603))) (node (node (lf 927837190414786694) (lf 139654889193477) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015777091751) (lf 131948912312404) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374549144) (lf 7674638245168773726220) (lf 119311374549144) (lf 119311374549144)) (node (lf 140204310257855) (lf 6789194542823244169252) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972893717) (lf 963882482523619404) (lf 5972893717) (lf 5972893717)) (node (lf 1026930679425286276) (lf 1022408384273760268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705543946405) (lf 990896381156360206) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293511) (lf 999907982081310788) (lf 3293511) (lf 3293511))) (node (node (lf 125906229436579) (lf 8855401025763917086774) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132458639373) (lf 1022413882771505178) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 7231844335302459260950) (lf 16175177957) (lf 16175177957)) (lf 3441023))) (node (node (node (lf 1187975) (lf 9060483156) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 138552155996236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1022438074846249028) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 7674593220167616217120) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 138550948773934) (lf 14026940559) (lf 14026940559)) (node (lf 3825655849) (lf 138552827183190) (lf 3825655849) (lf 3825655849)) (node (lf 120410684874907) (lf 999920072951300108) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 999920074696130598) (lf 3260681) (lf 3260681))) (node (node (lf 1270064574753816586) (lf 16912908372) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 127008023044291) (lf 1022401787338113038) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 6789077440436839301140) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 999920078051573848) (lf 3490133) (lf 3490133))) (node (node (lf 100617059360931) (lf 9371981917422762115126) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306960629957) (lf 124807321747488) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 7231916392896497319958) (lf 8523735087) (lf 8523735087)) (lf 1080959575597105159))) (node (node (node (lf 1006739467) (lf 119855827910746) (lf 1006739467) (lf 1006739467)) (node (lf 131953275027600) (lf 138552156094540) (lf 131953275027600) (lf 131953275027600)) (node (lf 12618104419557713788950) (lf 124809469722716) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023657) (lf 7674674284960909033504) (lf 2023657) (lf 2023657))) (node (node (lf 10403111059) (lf 1144009971320127534) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 8855473103149164445786) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245099727) (lf 8117243010447808053262) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162391) (lf 999907980739133488) (lf 3162391) (lf 3162391))) (node (node (lf 14832378005) (lf 138553767395428) (lf 14832378005) (lf 14832378005)) (node (lf 7047094345) (lf 1022405086275698708) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 7674566191972782178324) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993)) (node (node (lf 7046766629) (lf 1035941176475959374) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300559) (lf 1022424878559035428) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 8117450180428713984022) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 16912908293))))))
set_option maxRecDepth 524288 in
private def p29559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x924188454d8bae153236ec7af0dba017221bc43720ef41dc02e508b848a07a237fc7b30dfd41f60aa907c8f531edc3d4862c8dbf1b7c02e5089a112043c3dac7670def1ed437b508986f212e2843c6e70db54216842908714fe13c4560508789da13bc52f508595ea29d42798ab88f571ec43d5862c8ddf1ecc3775083861e0972840c69b0d3a142a373c7b50dcd41fe0ab907d81ce01ea83dc0e900f5223e447889100f51b7e36f810f0f3a1bea83cc05d087241de83b86dc8ed30df40a18517097210e43b490778f5e1d4a7d8c69b1f6141d606f807aa0e7056403d50718bd2098223fc137028a11fa837c45d06560d8a836c2db05a603fc0a58128a0d703a40d28077089d41a614b82952029419e28e86cf8d9e1db2832cf6320c7039c0d247638f621d8a830c7850e9d1e3e3d2878ea0bf09a411e505d86c2155a82dc45909854166075845100f20a0a36bc76d03421b5c3bd851ca0af19242d747498f761d2282ac0dd0175414e2d2864709cd41462b085fea09f047c6fb504d8876106a825c38f00f5412634f8f6f05fe3ddc14a829720313f867f0805c9edf1a7c2d68223044a3dba3cdc45908fd16463cd8590a04f0ea481350478bd2097280bc69f0c960a5414b901709d141162358f36a0871a7c271864b060141062138600a07f087c2d7503da02a16ba81dc69f043e0c1c2f986c10c7e0c0281cc69f043e0c1c2f982f90c7e1b0281bc7bb0ed9403634b84c7098a16248064f938d3e05b41d78f9320691ac634a86b0a06b1a7c112816d05fd40ce0d0851ca0630d847b547838bba1ac2369c6d30f0540be07f812ea05b17447cf427f895e11fa13dc27f00e209ea815c0a7083912a63b686d70f3e1802251c4a90c7a128a814c5df1f3d409e2f385aea04b0eac1d3802ca0470d8433c855d0842105c12a80df01711ab634a86610bae1ab2810c5270bda0d8433c855ca03f08341038542a03b149c29581e88f2f1b5c3cb85908eeb1b4c3ba46a78d3e1a9a80dc7b70edd40661d79017875a00b280ac3a5074200b2809c6ab089b11343b75011812a0cb4083802c8f7316dc3dc86d70f3e403e13885fea01b18a4355500b8a5214ac01650098cc61aaa3a2c7a50e89401e7be879ea00b16dc3cc85ff0e3a1eec3cf500388ae13c426150018ba21aaa7ffc2710c013ff62e385ae9ff7149432c85c50a853fe610f82608e4b029c20d46d58daa1c92368c6950da11e6610d826b04751c863cc85908da3086c35987c10da21c84134823a9fef163c1fd4ff5829a049a7f9c45508f91aae34a86aa9fe31db43dd87429fdf39a47f6cddd032238b27f5c7a50e413fa639087a50f813f9e06080bf004201bc0944fe583ce17bc0f54fe381ee04527f0c79d0dbd3f7e149864d02060b527eec32306c93f6e01d82070356071a158c2c105e10a9e153863705613f660268209048a079a7ebc45d09c53f5607e80fb0c993f4e14482f89fa3049c33e81289f9f0a1c16a4f6b8cf63daa244c63f0c961282240c481091219327e6cfcd1cce081473b4fcd8402080c7434fcb8072054403d45558a4e15542d74fc9835607127e3c65705553f0674583751d293ab67e08ea106ee3ab27e2c24f05ee3f0e0d882269f830dfc1bd8e988817102c7b4836906ce100419183e69ed30e0c1c283e68817102c7b44fbf8bda3ef61cf85ae9f77080c0ff8e4a9f730c2c2f9830e9f6f0e8c2d744998932124c3264fa19cb63e8c7d081fb1c993ed61c28401089d3ece35e8e749f631a7c1874faf8a4e1a6c339864c9f5b0bc47d5c657055d3ea60b882ae9f4f05f4157470f8f6a1c3a7d1c2071f453e960aa81a49f4701340d581ea9f4339e47338e5b00070914026820903d900060058003000201741a686d90e731ecc39c4f9f8d2a19943594f9d80de12fa7cdc3451f331154257847c9f2f17d42104f8388ba1a747c184e9075a0d927cacf790a311b3e3dd877a889b1b3c3de4447888e01cc2264f938c9613a27b6cf6d09d13e46212851c9f0f0a241574b29895e146258ec5250a812a9633e864c950b1a741d184e693b71a542ee839d0d5618a426147078e0e2ca2399c6d50e651c1e59386950e0e13e45638aff08ae2a143b786cf0f7a1a6434a8b1d122a28fc55289db1f0d1c1e3838a3e9ef33df43bd49db8d2a276a542c4eb09f213ec57f8a850736130a383c6530d321a9c2cc859b0b922a143838f7915fd3e3e08f81989f1b0cdc0164f8b8d3a117427f83a909c13e2634e845d09fe0ea427449db8d5e1ac433285df13b60c0c48a4f87843e0be27c2c6950d5e1ef4367876f073616f47c0862b09853e0e1d4845d09d13e0634a85df04361ab42c887bd0f331edc3cc4f7f86460e0c32a833e9efb1eec3dc4b1d8bbe1ac2552c28f13b6260e33286ae8e0f16f41cd84ef0d2e28fc4c18b270d3e0a2432d86a70b2616642cd85c505f20bfc58e815d1efa148448a81a10436131c3b6876f0ee61b5c36786d10ef61c1c3cd851d033616442118425014e177c5528b290d7a10727bec21f02ba0e6c277869f0d2e260c14482f906060c1c4ed8b29098e19943ba86af1ef71b4c3e14f7982d23dde273864b05fd3dd627984709ee71a643534f718d32172427a86a69edf139c7b6c46308ca00b27b5c5270bde07942ae4f6986520daa7b3c6770d813d961cc834b07f13d8e03780750505) (ReplayFast.packedGroup 6 0xe8c27b84e6a2630a24326512f85fe44b610f8312a253443c8945077a0ee10d2895c7750f861aba894d1230a1614344e789c52252269c4da905b93c61e243b987750f161f0c35687070cf20d842f6905b0aad44a64f091278b9213ec7b95125834213143bb8775206e1c2c3e1877b03361ab4358851d014e1c1c2e6842306c2106a891c6c313c1448604780c0a23f0d8420b505b8ada416c2dc89d4a23b0c9c19d511b9efa130c2c486aaa0b7157c2b6905b13a944662af83450aad445e3ba84c4a21f194c4f0501f8aae156c2c985ef203e443c0f351158bde155a889c1af038544460e18544a21f06ac2a1510d86460d8a885c5b9095e194422a84f3066611c41e087450eb944262f58673070e0e542ab5107841a079a882c15105e1440e80d84c2a203195c17850ff866a1cac02e50fd8d5a13b43de901b216543ee7b2841a8673171c19c8b1ca1f31ea43de50e38b8a438a845c333211543de04680b8a1eb03fc879c14b024d43c67b190ef842a0bc2876c6e10e260752875c26104c608740f550e9843e0be2873c08d0181408e2dc9022a11713c48458788a1cb1ef480d87889eeb0ccc25784550ca23dd2871c659163943860469054a1bf023405d50dd89de0e6c3ce50d189de4342367c6cf0a35436e29990d988e21d7c3c650d7884a1ec286ac0df017d434e3698518a1a30e6c26150cf8342146a85ec2170afd42ce22b909d873a130a845c4710e6e1dc283ec0ff024d41b625184a108c2049a82dc65120470ccc2995005841e070a801c0dd017d3dde10d8590815302a47bb44198b4210627f3c32306cd3e0e3ba84c29eef004c36c478987361e227b6c5ed20453d9602490ce9c47388c836498384d640123ddc69d1ed91da606a87688da3177c368440b809e102a3dbc04f1f051ece34f8f768f6317647b247af8d2a42ca2a6c5230a991eb6026908a8f4b085483e47a38d2a42723cec69720b50ac60a582b08f3317543cc479580963f9a3c9c69513051e2634b90028f0b038c14145338a4214ca086c031021906ee01981ba866b00d419a409d805e0272090c043024102ce02080b283af01140eb41d9808a07620eac04503a9077602281dc83b701140ed410f8062043a1a7c047069d0d460238350869b011c1a64353808e0d4a357c6950d5d1d663db87588ef31edc3c447618f761d82388c79d0e211bae3ce86ea8e7b1ebc3c946f98f5e1be239ac7af0e791c2e39a870a8ecb1e143b2475f8f0a1d7a3a3c7850e8d1c263c287088b231e942c8475b8f4a1e8a39bc7b10eb51cae39587368eab1cac3aa47418e561d0238bc7790f291c4e3bc871680271ecc00946e38f661c4a316c7ad0c590176371805c8dc31b8402e46db8db6017236cc6d900b91dbe3de87b70ede132a3c1c6950f05131e34b84c689971a5c26544c38d2e130a262c6970989132634b84c88a6b148429a45378a4214da85dc04921753fd60258ff4a0ab012482a50918a4e4242857c43b215d41be027906e9fa3012c7e84fe5809a3f9280fc525203d3f8e01c8fe29fbb013c7ee502f809640ba7ebc69d1fad3f4e34f8fd29f93081c7e44fc581263f120f3c04d03cd07a602681e883d701340f541ef809a07ba1b3c04f06cd0dae027836a86cb013c1b24363809e0d8a1b4c04f06d11b0634d86c09ecf1a6c7b341ed809a07b20e2c03b0389139634e84e489c71a7427143018d3e0c02274c69d09d1138634e84e089cf1a7427341b58a5606d2197c529065d02f602480bc81830124060455d8a4e1572094c04b025104ae025812a825f012c097412d809604b205fc049017d02e602480b88177012405d40a5806e029208ac0390229049e02581268a8714942a145458a4a15122adc5270ab5156629385588aaf149c2ab41c38076070a0e5c03b0395071e01d81c6839300ec0e4433d807a0cf219dc03d06750d0601e8340867f00f419f4343807a0d0a17cc69f05f10bee34f82fa85fb1a7c17e42ff8d3e0bfa2a3c5250a8d414e02490bc8a8316fc2a0501d8d3a414a7bfc04d20391b3601e8f7e80271b3400950cf8172023c866c0910b5d432e02e810d0dee1b6a864c27104d22462863c3670a520cac32650c58c9a042485f50c38b4e0894111864d2183117c230802ca17f169c85f5089827e00d484450bf8b4a025c8054f7b8042119a3a7c18f0312021c05246b38d2a17741fd86b31ef61d3a85ec0df07fe42ee04880baa173087c1818260a13f149c0f2909ea16f1a5c34a8b08a0bb19bc2f385270ade417285ac04f094542ce2ed86610d652c7e2908523163d42ae1cc842507f52b9e330866315cd42a617590a88247048c85550b18bbe175c48b50af8bce42b61cf841ca15712f425150a985d201ea6d0cd7f19ca0fdc6be4d9f9b4233ac1fb8d9ea14f3a2c68c83f71d19388e025804d05b536fe68d8dbf032e387a690ce231b8e065c69047879efa1e1a852c527213d1c6e3d2871a98d30d2c63450a3807200ec850c6571f0d427e2b7866d2121427622c84c48e9b1e943a6508988da422284dc4830c99426614c864ca12f200484ac6572129423e134908ea12b00e401d828721291c763dd871ca12b0b9c156509383e6307a843d08700b942462f18558965313cc594508f843608ea3b6c76d0f761dec28c4ff19fe20f022a0c5250caa15d42a0478b8f4a1e2a846c69b0d3e)) (q (ReplayFast.packedGroup 6 0xcc6c441db83ea076a028c68d092610ec2e185e70bee18842928529073e46ec02891bc8e7b0df463a405187e6149c4da91bb235a470410a85250a560ecc07181c5237e01147d2805116f22fd463a8c090196050c1be803323890146022838103f2159c39e87170ea601445f38c0316e2050c01980c70dc1014621a805300a2470a8dfcbf71836307c5b281ff06fa46fa8e2c1f320ed470e83b80cb01aa2d828e0c3b318da307463e81f906fe2dcc8dfc0cb086a1d4c39e8566a37b0fac1c1833ea35b18ec3208527073e104406e91aca37708541cf91a70835124e21d85c3073e179c249841b0d1a18848dcc215234d319e6338c1d0a9631f28d5c68d0c41423606e8249211a3d92249c43b0b86179c24986c70d1a46ac31051b78d3a4234285841ca3570e7c2a484791fce0f9c8d584f70a1546d6160812c8ad31b8438b8568a35708541cf91aaa36739cc78385171e0546b612491ad1fce0fac8d8c08501713f9e1c18fe6a35b0854027839f230a0d5c03d814b094a18d43258647235946be28b9088a35b12648d5d1a708394696351865923430cfc1f34493809e152421d85c3073e46142f382dd0d921b1c34686890c42099c8d08493234a42a2249c39f0b8610ec2f3807301ba038c13b841d07d63f9c191849306222a94292833ea3532c7419c8fe6a34f092406e8278a34310ec2f385c30c42099c16e91a1234b0d5c5768adf0d5a1f1439991a383420c728d0c31304820c3c1cf869f0b5e14a4292833f073e0f9c1f5817b20ad461601e803707d526d615f824513691e6e3cd84f92309467e2ee8425233b06848c6c6b1225b3de428e50578d3e087c2fa905705fd2bfe1448aff05fe0bec338912c95ff1a7c144865705fe169c3264aa58d3e0a3c5524897851e225a442c14902591ec606d80be8f371ec434f879b110a221c579850b0a1a46143518aff034219bc3e187c50e121ccc8c6828f22ce05e48be896ea33317b40f1855ca31b221c442896f0d3e0a248b390c3232605740b2816102f20c4c0cd900b0bea029c326919b218146163d886ca964317b42d74a93832e34623d8c6c30d3e13ac8c284d1099a140c28084f70d6a1ae435e8f77162e2aa45748acd15122a4c21283990b7a1e0488587450e9a2c841e087b10a4a19541988b270c9a15b414a8545231a1562549c1a10a36147454984af151e109452e4a93952610945335195851e0b528c8c4af232209fa8c2c79b1609460e10f8fd295ff2c1c285850d0d5a1e4c3588aff134e177c1b08f6b120d1f76147830505f51e6e3cd87dd09f646148c18a0ea30b1f7426087750f864654285850d148e1ab43588793147e177c8c289a6a32f12bc28d51258b7245ba48ac06f0501225e181821f0601219e195846690830e6c1e247dda32a1e6c34c84c109d6142c28684fb0fba194c337889702ba21043c4886910ce459c144895c9083211442091971291225e26384c50736115c52e47dd8d3213ac3bb87750e161ccc3e186a30cde46643c986b10d5a1abc4d385cd0bbe18a41479179112e1f743f09167122a057429383610aba449432681e32021466633788bb117a2c648cf919d02ba46648b3519f917a22ec337828f22ce05e48be898aa33b068445e88bb0336029c8cc91672326430c0b2816102f20c4c80585f50c9a43044c5919b855e0aac0d582dd04be099c18e51998512262a8cbc28922cd225e147889711322c648c986b10606177c48651958d861e6a8c9d0c305f145e6147830321d13f5e07f81288f3729143658b1703421e6c147830521d2432413d91791cd11e6e58b81a11fae13ac4d38acd21662aa42828ae9095e047c334879b2323146c3b0877aa31f18a42c484c2a31b081c0e14fd79fae29128c5c21b22993f5e36586bd1fae05747bb89889faf13ac36590370ef62c5c0d0851b159a12bc57485050d7a3f5c10f8fd3131145f6173917ca313280421289f49faf13ac58b8aa91fae24628c3c28f0c9946161b08f6b11b9460e3c489f4a30317b433c83610aad45fe2ef86b0a2fb0a1c7e3517b8d0a155a8bcc17505f545de14881e8a2eb0a1c17382a8a2e7115c26251718be60c1c360516f866614da8b6c289225e3dda8b5c949084a25528b4c28921863f4a7ebc1a11fad459e86182fea2cb19e4326511f8bda447a8b1c5c722c3197458e458d8b1a130a8afc08500594576336855ca2b717747cf5159828e049a8abc28905fd45560e9823aa2a70dfc83b4f7785120bea2f0c5e11eed454611282fca29f157c2ac514d8162178411e5149825e40bc08082faa247047c334827f88aa09fa558c45908ae2ac2887c39d016217841fd505b829a04b27ebc39d0162131c0cd870b0eed26fe07083ea936b082c0f649a7936a278488789cf2292269c279905b138a068489189e3227226fc27c8f391fae05a4187505b89e61e2481b877b0342146c28e84af084a1b0c4df905b1359452e1878e92a29327848a3c653224d45160378450a2870a2415551419c1a06546a9513f8292049a7cdc6631f3544f62e3833ea25305a4824510fa21e44a289dc169226544d62fa85aea253273c4f09129136a13ac2799134a25326d489189e313c2273c0d09139225226fa89ad135134d44e633184af226f1abc7bc851aa253278c0d0912909fe26b43c187c30da614742128f71134d44d62e48f72a267) (ReplayFast.packedGroup 6 0x4a460ff81f917ed4a3e01a803317fd4a361bf837b18b54a2e06680d516954a261f08340a50f00c401a8b8ca50b0a84925528398ea145c63e5281808a01045b2527fa4fe30d40fa8c1ea4ff080c0fc8c0aa4b70e1c92d527d97e231c6638851718f149ee5c7847b16f549e60799088a4ef17ec6185275971211b4621527386e21b6a925c5250a56492a938cc3b18720ee45a1526f8a622f8a936c04700862ea2935c63b0c8e149c29484a7094a10041b2526988de256a92bd26717da495c5f45267a4ce145c28a8c76a4cf31bc2898c6ca4cb14942958213038d436e2dc833321b5498e215833318b549865f1846d17d1497e20391c0a4bb1494294833e8e2f1c5c370525b8a4e14a42438366a4b30f4c1c5833ca4af14445f3525587160cfa929c5250a4e2b14567856115954946620831b18692fee5fd85311871493e0f5825ca3a303948e8524d8c761924293852b00ea05640f482d698d318ec2ce85a50c8e149c0258049009e2254255842110ea31a4428524b8422071a924c5250a4e01dc03a857ea48f19647b9524582ce058c01652438b26166c13052418cae3f8a91fc323067d48f61d4841ca4774784093449f892e127c3265239841607aa7f1c1471fc548de0d581c2a46b0a5411182f8a20f15748838556a467151c1098b1c91c710ac21488e282db05b48a8517b8cda45ec326523181c603ac1f5522f8d061a2432649bf81d226fa916c5c3088a03841f6522b82d213dc824522981b643da80bc64b202d489e2d68223044a1eea912c3051ecd14ce1998532a4470e8c27052218ce20b5290fc1490251487632584cd09b63dbc180476d8eda427290dc5010d8148660a5812ca02f13a41d79016a42f1174250521586c219e4250521389b64122908c671241d3efe2938fbea41f1a7c8c3520d8ac2173c807520b8cf2155a904c28f05f1403e2db900e8f1b1e2c3b945338a660f043a3c7470f19481e1c78342a40b15b434952038a06111a900c69b0cee47fe143864ca3fb06ac0f351fb8c7e0aa23bcc7790f4147e60ab91f781d206928fac28d02220aaa2bcc5c707ce0fbc58e80e50af215dc03d51f38ac214ca8f8c63d0d2547be33882e71f9d47b680386aaa3d705a48f4c45d226545a634f916896231c1c58851e785963fd28f2c44708a2037c21051e38256478608181010c9947668ec86d8a3bf164c2d083eaa2bb45742bf43f187e216641f443d187ca0f442d751dd85160a4417846fd852a088c17f433586de0c8408786fd0669476e2a581d706a61c663a087189f7b0cfc19d85c71f79476637181d5046e02e2307c59b0b5a0fb2302c60f0c0a16ba381c65d0a8d107e3a087028833106420f51d7808e010c70251d58bd61b02395c3350e561bb28e9c0eb08a147461ed8450a39f039422751cd80f201d425f51cb85b2114248ac075122947260ab81a4a15b17c485651c78b2616841f651b79ec606928d5c07703491bf639586fca09701e4038844e9f8301d40d24e8b86ea1b72388c07905011bae14391b687bb19ec2f781e50ab10f2e32d8f7285b30f2c1ee85ae85a30b6431f82d08a9f04fc078847b02410f5624384be80b703648d5405980b63a3c02c836d07aa3f042a784be820b0414326454f80b63a3c2438e92887b14ec0e342c78caa150a15ec2c7057a19321eac05b0d163a3a02dc37d06e63a3474583d50dd6016a1eac37d1d1a1c440728ca901d639a403883791d120dcc745832307023a541b68bdf17c20f241ea843d06ca153c2d7822f1c9e14f40d681c48e230de474483731d16013c1be8e8d07023a5402c836d2096084c10b8e4f1cd247141eb822f1951016e1c08e9506f23a241b98e8b06460db419e853d1c9e0df4746805b01ca03ac654822f1cd11c36079810e80b30db402c8e8f06e60de47458e8906460cfc02c8e8f06f23a241be8e8d06da01bc1c08e9506e63a2c19186eb06ca15ac227452d8dee043a02dc3650ad6112a02cc05b06da05340ac8dbd1cf212f402c87111d1a0dc41bb837f1d163a2474a8fe706ba154c2a48e5d056e0cfc296853d1c9e069c0dd81d90dc61c32388c0590d161c42886c3231fce15b419f47119f821bae2008e9280b312f41b691c71d1a0164744837b06de3a54745836900de15bc2274059897a471c746806f06da11240a68dbd02a635e407880590dd61ba437c810c8dd712f48e38e8d07ae32a437583b3004a01bc02b809d00fe02ec68c46eb86da12f48868fc1238e3a340a68dbd02a635e4078805900ae016c19d83b307ae32a419f852d0a7a393c08686fb0dd61c4404e80090375471e1b6837106ee3a2c8868e88a38b0c8c19d51c380fe02ca8e0c08501b202ea8dfc6490c760b5a8dec20f038d2c868128b20a37708440e251b78ce20b4a8d6c0e71f49412e01e904a886f0df428b80d5086d2cce018802f166546ae04280a480a3179c21d85c300a246aa8c2c0b50621424622e84a4a11b119c32640518bce10ec1cf9091083a170c028908ca12301442e1843b0bce1a34310908d0876179c2e1868d0c421af4028839f230a106c02786890d0642448d6869f236e0c441ab827721520c3a8d6c04f042a0e7c2d78241235a0c4c15c8499218d424610a90a5212209140f3830d03621a7c2d7509185860afc84851ad80e609e26c4c0c9018e39ba4dac0d501963452249c031006a))) (q (q (ReplayFast.packedGroup 6 0x36660e98ecc87c711bc6cc43cf879e0f8c2d74ee59dca0c5c73953cb8ca20ccc9e584c988ae13229e7c66f094913261cd84c89dc33b8418c8e78a79b1de42ff53cb8f1a14da9e4d32b024e044c15553c78b2616841f353c5864a0d029e1c38d067d4cde99b82fea78317542ff53bf8ada4ef63368558a777063c071874e9f1b171c58e8f8d0a854ee60df802ca76f0c9419d512fa25e0bea9dac5430a8a0e0c19185c706754ece1388d8b9de2362c2358eeea763054c08a435f809e0d7c01653af841607a29d6cfc904ba09941079398a1f7168c2d385ad21f54eae0a68128a753085c141491b84e209a448d4d959e3e36542368f18a74f0a0c13053a581d60a0a9d1c32d08cd410e82185ad09c94e8612e905504c94e7e2448ff509554e7690485a31ecd4e6e01284668f531a5c22b87a8a73303741415397a44e405c1804f8d837e3e32919c5472466070a6c6cf071b1a11b477c5103a012116488187bc8f2f1e5c3cf51fb8c5e47ea9cac21d03be06d280cc64b051a406427444e3a726491427184e508ca0ebc016539388c60eb4270539180560cac9bf538f8dfa07129c6c38906c541461369050a71705a49c4c28f05fd472e07291ca8af319542bc4b218a4e2c828b3c69f22cd464e34f91929edb149c7b640958b52025225bc13f096d0a960a882a4a2f7149c8bd51a58b92469221bc143086d430e34f90c2a18f013c86352ef8d3e4bba909c4cd242546a62e391a8a117194484549838baa260a9bfc5eb26fd4d7e01d935ea0f7012c83d4fdb827a3f6a970c38325c1043e09d810ea21b0e3c8865371829a4dc29c3c40721a94d861099360887b084c21e52f1828e4bc2986c20d261949360a6924c8dd70b9c37551e78202479a8ccc67b2331470e06291c2a70b083c0e24d89819636224dac0d7136946d60a591b48a9b19842a647ad84121eb29c1c2150f0947f610391fca47f0e0c91f5381871a49728eac67323a93f761c18fdc9f9300ec7e4537f8ce6441a04ac105012a05ba69bc1951a6d4d4e1469352a6fb4054834816105fd4dde9bb85b7157d4dee1d184f709c94de69828556a6ef1b2456053758cf61572839c21520e54dce19e802501494dc6248812aa6370cec98d833ea6df19e42ad536d808604e436e5161838645840e2536b8bce0a0295ac0dd017a4ad486642578442095c866536981be101c86f53678bce18849b2c59908394d8e2fa841aa6c314f40e3535f9f9248dc32e8338a6bb037487b535b84a616ba9acc66f09554d5e06f80bca6ab025404985aea6a70a2c016535181ca063a9a7c02b03894d362f3839f2697170c2d7534982d600b283dc14920f544c634f9130a68f13ec1e5534582ca058480553438b860e7c8579341849a4cfe06e8f64a67b0e641e04263870a0d9212dc2630b46096a11ec5d504794cee2b683dca48f171492353399fa6196c99bc59b1ee54cd627284e708ba143a89ed13d07d90fa61f483ed0b8e48fa8f9c5b323e54cce06d90dea663117428084e0a08b1e4c7c787090f853d468228d9c9aa7354c7ab83f71ea14cbe7e892c30c994cb624d8128a657052c1608126a6530cec9828325082d4c9e37392fea64b16fc2a153238a622aba8edc0bb01720fcc11b91daa6430d8c96f8366820b041c082531d80fe4c7298fc07500e2069298ec0c501394c6e2e38542a5f70c8497d5319834e075298bc38700f54c561c2840306c54c4e1d9809c8ecf037c3b353118bee111a987c6870d0247823b3c4030175107e090841f06a114b61f980ba896f12dc2968766a61b154c0f5530b87ce4212984c38f067d4c1e1c483668a77478432b853aa60b0c8c1c1833aa6070e3425f530181a20ee404e52ff8102027297ec6750a0a4b3a97dc37106994be60ab92f781b6069297ad1e102514bce1c38362a5e303dc09442c385860ae43264e8b808e3a2a977c6570512120200bc017003601ea976c1af05310a8e00a801900f50a6e151829b0c994bae1df809ca5d3478496352e7872203a422452e5864a0cf2971c66f0cda0d9a152c115053a0a9432652e186463f9c1b192df8bda1562386c13b0e19022e044808b0b5d4b7624592d4a5b70e440a6848b097d48de1039236a5b30b347ec52d780621b7a968c3d90c264b4296ac14d1fad4b4e1ff84090b5d4b461c88450a59f17c436052cd88320e7c20b91c70bea46c2965c32706814b2620684130b5d0936121824d0b5d3f6e079810c8a7714ec7ed52c7829a122c09452c58e2607623dac07300e20cfc01581c6896b04fc235810f0f6a12d2961c495020604a2960c40f21754afe07f8ff49f3b01cc7ce52bd83d24aee01180b8837707cc0d381baa573104486f52b78b860fba95ac08f048602f2959c4f90315331618b8cc4a5632e142a58b8ea55f2d2c28b8b4ca55b0c5c18c8c20986f0c5c61b52ab811a402a954cbc90a2e2f1a925c2e7249531a60258c68a54f012c02691be91531494294834100ca017c4388849117a22a4450845124c51db622b876c98d318ec2ce85a50c8e0194024804f00be114420d84a70a0e31c463452a5818e2dc2951c36d23a24a32950c5fb17cd4a7e5bf813f17d14a7609e810ca5371d6c3b952918212402a946d28d18c60ddc63a5093a522424c6045299828604ec5c9529781b246c28dec5250a5646f294ac0d701922dc2949c2b71241) (ReplayFast.packedGroup 6 0x545620b9513870e0d9aa88c1a11f21543e3378692aa1b1df43bd901b1efa434431486aeaa17039c1415509811a05baa83c5dd220528de19883330a8228da820c27120812ca62128b28a9db3e74a76550587164792a81c4fb1e7154062e886b0a9ff142c20b536b8cd61b0299fc0dd267e4dac05f54fd825a049c33791e0a9f70e3401e804901ba41ca36fc13f01e61b7aa7cc48d083153de1cf843b07cd518ea7284f928c553d608a8184a26b087c89a54f381e24b5aa78c39b0b2151b634f946ca2df19448b752338b8e48ca9fcc69d27f13ede34e8fb6a8c316fca3051258ca24492a2bc5c328ad408e3289022a9cb13e40b482ff0c6e53943d9519b843a466a8ecc04523b1476e0fc91daa9df16e499e54ed87221122a25c673289553ae21d8416a9d347f49da45478b8a151a99ec3332679539e0378448a67b109499e54e58b323dcaa71c4f3151948ee2e785fc8e47418439144898d3619d432684ab0912053491d54e18662157c87150418b6a4102a6fc1a10a3d532e33c94caa9bb0c8c19e54db8bce106a315c62b21a153662148600a9af10ac2da8600a8c3178ca3054d5885624ea84ed09d2925534e08f8ad6a9a30eac20e54cf8d561ab42ee8aa6a99b17a412f54cb86c212aa4aac5dd12a9531e2ef94c69ea33d4479c54c98cf217bc2ac54c78bba23d2a62c2a1031d530e07c93b08c5b1484199862ca98302841d283eca97b171c80a94bd005952fe0a3812aa97b0cdc1f347038b7e197632e8702a2cb149c8b2520b8bde482aa02c289280952e600d94b8a977040409754b980c204521dac5b504d60ed411a54b786b60cba0b5c29702d60bea883c679220d52d658e9305203d459622e9164a967115c22a8ad2a2330e642fe911907f152c68f0812ea95f47049b483eca95b4afc25547a38f4652ae22690088cb7196c8b454a98ba240222c6c6970d561efc2c687bca94f3f2416b54298cf650a2a52c45d1549528e2ef9012a9431eac3b884c2a663486c2d09330a93f17a434e85c328bd527627b9222a93716fc58e41df83be0b4aa4cc64b05260eb42745497866e0cbaa4ac167075e13a29d0c1df2741524e2ee86aaa92316cc2c8548f81b602eaa46ca7f153e109c58b5489a912250a149c2910525522e06f90f6a91325e42138950a90f19d432647038a8e1c0aa42c38b082d455610d826922a9508622e850109d14e7614790350fba0c1433b94212739520e0b48f88a90300ec01c82aea8ff13e47c552cf8a064b3a90dc6752435439687286aea7ab4f54734518b84d2462a9bcc5e326f1404e8098788a8fb0ccc4ba53798ad64de458e547b8eea1e22a3cc28902d244ba2c6c7ab20361632a3bc5e708761882a3ac5b71ffd51ce89587a2a8e305a444b546f82d24dea84ec44d213951b62f4903ea8d70e3c92e54698c6a12aaa00c4a50946190c323846108be013ca0054678d3617cc81f471180e61c42a32c443067d518e0b48f6ea8c315ac310545f874613dc899901d08c61194a00d4010b5d51762e1843b27d5516e144944ca8b334fc6fb81951d21515e21d9455873e0faa780c5151e01514e2f892248d9f13b436790b2a20f0d7c883545189da1b3c8b9544f820a4d540b7544d860e43a2859c4ed21650b96143811305ca0aaaa25c5eb0aad4f0613693c0a8930e341a154478eb61e02a22c26d0baa18022a3c03d0076151a9dcc52528891c0e9dc8702a88b44c4144845f22ce1c0c0b281bf2181510e33a84a0a117115c84544a984da1754254544180be00b2a1fc3a307d950f60a88114a87705a410f9156a87305a40c545d98a4617641ce8590a86f17a418954358c86191c9a654338cfa430aa18c237062550be80c942d8b4a1932a15c66f0cae0a248619156a0330a2c80c54298bda155aa13d3530c9950961d484e4a84719c432b82e70d2547c631a91f0a84305ac26d900b241d507e2fa841ca83b0c4c7e95275a4ea312aa0dc66d0aad08fe0228041047d506681b878890830ccc42054178c6e18fc3495415809a013c2ae541380f207a2483c269120d50460e98798a81f06ac16b540d835607a2a05c3191ddd502618d8e90a80f171c58e54058cba459aa01c30527394e561489394a13300a40159098a803088410e802ca79b19442da93cd2045210623a8841021602640c245f986661944290839b09e216d43c587450b22408c2fc83c0a2eb195c8ba53ff8d060a929fec46d1d5d1d7e3a388408c5b11c43af862ca7f71174326484189e22102919c02b066e48ca149c29300594fe62fa83a90b5d4fde19f83f0a68f17249a34cc98bea105a663ccc9076e331a8a7cfeb0eb608ec2ff81cd229d4fd62f586730ab13c5e07c81149b2b0e3419d44c989e213226c8cf171b2236529f9c21d03c206d29f8c3f107060fa29cdd39b02dd4fbe2f983091ecd4fb605180a101710ed61da86008e071c0c2a1838f06754fae1cf83eca7d300a40b753e786323a42665cf1b0772332a9f2c5990c413ede2e18fb6a79713c49e553e380ea01bc13c53e181c6029238fd01b0e3d4f7e10a8278a7bb03fc9954325864a0ec278bcd9508d611bc78b4d939a6e3a126c8cd9108d2364a69bcd371bd94f6e7858f0908d23bea9ecc12700de43da9ebc457073a132a820c5d320814f5669793d3832a37729e8c307043e0bf27c6d227202e0bfa766c65d1f19)) (q (ReplayFast.packedGroup 6 0xe456589f9066628f2ac1c68d0b2a18cc6048c632b063dcc3478c7d2b0a060c1198b58ab071a34631868f2b0631f4ac281832ad556163248633055e2e642368960ab07318c63e8c8308d22b42ac0c215274949869308b7e917722f445d8acb148d55f69318bf4a4df560c6174acb8b4e192493749b99596074c4dc48c18296005c99542e991821b24174557784662d1aab8cc03167a0ee45ff50b98b3a165431090b9186948c61168bd6a1731494295807101ca071485c48c1a4621a34460556b96b208cc604544196722f5c1178bd0973714ac294806728812d7e5cd8b5f032a2ee2918d2310c661924154898caad3097c1885231a4620ba42ce85952ad655b4310523185d249448fc9230a4a318ec31986190d2548c617492312ad2186430f9250aad318645fa52ad97f214c4614448f8a4e14a4247836697ef2fdc2988c16a4ef0e2c92e526fa68a0bfa918c55f118323044629231131946fe31d86490a4e14ac16a87ad237d498e9378bd0a463508c17386330c92149429582a9270a192431982ab2ade4be48fa817d02e242fa85cd5771811261e2928527130d0f1e2d28595078d309629585292ae1261e4c08561130d0ba661282e712fa3094346868f24960b9c365956905d242e402f806700e61e94074957d255a10ac288927709f6253285cc0730d9642e407580e52b0142e692b85250a5213ec19f8961129a1494931842b21722f9a174d569184a1a3417482831f4a09c461a923117ad560e5c3846d18515606138957f97f208cc5a0557d84e230baab9c5950c6606047b952ad84e230b293bd277190549260c083e6984b3094aba9573249255a49568271034a2f5aabdd57524920692abac5250a4e01cc038857eaae7149c2928c25042e42f40398282984b55a431d86330d2655d49188c24aae3491480e52318a4a149c85c856103422c5285cc1a1161d3096ab4863b0c661a4cab895752702169432485250b2a309413d8f6320c62f445f18531161e42e41698209050603ac918957317cd42e6292830314793096ab4863b0c661a4cab8957504e24e04612859d0a4a2f5c5fc8c2925f214c485c8a3c984b1b2c48d8bd7184a169c32485950c660c447b9957982ea0bfaabad571181255d45fa815720c630d40d280e12aef08bc5ac5575988255c460481fd0566149c295814124a209ec62a82370f5a307c393c1a703aa1b8c39382e2aae710ac54155718a4a14ac0e485250a564e14292852b038a18cc1728071034a55be9568bdb062a2f5aab6c5250a564e12950cbf525422f5aab4ca47131655a42d386490b2a18cc36582ff228605e47b9556b8a4a14ac109556985ce262aab3cc070a62317aab2c3ed06814aae07f92aaa6eb17b41b09374aac70e4422751698cae52048b453df81ce4f7a83ac39120e9558672a8e73045e32c29b2c59326c9557e2bd857d00f53d4e7ad8d5507ee3d4a911c45d24454d66027804b08ba4d62aaec67508ba5532a9ec3a92a79556e2f8839f084155660328061097d41362f3804f00920e7c82655578b8a19542758f728ce717ac3399414aaab19b4a0a5553832a3a8c1fb8ea8aaa30e1c1c88416aa9f15bca0d505f8436417aaa6c04b009e12aa9cfc63f273d552e32a856d29d14596027845d0d3a19348b28529201601b41b25549849a3d928acc0f722b14c5e0279316aa8f0e7c1eb83230835551669092c309cd53be27994eea8431944279862ca43750842d0921aaa870684758554182963f5a2c8c6270b21454605c90f722a154fe0c98d40aa7b17c4210553b873e507aa9cc38506cd509e32b869d0b4a0ebca13542d8d3a50b4274542f8cae1a7422e85010cea50bca105537a5e2529aa9ac1e326e952462909490aa67037414043c781420fba1e1c3c70b060f0aa98c65723fa079c10582a88427084c0e2552f852a088c180552d87422892806d0371efa4032a95c087005944ae89584c6a7f71a749fd5529836e4492a93c657007600e415655258cae47d408891bb1f0d3db61cf8f6caa4710ac2da9444a9d319cc2f594e92895407e2b5901f29d353a42ac5521823e4642a75c39f29d5547e74886bd1d65178629085e08e8f16e481184f30e8d54760d68226aa0f16b41f3547f8bce105a88dd03722354fb6859844d292517862dd85e0a7c705748b6533d8bba177c46948fb8ba2177c47d43dd92060f744e047478e8e4cf2115c58f04554666a658361223e466409290248eb3465c3ac877ca35701cc8d5523b88760e7c2f390af082e4fb491f9456a26f1f048bf508b88ae0ccc2788474878b0e6c27884570b720ccc34a85210f1a1e2484587730ee21e2c3a285910e6e408c1e283c10bae11d40ff837f01a204fc38b475f86661d7c8924ff186663d2a7c8c5b309da0ccc1cd878908563fc2521c26b047929063699032947f158491d484188ae210251bc5e91f6d28be1d484e8944b170ca364a19a7c6418a506c39d2a0d27fe91f841a845708ac1e247178e2e159a238ca2f1482194c893847093e7068489b4471834227cca8e8a43148211c435885d10d9228fa238ca0d08e212bc50c8a4109e61ef43e1901b0da61e247c88a2528fe27fa238ca0d09e6146c3bf877b0e6e3df4a8e8a43141a1abc35886290c4617442388a37147d54763618a408f1b1e243c69124aa3713b4867551989ee3e2aa8bc5f1082d) (ReplayFast.packedGroup 6 0x190429386330e2a076c03b815902aa31745f180cd0db61c04460c37324d6278a38ac0c30db61c0406f80e92b211c06ac68c5a83b7305c0eb8ba70266563c022803103b630a49438c6083b7075c5d393a91885075e0ed86f10296310ca188701185226e40eb8b4723622dac12480b90042049a0ebc6f1188650c43808c2911820db403689b9042a052c0ed82f10096305c022871500621494295938517fe069c0f9938303ae557c631854b18b20e1c1c28c5d18b604fcac986daa3631bc462194310e0230a4460836d0296076c60b80450062031409684bb18ba04fcacb48c19372085446049b98a4e14a403980dd01d6038c5b58c5b168e470c1f983f713711c060a58c17008a00c42ce85a70a4e14a413381f52362097c947870100e602d406d80df06ca2f8c62d8c59027649ca380c14b251e305c0fa80450062562c5f1813b0e021b6aac5c14b03494a3e06180d3034a2f8a8d8d28f0186033c0648b4723622daa380d58b0e014a3e60b80310d1a318cac59599251d50c60a581db182e01140188237286230a40fa823916d6049c01080b90186036c06f8be318b604ec36d958d86fa4a343488c5ca86308dc62181db2862085460b80310d8e1a34ac6868f0502318c62e80c3027e4a3aaccc13f0d1e3172acbd58f0db5565630f9580ab271924292852b0c6603540688be3168e4e147d341db83b60b0462151bba3762ffaac7c1f90e031a34631454f97fe55b461441db8566305c02287150e0200c431d86490c82149c3198ba705b604cc078812108f24ea461481f518c2153c94380730186563c86386db16d6316411c834703b54a1e94381a52b232dac0ca8be28a9f04cc078812108f218ec32486410a4e18cc03b8159218e31742a78c58ab1f18ec32486410a4e18cc03980c301be431cac786daa50f06945f180d303221b6c5e1936918b64ae494353a9842a4ea48d38b6aa75306548d68be2a51f01140fc86daa1db43b483182dd0c7618cc8dbc1570d2543b60738727046e085c30d82808e4f1c9c098814120c62f8a393d1b70e4e4ea40fb956d008a2ffc94781a721d91c9e39382b3056e45645d353a98a4a149c1b693a918c64a341ba80eb0c3e31647da8c60ab1f316c943c37118b11c9e16e956d0e4e0adc5d38b8d17fe069c319813d250e07dc022863b236e563436c86e303ae0ba4631854b18b2563c1c38692ab1f149c294836709363182ac6c5250a4e0db4ac593a918c5562e1b68c0106ea123e2478c588e4f2e3409e81f70e4e2ffa865c0f1219546de18a8c292b1a2dac0658c5b2b162f8c061861f236d5636ac58be31886092450c558b818e03546218b6b18b65626124861f04f555d612491b0a49316942ca924900b54ea610b861b0afd4ac609d810c97530c6c61449e3a18e31624efc0c701a62d9a459d5750322064c5ae48138092013413242e98c364ea204fc9df05d222cc4098525013e1924295863304260aa45d449df85d2149c45989df0a4a2764958856113c61b2417488b313c94ac604f8c4105d222cc40986490c662ea418a92b10551561e293852b041207aaabacb9d032e2d82a93c0390a5614a404680f900594ea6aba93a8a173149c2959079841a07aa459c8b3101222cc5d4c807159624e245dcba1176e152c5d448b38c66027c32482a90a4a14ac4598063038922ce32485a7116622ec17f82e90a4e18cc04f82a91f461674470956d210522ee04f86492a4e18cc15580f920160ba429382a91f460234174859d0b4e4d14470830f04c922ce17485270a5608dc0f788b3061a41e460948b38c92169c17f85270a560ba411b81ef217208dc17485271176074c4599344a56355b461a507988e2074c4704c6780ee01e4178489fa5622e6204fc89f013e0ba483c807700f20bc42928529268e0d0244fc09f0a4a14a41a0868d05d22e6c2938b2b013e41e41c583832b0a1b2c9c08c6706da01cc2fb88c3130e424c1d9889f1f4a560aac2d58518c9560eac18be4a0f3497404f473d8e7a0e041bf8c6c8e7b1cf463e489f8286145c06a889f20f14966292852924b1561663a854b1835560e5e9854b17e955ae1d98340a4a714ac29281c4a1730c4c6094c0186f60e0462e4b9b8a4e14ac91c49b986ca3162454cc590a62300204fc9b9250a027c45486c915a1027e5cd89b911521b24347809f2172187cab59253046208cc5fc556b8b4e1924292817705fe060c51e85312ace11a460250b98b4a14942ca90b924a605dc0c1817d07ce4074842956717da499c58752538a4a2cf42988b24a17316942ca809907d608ccab88a8c973726e445486c917fe2e6c30f95770b4a16540bb818318130f9c62f901d21092e6e5ff822d185126e645486c90c9218cc4c382af1319261e292852b237521be5a38b4d08da2cc204fc68f0d1a0ba4437809f00ee0bc40368065130e1924292852b038a30247d6823316b204440c1900b190630941e3908490df1a340388215186a0c647d28bf4813f261c34682e910de054417880390a5614940e2809f118a01ea04fc1111736027cab5486f8d1a14ac29382e903d6307c63e8c6311522e64236887110de26e447f896105de01ec13b90b8930f1b2445448bb902622d40e987e4915314ac29291bb0b2a18cc45d958324a61b2c7b991271152261c0c195852aee2ffa4c3c6490c660abc4c355858a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x11460c44b980f249721c7c0d525490aae31d86490a4e14ac0f481eb04aa0b520d3c6ff071e0484292852916c24c2493b8bf50c3a2f440ff8033009200f45f3837f09724e045f481a717ae4a8406b82ab26da2e7407b900b010a5102155c0d70ea61eb41558bec8f5b14942949289045e2ce2155d38117d2149429485112ad610e20d3d3810c7618cc34984b9009214a4295803d17ce0aac0688b39010a00b407b8b9d27022fa430e8bd10e2a2f4c0d380dd17ea0dfc10a8fcb07062f9423d91da855718745e8871517a6069c06e84b927022fa41558bf517ce0dfc0ff8033009200f42d386490a5614a43d68b39010a00b407b8b9d0272476415982b717be2f6c124821505020bfc363830e8f5b08cc5e846efa6260d0225ccbf517ce0dfc5bf84b91672034437787ad027a04fc5ed94fb17d11eb630e8bd10e2a2f4c0228bf503fe00cc29285290db61b9c3d68bb92ad64bfa3d6c0dd0ed71c045ef46ef89721874a2044b996fe12e409f86ee89732f9c25c80d717ae4a5c1248bde897314a4292834117ea18745e881ff00662f9c1bf87ad1fc21dac1f0938117da2dfc1bf8be90a2211ac25c47ad8a4a011c3d646efa7022fa230ec9870ddd0e3e090838f0dfe149c1f98fdd17ca0fdc30e438f824214941c786ff0f5b48fc5f247118a4a48fc632438f82420e3c30e92770e2205f40bf8b8c8e2351ac93b8c7506ea0d146238b910b4a1674053841b0c92149c29586330e221eb4ac291ad2ada0ab44a94711806231d402080a7185a4a5410186ef270231b409f86dd0dd21c4437292d7175603bc99547118a4a14a4235834118de0ecc1f0931d16951bbe9c086ed8c7618cc34946e5826653ca21ac5250a4e10d230ed27717cd10d630e90bc858b0b145cd438f82420dc41c786ff17da51ac21180cb0a4a14a492e834107660f8459c807f013a1b9437686ef0eaa02cc21a82370bee1c4495046ff824246ac92e438f868a108c1b880cb008204842ca84eb0dfe2dac5c6817302fa2df45a394c124ba00f4292852b0a52019403c838f071a00b40e28bcf179203bc5dd813f08d607fc96b4b8d8b4a14942ca85292ac92dae5dc84eb0b4a16740538423083600f42ca852b0a5218cc7b9885b248a2fc44dc8bde968f1494294834093731af428646ff89d616940ae83450b3a029c211841b0b4e19242ca863305fe3dcc50146918a4a48fa247c1491fad056602580ff118104860908b8d091e060c0ac8b46891f04845c689b901ee051c348848f0dfe00e462f8c25178526e6348848f0dfe18ec2d286470b2a18cc5d384a713722dac62f8f73210a0f9c7b4926a8dff18ec323804b009e129a247c69118c2122c5d386ff0d2231842458ba71372317c0908b8d0b4a191c0b884e70b4a1654319848e978700e42ca900b022a0f1c1e5908497532c4c56484ed16011a460908b8d25e22e9c4dc8691203a05c437f469182422e349788ba71372317c2d285950c661a445f1848f82fa123a348c121171a4bc43488ba6937304844dc8b8c96d704845c68039184a26e60bf86ff8d222f8a247c3ef091d1bee024915e8deb187c8e9469182422e340c8819517860aac5b5454f81ee402a247cf7321090aae024952683b7149c294953882b308cc118854e824304840ac8c39040207f42a741218d22056461c813d05562e9c078810d03b603c40218c5b02b230e409e80310a4e14a437a86fb0dfe3f841b6928d06e231641b3847902420acc15b90b9182d0aae0ac8c39027a012c24786fb05562ffc7ed810d178603bcabb88c18a5614a401b952a891f1a440ed848e8e2b08241238f7e891f1a4462d848f02b230e409e80310c7618cc7f0804718b21c541c383890d251c56018869118b6123c0ac8c39027a3f840208b6b008e3164293852906ca1044630448f86da0df41b8848f18b91a460ac8c390e2a2f8c5d488c10d222daa460d58918851a4638a8be30d22064c5e1471582b230e4074871521da305cac391bf0e4f05240d247159852056418a8c388d231c545a386910557149429581c902b21924085863305551c5638a817317c51c560ac8c390a4e14ac18d8c431852187c3d68c170e4e075e11b827a82b3075c0ac8be3063230a21a6c3f3069905660eb8c2902b205cc1188b468e03092487b41d7ab2a075a0acc159168e075c3809595185105665e18715118230a44dc80f302b2278e37b810c9373075c01b813f026631745d3839120f608441168bfe9183075c01b80f302b21bdc10a810d027e04cc62e8ba7072241ea38acbe3178623040eb925f18c1075e0eb8c290e2a0c645f148c183262daa38ac1d7185216942ca8701168e05ccab9818118111c06292852b045e46ea0ebc1d7168e55b4348c23317fd075e2958525270a1a4410a81d702b21bdc085859d0b4e192431982af0e02021c5e180f3021a04ec0998be3174e4f7c15882648e0316942ca93e107ce05ec0c08bc317c603cc9584691842a469c62141db98b6032c06880d516d62d1c9248be282b305640ebcb9b057e310a0acc159168e00dc60b81d7174e04ccac78031008a076c36d810b0c8e192462193a91852034c0648be316d6012404281732521076e293852906da1c040ed869118c60dd462c8365080231820edc36d0c76192432085270c66230462e4159982e075c5d381332b1e0114018863b0c92) (ReplayFast.packedGroup 6 0x14949c28fa70002032c37d843500ae31f45c98c0518ee14c493446fb832e2f1a02bc52b0a4a4e14000836b03b610d402b8b95170649ec5cc84692645015e00083310a4a11b402b8c6b1152256a02bc0f100ad1bbe042869191662ee225cc52b0a4a4e1400083310c660214324817317d22dfc5b082af08da107e065895b17ce10d4abe438f801a021406186470c920d3408481730ed5026e042809b17ae2fa45bf80c901ae03c45b08be708662f9402bc47b00ad026e00686470c9205ccab98109069a026c1c78b7308f6107a1c7c479019603246168c2f03b611ec615409b871e107c06580c9185a0dac04d441f96ce2db425c9294871f191c31d8345094e026c0648b5b01e2015c5b9434d806e14ac29486fa80af015c000846d096d026e000833124de2aca006c08500a60004198834d019e0e3c377836b03b600346158bd7174630bc23d841f02fe2e1c93780f101360cd220fc001066216942ca83ef0a5a30c2006c6ef071e0dac0ed80850186000419885250a4e10d4388800d0566561c7d28b9d17d22fd4ac18be508f61a42006c711069a031404280c3001a1c547d28b60801b1c443778435071e0dac0ed808500a6015c02a80c300021cf47d28be917a6560c5f2832108f60d4420f873f001a4b1239ec711010a030c7d28b9c8e231bbc21a838f0dd90dae31d864706d6129a377c38f069a033c06280d1010a030c00086490c662f9c5d58b71185a31b438a8c1b1f4a30ec8df82b7034a053c5c8956d055a11b4490438f8dde0d34068808517ce055c1c746ef81864724377470180020cc42988bf717f60adc5cf46ef87220d3406780c5010a030c5b08bd70dde101c30f844e8ddf02145f8469195c655b4931452d877e11a452944b983b60dae1c2926a869b0d345a485270a522d5425c81db0a5a0daa25cc34d16922d5425c8b348a5b10445a580cb165d12e60428b3900020cc431d85a50c92165431984b9166e05d41f78b511ee642140b181671f16459225cc0c3032e2d14597843308222d2c05f80d704922d021a6c34d010a2ce425c8b2f0a5a2d2c06b8b410e2a2cfc3488b3500020cc4324863302aa055cab68b43237e21bc15692928d2302141c78b388a5b2d540428b3909722cbc1a6805300ae030c29683b323922cd459880f100020cc443783348a5b101c59a8b3101e2000419892e710de2d3423d84b68973021459c80c3019603245a58b41034a10d431d863302aa46da1c7c0c303490d360428b390186053c0d24085810a03341a680c7165e4a2c5a28249270e2d52042c0d5010a0d341c780c32aea311a042c085069a098e21a95950dd90216063808504c62db4000834d086a2de42958525270a2d8c29880370186149c1c884b916ba10e45b2854b114641cc8df8b69056e274a25cc0c7010a4b6c5bb4439809a561c83991be84c7031c042826308022dda219c40304c50216042834d08664152131c5270a52098a219c085080e0d340618432886b0e4c21a443381720924628434d81a6277c3d680d5185a497c61941a78c32113a0d1cb6d24b62dda090c317187500060909381024251ac000405d8a4a14ac93f938521250006000805d03f21bb40d381a3000201740ff86ed17360afc9258bfc8347068c93f8ba103222ef40ca8b65021e304a0d1c2c524fe0b14ab6909280bb00040f886ed0a4a14ac0e2805c821f0374380405da1262e6c15f8c548003048492e800116d62d34292852b00f207141198c048003069c00081a3034e000437681210972496439e86910c3a14b40a185250a5210cc01886db00ba1b9c37b87410682048425c92590d22069c28b8c6518e2050c01e863b0c8e0ecc1f08b4b0dde027498e84d1000e002c5b8810f00924aac25784a7069a1422219c1a70002145c37681210972496439e86910c3a050c16e85250a524a241a0871112a62d2c1d9810da64e1b6a000c1210a4a14a4ab58121097249640d385250a522d6425c812124b21cf4376852d0d22000430e81a702860b740868b4712a610cc36d805d0dce1d5497f8439171e05e45e24439a4b22df492e871102f201cc03c84390bee17ec1418bbe96fb0fcc5c88b7d08720fdc2fd8b5b21c22e1a219c61d034e050c16e895300ba1d542194b47968e0482086c4b90242496439e86ed0a5a1a44000861d034e050c292852900621b6c02e86e70dee1d5408692890867048492c8b4b169210e41fb85f70bf62cbc5a080dd042a0a0a086c09d000e0432000c61d034e050c16e812124b200f4292852924ba0d0403283e12516254c36d805d0dce1d542198c6516964bfc5e3809d263a00045b8847b25562eaa4a9c031006600bc4a98b308c3b1874162926c96b34a24945452d8242149491f81a7024212e492c8c7501aa4a0c0a1873d0a4a14a4635804716d62d6401786db00ba1b9c3aa925d068201cc1d9809d263a10cc03e852d16f12dae09084b9168f149429492888e232e440bc8bc68d231a4409046ef834e048425c9259019a4aa43888081005e14942948e8b0dd21bba4c3c5250a4e49442bf4953967a4a145a1454f8096153a25cc12124ee12e23d6c0d3019a2d023a9c143026a2eb237fd16d061d12e609084b924a6069c93386490b2a18cc7b9889d0dfe0abc4bd46ff8b2a18cc7b98121034e499c01e85250a5614a41a094c1005a04444bd461d808e)) (q (ReplayFast.packedGroup 6 0x201e0d088008fe71fcc0d08eb309da212a3f9c04900961fcc40085151aa206547044801809e01247558d2307ee3a923fec5111d551fd628688a1111a21743f984ed10e11fce02780491ea51fc600a822326911fbe126933e8fdb0b2c32647e981fe4f62156c65705591f3606d8fa4857b052c96182bd024e04b424e91e08f9700045a283b9188d11f600a8fdf20790fe62ee8459073a427423e851107f11ee682980bf0176113c224808f0bd24d2a3d6c0dd21ee02ec1cf824c821b00bc08647a98a6211b44ad476b86ee00d406a81410db51d5633886928e7b0b448bb82d48e2b068489695008deb0e4437a4625806200bc64544f5a6d609547cb44778ba61d6c3a68427223108e611c8ed688e700543229069207d10e60a5910129f90e3e16082b10cae53f2163c42b084e27f211dc4770c4a11ca036c21f04b901ae73f8d1707ee39f2033c5bf0aea0b1a01dcf3119a20ee47944039804a0e94a60925507dd005627a8657007200ec7c380151051014e16e91a2807b16b41f540158d86005421c403780a6352200ac7150eaa09b400a806700d608ec14085df0d5200ec01e8037214642541c7830d10163b0477590290a621ee201bc7150eaa09b439e8653002a019c035823b0502449c3f48067006e00ec03687f308a210ac65f82331d851d5611d882321461ff23a0c5b30bbe414480386ac8e7f0eec77b473d84761aa4365423b8e2a086c2ef82690e7a1abc3e08feb04761b240e68801214a425445781d310211cf633286c9212e204238ac7150cae005401c803b1f0e1f3238ac0150f951bbe7be95008413178caa740699efa45fa00ac4f50dde005432890a3071d005627a9095002a1c541448829101601a4816873c80d31bbc10484f5051220849a38815066616ec2908015212a202c3328039050a01a401b803d0f821ef43c587a922de2074119822d09f232f4831818e8e7b0a2436488228e2b13d432b94808df717442ff44f58e2a1bbc033806b10021cf414187fd04e21cfc3f484f50b921fc43f984ed09f6019c01b803d00da0fc41f786fb1e151cfe3fe86ef00ce00f403683b306661fcc228842b1ded1cf636488008e2b1fd410488008e23174480746fb87fa113a372c0430dc91bbe3f690a3103513d62e48037007a0e8c27a83ee8d23091416b425b84c23f9412d4629912e0a3c81881e50cf6388a308c6292001112e22583ee8aff08c47624555a0ce43722a9c1971b91151e70e8a931b79005621c80150d8621aa00ac5470cd61b1c36188290be645c4183801500ce01ac10f93a68a8f1b0c44d86c30d8e22dc36386c30a8e21640348067034a00e401e806b00da068414182711aea3ecc73592fd08da12fc7384547916e10a444484ed0a671b5c85944b99d3a4ff46c144398872201a225c39f089d10e6851882e886719d4848441f86963fca1c7c821041220a200ac067002a140c05d43838ca2436a157c67d0cae0a1c9fd42098cb2151a0d1c04d009216b42d0826481b301140208dd91a0203641c784331936068c2e185c71f92374c10482ae834703648eb81a30b7e107c1c18e09008a376406c81a30b7e3f246e9843319360ee441d822f0a62379c3088e12870701146ec80d9034616fc7e48dd30866326c30b82af845e379a0d1c0411a02475c1578e0901be068a157c4331936475c21c8e13055e210c1c1844a887310e42198c9b071e03640208d01008a376410685391ba608bca998de6889710cc64d91d710860ee48e28e00887310cc64d80451bb2475c7e484351ba6384c15788a5108614c41c194dd1c0110d610683890aa615fa219c0411a020e3c94b4383870a0e0c70483b91c01107e7008413870653721c7c0451bb201041c78d0081b3010468080451bb203641c7c2551bf103660208d01071e036464d80dd1bce01146ec841323fa08bc6e94413808234041c780db1b9203746f380451bb237e415f831b1bd90e3e0208d01008a37648eb8bb517660e3c20f84131ec90abe15785fb1bcd107e05e80250046023c048855528260d921c7c0411a0201146ec91d7176a2ecc1288257259202ea157c5f7008a37640208d01048e0826104953283470e14201844a813716e429940539e8a0fdc79f400d810a000432386490a4a14ac319800d00a62e740c0817d02e62ebc5bd810908de0d345ae80c901362e8c5db9385173e3e9c298895a8137014c06580c9175610d45d14053801a0214061805302fa026c0d18be701962d84aba8bde83470214006805302fa026c0bb8bb9116605f421a864902ee169c17f85270e2a10ccac1847081370034029808502fa14942958bd701922d841a681110392015e9188bd080a70034042800100a605cc0bd8b7f17da11bc02b8bd70192035c5b08be726d22fc202bc08500020cc432485250a5618cc9c2838f055e107c5b04053801a0214323864902120d3434886470c92042402b800d006e030c2d285250a5618cc0c0957309ce014c06580c90df60e4404d9385086a10e47d381a3032e2f2a0d1c0010662149c5d49085078e402c027889f000211bc3f7409b832e2efa029c6470b4a060427380012ae60d340298b5b16ea03c4237908507660cd40d14057801a00042d386490a4a14ac319809b270a0e3c25c86ef1f4e0bfc02b8b7316b611b449540578c92003404d838f09721bbc0c086330a56) (ReplayFast.packedGroup 6 0x4e5a00ec049009e06a420c801d0a160ea420d85a30bce026445c94e5104902660d480ad003a013c02484190a160ea420d85ed26c6077404c80a90fae225444e87af0f821e2c0e792471121073e2b091f306620f9c41c902310bd02a60d4804f0092106400e850b0752077411a83e7015a4d8c20d85cd01521ab43e087bf0ec61d6c7f58661003e019419f81cf10f61f8c4368f990b6e09ac1a48798839f19640e742358092013c0d480ad0832007428583a90836168c2e680a90d5a1f043e186d30eb6007c032833b046a10ac2da882f0bfa13cc2af856110da438c4304235908e539440b40a98352007402780490832142c1d4841b0bda22c405681a9009e012420c801d0a160ea420d85ed10ee52a43e0875b26c61f640ee801f00ca548c41f83e7039e196419f40998352007402780490832142c1d4841b0bda077432780991ee622c204cc1a9009e01240ee8099113a193c7b940998c4606a4056801d009e012420c850b0752106c2e6936320021f043ad80990faa02a441a842b0b6a09ac30040a98c9e00740e7887a8133013c02481a90832007428583a90836168c9b181dd013202a43f194e50f9d02a63278f73108e1f2421580a909e621b204cc623009e01240d48419015a40043e0875b0e36193c00e850b0752106c2e6936303ba0fb404c81cf0fc616dc10d826b046a17fc0db855f0ac2150c45341cf8352013c0248419003a3dc4285401d839e06a400e8f8b0092013c0ee834706a2222a1a3cf8b003600640b78f8b077a222a00ec01d039e0d1c27784ed10650d1e0e781a91f16012402781dd003600641a3816f105a0ef6030805f00360f2c0d2811510a6061a1a3c1a9039e0074024804f03ba018402f8351108e06941a343518ca61a9a1a3c01f00ca0cec41484790092013c1f9804b068e06847548d211d46371c0bb92fb1b061cec078813313c50d1e41481a11d520ee46584335832633fa00ec1cf03523e2c056887f1072007444c85e7066a225433085d7068d00767c5887f0ba200742fa8335112a19841a3d01310bd0cd633c9414803b00547c5887f009a006c00c801d0fae0cd444a85ed26ea441a19ac6612946217a0e7c1cf0352013c024839f083617b42e685a303ba4d8c1f3904d1f1602b400f8065067e0d1c44387e1162221a43d787bd203645cc0ae833510490d1e1a387c10d610d1e1f3801f00ca0cfc1a3924711610d1e1f3801f00ca0cfc1a88347248e222a1a8c7d30eb63fac02f804f00c609f42db826b0f323bf41a4c54b0bfd0d1e35687bd203645cc0ae8335248e20b219ad1571009073e0d4804f00920e7c0ee83e7003e01940e7833f0caa3dcc44e41cf83523e2c0e781d1911613b443641cf8092013c0d481dd003e01941cf91a51ee502b60d48049009e077419088c48153013c026803f0092012c7038edb1e9a353c08c811d03a2073c1a38349015a02a2190c6531ee507762c98599083506a60d4832103ba2122190c1a90fe6207446241dd90ba2284212880109e621c20d4c815107607743f986b3085206a440d83a3003e019445c85c3234106a60d488151076077421488450d92211a0eec0650d66007c190833d107607740d48815100220cc3c187c30da60cd423494de866b018402f804b1bfa065442c432183ba20ec40086b30fe6007c025806507464cd4190833508de0cfc1f88dfd02e6065474c43358d66206c43643218fe60e8c99a801f00ca4fdc0278049009605dc0b98d63032a36820eec6b3003e012403281dd067e35120eec7f3009220ec6a8850f08ba012c67d804f1a9620040d4833103ba2a141f8817719d211bc07881330669077641d81a90bba1fcc3c187c10e9a0fec1cb933502d2205a0d4c815107617743598695009e013400f804900ca0ecc2128399067a200442190ab1aa2352c6958b6f1a8a1d2c3a6850f077a0c841b787210f8211e40d4915b22fe1ab41a8871903b9210e212804b1086202c0d08dc29087109440083b300c2017c0ca885310860efc42cc1a51d31214e02f80190149210e030805f034a32b2400c0490096200241dc6b3102a007c032885b103620c419e883b09e6212a41dc06100be20ec0d288289077214c199884a905f01240258e071a9e065428e48298092012c74e8d47032a37fa411ccb11d520ee474e481b8fe6007c03283a30b924682400ce071a9e018402f804f034a554a359c525102a1fcc02488050cae208442d88010512206c4238425073250ec3f180b11aa21acc287865f27f5206e3f983a302d24cd2400c815100a208429287f310b6018402f804f009206940d08801214e143c157830e900b491c40248158fe6214440a850f1036217a410c5c50795206e22e804f009619bc25388231036207444e481b913a007c032833b1072018402f80190092012c0318821111e0ccc40d80a5105206546a283bb190d20a664c83bb1bf9208e030805f009e007c024806300ca227440e8839067620844478333034a3a5c74c83f71a35208634590e2903b194c7b8481b809e01247a18d4707ee3cf240ac8151016200240ac8150092012c680804f1a9a0184032935910ea12fc3fac47b1aa51fce024804b0a1a1fd43f9887f10a2202c40087830f7a406c40a8d0103224f5c42f4815809e012c0ca88119c0a0fdc704480b80c2017c0d247f380c2017c0d287f3109e))) (q (q (ReplayFast.packedGroup 6 0xf04a7085fc88e7192423947218a223ac2315c69708560e6c30087a1203618ac3904b7d80922df260cc1ad0385305e2d2859d0835302627e84672746060c19383ea8727008405c41a78726069a5ffc47b01e212da5fec157097d2feeac08f228aa7064c2a94bf79a0638640ca8da497c712bc7ca94a8979f17d4a7f4bc9836607aa5e3c1171a4206440ca8d0c978b3a641df8cac9787141c79949bd8cca198433189bc977b38dc71c83b9193d2eee06e807a97732ee464880d519152ee606880cd1afd25562e8895485a3012c02682d0976f1dec28d4bb58ac229ea5d9c48505ad2ebe2099485068506be0d781c88aff15fc1168233198515fe2bf8cb891e3243421388f0975b194429a4bab93ce462451849e7858e27bc21489e6975310ac52348138b36164c4094299805200ac14c4ba79b62065468745698a620dec2b44ba384a6414c2d74b9f8cae0a2499b4b9b8bce48f25c8c5c909f60d425c7c1230eea43425b6c77502452a3e14581c4940310ac38a49e185120aa24eec0c1017e008c03881e6935b0a1c33882e722ea54dc8be4997875a2db23c8c02708cd1ce603782f08acf05e439d434f8666436489240118a96159c3c887390dc60d3c00881d8922701dc8a249018b7a3ffa2b5c56b293523ce193833e91db139c07e8114919f03c494e45878b12161ca50472ba6020ee439548af8a4a195432647dfa22e048a3edd47b024518a609186af0d621dd48c74623850e0aa22c5c15326050fe6276917287bb083c15443c582461d94830834b07f1048e3e186af0f861ac433186650f8654041ee86ad0d522c442ee83c5024613bc2768a8f134e40c4574914714cd048e1e285dd0cca1f0ca8083dd0d52048c260858b135a143479c83031401162e3e1950107ba19944d383c50f861ab4a8086a907ba2c442ee85df0cc619943148996878b1f0c35695010d520f74588866d0b9a50542ee85df0b16198c33286230a4e246448087df0fb6233c47986990ca60d848c095350ada244c4cb8b91241e23ec23083c5115e172447643dd93ba1b243e183dc93bb278436487c30d5a245c238879313b90f763c186af0d621e4c33183dc93c31f0c8bf43dd8bbe15bc1ee905d298e427c4d74997932e2372091c7c3171e54043c186af0d621e4c33185df0246278450e88df140640c44cc49e193c21b2446e49e18d92265e50089972062286a091c5df0982278409191790d92269a091c1230d9223ca5c8c223044a1a7c48088cf0ca6228c8c341238d922404467879b024527862ef852709fa2784a63890320ba24624f0c69f22f2087c4d7934d13c12e3e3e186ad08e21a7c26086a90d6217442ee8b110d9213f485888b1154e087c565934c93bb45e44ee4b8d840e50325b3c1130559049604580a4824719ec2f6941526ea0d848c081e3041a049445183ab223e10841c980df024601ea092d18126ea08340f183610cf617b4a0a8b670942532c092814d10b22df421048ad8b7e15d431048ab8d2e53c21ebc3d701422d8a449c3a1065d220634087c690c7171c34f85af044a48cc016483d8736440a3e3cfd527610f0e3e383c3110222b45b2847087870f0c43184ed11251fe62e483208e8713ec92343c38ff222b40178035268e20f44498743078610ac36488aa8e8722b44319347107a50643a14b838d1a438a2a7c211071f052c1c74015802a153a5bec01520e92dee00a92aa96f300549a24acb802a2b2a5bbc01518492dd600a955e96df0054a174b6d802a509a5b5c015262d2da600a912896cf00548cc4b65802a518a5b1c01529792d7600a940496b700547c64293802a0a4a5acc0152931196e00a865a96ab0054a194b4d802a4e725a4c015293d2d1e00a9400968700549dc4b37802a517a59ac01528550d7e00a835e966300547664b2f802a4eea271c01509c52c8600a901895c7005483d4a93802a4df24f1c01526a5277e00a922a93a700549134987802a49124a9c015243915e600a85789243005480b48b7802a484a457c015164122a600a9166914b00548c948a3802a430244fc01521851d3e00a874e91370054862488f802a42fa444c015202121be00a90a88f4b00543d2486b802a3dba430c0152091216600a902490a7005480a4843802a402a3ddc0150f7500b600a802c80f7005403d483b82e220ea39fc8430e7e3c0c1dc8ef88e7f0efc39f4843998232fc1db8cbc907720ec07380e901b645f441486c706260c3c17b90a104be3f24a308fa290771b1c8be830f1f4a1cea417c231045a32da414c5e5286d209600a8acb0e31206e34d94868c6b191c31e86430c6a52c240ac5dd0cc61aac7bc8b2883d317cc2f581e88bc7178c80f4805851245a2400c64b273d08ae2c2822a8fe7009ca9243bd8b560ef23f8c0930fe11f8e34f91348fc30e4c4c347d98ca2422a3afc5b90ebd1f562dc93ca8fa7195c7d44629860618a23e7c1f3263110ce28084328f9314a4a9647af88be52da3a5c5032a790b9632b82e48e77195c8a147198cae44c2359c65723e91a9e32b92008553195c15440d980860362327c5012ab910f632b843c8b1f195c8cd43b58b1e0ed2316c6510c5917e632b93c8877b166c87d43498bce4d0a1a3d25d1f7908d62df9378839f1a5c2fc41a9a8123bc204ac5a5012902b600a8395042e41fa054c3272611026600a8169243a) (ReplayFast.packedGroup 6 0x51c04181fb18f60ecc2888c8102ea05fc0c08bcd172e2d5c07980d10102027437486f9253a30fc34686cb235a18820a3c1470d3a16a42cb8699261632020a3c69d0b52165c34c84fd03020faa041c157260501ae04190630d321a6c365806b0106190c31c954d0b52167c2cb81470c4212842b78b751fba26fc0fdc69d0d32421427e8c80828f1a6c2cf85970d321b2c345862080d701ac041c6430c7205240ab84a480d716a42cf92f70839000e0418003028e2fc492080f700d64bc43959158838f16542d283ea828f020c5f9406b859e4dc2001c083038e060c0418cb301ee051c0f9806b01063ac40018e63008a0344758837d01ee456499582b31d0a05147f0872905c507ce1668126838f1c8475941039d0a0c5473a408381ee051c831817d2656020c0bf81030a22337c1188f0a82073c2418a8f208107456416680f7028e3f440be921f20c6012c0d2817101b6223c0f9406b806200d4017800100d6040c0a49063038e020c07b92f122b23f4416681a501b607ce0f8869f0b3e16ac34d956883e33f8c32b872a8107479c01a8001005e00c40418b33191e0e345fe8491090a1a1c32641c7838e020c64941c78292000407b9159059605f45a781c719b9040e035802f006a040c0f981fb03e232bc0c18eae83e303dc01a80010066162c24884852762195c100818317de07c472a42018cae00d4000802f00662cec0f88ca283f73a740c18caa83e7040c07b806b006a07ec0f98e9f258e3a6a0fdcbf3258e2faa0f9c10301ee051c01a800103f607cc39041fb81ee00d400080330b161244242848b2762395c0fac65703e30a7c326410380d600d40008031170236046c2930f258d01ae01884ad0a2201ac08181f11b0636149958d7703ea01dc3128035006235ec1f0833b004a4f8418a8d7483eb189401a80311af60f840198d711702000499692c31fa2049c6be82cb059a19346b9853f240e361c2ad854b078507c601a8001005e051c0f88b3b196607ce920915905964cba0f8c1470002456416581831d662fbc0e34103820605f40a48127059600d4000802f02fe337c5a981c7a4824cba081c149024e0b2c01a8001005e00cc01880831666323464a8c8f265e195c29f87b5034901ae01a8001005e00cc018802701ee0404035814901062ccc6468c8f0a9e06940388fc7038e4d8429f875529f9020e070872680d703dc01a8001006600c43128d83170235ec6c28d7107c2040407b8021004e00a4052807300e20cf40e1853f057a3f1a001c5170a2212b40f88003004e01ac62c808305ba07dc102820102063f3496c8c608207040408180270cfe1a140f98bd517a647820f9c2cd25b207ac9868fe517b245ea041c101020603fc04181f31d06396c6318c610cfe1a8a0f9c1f105820ac435e8aff061d020e01381f1059a4b640f5852703ea07ec10180830c5e18e42a882bd1f99020e01382cd03d6149c0f980831d0d07ce01382cd1fca07ac8da849b03e6155a0face6717b21a2415e41f3804e0b340f585270d1a020e5ee853b1c9901ae08080ff004e01ac0f882cd03d6221433c814920c607cc041820504021af4836930d1e19020e0f882cd03d6149c04188850cf2052435e8ee720da080c9868f2483e744bc18740839f620e3a035c14920c6040408181f1009601ac8da82c10f9a0ac43378657104a3ee4187830b1036169c12f406b8292418c0138055010607cc0fd81f51d7630447698c0f00d507ce0a4906300aa020c0138ecb184630840f98ebf087a19fc8f04083804e07dc0fe82011d72302c7678c0d00d710f48f0849d059e04b2001c0030292418c093932b05960b3402a808303ee08046058ecf181a01aa041c14920c64cac09382cd00aa0b2c04181f5184630840358ee68107052409382cd05964cac6088ed3181e01ae342932e80ab0154035820303ea3b52035c0551d9607e4774405583ee08141008ed08007144428b8c5f08f2316424a849d09364cac62182cd024e01547e682450006512c1894055839a015428b851106fa108c62d8e831cfa3e8448a85491cce07ec72691fd046e095468b806b06a61cd437980b32386020c653817b1c35316e02a85170a220df40fe8201122a39b47398e4b23fa3e8c11b82550a9234541fb83530e6a1bcc05991c3010632940bd8e18922b186c122891498874cac6218c6318c2316c09382cb0d462f545e986850c991a8e0fa81f717ba2f6c733864d0d7a186c3514c5b98c6318462d81f503ee317262dcc6318c2396c1008c5b1cb1318e0fc82051cb5318673281f71d0d31666308c591cc607e43468eb698c30b346318e850d1a3adc0ff820318c1318e0fe820118c3395c73a81ab1fb1317e90f8129025e46d416782cb059a310c62c8c5f17aa2f4c72d86bd040a08042858e651cb2133430d864d0d471a8c3654c5f83ea07e40fb8e8718bb399c62dc61b1ec5316674281f71cc5310e73081f71d051dae0208c971be237ec6f9807f040a4c04373876a98730b640524635892a18d2619c14d16d52d561478b549857115c3ef47ed9b5238740ca8d068a8f151c0c9819119e91cae24287ec8aa7003c2a981911a01003e71285531a45001e844846d000e003c3954c299c5208cc64e4c25827a4b5a296c3bf08d214b408f899c8b1b0cbc4f145878b0e16322fec38b08a10f062da875b0e8a)) (q (ReplayFast.packedGroup 6 0x3e74ab191c707ce4704041858d96a6151a155cf9d0bee4734141868b2ac602f4683818500b6029401093ab0f690a7e54786b31f8e318c8b1828b07ad02f605e86bd0d161a3c7ce91c921be17dc8e682832ac632f496e86bd137e17ec5e689bf0bf639a2095cb7709ba1632086c4d109f902f6343868f0d1617dc7ce95630d721ad435e869b0556351c0a9858b097e44246a788811faa02f409586eb26be45d205ec153097e0ce47ce85f7239a0a0cab1810d017a05fc65e410da3de17dc7ce95630b16353c0a984bf06720db48e68b6b07660a0c05e818302fe13dc066829f05522f2402a8beb137e17ec6528c23198a04346144ca5994a08cc725429f9faa0a7c0e28d678c9a35960158466817b47bc2c58f9d0bee4734141956307e23204050817d1abe02f42a34d5f84ba4eb46af4d4f9ac6060c0e34d478556353c27b85088c4b03343128d469a9f1af435a86871a0e556434d81870a1247045bb8d4e85573e742fb91cd05061ae435e82ab02a612fc88491c925e2151c05f80bb004233648f793b085573e742fb91cd05061b0c343868f0d161ae435e869b1aca02fc05d8025004600841108d9525e64b1c12e944b0556095c0f585cb23de44426b2cd071f3a35949638021014a06126b2c6bd1a0e151a274d0bb09d1358e2ca85a507cd327e2ca85a507dd2a3e7e38a8f054d210e32486471085319607b94be981b47043da49bf997e327c6068e7686e3015448a89bf0aa23aac1b8803118c9357e5e482a89ab3249c21589309a9f4ba42a3423984723bc2653cbef1a1a303473a4ca5994a0c546534d4b9ce60c547414d4786e231926a2cead18cb26fc6328043219516360b384db0b1a19320d4d0850351318e8e4818e83f726fc63181fb08de3a8473585fb1d3134de1c693b681af01545f586dc805f00d401780d69a6b2f1c6d74d2ba7263252687c5031a1d347e0f393208ed72f343b5831b1a690d8e884944b27ea0d8c01581e68f6b1ed40074d1ba52e151a687d08509fa06a60d48c6283d306ac0f44c9d871a12fc0a68c9c9a1b31c463985fb1a13379c0c88e309a0f3e748e44d03a5b6101c2a34c9d817e151a0d4c1a9193a3c6a631cc631d512d4e0a68b5298f714a42d28c7a99ff14a429385a506ce33be2f891e52a2d08e611c8d3e99d7496c60b4bef97de317a674c31706323ba25a9c69b0252416c33b91e0922b24545a9454f829a153a151c2172731005e00b82a302dd33962f9825e99c7216420d4cd98046023c9274cd5860a4652668c1af25da22ba65fccbf1d193306a238600997f0c5c7874c9d993a3bc265ece8d191f323c7764c9d8bf63272647c31b1e1d321e0118c869913010c6e149b5806200d40178c8e8577364c18d89b4819f0aec32685a71911033606680ce9973065469d4cb7832238da5a9cb531ab604dc6bb4cb18bee522421494d4993f3bd464ec31b1e25326682593a48a7f14fc6ab4c7b86ce545a611cc7b026a05046ed85fb1bdd035e6118cbc819b034c06640cf819a035c0678cac992b00949f44c9385ea1932639ce490322384a3dac5530f6a31cc2fd8c7098bb10641c38c5c99233a542fd8e8c991b26d473a4c8b873e106a644c2611efd321e013816e990b39bc1168e509903166ca834c7b826a05046f548438212210a63ac529213131ce29f8d1098e339140c88e0898cb36e42fd8dca98c739cc2fd8eb483f707ec4df4c619a1206546d54c0d862a30325f7c31706323b8a0d9c1b3005907ee7568fcd03f62fba62fce6f062a39fa62ec5f118b7107461fc419074e0d9a5f5c04317d5238e06988e291e330fc47849bf937e35fa62cc24d04f515462a888e29887064471f4c3f8636364a48ac13b122926d64da8de68aa3035c2a84c2399b217ec66a400b806a1b7437483bf25d6002c87f4c11a6aa00b20d7c1af039214ac32649bf9aea17ec6c341fb884607ec2fd89be981b399c2fd8e8697df3ab43728dc297d7011c0228dd6976b2ed453c4b8180862e021b8c4231d5a0dfc1b892e11d4d2f7618b8d3697b3036c3934bd59bbe0ee46f04bcda7a633c44da86bd1a5d2eee215842910612e5e28b8f088fdb166c10e91608df31fb437c4b81808233ba5abc5f1289d2d4e09e813b026636ea3b5c1950ed637a23dac7b50d7a23c25a7c04917751fb63f68193032233823f6cd5b032e33922a3c5470fd92cee7dc935b0615034632b82ed0d25033606880cd01aa32fa068cca501a239ba599c8591f2d2c7658e8b3301a2032c6424b33995a031468f4b1d819a03540638c88937f39bc73b8db906fe1b924dac1951a6512766c2849d19d524560a081351abd23c62a98bf691c736244da8d30904b20947808f06904b145c2898f02871f0e3c67347b58a8e2fda225c44b08a11cd602492c108221632395c0b501d91ca6145828d13c60cbc1ae835f0a111c862f79414887b04ec21e46f999c635ac0ca8d588de70884866825e8d4717dc47188f111d115460648d1e8a9f1a6c09486b723c114ee026853a8a7f0654709453b93c600b40d58faa893b06546b3443d827e04cc6e24143826a050c6b2438f832a35821a9c0df0bf90cf607f812a85c74c3c094424581ca1142100c49b025d07ee6c386e51b95051e2e194f68103195458e406b80d6020463985170d1e31ea040cc3f062e01ae5f9806b18e61a6c2cf85970d32) (q (ReplayFast.packedGroup 6 0x36e204ec0e30249020e69a8bc7066a348202ace470322384201ec411048e1572017c05502a6183c02a92f102a6020c2fb802f01f2045404e81530be212fcaa883a90079027632b8f9d0be2140c35e86b5097e55648e6868f22120e1c141809d2a12025420d409d8cae17c47e981eb077900be361805502a6020c2f8802f0a9e509401ec1530be21a6c3408687097e5564aa885a5074e0eac7ea87c713c64232017cf9d0d8601549788153010617c434d85f70a061af435a858b0d16069425f91cd0d1e0db4884838705061a1c05e84fd03060ecc1cf94071a9e0334017803d08361f1c8f78d5f03da02e403e86251846035c374809d198902f62fb91cd0506054c25f83872ab2162c97880bd073e0fc42bc8d4f1902106c3e3929723de357a05ec5f7239a0a0c0a981a50351015604185f10d3617dc12e80bd00aa0e440988f9d097e2ff4347845125a23d8c340868726d607ecab784f7289d07ee1cf85f10d3645c417a82f721ee3efc8638420826301541c880bd04ba020c2f8869b0bee3e7425f8bfd0d1e3d8c9b5813121ee094c0c7956f239504c604185f104ba015405e81fb26d617dc1c88f9d08a20e7c340868b17fa34ac34d842103b64c847e2813083f701541c880bd04ba020c2f8869b0bee3e745fe84510d024dac1cf917105ee43dc21081db0263472c0c74055817a4b5412e80830be21a6c2fb86c31f3a07ec2a791c90d161a3c03b81311ec61a04343936b04e608bc04690f704aa4fd463d810502de13dc0bd9329019a26d402a8bef19d217ec15dc3171dcd015602a8d4518bd09ce2f8922522e209cc87b90ac83f73e7405e825d010617c434586810d0e4dac8e481fb1a5608bc87b825527ea544c20b83a9012908be91e8095083907ee8b890f7215a1d3a05ec25d010617c434d85f71f3a07ec1c884512ab247348e484bf26d6053411783d9017a0aec16480b710862e8a164c30b249a3d9215dc5f705061a6c81d8f6517e209c468440bd8bee07ec1c88f9d04ba12fc0a691cd0506472434780bc845f3e748e4818883f73e7412e80830be207ec0a6812920b600a49f786771ece0b341c9841918ba0e1c6198573264107ee7ce86c304ba020c2f8869b0bee1a2c3479559239a4724340868726d60a0c0fd854f00ee0d1c1cf90ad082e0aec05b825504a6210c9fa932107a246a401581c51a1a08ba15dc25d010617c436185f70d163e748e486810d0e4dac0fd854f00ee0aec1a3839f082e42b418580b9004a0084a89932105920dc47d743478be213f491e805b03090aee8e685f1244a40ec139839f215a105c05c80250046347a139c5f10d3613f467f923d1eca0aeca7485ca83f7020c2f8825d0bee4dac7ce91cd05061a048e4868f0d161a6c1f48347215a4b3494b825525c234340fd82731ce90fa60c3805b29a2029215dc5f10d3631747b280b90b320094aa8951319dd0a7e32582d684bb17dc041825d1f3a101c8e68283239223c496a86bd179a09c4734425d81061a1c7ce85f7239a0a0c361868f0d16556447892d50d6a1af428185f10d360974086817b053e104404690f7289607ac0b781052702071a14fc0830d8623c412e810d073e05ec3438f9d0bee473414191c90d1e1a2caac92d50d6a1af428185f10d3633ac20d829f16ae0f7c3b58624853f1a6c082873b246a070c431923f0ed626fc642425d81061a1c7ce85f7239a0a0c347868b2ab223c496a86b50d7a140c2f8869b16a60a7c208808d21ee512c0f5816f0f6a04120f5c69b16f2058466a821f04ba07ac5e48d66853f0e7c2fb828323921a3c34586bd0be21a6c675841b070e0fa414f82bb247e16345e6c27117992d4e0418f9d0bee473414191c90d861a3c34586bd1a1d23c635e80831f3a472468186871f3a17dc8e6828323921a3c35a869b11e255bc97448f19f3a17dc8e6828323921a3c34586bd0c4a3fb447885fb191d23c672081911bf518966488e688c1f0e4425f454f897e55441e7c3a9073e13f21b8c4f708cd08be02a89150c4a32b4737822f1ca10d1e1f8860f073e0e341a38323082d0aee2e38543280e30641e740bd91e2003a041c08325e247347ce80830d1e17dc14180bd057605c486f83639b260c5464642bba39a3e7404181530d1e1a2c2fb9563050602f40d28ca681071a6c05e8f9d0bee473414195630d161a04347808316a6153c35d91c925aa0d8c8e0817b05764a842a881fb079e3f141b84363817a47347ce85f70506558c34586810d1e1a1c0418b530a9e1aec8e490df031e13dc15d80cd0d363f34950810506c6513c64a8eab0b8e0f7c2338a8f035e2faa1b1ccd5060e0d8c0f6891500aa18947554b539f3a17dc8e682832ac61a3c36180830e7a47240c784fd02d2279c5f7454f81064b542a7473d810e02922a7c0bd23aa4dac2f991cd0d021a3c39e81ed0d163e742fb82830106558c68390df17ba0dc2041cf9d0bee473414186870d1e020c6838b532ade153a5a9c0bd0d16341c7ce85f7239a0a0cab18c0d16a52fae24989151a892d4e6838184807b166c01e49bf936a033448a8fcd1a891ed69c08d628b1b15440fd42ab87e200941d2913c81070aac7ce85f70d0e558c05e936b0b3a1ed404189bf238216324dfc5f71f3a558c15580bd26d61a1c3da80830be632748ef4083810606048ef47b5a6d616742d085930bee) (ReplayFast.packedGroup 6 0xf161778bea841f505c154415b841e0f141078c8f049e143c0d083a902b6195c3d68b490316062402d811311e12d260d0869d02c6136c5a486830d1a55049ff8cab04ba2cbc02d93e727a92d266a5861b04ba329a0adc1a10a1e083c647824f1492329c188830f213e2b9c35787c30e12056c0c5818916923f8c02d808282b7179c1d4869d02ba059c26d815b0336029c20d8fe7193e4f846a586890585327e1b8894a991f083c30f850f034210fc2208ca71a9621bc18748e3994a3aca3d6c5c3287e0e8c1f385e70f5a062447192f1252e020a3d6c5e70142170c1d1869d02c605dc65e8b3117ee48fc3d6841a841f093c5b4820f0ffa083c0d08619126e508c8a549ff888a110c03d440b80ee539a14cc607191d097664f830e841f0684287824f041e5174663815ba8ba02840a3843b0b86179c1d4869d02c605dc0ad8cbd17ee2cc49a089fe82b7136ca2e817702c6051c21d85c30bce0ea434e815b0c364d0420d954708163da4366898725c642940f1825c82b7051c5fb867f0d1a1a1461185750c9a32440ad930905960a62107c50f0bce093c1d4869d041e139c0c58189126e192c31e8c8f00b64bc420d8547260a0c3c2a082e7294e45d2107c1a107521a7426d8163126e3344107917d061e3a342888e8e841f179c0bb93ff195e185430d93410b5e505c20d82a9260a06b41079160995f32bc2888bee99a3187c30c843f08821d3ca118113061e01ec1768c90995f32bc1188e70998f06245a492f1198b0c4468d4cbd8d1a15f42ba8a8e995b00cc0208568994f4f9c6538e908ad307fc2b44cab8d3a058c152818e994f3cd477885170c3e3cc2652cf5b0a2e3d7a64fc2c30ea9324677083151cd11ff664887fd1d61324628985151ead093e3658c9f049e3244285869f1d660c6418b897b1e723c2c791865705ce0bbc341821523c6469c5e64c9f849e142c1e24c8f8c26039409243c59ebe3acc28b83191eb6187c785424f8d96093c8428adf1636198c57a8459192242dc4bd83c5153e0e74a4987c10f7a406c265815d031606248ab80a10222044c10f8c23121e2cc42f08b0c878b170c56f86630bce0e7c21d81470fc60f144874725873a1dbca49424f991e1b2c8428c91049e2c243318ab9095e1c942838eb10a2a0c647ab861f1e111c962f3839f0876051c5128909078b1abc2ef86d10f8207347f590a520be3f9c392424f8d9613b45689085192213b44af82890cc6116427681230d5e1dd43e08feb193e2a441ce83c509962b240ae90a50ade0bec37e82ff049e508ca984c9f8b86179c1cf843b0fc61dac36885df20be073405390a5215e102c20d4c91946632445248a1d1452327c4fb8ca396da437264fca490d9628743318a29142212bc9f68eaf14060c5c78f80511e6932762858f5e992328cc51484ed1421323e56b84ed1565308e2bd8c22990b280c21289f698f7181c63d4c81951213cc5664823a9f2208a5a5c607278d0efe00083bf076e2d2a2c3c4ed08ae161a3dcc0df0f7131ee30985ae9873039461c4c11990e325407f8c10866b0cd44774c759b4e34140ca8e1a98d7179c2104393871a0e4a1b7c00106f60dbc635489190be2244199883898e70124027841898c7078c0164c6183423a4a13bc859083909d613a827700f50c2618491ee98bf19848094c5d8cca427262cc5e727ca105a615c6950cc243e43564c298d162fda611c5c30aea2dd422280a3049530368e3862097ef170ca3b476d89da1db25f5c2ed00f5276e7be89da97bb13b458243ed8dde1e7a126c0dd21760932125c24b07d90e86749953f1c7d092e1d093f68483090412585ae979b3acc70881951aa92f2613d8c591f2d2f1e1248f968b2f165c2d483ea978b21646644ba7974e34746e081971c412e9e5d38d0b032a36b25d3c193032233e25bdc553174e003a5bcc39f21752dbe1cf951696b352545ac4b5f80020cc48e78c9f088d2d5e2e393ea950b11745424039814200e23dac4ed1855154e0ae85528bb31a5c2ec4251811e094233bcceb0f69050e33b8cd4827704ec0a14b538742525a59bc5e729d52a9e0a490629527193c5b741e9840e07a23d7c04916f511f61d387ae85a30b4423e48418b7221022c7c28b0b1d26fe2ea914e91e3551427246df80621b7a1dac5890769238e34e8b36916716b4549489b8b921b2a3b5c76b11f9097663a825c8b3f167c2d4842090c7377471681971a5d07460e8889c90870e34994462f8c5e51a2411c41921361ed62d2859d08391dae48784ed121118963128f5b19be0ee47a5425184a23f0a37dd001200e1bea374c141026a37b21b8c37110450eee66383bb077e3c52312c62519ae0edc66d462587760efc7a2437186e22f1206ad3890625031e06a80c71aa1183e0b4850a8b1b08b41188ca28ae725142b089468367013c96f835d036515462e889bd0a9f47b4300453f951e072a02ac0551d65103e29f8eb687d331cc75b43bd954e0e7458043ab9a1239d21c9c39107e10dc61dd83b719550db64f18faa868f104c972841a866b13bc48442c989b64e6a139c32708cd0976668931a836306c40f3425383024f1a117c6330c92191c44d41fb91662d7a0f5c8e30aa106a671c8d3b032e37ca098cd251c4e065c6e540e3881e552206bcdbf18c2064c0c88cf6817b2fdc05e8193032233c205ecd15032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347e34f82bb0c2a16ba68ec0e91f69346e73c82b71cb933a62e1943e982f519467e45e58bca179c2864bcb98323ff40e545158936305c15e44a58a221454740443d8946129433c8364827704ec21e49cf80022e545e5927918ed085e9c182170f091236246909a887b10f467481391ab50dfe1bf89cf1eb20dec7a0437f86fa0ddc1bf8f48939f0de41c08f46939b27344e787411395345625e84bb00f502062b680809a1f5224658ccb122d51ce60388738998343c4921455588561552631c2710b6e2eda4edc42b176d199e214851d0efa1dec80d89da883f199c20f4bb7998214722bbd11b176d004e0dc8012867319542bb83388cf701240278c6a83cb11640f245db8a46176c455435d8cf650a496f835d18c534362ed91549857132c22687828bdf17bca0d45718a4630aa1acc5ed06b215c4a0d4bafa78a2eba685c14b23c5342616e87549a0b0e5c20e4d038bda4ef216dd3af05b5026e328809a88ef16d423b4cff8cda195490242bb843e09e2081c2bb020533f61d192b69377198c4dd4cf984460a540da4cf19e2237e415b8ed899df16740ed842099d72fac838496392c63a4a674c13b087a3602008c1f90021071e0008331038d2f765ee8acc99bf089404b4cdd92a6139a164c91323ed041e08382c899b708440e14cd58c9255b47d54cd380ee01bc2274cd1a74a560410bc2170d252d265a48e8c999f34fc6fb81971c7933369f38ef0998f38ec6fa81971a7933165fb8b37221a515a65ec1ad2709185e1c593b68c17414c30b860b268132be784823119b92d5e19f8b57223930fe021804119f9209661f882526cd32ae2cc85a10c4130fe2f3841d26ce15bc61f4ca781d23e92652cd411c7e065c6fc4c9f90da13cc4234691a44219c434847a38f463c2a647c291244130362e18c0c98f33b1c1198ccc98c319c4296413f827204fc6b04c4384820c423b3c767004a4c5215dc31905752fee19086ca97e30f6c03583d092c7258c6218db097d7166c2d1862097c7257c257896685970404165812e969338e40c88df281f74ffc07d922e940b187c3654963832237e2478c41501ba185407148ed8a2631e2471cd411bf206547494825871210621f1c3e31e4d18e631c864505a91ff621f84411f951e8e78485131ce91dbe6948dd3032a395a318c41328c23f9a307c6310c721a4a2a8c825236639bc2888e7083631a1433f864c82b706c40ad85110a263a32296c65723fd147e2db8550886b333c1198ec8867b538c568425d937a1aba105c38b070a0cba0dec1bd0551022e2d7808b2a3906c60ad8f2f0a2a3a3a0b1c20b0361056e79a8f310a2e3a4204fc59b04bd003e0078acb001e18cc2ca8f730d96056c0008331013e28446b181470c3e141c9ed831917e1027e00786330b2a3dcc0ad8527013e2b9c51489f721ca28420adcb77001f056c007816304ba1b2419085c9067a491c57b8b1915862c3c540833309e225f45cf815d09921f543b98745080708ac0e7433d84ba1b2419085c90b62166c2cc8593248e100c5cf933902ba183c4d68313067a540481785d104e21f043de875b20361c443008423086a147c265845929662ab228fc55f07360e745da8a4f0cda156412a841c886b2bbc55a8ad314da270c1998427023e2a5c5d78e0088071a644bc827108060bfc0c4863f0c960a3c14b82a5282e157c37d86630cca26ea201c15d067a17444b4896308b240243de901b09960e6c4a1433d95ba2bcc53e866308b20e6c3b786ae84bb0c8436485c9146a288450a89ef14622824127c5d1048b198c80941e58ba252ac265416396d2056c0f2816306421724923825c82c707940ad9247001e1b2419085c90d3226b41878163165e28c49d98a0882c740bc0b18177048a4e4c1a08cd31e6e3cac79c852d1bf10916817815d05924ffc50a8a351326047c82283171bd10796498800f82b6003c0f2824f064217242cd85990b26491c34c850b0d42244c122851f173e26b40b2833d187210d43d184031d651e8e28987a3062e2fea3d1c51306323c2a350c7fd11c5147e2099504886b3ac47af8319062e1ff478495811e41100e74f8cb30a5a37221dbc6532421091648982450316063c0b08114848b30e4122802111e107965b4800e83bb17443d14119885613cc5f1400f82b6491c34c824f0642164c2cd85c902321a84285800f18c20c3c4d6892c801f142c0d08c611d623acc188830f0ffa19c4223891325ea372423d8ea508060e1400791d3192a097c0f283668233056c12781190642172492381a1125a26b41878e91140a13cc4f541198642172408c81a1142627e425784f31d5d046619085c90b62046492381dd02ba0976959818900b64bc42a381af061d077633186af0f861c243e0875b034241140cc8117035e0c3c4d38e8f1d22174413885110c0106be14382e722ea19c4a5341198ca60c842e485b10b3616642c992470d320464959818909ce4cd402d92f111da33147b1891302a2097c0ee843523e1046633186af0f861c240d0815d02c606644788119068606bc257892a835f1abc3e18709034205740cd80410da63a3c4f9851f1d623a6c18780cb0a1e136c01a83b706ee19c416183f304ba06bc740855f1ca60c540fe86fb20ed23c60398077022a1d3a127c6c902b71b2c1278b6902b51eb610e8a3682b728cc1278b6902b5) (ReplayFast.packedGroup 6 0x114003868b00160134062804f06de000401a803f0096003409a86db0dee52e4953804f009a012c32485250a4e55b415687e70fee1fec38088bb1882233c5cc400b808a021432480cf0b2a01fc1908007001602140008331002a0e44075861f089605dc5dc401580fe16541908b77008a00041988d63002901fe02280850c92033c03f40c5818a08140fc8c0e818b31040fb8c1e80ff002c0038085008a060c8de8bdb02121b2427d827b018a01fc0ac8317049230ec33b8cb08213002c0bc8bb88017011404286490b2a55b4156800b06420482005c0850016001c09c86f48017021400083310212002c09cc4fb02710486565893680170114042956d0c920ab400381390d9209ec0ac82490cee343c090800a82730214022813882b330dc5ef4139959655b432482ad126d04266b18b2e819f55b415440c58722474a059cce506150216003868f2add01fe000852512b251f44a1405da39a0a0a005c649055a002a02bcc3b184217ec62040458d1e001a00ad08517da0c5c61e4007800e0ba2005cd0f17cd001e0039285001600540bb8044802b01740c5800b000e4a14aca80570a4e14ac02e80070b4e192417f800b0b2a0c84346807f05ce48e4088834d250a424caca901d00020cc406280b3010a00541e39085063230c2042c001066230040429281006a04e436d83190e1e2fe460592ad03750316000852506322fe46188c2f186a14c42348abc80ff1654190893680bb001c0058183250a01165ed959500b9002e003928500020cc42928595001601146b19257064205dc4488b77210a301c1198b50808b001c0bc800b808a062c0228007250a01fc5b98bdb0466002a03fc001066216942ca804507d6001c9428bdb00fe1b0c36484f918d203141768111111e4e6402e40c5a50a2f6c7f183192afe08549cc81fa80ff001c942804517b6011400392850d1a000419885a50b2a0fac1bb80350a4a149c2958529010a2ee417382ed022248e44489093111e00b48ac807d02722e8436d83190dce55fc8d38c4726022d12022c007250a000419885a70c9214942ca868d008a358c92b901d05fe0c848428c07190614c451640458306001a005cc050a2e300a003c0010e26001c022807f0d1a033c5f48b7f1a562fb45fa83790212056416287af16722f4c5b0928103f20314005410980022fa41bc836b173a076c5ff8be4819f01fc0c7868d170a001c022807f02b20dac3248fab0212033c2ca83210ea5033e2d285a70c9205a456582f9019e019402486c70d7a33bc5af41098b2a0c844bd40cf8a1623b463f40b39906144c63e407f80fe098c003407f8d1a01fc022817b170a510203fc0070c7618cc03f80450d1a2e140bd805d863255fa022c18900021924292868d170a3eac0228be916fe2fd43d48bd0808b0114319868d170a1904003863b0d923344323859d09f6061402d91d100f2244c3248fad019e424c1c2861d00020cc49518713006a021436d86f706322e1c937870d177d0116003863b0c8e1924319818507b613f4a16804500122812022c6490c66191c31d942d000e1a340048045010a497c6928bd6808b169c32482ff00020cc4293852b0ea6492c91c830f00ba49d462a8c1318962f045c48c01008a1b7a03fc61f19a100263639202800f00041988377000e358c92b800900fe31bc1df8a5708d211bc5c9407f800214944488b770b2a230419080ef210a2cfc63b4009800e407400083311ac618ec2ce85a70b2a18cc4e78187210a1b0c364835100b6085c69481fb058a0b0412f87ce800f042400083310b4a1654003927d09a21a34004821502f60fac5b9810d0d861b24ab6827b273208dc58e8b7100fe14341f980b30de21b9c98e82332ae100260bd8b8518d9001e08483770e26000419885a50a4a1654293852b0a52001c0bd83eb0dc222444c384fd0d1a1b245c28cd504f63d8c11b90ef0566002415f876918aa1f2c5da400786ee00040bd81d506322e1c6178c2d000e2d02084c109042a14942958185270a2cf43248fab0b4e2e525b9d2af16712cf6364878482131a342d38649167a0bfc0c28109170a49f43a984f909f61b0c02d85158c8218cc28585150a192dc65b08b710a2e2dca59ec68d02122e142d3864905fe0b143a986c3167a0b0469441098c8e19240848c1b03092e1600083310b2a14ac5c24c6daafe0c64a204c1d8c920aa45dc4c1b869a07ea174c6ed05d255ba5dcc5a70c922e5617f8936970b08448b04b3fa1122e523a9c6491f5624da067c2bf019d04e63a9813883ab0ddc0008be917ce07545bf437780020ddc1bc8c6c967b16742d390830f9f0c34694400980020cc4946909300122cfa389d299253d1b86000808517722fa45f381d5800e2ce2004c045000200d436d86e10dce1c4c0ea87cf0012300c9808b3c967f000459f8c1d1836001c5c24c6f800231dc6378b95000e2d42695c001066249823b4c0010662312c93a8c470f961da45ef4d298002312c5c49279178134960648b6097b72f441198b3882732fa409c8b9c974301140218ba0974b019402f8450826b04d45ed8137173904d609a81411749125633e852d092a3f3a679d08119e534862df8fc883fb08140fb81fd1d792a162868a850a1d345e15b8e6099e7142c813850e98eb31d46798d17032e36ea679c193032233ca16dc2db05a9)) (q (ReplayFast.packedGroup 6 0x1eae1bb8ff48ed3012c85a460186ee04ba1a9c42106a6105a2c8c1e515861b0c56041e5958218043e08a0910be2d9455a81e511f2177c9bb821b0b222af429088ab14ae4d1c4ac46018d92540455f459183ca23e410d8a0910be2d9455a85df0d2a4ddc32c9247224e13ac52b86b107363e142c887c08a5f0fec3a6913683cb25645048289043e2b0436191790d922b0c17f89b3157e057481687bd203650ec9a38ab514ae0e6c26581e508a62ab41aec66f07ad0d460e0806686574dec27b8a84859719bc294400185ce000211ed429009e0d72102c11d128604743b48205134245e44748671051e194c39486630d320b94173861705ae07343684205823a1ca43d68769040a0acc354924709d613e453681dd27c6250a102c2b3023a1ca433187ad20021f043ad876912861fcc388855f05121ebc5da866d07ae119c015832b222a54c42ad411d8e521eb433190010f7e1ee411e86a90ed21ebc28583510b8a16c42cd84590f8a1ccc3e187090f821d6c2e885f703420b2c0ae8f8f03360664020811d133a45e413d82711cea180437d831d02e210bc2188205184a363a165c7290cc61a5437e915705fa0bfc0e48285051e0b2c48f811f128a2ec46e987110a5e1eaa1a8c66309da1ea211ec7b90ed21ebc39486630f5a40043e08feb0ba21aa41a884eb03ba440c506815d072e142c3d486a91496415c38a88e5084609b411e80d581aa0bf23dcc7690f5e1ca433187ad0f7213ac3d48a548f731ebc33190010f7e1d8c3e0875b248e0d4453785930e2248342af8a7128360d147cc8a548f5f539427c859b06a11eb63b487290d9221145b28a7314fa25243d68b9f02ba1ed452e47ad8cc613ac52e87a9895e27ca3b4c7290cc627bc0d086af0f7e1f0c3b186d3124e1a6439489e92246465c4c784eb05ca208437c475389d627ca39ac15d0f691bd609781010de91ca6532893f0e521cd45358a6914a61da453187530f691da641a8b6513d51d4e4f5815d0512225c897473594d224fc532872914d627ac473917f0f861b4c3de901b0f823fac0d088350d922d945338a630a1609b452984ed0f6a42cc28e815d149a108c11e91568aef115c2bb47298d8629a224ad121092a030238cc6ad16211c4e0c58189252e4564041470f8cc627ca386c5e7083904568ab81148e031bac5c691748df319c432b8617035d1bde88e88ae8deb456490c8fc68c4f189c455423d8432168c2d6902b04791bce3c487750f865402378c66f11460f5a376c271120d125604882be84b3435412c85a68003000424a460580021812373c00117951b860008cf28dbf000468f448d8002123236dc0011a150276000809c8d6f00045f846a78002310a305c0010c1519de00088f083eb00040fa464d80023182324c0010f59191e0008a36836300040d84641800231ea296c0010a5918ee000922e81f7000407d408b8002022a1dbc001076d0a6600082988c670004608424180020902315c001179118760008c388c2f000497a40e38002038a0f8c00103e10b8e00082e28bf7000459d45af80021bca2d3c0011745049600081248b4b00043e3459d8002220221cc00108710af600082bc8b2b00043f7456980021f8a168c00105a115560008a248a6300043dc452b8002206a157c001055d14a600093fa8a4f0004a7e45258002513a244c00109111456000946c8a270004a5244f58002519a24fc00127f112660008fb684af000412b448180024ad21f5c00126990d26000834887af000438c43d180024bba1e4c00125a504160008104878f0004987429b80020a6a161c00105850a9600082a4877f000499743898002127a1bbc00123c10dd600086a686df0004908436b80020f421a7c00115490b6600082d8869b00047b2433580023f52174c0011fbd0b1600084988583000424042bf800216ba158c0010c9909de16e950e84c717c413b40bb825e04b4010806f01750936000869b0d6e324a117c02500560eb43dd4217875233220fdc6f908da035a0fbd003000209320edd1411d6107561d4941e838f0004144922f0e7506ee1c4906e836726f4355415989de155209cccdd208504d63258b58825731cc5e241218792185a084c69d025503ae3258728819f194442040c58cae2d0a056c735017502162da862a80ff03f4604405799b243aa019c0330ad101161f083d6807f17c427a403d866a243a01ac63f036500562f6803c802319441a7400d86ea0042005c14923ed001e27c850c8003000440580068003002c00391f90001002e003800101d2002c3768fc10fc1002e0038ca700030054ab68007001a0054056800b006a2ddc00083311ac6165419090850c920aa400083310a4a320cab3897e802b00d42ca832100162ddc00083311ac6005201ac007001a055c83180070302071c0bf80010662167432485250b2a14ac3478fc703921a2c310957f062a015c9388948801b002c0068acb006900568428014806b165419086ed000e192401a8fc724ca1d4a01ac5250a5605c41098c1c802b30f418a8c30801b1924005800702fe3f1c3768acb126e1b24abd400b800e05540058b7720c61a3400083311ac61654190859d0c422fec8428c4f0d7a31fa005c00703022b2c0bf81750d1a19245c28fab126e1b0c27c863b0c824c7c3e6822f0562145462840078c92021402280cf010a) (ReplayFast.packedGroup 6 0x1c42c407b800e214a032c0070f7500b6003802c80c7001c03d4061800e201202fc6b705b21a82027c5c309324e8c15f404d9a3636f2025cb971e09012679b85171e6500de003902123020d8412a81e10d1612842308b32803b17442a7401b8d5252a438c40198b6628fa003c01b000d005e7ca86aa800f001c00c889d000e018445891f7002d006602f804f00ca082400e9554802f006400b86a9000e0134024804b11da068436586190262152c6db8d13032e385a00ec5ed089d005e00b801b800e017c03286c90ca6449c2284017802e20b40b481d0802f018402f81a500360064354804f0092012c00b84d102d2516418783111ed6207c00c8007084646740d085dd0bae147442a877b09fe3df400e401780360574030805f00c6019400b803700c6017c025806100920194041869f00321aa4003850d080a0ff415f86411136121201bc0190d520134478803710fe2254330912b113a0e6c27d8838806f006435480070a1a013447884230e2a46740d0879b0bae147482688832a1a20fa00dc15d0092012c4058bcd006e012c00c80070846013c0d184a3022a198c00d86af0f86290443f41a3809601245e6800700321aa40d184fb0d922e920d1ca0502df1a3c08141158032001c2118873201a1dec8198874806f001c02f806509ee135c224867b1749006e33194728033006400d86c91189006e003801900be019422888c5268e202200cc0370d8e001c030805f009e006c00c80490096019422788350e961af40b781a50a8d00de3638063006e017c0038065089e09f441a86bd0092018402581a50d8643249ea4037860e068c40984f4803f086c2ed401d8d5a1abc3318876800f0a041a586c3000e22f444c8283110e451c42287db10d1001e36180070ca62284141887f224e20e43798590800f1b0c00f800707ee0452003c037000e0a0c00e850b09f607ec424428389f200720fdc4ff10e2223408ec4ed0dae1e2208ac00700be012402580630ba20a0c1388de11a6204541f694d6822b00dc08e84ff032e20cc3da8836800f001c01b401f8d8610a43f580370856018402f804f0036007c024804b00ca0fdc424811d2a0213fc3de87c310660cec41b81a520361b4c27684570f6a130c867815d072e205c0fd8115083510660ae87de87ef13ec00e434b850200dc45c889d0d961af435c834b00c2017c024804b034a1be21a5c04f009210a4215885b1916211a140c0370d921b1c43688c5009e08244588661113a0a0443d834b209a216c9f6876911150d2e027820911621ab43e087450bae198400f8065108e0cec80985411116229c27f94ef10b50a0635687bf0ec6175c0278049095e107c42d904d29b6327c1cb83a92206222a003c007003904562d18114806f00dc3398049009e1064026804b0502215440588192806203481c87d103a634b43d68dd8850300dc140834b00c2017c0d28806869719cc0278049009621fc44a864f10ea0d2c3e78d4d023e02c440793ef0fad0a0601b86730502013c024889d0fea354c38384291e9e1db4345886507ee1c823fac281006e1fd40278281009612b4251887a8feb2274024804f00961f3c23c8707085200bc3fa8f4e8e0f1b1c45c4037850200dc383886d118a22743f2cb6d216500de140888b0e0e21b400e801f00ca13dc19d935900ca018425f804f0092012c01b817f02f22dea3b4c4f700391c1e024804f0832216a140c7070d920a021fbc04d0092152c69683f71db91c8602780491eaa355c1fb8f5c85030124027841905021b0c42e4281809e013436188a1117a10a41408721116a3b747a7834b0a9621f47ae868b0ed11c863368720850322f402f80630fca0a0413688f88e0f0124027841900961c1c42588510d92215c2e88831094621e4257884c9063194c425804f009a1a2caac936f26b2449c42a884f18be20c243cc049009e10647ab87eb97764d1c3f547078d92017c027804b00c60a0c47c8707095a128c43c8271113121e61388879095e21a2383c05f00c60a0c35488f9009e01340248d530d165564138936f26b22264434870721fa221a47cc04f0092223e4478efe91e31434810850a91db013c024804b174d23a61d484e102ea28ba473c5d329b1233e1a48c289183062ca61818e91773a146f681911c6922463459180911f34cc1fb8f04910309a446f485f8a223c2a1a9cfe706a5210632b89e3056106f601189e3078a06f241ac049009e31ccaad8ba4903713cc508474d8e9a11dc86b847090232ca450847fb89e644e2297c5dd016214ba3fbc4290ba6318a3f7c5b50baa09b44ed46118ee61f0430884c2859f3a7c6a481951c0107c616781f125e11be67468cb91be503f632b915716aa0b9434f86f905ce45f434f864d01fa45d433882e50cae0a3c8ab8b5d0b36089430b865d05ae0c9c0408b8c8fcf0e148e747ab9c8237ec0cb8d42896b06240c680e181c206920c9ce691a5e064c7164377a27e221433a837689231eac248905a87ab195c1e8950e81ff03fc89f4387870e0f521b9c37309691f8e2fb950a890b017c0328451003903de0a992f122b203dc7f18fd1090a14b23f0c8af067d1f3e4088d0084d7086c13589be8e6b195c39a88a88f970c4c414825e8107020ca2c82f7002d00de01b8d9f08da354a3e3d07924721a4a3dcc52d050e2eca3d6c1951cc5))) (q (q (ReplayFast.packedGroup 6 0x17b4210825503ce19e4836806f2575033e27880ce8213195c0844587982e33a2160c6970b0d038e160882281bb037407140ad8c9602b22cec6870b391d360b2802c8e930614086818e8c5f2c940f28b088b4f170c1f3412781fe0bec14b913e8203049c0968461020214aa2d2c5d50b9e245a204c32716ad0f2620485a70fa20f22255c7ad0cde18bc25585a508be06f4141471d8bee244a069c20301a61b921c7c38f1af114b61eb852d061d1b5e22e9217057a129a32ec5c702b1184614487348ba71e0c7f4918a8b67119401644c7816209b42e9842911ce1e7c38e87491fee45320f2c93903ca2e444c643a58aaa1f2410f88970bd20c0c1d28161274200b21e0c4ed0f390d76448921483cb25844a6897d1f22262c364898c83bb25f4215894c810b1b240ee808500d21b0c567859102461dd40f290d10b650796229835d1561077604286c912b90216361808503ca256c329806903ba16441e09127069d0f062e8839b10020f0430841dd92c20216034828903ba164426382710cba0bfc10c821f11fe1754042465da48e171434c934702c205940bc865d0e76071c1938b82810b02149a38a60898f491c27585910dae05740918775268e131a36bc5d105120bfc10c82710dad077603481e505122b1413885d10b2207740ae82ff04321b5e04285b3a68e0d3a0eec5910b6613ac0ee8aaf0cde0f5c22987de8b67164419085c9069e048c4008775098d07962c886c300d2079413886d711fe175410d85b314c24d1c4b046d783ca258410f806905120bfc9a3815d069e200421586d7098d16ce2d985210d2e0e6c3cb94d683cb01a40f2847717220d3a23bc801140105661cf8568806f05649f786c3133200dc50e8669101a11dc08f81a12322284223bc6c31036203201bc0370bee1ad201bc6c3006e280c1d9880d190a19d42f98a45088e1fd451484ef0e9a40cc23b84708feb0564361880d03420ecc01b8c851d56284449b84f3152605d47ad40378d8620340ac86750be61b049f786b5006e11c43a68a290fea24da3a6c5cf085616d40d084ef04e22eda0acc1590d6b1b1c3618a4482b31ad440685f302b2140428186c3143a280c3a6878110210566361880d145213bc0ac8a1d0a0a280c0d087f682b30564406c6c31465202e22e9495000d200627784f10b211fee22083c48fe3203447087f111a64cf446f87830f821d6c36488db101623723f8c8df0fe2203418886c911ba09ec1388ef28fe3203447087f111ae200446d81a111aa1fec46f881d11a12006406850b0fe3203447087f109fe236446d88d50fb6237c8a388d08fe320341888c5311aa19bc40b845d1f12204c40786570a52041414587f11001205e406831111c2236446f88db0fb613b4a8188d0902719bc29688c6901f3e2c27c8936901b1b0c46f480b885251d2404c63f0c7a18ec8fd4807840a2a020acc1a102b1201648986a0898f45cc263839b069d1f562c88b0f0faa2a0223bc4770f011ff619a810503091fae859929b11cd06360c5818d029e47da333c1a10fdd17d67c181228817102c8fb449b8a16143424d94da899719f42964017884a177400b447f840a2a2a1eac5a30d763f4a1a7c66707aa239413687fd14c216dc4f48a5f0ba2164423f87c11fd61d6c847871111ce07342af8a4b1a06296c3a0915514b20d3c4ce447f8ffa2984a80866687ab199c23f85b707a911fe33387fd14c217443cf8f7d08fd0f5652f86670ffa29842e888050f7a1f0c3e2901b0e121ccc3f589e904e21c44a3a855f084624f48b6815d040a1ebc034866f0b220f5c47381a12346114c525819b05ba132c2fa80a707aa3412402c6670ffa29842e8847f9f3e1fac4ce419f833e11fc18e47fd8d86297a3fac65715261174165848905161fc61ad84848fd745e44f446678cce29723ebcdf50d7a3832333c6c914bd0d3e1a787af00d10d3e2e286590ba2555c0d086b10246199c3e087c50eea1b4c525875b0e66433c1a784ad0b060e5c2b488e504da4f0418e855f1a110d3eaab86590ba21aa488184c3098e1ca4229815d13d20d3c8b6893c878313bc1cd842b078101a65038ab90d922ae403486c3157501a63eb88f7156e09b42ea8ab90ca616448938a5529ae01a43cf47d7a2f226c43eb8ab715721b0c32985911576449c3c985d114aa1f04215875b12011f5e3648ab88fa3168c2cd80df06990b8e0a682e28f9f0cd4a1e4007800e21020dec007037903f600380fc8e6b001c39a46f1800e1bc2117c007045d098e00382628f77001c67147ad800e345209cc00702711e9600387fc878b001c1e2400f800e003a3b6c00713fd18ce003863284eb001c13a4769800e308a09ac00702690db6003836c8213001c08440eb800e03aa022c00700891d2e00387f088e7001c2394099800e0262390c00716e91c6600389968e2b001c5b44707800e3db2381c00716c51ade00387028cf7001c5ad4293800e0a4a32ec0070cb9196e003865a8ce7001c5aa464f800e2d32062c0070189176e0038b348af3001c59844e3800e138a2a7c0071641152e00388b289eb001c4ef44a1800e274a242c007130d11460038952889f001c2bc4405800e24821fec007116d0fde00388a88697001c4524283800e228a140c007113d09f6003888883f7001c43741d1800e1e920d1c00710d5045600388608107) (ReplayFast.packedGroup 6 0x23ac8bc89a4837319843dc41b38a9209c42db85d1224e54043e0875b0e2251d4a6b88e70372157c8c081b322f21a8a0cfc5d1205a1f043ad94750b6e09c433286fb0abe17dc89381b923022eaa067c55707ea086c3a085210b6e17442fb84cb0ca60fb438894750abe067c06781d9047e09ac8c089cd08e240b44bb87c1051222ac1658af084d716dc2e889ab058e40b44a887c1051222ac1658a96847f07642ab83ed033e033c388855f0ca60fd411f9181224e293a11fc1d90ca6155c3a0912714f5076611b86a90aae0fb40cf80cf0cde1c442e886530e8209c4a6b9501224e08fc23881d90ae508fe11b85f70d5219bc388855f0ba251d48c087a119620766189865a836726948c0899a819f194c06781b903b206cc3e241d98ba23e7c4dd900083671c442af82370d520fd436a8799039a340c9de89fd12a2168ca0e40cf8d52194c3a0852104e216dc2e881b3137a1f043df87c51f021d1438d87370e660ed40db8471037225dc14490a105520b74347831d033a449c3d78813040a2bc40678590837309c42e894d70bc1067e2ab83ed0e22158c2b285d128ea086c3a082710d2a0acc13583c32a021f043df87c506421c6c7f594910ec61ccc3cc8a43047e032c23883b708a60ed40db81b922ea07644b286e30cc6067c36c43b58ca60ed42f0d12704090c862e8947508461c442af86530d320fd410d87410f823fac52180a708e20a3c339851305fe02140ae832101c6508c4bb87b512d90c8654e87b5153109ae338855707da1c442af865307ea16dc2f091812a021f043de87a11fd609ac80d83b7051e19cc28987990b26114c17f81cd0642057437784eb098a125c0d7894e8bc319c41f685570bc254043d0c5d128ea0fd42db87c104d617b44f393471251178633883ed0e22157c32986990b6e0edc14795010f823fac13587990b26168c0e6832105fe1bbc26a810510cd0fd62db83f507da51121fac6950f42086c7f585e107ea290a3d0c7c12a011de60a688228aaf0914265c6a90bee1b2a122c557048a4d1c3bc89f0848b0ecc2ab82450d3209c42e88779145a282ca6b81190f42285c80d82af0996288c22990d08ef309142ab82e50bee45e413d917d05ce06bc1db80fd02e24b0c0814557848a155c49987af076e114c4ba896b0e6b10ac2b0c1a11059155e3298556848b1744302902d0f821ef43ad901b28ea09143298560848b1cd42e8842b145a16443d78aef048a132456d815d0bb51cd632986a9224e08144f88a79069e19e433782890e6a29ba2b0d02d0f821d6c13885d112ea535c2abd127128902062e28557260a02022adc68d1ff5155e2b6855b246e3fea01ac0350aad00662b090230ef20062419c085142520c610289f8905b13bc83390d09047416c338861687770eec6658f18903f2be48118a729023175c2e888fb158e19b42b6933b29690786a64920b03c20d7a25cc6c312e511be23784b91d3611ac6bd4021804e0084082806490170eac8738c8c8f9711f4016412f825a04bc03a8029004e079c2ac446f897211a42378d8089d3036c99984e88f4b19f4294479f806e1fc23cec67527261a5a390c2dd062e324204fc5e90c42348404f46ef8cda156a063c0c71d56032c69146bf98e238247998195021e3542025c04b1ce903e607c82a48d6f0ebc01646058d6e18144ea46b78d6e276436189d68d6f26542e889cb13ae1bbc138879f29ae2e444d146058d92275a255c6030c1a0afa099c1330b5d0f4614490350cae1a7c17d82ff0dfa19ec2d6879d0d7e0ac21d8c69f20a6037c28a834c858b45847d5406380c6097e17781130e7503de32b86190ea9018e03182ed01ee15f4a1186c7051201e403881bd225e1cec0b8881080c71b2407b82890cae1a7c3b684ab0cde0a041fb82cb00c20ac441d84fd08be187c1d88fc71f5645f49ee8063058a4da42f282091f46097c363831280c7128c1c2935100c50ec63b6869f02ca0f44302872108820ec21e8d50f0f4a0f42255c61f0d8e1db436480f7051212ac17391f7101644ba255c6c701ee0a2439d82a9095603a406f800f01ee4bc435b8575284605e48b646b7835e3f240e281ad0f9648d2255c2890e761b1c07b8721284647dc409912e87a30ec432040f7851203dc3478fc681ef1a0436483910512195c34f82b1066a03dc35b821f287647e48ab816502f220b41e8848d0956037c222908517991ade34f828901ee195c19a82b110460e4440f915702ca05a441683d1091a117c36384ab0626111435b81ae905b4e8c320481f87220bdc40f482382a60e447e99235044a1bc425f481f82a6176c25f43dd842a0f722d7c0430062432a130c6bd266a26e212bc2210b5e095c13041df8522077a37bc6f70685027e2c9809e90373c2c18a8f229033384476f82b71e45205e0b4867a902705e4007481182f20594378800e9017202c007480f85424412406c4d509f9202e0b484fc82a3054478b404980923a4a3face89196e37c23e8cdf11a720654744445188a20f5a3e4c25525791ee62b086fa8f67019c45681ad200915662ae938d0ab11e76266806484831854120434d817e179c1a6479788c60cba36bc69d0dad1a5e34e880a837b00ac0de44158cfa1ee20e3c69f038d037620a80dc8cf30abca3c43778d360dda278c1a30f6508368c09021041a0d8444884a3059a)) (q (ReplayFast.packedGroup 6 0x9ec00a86ed09e60774500896e803b1b0c041808102de007400d81cf15c201744be41cf90021b248bc827b1236077440081cf0cce23320eec2e722fa03f40bc81711dc905be04186c9010200742de88010736115c0ee917909861dcc3ba87c32a02243410d94a30bbe189a041c01d01061b0c3ed84570d920b1c2b04083803a1b0c0418a34823b1c7c8c5408188ae0074040816f0fb61b0c0f2866f0d92047452385db003e057426487710e6e08143c687d9036e042c85042058e6a2c8a0f2c6c900361cd4575416f810205bc0eec7db003905be0b786c3039f1b244c5416f8102007408ec42b0239020600e80810d86248c4be866521c90206364801d00361b0c0408083051205bc33785db00c2007c0ae81650626132437887730eea1e2c3e1826b2a024fcca948b0a82df1bcc56e40838d921bcc518408195c228d402ec66f0d922c6440085db02ba13243b98745003e2c3c3ea81cf066608aa00fc5c50189007600e89ef0d86007c2768653003a006c39486c9024618a436987c10f8a1d6c39989f504e21c44a8d91a30abe12b413b401f93f2007600d87290cde194c00e84ed0d86007c13885b700ba253414483d70bb605740b28283034245cca2887730eee12b43c58733063a0b7434982a90abe06dc0df8bad150501762db827109da19bc32984570c220174142828f052e0a5448f8665205a317416086fb0f8224ec328855f1fd6020c4a291810b8a251c2b48d0d1191017620c83f6803f1b2433789490c222a2a00ec6c900361ca44a18a7d0bb6057400e84572a021f043de875b20361c449eb84c50abe293c275918110422ed200ec6c31501006e00e801b0102079400f86c30d920ed40ee898a803f1b0c00e801b003e07942768479040a4734364805d02de2ff41c6839521c61a3c00a8a8f02fe142c40d416f88f20814364805d002a142c0b74205803a07942578479040a093a1dac01f09da12bc22c84790a321e043be875b203643441e0847f0b1251d2163cba913f1093e00a850b2a85081623c801d0036007c0f284af09da081400a817f02ea45f48b6830f0a163cda102c0151939079600e801b0102007c1a784ef034200544198015010a1b143cf87ef141d020627d9247268e006c04086c31301020600e93470036007c36181e4803f005400f93470971007e00f80150d921b0c5838a7715fa10ac0348f7522161d742c483b4803f1d0c00a801f010a491c25784eb0d8602048bc89c9034204663349520810300543618a770d922c1c21585bd248e13ac485944521a61e9a00fc0150d8628aa00dc01d003e196408c91270036005403484af0cc611e40dc8204803711e436487430102081400d844d21b9046600f801d104213ac23c9347040a19642e280150d92046403488111079046633184af0ea6208200fc01d003e11e45c88205002a093c08c8084849f11e45c882050d92198c00a86af0f7e1ef439b901b21ba093c57c401f803a198c3578479002a1efc3de873720360b1c9a386c9040a007c86e824e858f1ef480d865308f20054497845921a21782127cf7500d108666518068803f091451c401d8d8600742c886c908f225f400f8205172224c200fc01512f225a4127897c803b1b0c00e83c308f228d41389347100e005457b88010b6e164414487890ee61d6c8208aa107922c3c2e283cb037e0b1c8719305003e2c542f6941a803f148c2e7801f1156244410c856922ae058404142c78abe15b416385fe8797156c15443c98f121dcc3a2833308061e3200ec479268e201c2c883c3049e0054510828904e2174433185b70d5600743e08423084e3fac54b83c905fe1bf42d1821f01fa24144e19531019e50449df8af0879311e49a388070d92005434c81610a160f241e5817b02f245f40e389c30dea119c43393a3023e0c9c3158bd519350f262c985c50d4a4d945d7805b0c490f0e23c9347100e1b242c88b190cc62c6400a90e515e50ede2de801e84b30f2412c43218e423b8202ecf9d00b902063368080847f3c1442f8f08802b20743648014837313cc4f940158d861ebc0dc8939064200540dc823f12aa54043e083b58eb651d2190c7af037224d211fc0151a1e06e600a86c903721ebc27c8821268e0f2c223859909c2117436189ad061e2eac79941b9802a1b0c287845d0d921a640dc866f05120a2c296871909f220849a384e7047e0c8498f8173038a0d1e5d58c7886430a241908bab197e0a7418c8b2f1dd90c865d58e8c8597134c38c41b98ca60b2a0cfc3130ad20c3a00ac4f90d861ebc7c58015125a24e433186c9127224d413885b7003a1fe46ac40158f5e3e2c34c93470796208441885930b3616c42e089ad061e1bd40cf8a31146a2854516899304e2033c331811f037216443f8801d1bf237742388333275a108c4048359002a0d1c6f8419f8f5e4d1c41883cb0b8220844d686f5061e195c0cf84f3076a0c8450f8a3d1eea06843ac43b5934e413c50d419f941e284c4c882710856067c28f432189e62802163c5cf162909ae3569501162108fe32b8f730d92172422341d98a021e720d9c1b303b2033a0d9c1b3048a076632c9127248e13ac32c85c504e254040d08a010f821f0c3e282050eb61b4c399866f0e22146c18e80c50abe12b416e8755123d06ce13885b70ba2194c0d99127037254043e0875b29ae) (ReplayFast.packedGroup 6 0xb404b8cdf0556166c5f582210676006c1859161259e0d1a28cc4d90e31005600a880c8a27005431744fd802a1d2227dc01511010f3e00a83ce89f30054a6744f1802a2f8a270c01517b9137e00a8c80867b005419e44dd802a523226bc0150ed50ef600a83bc807b005401e410d802a043203fc01500fd134e00a94d2899f0054a6344cb802a4212264c0152191131600a8b1e8987005457344c1802a1ffa25cc0151005128600a8b0c893300544614493802a2c92245c015117d120e00a899888ff00544e34477802a270223ac015121111a600a88ca889b00544814449802a280a21ec015152910b600a8956884f005458b4419802a2bd2201c01514390fd600a882a87db005441343e3802a2b5a1e5c01516010f2600a89888787005456843c1802a23f21dfc01513a10ed600a897a875b0054589439b802a2c6a1ccc015135d0e5600a89e4871300545194375802a2b7a1b4c01514fd0cb600a8a9e861300544874301802a23d217ec01512390bee00a8aec85d7005452442e5802a2caa169c01515d10b1e00a8aa88587005448c42b9802a2aaa149c01515190a4600a8b2c84ef0054522426b802a2c22127c0151609091600a8b2684570054492421b802a263210ac01512cd081600a897083ff00544c241fb802a13f20f5c01514a107a600a8a8883cb005447741dd802a29d20e8c0151351073e00a894a835f00544fb416d802a2a1a0b5c0150b95058e00a8afa82bf00545514155802a25fa0a5c01515c904ee00a8a3a826300544db4111802a2b3207ac015159103ce00a8ab281af00544af40d3802a2a42052ccb319360644650409981320294794846b1b2d029623684691b3502661f18f3480fb068ca97813906020eb41d782970059010e0c4815509690016072800500861bf466d40438e2a0014108869d09aa444c31d40058e2a0054002804318ce1ce403e86890d1a1b2c7d281690cf61bf49e886bd099e1404281816b05fa00b42cd81630a864fd41b4879709ea4dcc088407d802a05b47c986bd0d95010e00a86890c9e1b2a002c0150086185430480050d8e1a24347807d126e0a3c1b7920905f6118c3a5407da35a1a7415c82c30f4a003c26984d5099a0afc25086a68087005400280990d1a2fac9c58936800b026436386890d1e1a34072814b035e05a46558beb18ce1ce434e84f10cf61bf417e82bd1f4a20a45f585f70982126445680a50306016c9b98cdb00fa04ec0f5837f0262010c06980d701e62e040028c3e81e704ec0198dd11b9e36d40798d5c81a733b46d18cad1b55010e09d804301ea034c70a80331c3d034e021815f006638ac0698d6c82bf0c6471740d3808611b401980d31c5103d6021849301ea057c38286dd03223eea098c131039e36cc7058d691c06383c079c0f3235d073e0e781911a21073e0cb83191c6500160218041000a338467d91af19ed06ce10187168297319c39c90ef0c12085436f81d1029606cc33d84cf022906ce1d683a909ae137426f843d001d06be072816901ca1ce47d281118cf60ff434e811081cb005449b4099802a039434e8613035e1b1c65389370a2a0c4c27a816901320a64088c0fb0309039600a868901ca144c49b40e5802a04440fd80e901ca0bac36386890d1e003c0d9836f126d06ce23284d529e906be08886c70d3a1a2434783a907460eb41d7844901d21ce4149863b0f4a134c00741118d121a0c363868f070a1b5c088843f0a1d044600a8817126d007619684650d6d000e00a893705ce45d433882e5050e1b2c1ba8003061206bc16b81c1171a33fc00e8b6b09063e72001c0150d961a6c49b917d02220b9c8ba867103420b9414386570c2e0e241df82af27de069c0d982d30d76000c2ae80150d96068486486b50b6e16945db41b383e607a49b541a7810a13b40b7c015145104ce148940e820f122c17140f98f2a439c4b140cf839a423a04dc18b031e041c07c4085802a2842041c3990a5d020600a85010cde1b2c7c5845d23d20e8c91685c302e606948e48fa5287e0fbc0a481a7094e01763668692803f007c65d822d1969007e11982311d810076345944a80370054365401989da10a429940158032006c36180151065006e00c801b0d9200540428a0e803700642c88019002a006c9a3834f08ee01a200dc015010a24aa00cc653224e1b2400c801d002a289c00e80190036007c27980150d862804515401f802a27b200dc01514410066361801d0d92017400d8015003202043948a73133e19bc13885b70cca40b44a086fb0f82176c32d801f0fe6157c3ad8165062629bc0f0920d14e1020600d801d00ba1b2400c80150b7a02045698af3138619bc1388665205a25a437d87c10bb6196c00f87f30abe1d6c0b28313048a07849068af08103006c00e805d0d92006400a84f314022b544e2866f0cca1abc0d089f30f821efc3e184b10f161cdc36987090a3a10b44b785db07ae007c0ae845315f2207c0cc8651066644940ff813308e90066364801515b22bdc53b8b070cde13cc21582710102006457e801f12e5006600c8b032302157c9e685890135020600a8af703421fdc54d405d8d92007400d80150d8645e4376827b00ba2bdc53b84f303ba25ca02ec6c90566005402e8a6d036629ca02ec6c922f20054338805d15a62bcc48280cf003e25a202ec6c922f2)))) (q (q (q (ReplayFast.packedGroup 6 0x333426b826927a9026e3258297112600b2046c4472096334c28482d901420bc411186f0810f19ac34d8689194e021c7bb87cf030d021e9b48161194e001404383d71fa601849d18467064e166c1f784cb28b1021e6538151031d01ee8bc80018fba0234264940300f60c1413d869b010e000496e827b1b1500067f1800125e10236264807b0fba0c142c8827b02220f040d085b7098e39a406992fd091d021e0ba83210d120af203dd403060a0a3c335814300f61a241a5407b82861a6c147863b0d1a0014182866b0fba1424147816502c208f46b282da80cb3bf46f2847b1e0d017e0028692808f19542ba8754807f00fc0478091208e51fc3d8403f8172523c82385ad28fd00c619e839a803b087c8904015a756185c01485a92a2900263258467269e3eaa003c2ef05ce001434186890d1e1a34003801b0a1a142c2f28021003a43d40188009002a0c3c04a841b0df20d5c1e2817b01da1854292838917c2145c626401587ae0a241409435002900c60468411094e190c230828303f60fac1119508803b001c00d80050a1a142c82e802107e617dc17386830d121a3c34686ff003a1f342088031094e190c0fd867717ed00c615e915921e631246228be118ae2e2c6268027008e00c43e3843703f2305200ec50d0042007415e85a90935007617785470013418c5fb81fa800f0bbc17386890d1e1a3435e8101000e03840d290630f9a329c061817f02ea218c0d48cc706fa04fc3d58203001233d42d78ce6801300242d781971add00261188c96800f1a2435e869b05da0014341868d000e00243258fd31eee48d4030859b020a05e413982c480131b1c344868d0d06001435e86b9000e192c17782e702021a6c17680090a8e4e640fd801d0542060c00f401d9f5606141b583e10fda4a5a004cc870a4a05e47d581c50b8e07ea003c68905de0b9c08086b90d7a1b1c34d82ed000a1a0c34783d70c760a6c14e828d000e002400e81852a1214941ef838f0fa202142368434803b0a2c3c2836b0112028c1f080eb015a43ac1134009800a07ea003c28b051a01ec0fd4005803a1a7401f800709a2133407d84f7030a00140048299003500163448683000a001c04d803f09ee1a7426680fb09a200740c2805b07ae017c36386bd0a060d0a02fc01d0d3a00fc00384cd01f61a3c341800509ee13440c2805b0c760f5c346801b00be0194043838881371a7415e40878d3a0a6c1eb82e7010e0c3404d8e69045a393a04dd40b0a2e0c64776408785161a7417682e70a5a096a032c6090c2a027202fc59b0b4602745f54035861e15541894021887e1fea003c005000e1a2434182e70d3a153c29486db007e13dc00e802112c602945bd91b904620eaa010c05b16f5001e0b48389007e13dc26a817b02d20014341869d02ce017c363801d02f21a3c17782e70d12149c848863b0596008434680650d760a2c17782e70a4e001c14d8085010e4164223820b006a0f141a980df03b61274646846d0462335a043c2ef05ce149c1768087273210745d586bf1d55021e173830b010e1cac09583550789021e0258bab105d0196363869d000a0bbc17386890a4e0074341936b259e17cc22380c1068e1be202fc68f0d061a7400282e70536007400d830f0712012430f801e807f007400286830d1e00fc363805f27261a5c007405f8d1e1a24341801d007e1b1c032871500bd019634e8335054a1174007405f800a00fc36382e7061e1a3c3448683000a007401f86c70d1a0bbc34e84b5001e136c36b829b276a48fc28f403f8d1e001400d869d05de0b9c3448683003a149c21982ed0d1a1c5401f86bd0d72140c03287852382151c26d863b0516021c87585ef0fce017a043c7152382151c043869d044e187402fc15b071100fe38a869d05de0b9c293843305da138c8ee809b259e17c4185821d093e00fc0df94c502d6017c1c4403f843a4b3c1d4869d27e606d401f8255218e0e140ea409b85de0bb427191dd05ce026c38a818f05420e243508c990afd026e271802700464e4c38a878523822dec0bb8fab0a7606b4672830b010a1274a2c846b03b5025e34e85b3000d019634e943901350076341800500ca1c641d1801d09b20ebc1d4948f059616842d682ef05ce1a3c34680e120c6329c38a8cab00364dac1858ce503560e245d5882f047d019634e800505de0b9c34485270d061a3c34680650056008c0138007012e02cc38a80e1034a1f34653807306da0cec15581bf0a890aae17781a500e6008c01380e1194e0db417691dd05561f4c63c8389086a144466742ab85420aaa1b6c3f10af223ca155d2cb0a3d02ce0328097000a0bbc17691dd05ce1c54187830b0d7a087483187cd09ca33940d587d2812f1a24341800505de00ac34e8023000e009c173852709aa13340bf90630f9a1bf41b6853b035a3294059830e80cb001417782e70556038483187cd02fe05d404b806509cd025e0e383fd0cf50196187830b0d7a0194110809689cf1a7400282ef05ce1a242938683194a133414d801e868f006c9678baa86872eac0d442ab8d3a1a3c00282ab01f6139c341829b07ae138c17781a500e6329c83180e1068e20ec67480670686147e04c8084868f1a7434180050536006c35e801e8557001427182ef034a01cc65387cd20c6038417382ed0d061a34232846309b6) (ReplayFast.packedGroup 6 0x4f447bb8468801348d4335869f0cae0f5c0308fd31eee041413e859b0b46024c360802d08a20c9c06183ef02ee097c22780088017075c029826d046e1a7c03d801f0d7a1aec010931f009622148ac913f06ee1c9c07f8bd9001611e4014802701de11841e386850caa01cc0f39443067e0dfc9fa83650f6e107485683cf0996363c7838d8d096d012e02980eb003e008411b86bd00964c7c35d869f01c641ac164839f0dce03b40369297036a0632076c1730afd038e98f83b5047e05d40c086fd0386330c1198ec480db379c71881971a65012e35e802f0d0e47e497c8f05076a10a40258295052e098c216404b8d3e038c2164021803e1af407582370d3e014c010880b0756323417a816929164a5c1da804b005e1a1c24688c116de07ea010c07b046e456401092970fd20612010c07b22b2007c35d86bd01d619ac34f80ed0cf606140c481fb06d601b4179802105021802010c687004103b603d9159003e1aec35e80eb046e1a7c17b8165205e4afc83e93dd00ee01d40768283092e47c4093856d03da33e429c853d057e04e41e78cd30096223c4a841278abe014c8ae81cd130503b603d907d00ea007c9ee92bf205e05840b4816505ea456435e80eb046e19ac34f824d115e510c366813903f6049c0f6870701d904e63d1859108de0c5c6c8412780ea14fc67c802d08fa03b6669802180960ed200fc07b003e00849ea819321ea0c82010c01f046e4a5c010401f846e007c06d9150803f01ec00f816901da4524431401f80f6007c0938862803f03ac03d816502c205d40b99235005a04e40a1801f06524fc42658ef0803f48d411b937f03de08e400f84ca828701ec0ba817302c2059491a802d027203ac33580e9028617f4191801f96a6072400f414381d2050c2c985990d823474197414388963bc41c28893099504e691a82370c9609f49c8832705f207bc2cd823907de132a075c07b046e19ac32b83d7051203ac1ea81391eee3f4c1a592350d820584817859b0a1209cc43381432452097c8fb87ba82874f548a8929726d201cc0ea81431de104e61ea80eb0cd60f5c32b807b046e1a7c35e825f0a4e379c09c8c8d0756202c94b90f729160bdc03981431e1607ec1e78179057e1cec6c783df0d1e03c477d8f090096422209cc25f034a03848fb807301b634cc0cb8e3102ca05840ba81711e1604e439d414389d6132c20483f082731a341b684ca825f10a41fd40fd912e03f207bc2e701ed01c603881bc822303ac33c404f8c86013a084c4ed0aed041e26881088107109404140df82d204e2029c27700a60f2203ec5050285014e097815d084e041c127805305221ed408840538512195c097816502c2057421381a1020e093c03e867500f6516c2958061134e17e4161811109c20a0c8b987770e161ccc0cd80b1058e141406f84c900a504be03e801b0cea0f2432b828907ed041e00d842700fa04bc1638005020e0ea47c492fd0a0219d422e88e902d20c2c08180e5178e0d6c34b41078a020abc083412f80fa140422e812f293a07a2097c3f3034201f428083b3084a111c75584df1eb605d454983c880fb09dc03e89a700f6006a083d45301c901f613b81f9052201f41839183079101f60fc82910cd60b4c1598427023e0b0c03e824503a6068410081f905221a6c159820a80fb07e414882b305a6047c03e812f0f361af42f584270d36041c13d84c91bb9041e0838635297622140ad840122f504be15982d3023e07e4148866b0d3604bc105c6010cae0f22097c27b0992379a03ec5eb058619ac163812f016201f468080c113ba00942ac407d8d7a14243cd8cf521ce01f2100c27b099236e46ea931f03d907e616986690d5e1efc3b18427224604420f9c4cb179907c60a98b6a83d707c48ac41d582f651540fd41b587b209620a2c141028a3ac206ec0dd03ed06ae215842903d506a632a8512816f02dc3e54195890e106a0c7c359230212fa043c211101d00860c7802103420ed2010c19500423bb40c783210d1e3bbc28b819506421a0c61386570ffa0b9c1df82ed000a10e46ee8fef27aa047ca84806106e900860ca8ef3032a063c19080210036309c32b81a1000e0af404383888043065419080050d8e00842868ef2832b0c640c7cca9046239a20b5c25323bd05460b8881282870d741b090211122083423084a303e60f3c1cf913f100904fe335830b259d04ae10e8221012d028e7ce80a281f7195407d410d890a44ca07dc05f0aea006a076d21b02ea4cc2075c16907a21c5203fc5c300c6097c34f864d05ce45f435980eb0dfa176c2a5807f04e60f9a075c69f0c9a05940bc81770ed20db41c9942281bf0a2439d82a902f206ac40c40098e760bb4004409b9d06345c6e3406f8e2a05a433d84cd07a22bfa036c18507b60622000c6bd0b36000432582f88003166c35c86bd0cd60f5c000810d07be059403d90e9246a026c036873925723302036d0e90c6e48d40368f63070e1a4c151930d04c901b691a90e91ff201b495c930d00de0e1ca0b40018cd60f5c13d859b0d7a043426483df02ea05940b08001246a0be404d820106421ce487b93d48187001c2b340b982d207ea059c0251ef502b63e482d68147473413c40a197de154418c8315094a352a046ce4f1b9a0654693408780f61a6c04386b9000a02342038ff9194e)) (q (ReplayFast.packedGroup 6 0x4042803700060acc34d872f0e5a1cc43ad87630da6239c891844908060e7ca8c92fd0a0a01f40b7830b08e213b4906851d0276108c2e385fb2a75040634f8303112e077c174874c816313b48c6409188ae13b42fa404b8cae06a201bc20b071203f402580370f3e04fc05884488097012c048841908fe0f8c26981410e3a04b4080802f0fad050620c80fd085600bc0a08f570d7a3cba0a0c3e3020312bc03440918096100c07e879f01fa0e242da842b09524372025c141262206ac080804b012200142808f1c8283040497e820b0615040601b80fc8097000c1c481410a021174a4a82b3034203f421582dd0cea03940ec86570d662a4c34b817502f2122401582a706b60d7c7d193111cbe2fbc15b804b0202370a0a0c1a101fa10ac2da83150f3e05bc2ea84ef176d03f60d780fd05e20a4a07ec1af01fa07443c987c11fd6073c07e83690d5205040f2943b22da07740ae87b5069d05060a080fd03a2199468686d1039a05b207ec1cf01fa0bbc0d740fd86d207741a787b5035e057407e416d832605b206ac165044a035206ec12701b906fe32b81bf03dd0b4e163869284db32f412d423d8d160b6a0d5c1ab0479098e345826284af030c24880dd006a151a097d02f003600d4097821101f2238a128c01b0401093654780e4842f4c7c3f1420b8566000a0ddd2f3037647c20b5c16901c904be189812ba6ba238a058c4c70b0616042c2826d01624534391812e81230e240b784490fe210a413684c7221e16143a886d52299000e0bf80910002000c1c4409182fe0004241408f81224d5c047824481e3195c0f4820b03aa093419b812a80af329401fc96304a2036c8e481a51f4a006c03b805702861a1433f8189030a03ac07f80f10c86192c16182572442523c01f84a3081a2d1a01fc64b0c86036c863803f082e085c3e383a70f2103c606d8323279e314c1618257291e05ac0788b7905a6060413e416b9fce105c10692e480af036c0d2814f00ee006c98f8fa504a247246ce805701b63e948e491f10646183c98f80f101862de40b58595001103c60fd805d89963ce202bd1f1279e0c8c7998df91e6e505c910860f064e0174071917b1e5a03c479c8057079a07ea02bc0e3179e523c0478057024e0afa128c0db2392414c0d28fa5003601dc09c810501da47c430782c5057e4f3c29882510ece0fcc6788ed91e5a003479d432781b60b0c3d885990126030c20982a2864728bc2744319820a0b12186c50b11c5024604883ff26ad020e2168469076a020c0e7413d827a1ba474243098a1e238a183c1af09e60212182c737047507660ec80e483d7006c00080e4828b07ec265805482831aa400d413d828204dc0a2813d17e637240f58d84859b0c4418782cd00a503c6078847b0a220dca17cc45d295a485a0d1c1690d3a13dc19581a303910bce03181f902e23f4c39d868d04b50bc6000817e85df05a427a80fc85db030c0ac82c880bb0c8c971805c80a7533402940018bee000203ec5f700f900fe01f8052808f011c02942db99d6014a169c5a700a500d601a805280ff01fc02942c9874a014a001c5f70005027e04f805280c7018c02942c78956014a162c3b100a503de07b805285870d3402942bd8f66014a120c24100a50aae1a88052809f013c02942a5919e014a151d47f00a50a863868052853b33a4029429b8b0e014a14cc8ad00a50a5e3708052852b1b7c029429199fa014a13eccc500a509ee412805284ef2e6c0294275a9b6014a132c60b00a5098e655805284c33034029425b97d6014a129c63100a5093e3248052849b191c02942458c82014a11fc76d00a508f62fb84dc84730a6402942359696014a119c27500a5089e6358052844730a4029421d98b2014a108cbf700a5051e0a38052841b2cdc029420b8ad6014a033c06700a5082641480528403155402941f99076014a0f7d32500a507b6104805283d3178c02941e7a476014a0ebc51500a5075611a805283a7517402941c987d6014a0e1c34900a506f69b3805280a3014402941b5a0ba014a0cbc54100a5064e8528052831b42bc02941898aea014a00dc5f7003506162b7805282ff1b1c02941438c36014a09cc61900a5049e30a8052820b184c02940ff8c1a014a077c60900a503b6303805281d7180c02940e38bd2014a06fc5e700a5030e2e18052812716fc029407b8afa014a032c57b00a5012e2fb8f62807b187c0294027888a014a010c44100a5007e21d80528017110c02940098c42014a000c001003e09ea000c00902d219ec35e80008013007c00481fb0016002401e805309920c240108f0308560792010c00b001200f426482c9034239ca004c01f00120e8ca3784f702d2140c13080de8013002c0298009060211d418484c90b6e1fac1e0400984f6002c03d8009061213240d08001073e17c434f86bd1f663c2c98f8175030205fc37e857f0dce071412f873b0bb6552c19c91f70f9a316a004c0090746008435e946e804313ac06f40098012007e18380008013002c26b4001803e05a4000800923060ed410284ed01ad00060049183003e00041da81a100a609c4a8f90651de10006a2690390be600040ba817902f611cc27e400980f6132413d801f001619ac0298309034211a4734816102d20f5c03080090dea05d401e8867005e0194226401f8016) (ReplayFast.packedGroup 6 0x4734343814d18661de400a8b7d0b3d00fe044803f00023e748e680df02fe1a1c340868f012a0e344219449276e4c1408281d5033e10843e480c704b10256044801b007e0004683817f0d021a3c04a8105013a05145bd869d04b102761b19053291609640cf8255018d025600081970112006c01f80fd1a0e3e748e680df0d161a3c0de8263043a016caa881f10c4a26d448a81fb012a05a41264095819a000410e822f075622ec1f480a506ce152404a831b1d3d02561dc837b18e232240d94089803600fc0008d071f3a473406f817f0d021a3c285908107520b8c04a8089013a02cc0f8859d03da09d4083852d0dfe1f2414f40b389fa1cf402d8c75062a02f204ec0011a0e00fc84080df1f3a0e4408284bf02a6049427e40958b16512414c823909f902267ce868f01120e4420384bf0a8e054c268874e811303f4044854700b603045a480950fea0ee464b409583222ef2044c0fd09a21cf41dd8371006f0c6c39f401b807e00046838f9d239a037c0bf8127007a006c285908101ba0ea404e827503e213f200dc001007a049c01f8d07239a037c0bf86870d02210c00a801b234e0a8413b8b7b006e025200ac0df0d161a1c340814d031e005200dc0fd00ae238c0958243093e016c00d403f80023e748e6817f003e088c04482a5041a063405985971866469c01f817b028d02ce0008089031a083411191cd1f3a037c1cf82951a0e05fc34586810d1e0e3425f814d01aa036402b812f048e4b82044c001044647340bf850b011202ca06cc68f000205fc111839f239a3e7406f829501aa007c06186870d02323c31c91ef05a2070c15e80b30a15035600080c3006a1a9c18886450d21031e32282d681833a2465483b91d1902e61da87db040900ce8e6800102fe00cc07e8223011202cc285805481670e7c000801f0186037c34e84f7053a16540a39547278502261cf8223003e030c8e680df032e019c19b868100aa142c840829709ee0a743738089035a025a02ac18d0386469c62940339a0e4734000817f0d1e0ecc0198093032e019c1c68d371b2a162c25f814d016602e40fd84cb0a16325402a40b9800200cc04983b3032e162c6838f9d01be1a7409284fd0d3a4c1469b800101be1a3c421822704ca040a059c00101be1a7c39d8c19057d00ce1d9800102fe12b4a2480bb066602e405980bf006613cc1da40bf85de51e2019c4ad000205fc05d83b328920ccc059803302d2341c0d080bf1d3a3a7c2668aff043500ce0b484ad06ea11541c1855f076a50ec01940bf895a06844f98e9d1d3e199433184cd08ee1a1c1b740bb8942052c24984f30e1d02e61d9800102fe341c347833301660ea405d83330d3a02e4000817f017e0c5c74f8e89099a0c3c32680e4817f39ec0d08388817713cc1c440b9800205fc78c8e9d00020c6c7948ef904820c42059c1fb0996142c7a5407f860e0e22036c30f00bb00040bf402581ce009200ec0e90039013e13482fc805f132c061824b03120982012c00f000200640d28fa500ee05fc00e8a19263e0aec0a191f1282e55e40718295024e097c0ce869f05fe05940b98025049622bc32f83b5043613c4102810901ad009607e83250c490076000803d00020064007840b034a01dc34f85310292097c7d2931f003a206c07680250afe072c3738121032d009634f817305b201b410f826909ad00760d2825f030232bc27883b4801f00040bf8019005e003c00e800100fe0ed200ec07d003a00dc000817f205e52ec897401d800201f400c802f02fe003c05180c30d3e07dc00e82c5004a01740718473053200240d8804f0fe60ed202ec31301f1009606182c523821a7c338828f059203041618495004a02cc03987e123bd003e0fd800e805f01f40d0802f03f6132c759402f83420064000817f1d62028c02e802f00fe13c202ec00102fe006400780010402028c164821f01c605fc00c83cd032e01748b687f302a2013c0e3402f81aa0c4c060802f0611028e061869f031a070c0ac929704f901f6000817f0a15017600c81a109e23ac201bc00102fe00645bd81db0aa60544007849d09d600dc167837908da1644034805d0fbe0f0a02ec45b08b212da01bc00102fe2dec00c88e3001e1a7c17b81fb0186058413983cd006a0afc1b7868901de040a017c0bb205e0e8200ccd07005e0064000803702fe1a7c28582a50172017201bc02f0d3e0004171817f0a16258a019c00122ae028c031825a805f006434f800102fe1a2c171850b054a00bc0ab91f920c64be413d402f8a16000401781fb03e603f418c810f00b608741298624805f142c0a2401b83f6189200cc69f000205fc34086870d161a3c1718509239a3e746838019027a006c0a28b7b16f2094405f401b82fe142400c80d90d3e058417a82f721be0ac420793a304e6119c1228197059e00ac0638033038a1dba00cc96321be0c32001c6552a1d000600d80030566000434d81eb0cae19ac01b8389010a0684138801909ee076401784030c0212bc08f8dc5042e378a00cc01b000600040f5838904e204b48d182dd0d660b8416f85b7034202141f683f5006e0acc0b781a70032112408c840325fa141403e84710b9e0c2c5db8423086210bc843839f0be20ecc00182b300021a6c9b5953b049254242fd8f0b1c620f9497f8cc2825b16dc13881a10036))) (q (q (ReplayFast.packedGroup 6 0x2640be803a806f00fc2798036808f008c2668715002200b401c92cb007e03f4279833300da3ca2011c011005a00e496580fd0046013c02383331e55013e0008463000a06ec0278185002a47c2027d3072a2647c2023c001007e13cc1518037806e12bc0a5403780061814332815f002f005c01f4023902e01b4008c0010c7a012c231864b08a600fc016803901fa13cc32b80050d3a000c01184cd05520b2c0db8fc9038a06b4122819305a612b4a8980110546057c40a814a8047001401f8047004645d400080f708ca18f432b869d035a04cc169921f0a321a82011c0470046119431e8005006e04cc90f92d5031500de7ce8047004618f402580392596192c07e8005272a2d9c6838279097e55841c880370775011e002804722e9012e000807b239a0342023c213038a47348f8402385de119431e864b007200143118fc90dd60b5c01181c500ea04a2011c0010c7a192c16b805b004606b49f0812c80730004002869d018613dc1d184f50072011c338864d08c60a6c04b80450c46093c0254047800213d427b803f008e5274899806d020a005400f81d302e6056a023c001018613dc01c84f5000a192c31e8463012e093c022804f028e0254090404581524f0c8f84031800206240cb84631b2a47c2016c0010062065c1988189037e0014001803f008a18fc31e8047021a03f427986b31f8e00b40859035090601943c984af060a1efa023c001007e011431e81970cda3f9c5a980fd09e600c41988003008e042c03284af04761d5c7be825c80cb01bc2014047808a18fc0028fc6808b00040188189037e065c001803f01f603c4256838d0b163f9c4de8bfd008a011c5a981b901f9011e0868d94808b118c232911d090a13dc02281868063000403381c1031206fc0cb8093000a1a74338864d008e118c232838d1b2a025c2428bfd09ee011401894c0809f0004061869d000a13dc1d182ad0522012e11a808a8067000c1e583bd0065010e0018091073a10b201ac003089205bc3f28084805f0e74615402b8006000401a803f0d1a01ec0c4868b028604e4015816f0e7627849c7817902e20282015c001031200ac109802f030a00fc01a868d08e204ec04286610ca20b0414282a8805700d4346828b055200040d68035051600ac017803f0d1a019403d8189027203fc0918775008606c42d4833f0096165c1f38183151d012e07e87890109010e000803f005e190c163839701220212017c001006a00fc33f868d00ca01ec0c4814302720a2439d83d70552114c9c7815d02f205dc01787de806b000401f8185031204e407580ff0abe081426281ff0bae198435687c11fd61e3c2a6834502aa16ec021803501c9010e2348f8120be0e5c1ce80a7083610b201ac00103ae0e5c04880d68067024407a400380060302018c001047e0f4c089818680070004018866f0096024c00180c5027d000e00080d9006219bc02581970caa019c01980d500060f341008035019a013c8fe81e900c248d405f90051b31000e00180010096019c01980870312010c0b281610af204fa001c001007e00c48f580b309da068402581890066000c25686cf28a202f40ae865d042228643894031800200fc0d0803301aa031c06c811909da00c409780b2809704fc01980e70112039c059804b05ba04fc01980d50cde00fc06082890fe6176c4f0873b00c217e406c8fc902f205c427681a10135039e09f806f0181012e09f803300960304095803301130304000825f001e043c83182f28097000401f866f027e03a42dd80330206039c06c865101821fcc2ed806107ae04ac0ae816501660a0c0d083f909da0224a2887730eee40dc05f84b30f161c2c399877b0336468c28e80cb046208b4114826f0ebe14d42ec91528067036401980c105de04fa019c001016600cc063804b007e030434f867302020bb40e480cd017a04748594101800200cc06380c100960dbc22f803f0cfa02cc22b80fd21a21dcc0a48101019a05141db80bd036a02fa0a4c2e7027d051608e8788806700fc00080b309da11e403e84af00663d7c0fd81a10d9e030405180bc806700cc0d086cf017905064718633074104962d58221035a0a0c0fa409598ca05c4092806d1f3a025208fc4fb063902ee06d811f1e72144479b405d80ba02ea027c05d009d015e02e805680970174025413f80ba086a09ec05d04ad00c602e8030825f01740d1412d80ba0b3207dc05d01f504ae02e9478824f0174a0e403580ba00d2092c05d02a1048602e832a823f01745e1411580ba2f3a087c05d22d9042602e912e820f01748c2410580ba143a081c05d093103a602e849281cf017424540e180ba0c4a06ec05d0621036e02e850681b301741e140d580ba0e52066c05d05f9031e02e82fa8183017417540bf80ba0b9205ec05d057102ce02e826a814b0454072409d8af204e4381409580ba143c18490df00ad00fe02e8001007e0e2405f83b4807f01741cd803f00ba0e24007850b08320dd43318459076a097c03181a501c2418c03980db04f60cb484e84eb005d00fe2c8803f071210641da869f08ae19bc32b83d7051201842ed828108c205740b286f101120eb433090e50e4a03f40e4832c811301740c9818503c2078c189403f80ba0e6a00dc8e325aa0e8200ac68f1a0e006c00a803f0641005604480011f3a) (ReplayFast.packedGroup 5 0x100c00f839f1f360452005c011001a05ba004c0010022003c06d800d018600ac06e8c531e760024076803d011e009c0058ef3028235040d291c904064c7c57180c9029e3cdc02b8df91b3a0e040ba8f510dc9002600680dd0022003c06d803f0012012407c801a80130004008800f00060034061802b002a00242e686b10f8a1ccc06d80dd1de6067418a811e802b0004008800f01b6003406e8c53018600fc07784810282341c55380bb02ea015a007c001002200ac01f801f042201f403581c2801b0044006807d0002028a006c0010186004401580db001a038c0078025003a0022006c0150006133c0088019007e1ac43de901b001a11d48598300801b000400880030d621efc3b187c11fd6036c015803f211e07340c984c30066343400683e327da10f2006c001095e3e647b0841f0019005600183c10ba6034a008c01500de0044042401581ae00460118015002e03f40168333005200fc279869d00061a540088663095e11547ba94210eae1cdc14287610efe00dc13f851b0322390a008c011042900b60008023002a065c00b80fd029600fc257805c8053004401180290cf60392014c023002213340524017800213dc9bd81470209005601180170ce2001401680292266118c00a8044805300140148031259500a600280170ce2008c01680290072005600a80fa8073512490394168053000498281ed000a00b434e86f7115e01cc03b807907164f141a080290002041409480df083602b416a402d8d3a04d4117937b068200c44574023802205aa00bc01101ca008c3258016804700b40008023032e44ec07e930503da000c4de803f09e6004427889f2804700040118003030a157c008802d227603f412e87c10f16408c0aa40378d021a1c15840238022008c072402d80220392011c00502d2005c2029417002b0054082401782d20422008c001000a1a7401680110c9a005c144943b024e27840d8806304d9005e34e80110c9a00fc016803901fa195c0028003002e005401186af0f821efc3c58763006e449481181b70abe083a01bc6052246052a011c0010cbe26f40c2805e802f00040168657000a005c0f6866d030a012c02f8f9d03e22a3a00bc69d0022193401f802d007203f4279865700061a544de80370ca216e41998023036e00ec1588285008e017c25680170c5a11544fd4047807e00b401c80fd0abe1d1c224403b800a47ea011c5370f0e13e2008c001005a00e40028011004604e48f8801529d90046008802d00724b2c31e803f01fa13cc1d4851905963fc401b4023802200b401c92cb01fa008c26687150076011c01b403b807e13cc036801502b6)) (q (ReplayFast.packedGroup 4 0x3f4a418003007e001c1cc81a10bba10948c684f30261001e01f80030f261f0c3698009000a47ac07e9483022210b4a8884f301ad001600080e50cae002400281b5000e0abc173828700561d547e382a90d6600340058001097612f43378233024a00443d68021016a003c11e4011800212f425d8233055601c41039449016e014a007c0010042041c04f400d8002195c1738755097612f40da82110466002e06e8700800f000400480e5000a002c00384bd2a3200ac10884bb04660e7c06180df0cae19bc831800d05560f740f386450a4a04f2006c001003e0e7c06f8b4f032a0152003c001001254640158211003e195c01f950f00a246b4024800702b5002e00480e5000a002c07e8003007e05bc3ed80848017195c33785291f1213fc145848506b60be2002c0010012002c22e80e50cde195c294828b001a043418f84f7244602048f48719018652bc1468167013a057401f8003055e01b400281a10892346473c80590f06010405580af0f861c240cc8117026e0fb4241813b009a0b7c08d8fc90db2004c046400d80fe03f4001803f233e1122005c035007d002600480fd0022000c01f800b07c61f6c079400b801203f40088003007e08640018663002200fc00484cb0f510026000800b0022000c01f8009001a048c3b28085006a) (q (ReplayFast.packedGroup 3 0x177c8bf87c1040a3faca1182e7019e1052007d1790009002e00780d700020014005800f08d2087c00382050d3e000c01f80430172072407e400f800200fc0d0800700560024002866f0006018403185db07ae0384104815d03f205940b08453050607840df800d00d211fc1e581630ca21e4c2b887c30f8a1c24399819b0332029c15a858f234605dc133809f0b1900360008005001219bc1eb84530bb6057434f806105ee000c01f87b5171e00bc07e81c901a5002e001917f0f823fac004866f000a08dc0708061000208ac2e98d0d085a06d40ff4007801200148f594830222000c00394710105001e004800523d6) (ReplayFast.packedGroup 2 0x4800d0016003c2348001000600fc8bf87c50e661f047f585df0342002409186d30eea0034002800700561a7c06b80b909721304a8d90b3016203f4134908f20be12cc258842d0846032c10881c9063a073483b80df057a32f40fe40098016001c0158009000a1a7c001800f08ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29559 : (runProg 6 (evenMask 217) (s29559,get4 s29559 0) p29559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h22 h30 h31 h32 h47 h64 h78 h86 h96 h106 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u22 Z1502 22) 30) 32)
  have u26 := (R u32 (R u30 (R u22 Z1511 22) 30) 32)
  have u62 := (R u32 (R u30 (R u22 Z1515 22) 30) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4306 u26 26) u62 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R Z5538 u29 29),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2008,Z6374,Z2008,Z2008⟩,⟨(R Z2883 u64 64),(R Z7269 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4629,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1233 u96 96),(R Z5692 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2216,(R Z6692 u47 47),Z2216,Z2216⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7439,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z427 65),Z5281,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,(R Z5830 u62 62),Z1499,Z1499⟩,⟨Z2439,(R Z6914 u47 47),Z2439,Z2439⟩,⟨Z3424,Z7673,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z693 78),(R Z5407 u26 26),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1838 4),Z6112,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z7077,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4398 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R (R Z5559 u29 29) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2029,Z6450,Z2029,Z2029⟩,⟨Z2908,Z7300,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z263 78),(R Z4672 u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1328,(R Z5737 u112 112),Z1328,Z1328⟩,⟨Z2236,(R Z6776 u47 47),Z2236,Z2236⟩,⟨(R u128 Z3195 128),Z7466,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z517,(R (R Z5317 u26 26) u106 106),Z517,Z517⟩,⟨(R u1 Z1663 1),(R Z5858 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6942,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,(R Z7724 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5447 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u117 Z1903 117),Z6182,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),(R Z7160 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4498,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,(R (R Z5579 u29 29) u62 62),Z1157,Z1157⟩,⟨Z2066,Z6526,Z2066,Z2066⟩,⟨(R u121 Z2939 121),(R Z7368 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4730 u62 62),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1373,(R (R (R Z5772 u62 62) u106 106) u112 112),Z1373,Z1373⟩,⟨Z2295,Z6825,Z2295,Z2295⟩,⟨Z3263,(R Z7503 u31 31),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z563 4),(R Z5355 u26 26),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1763 u106 106),Z5982,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,(R (R Z7006 u31 31) u47 47),Z2607,Z2607⟩,⟨Z3651,Z7803,Z3651,Z3651⟩⟩,⟨⟨Z905,(R Z5479 u62 62),Z905,Z905⟩,⟨Z1945,(R Z6258 u31 31),Z1945,Z1945⟩,⟨(R u117 Z2781 117),Z7195,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4568 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1179,(R Z5671 u106 106),Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z6618 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z7419,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z5234 u29 29),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1400 32),(R Z5801 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2342,Z6884,Z2342,Z2342⟩,⟨Z3357,(R Z7634 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5381 u26 26) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1808,Z6042,Z1808,Z1808⟩,⟨Z2667,(R Z7044 u31 31),Z2667,Z2667⟩,⟨Z3716,(R Z7846 u47 47),Z3716,Z3716⟩⟩,⟨⟨Z956,(R Z5504 u62 62),Z956,Z956⟩,⟨Z1968,(R Z6316 u31 31),Z1968,Z1968⟩,⟨(R u53 Z2822 53),Z7232,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4312 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z5544 u29 29) u106 106) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2013,Z6394,Z2013,Z2013⟩,⟨(R u128 Z2894 128),(R Z7280 u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4642 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R Z5703 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z6725,Z2221,Z2221⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7453 u31 31),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z436,(R Z5290 u62 62),Z436,Z436⟩,⟨Z1597,(R Z5837 u62 62),Z1597,Z1597⟩,⟨(R (R Z2449 u79 79) u112 112),Z6924,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3465,(R Z7679 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5413 u26 26) u62 62),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u68 Z1854 68),(R Z6134 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z7087,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4414 u29 29) u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 (R u22 Z1078 22) 30),(R (R Z5564 u29 29) u62 62),(R u30 (R u22 Z1078 22) 30),(R u30 (R u22 Z1078 22) 30)⟩,⟨Z2038,Z6462,Z2038,Z2038⟩,⟨(R u57 Z2921 57),Z7308,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4692,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1336 u94 94),(R Z5748 u62 62),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2240,(R Z6784 u31 31),Z2240,Z2240⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z5329 u26 26) u29 29),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1698 65),Z5865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6956 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,(R Z7772 u31 31),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z823 1),(R Z5452 u62 62),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1911 117),Z6206,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),(R Z7179 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4512,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R (R Z5586 u29 29) u62 62),Z1163,Z1163⟩,⟨(R Z2078 u112 112),(R Z6580 u31 31),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7395 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5196 u26 26),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1378,(R (R Z5781 u62 62) u106 106),Z1378,Z1378⟩,⟨Z2320,Z6833,Z2320,Z2320⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7534 u31 31),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5359 u26 26),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1779,Z6002,Z1779,Z1779⟩,⟨Z2613,(R Z7013 u47 47),Z2613,Z2613⟩,⟨Z3680,Z7810,Z3680,Z3680⟩⟩,⟨⟨(R Z915 u86 86),Z5487,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1951,Z6274,Z1951,Z1951⟩,⟨(R u117 Z2787 117),(R Z7199 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3966 u62 62)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4576 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5678 u62 62),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2147,(R Z6642 u47 47),Z2147,Z2147⟩,⟨(R u57 Z3015 57),(R Z7425 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z5251 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u124 Z1429 124),(R Z5812 u62 62),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,Z6895,Z2347,Z2347⟩,⟨Z3375,Z7641,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5390 u26 26) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1816,Z6058,Z1816,Z1816⟩,⟨(R Z2692 u60 60),Z7051,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3727⟩,⟨⟨Z966,(R (R Z5522 u29 29) u106 106),Z966,Z966⟩,⟨Z1972,Z6330,Z1972,Z1972⟩,⟨(R u117 Z2836 117),(R Z7239 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4266 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4362 u62 62),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5549 u29 29) u62 62) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2021,Z6408,Z2021,Z2021⟩,⟨Z2898,(R Z7287 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z214 65),(R Z4652 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1276 121),(R (R Z5715 u62 62) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z6742,Z2225,Z2225⟩,⟨(R u124 Z3098 124),(R Z7457 u31 31),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z472 78),(R Z5297 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5843 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2465,Z6930,Z2465,Z2465⟩,⟨Z3493,(R (R Z7702 u31 31) u47 47),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5421 u29 29) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1862 68),Z6146,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z7120,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4472,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u30 (R u22 Z1090 22) 30),(R (R Z5568 u29 29) u112 112),(R u30 (R u22 Z1090 22) 30),(R u30 (R u22 Z1090 22) 30)⟩,⟨Z2050,Z6478,Z2050,Z2050⟩,⟨(R u121 Z2931 121),(R Z7340 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4704 u62 62),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1340 u94 94),(R Z5757 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2253,Z6789,Z2253,Z2253⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7480 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z5333 u26 26) u29 29) u112 112),Z546,Z546⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨Z2576,Z6976,Z2576,Z2576⟩,⟨Z3618,(R Z7783 u31 31),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z849 65),(R Z5465 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R Z6221 u47 47),Z1919,Z1919⟩,⟨Z2753,(R Z7185 u47 47),Z2753,Z2753⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4528 u112 112),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1167,(R Z5661 u62 62),Z1167,Z1167⟩,⟨(R Z2082 u112 112),(R (R Z6590 u31 31) u47 47),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2954 57),Z7405,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z5223 u29 29),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1388,(R (R Z5788 u62 62) u106 106),Z1388,Z1388⟩,⟨Z2325,(R Z6852 u31 31),Z2325,Z2325⟩,⟨Z3335,Z7576,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5366 u26 26) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1789,Z6014,Z1789,Z1789⟩,⟨Z2648,(R Z7024 u47 47),Z2648,Z2648⟩,⟨Z3688,(R Z7824 u47 47),Z3688,Z3688⟩⟩,⟨⟨Z930,(R (R Z5492 u62 62) u112 112),Z930,Z930⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨(R u53 Z2808 53),Z7210,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4212⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4588 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5682,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2157,(R Z6662 u47 47),Z2157,Z2157⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7429,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5261 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1441 u96 96),(R Z5818 u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2353,Z6905,Z2353,Z2353⟩,⟨Z3384,(R Z7656 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5395 u26 26) u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1825 4),Z6078,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2700 124),Z7068,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3737⟩,⟨⟨Z970,(R Z5526 u29 29),Z970,Z970⟩,⟨Z1976,(R Z6338 u47 47),Z1976,Z1976⟩,⟨(R u117 Z2846 117),(R Z7257 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4282 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4380 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5554 u29 29),Z1023,Z1023⟩,⟨Z2025,Z6422,Z2025,Z2025⟩,⟨(R u128 Z2902 128),Z7295,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z228,(R Z4660 u112 112),Z228,Z228⟩,⟨Z1282,Z5727,Z1282,Z1282⟩,⟨Z2232,Z6756,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7462,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z5308 u62 62),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5849 u112 112),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6937 u31 31),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3506,Z7708,Z3506,Z3506⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z5429 u29 29) u62 62),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u53 Z1874 53),Z6162,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R Z7140 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4488 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z5573 u29 29),Z1135,Z1135⟩,⟨Z2056,Z6502,Z2056,Z2056⟩,⟨(R u121 Z2935 121),(R Z7364 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4716 u62 62),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1368,(R (R Z5766 u62 62) u106 106),Z1368,Z1368⟩,⟨(R Z2268 u60 60),(R Z6803 u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 Z3245 128),Z7489,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5339 u26 26) u29 29),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1750,Z5970,Z1750,Z1750⟩,⟨Z2599,(R Z7001 u31 31),Z2599,Z2599⟩,⟨Z3642,(R (R Z7791 u31 31) u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u22 Z871 22),(R Z5472 u106 106),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1937,Z6234,Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z7190,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4546 u62 62),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1175,(R Z5666 u106 106),Z1175,Z1175⟩,⟨(R u57 Z2095 57),Z6602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),Z7411,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5227 u29 29),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1392,Z5795,Z1392,Z1392⟩,⟨Z2332,Z6861,Z2332,Z2332⟩,⟨Z3351,(R (R Z7602 u31 31) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5375 u26 26) u106 106) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1797,Z6022,Z1797,Z1797⟩,⟨Z2661,Z7037,Z2661,Z2661⟩,⟨Z3708,Z7835,Z3708,Z3708⟩⟩,⟨⟨Z941,Z5498,Z941,Z941⟩,⟨Z1964,Z6304,Z1964,Z1964⟩,⟨(R u53 Z2818 53),(R Z7224 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4236⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4608,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5687 u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2189,(R Z6678 u47 47),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z7435 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5270 u106 106) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1495 u94 94),Z5824,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2384 78),Z6910,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3415,Z7663,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5399 u26 26) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1833 4),Z6094,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2707 124),(R Z7073 u31 31),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3756⟩,⟨⟨(R u4 Z980 4),(R Z5531 u29 29),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1998 u47 47),Z6354,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2865,(R (R Z7262 u31 31) u47 47),Z2865,Z2865⟩,(R Z4293 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4307 u26 26) u62 62),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R (R Z5540 u29 29) u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2010,Z6378,Z2010,Z2010⟩,⟨(R u128 Z2890 128),Z7270,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u1 Z186 1),Z4632,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5697,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2217,Z6694,Z2217,Z2217⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7440,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5283 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1590,Z5831,Z1590,Z1590⟩,⟨Z2441,Z6920,Z2441,Z2441⟩,⟨Z3430,Z7674,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z696 78),(R Z5408 u26 26),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1848 68),Z6114,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z7078,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4406 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5560 u29 29),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z6452,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z7303,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4676,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1329,(R Z5741 u62 62),Z1329,Z1329⟩,⟨Z2237,Z6779,Z2237,Z2237⟩,⟨(R u128 Z3196 128),Z7470,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z529,(R (R Z5320 u26 26) u112 112),Z529,Z529⟩,⟨(R u65 Z1689 65),Z5859,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6943 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3542,(R Z7727 u47 47),Z3542,Z3542⟩⟩,⟨⟨(R u32 Z778 32),Z5448,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1905 117),Z6186,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z7174,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4499,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R Z5580 u29 29),Z1158,Z1158⟩,⟨Z2068,(R Z6570 u31 31),Z2068,Z2068⟩,⟨(R u121 Z2940 121),Z7372,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z334,(R Z4731 u62 62),Z334,Z334⟩,⟨Z1374,(R (R Z5773 u106 106) u112 112),Z1374,Z1374⟩,⟨(R Z2316 u47 47),(R Z6826 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7506,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5356 u26 26) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1764 u106 106),Z5986,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,(R Z7007 u31 31),Z2608,Z2608⟩,⟨Z3671,Z7804,Z3671,Z3671⟩⟩,⟨⟨(R Z911 u86 86),(R Z5481 u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1946,Z6262,Z1946,Z1946⟩,⟨(R u117 Z2782 117),Z7196,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4569 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1180,Z5672,Z1180,Z1180⟩,⟨(R u121 Z2126 121),Z6622,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),(R Z7420 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z372 68),Z5247,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5802,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2344,Z6885,Z2344,Z2344⟩,⟨Z3359,Z7637,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5383 u26 26) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1813,Z6046,Z1813,Z1813⟩,⟨Z2678,Z7047,Z2678,Z2678⟩,Z3719⟩,⟨⟨Z958,Z5505,Z958,Z958⟩,⟨Z1969,Z6318,Z1969,Z1969⟩,⟨(R u117 Z2833 117),Z7233,(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4248 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4314 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z5545 u29 29) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2014,Z6402,Z2014,Z2014⟩,⟨Z2895,Z7281,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z208 65),(R Z4644 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z5704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6733,Z2222,Z2222⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7454 u31 31),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z440,Z5291,Z440,Z440⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5839 u112 112),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6925,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3467,(R Z7682 u47 47),Z3467,Z3467⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5414 u26 26),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u68 Z1857 68),(R Z6136 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R Z7109 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4415 u29 29) u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1082 22),(R Z5565 u29 29),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2044,Z6466,Z2044,Z2044⟩,⟨(R u57 Z2926 57),Z7315,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z290 15),Z4693,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1337 u94 94),(R Z5752 u62 62),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2241,Z6785,Z2241,Z2241⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7476 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z543,(R (R (R Z5330 u26 26) u29 29) u106 106),Z543,Z543⟩,⟨(R u65 Z1700 65),(R Z5868 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6965,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R (R Z7773 u31 31) u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R Z5457 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),Z6210,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),Z7180,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4516 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1164,(R Z5653 u106 106),Z1164,Z1164⟩,⟨Z2079,(R Z6582 u31 31),Z2079,Z2079⟩,⟨(R u121 Z2944 121),Z7399,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5206 u26 26) u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1379,(R Z5782 u106 106),Z1379,Z1379⟩,⟨(R Z2321 u47 47),Z6835,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),Z7567,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5361 u26 26) u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨Z2623,Z7016,Z2623,Z2623⟩,⟨Z3682,(R Z7812 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R Z916 u86 86),(R Z5488 u112 112),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1954,Z6278,Z1954,Z1954⟩,⟨(R Z2805 u86 86),Z7200,(R Z2805 u86 86),(R Z2805 u86 86)⟩,(R Z4190 u26 26)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4582 u62 62) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u22 Z1186 22),Z5679,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2149,Z6646,Z2149,Z2149⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7426,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z5253,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1430 124),Z5813,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2348,(R Z6898 u47 47),Z2348,Z2348⟩,⟨Z3376,(R Z7652 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z644,(R Z5391 u26 26),Z644,Z644⟩,⟨Z1817,Z6070,Z1817,Z1817⟩,⟨Z2693,Z7053,Z2693,Z2693⟩,Z3729⟩,⟨⟨Z967,(R Z5523 u29 29),Z967,Z967⟩,⟨Z1973,Z6332,Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z7242,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4272 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4368,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R Z5550 u29 29) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2022,(R Z6414 u31 31),Z2022,Z2022⟩,⟨(R u128 Z2899 128),(R Z7290 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4653 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1277 121),Z5721,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6743,Z2226,Z2226⟩,⟨(R u124 Z3102 124),(R (R Z7458 u31 31) u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z478 78),Z5299,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5845 u62 62) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2467,Z6933,Z2467,Z2467⟩,⟨Z3498,(R Z7703 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5424 u29 29) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1863 68),Z6150,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z7123,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4476 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R (R (R Z5570 u29 29) u62 62) u112 112),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z2052,(R Z6482 u47 47),Z2052,Z2052⟩,⟨(R u121 Z2932 121),Z7341,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z304,Z4706,Z304,Z304⟩,⟨Z1341,(R (R Z5759 u62 62) u106 106),Z1341,Z1341⟩,⟨Z2255,(R Z6790 u47 47),Z2255,Z2255⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7483 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5334 u26 26) u29 29),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,Z5960,Z1729,Z1729⟩,⟨Z2581,(R Z6979 u47 47),Z2581,Z2581⟩,⟨Z3619,(R (R Z7784 u31 31) u47 47),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5466 u106 106) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6222 u47 47),Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z7186,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4532,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1169,(R Z5663 u106 106),Z1169,Z1169⟩,⟨Z2083,(R (R Z6592 u31 31) u47 47),Z2083,Z2083⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7406,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5224 u29 29),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1389,(R Z5789 u112 112),Z1389,Z1389⟩,⟨Z2326,(R (R Z6853 u31 31) u47 47),Z2326,Z2326⟩,⟨Z3337,(R Z7585 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z587 68),(R Z5368 u26 26),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1790,Z6016,Z1790,Z1790⟩,⟨Z2649,(R Z7028 u47 47),Z2649,Z2649⟩,⟨Z3691,(R Z7827 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z935,Z5494,Z935,Z935⟩,⟨Z1961,Z6298,Z1961,Z1961⟩,⟨(R u53 Z2809 53),(R Z7212 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4592,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u22 Z1198 22),Z5683,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2158,(R Z6664 u47 47),Z2158,Z2158⟩,⟨(R u121 Z3036 121),Z7430,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5264,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R Z5819 u112 112),Z1484,Z1484⟩,⟨Z2359,Z6906,Z2359,Z2359⟩,⟨Z3385,(R (R Z7657 u31 31) u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z680 78),(R Z5396 u26 26),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1827 4),Z6082,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2701 124),Z7069,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3738⟩,⟨⟨(R u4 Z973 4),(R Z5527 u29 29),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,(R Z6340 u47 47),Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R Z7259 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4286 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4382 u29 29) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5555 u29 29),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2026,Z6426,Z2026,Z2026⟩,⟨(R u128 Z2903 128),Z7296,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u22 Z244 22),(R (R Z4666 u62 62) u112 112),(R u22 Z244 22),(R u22 Z244 22)⟩,⟨Z1316,Z5731,Z1316,Z1316⟩,⟨Z2233,(R Z6761 u47 47),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7463,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z505 15),Z5309,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1623 32),(R (R Z5852 u62 62) u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6938,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3531,Z7719,Z3531,Z3531⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5443,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u53 Z1879 53),Z6170,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R Z7141 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4491,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1151 u31 31),(R (R Z5575 u29 29) u62 62),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2059,Z6510,Z2059,Z2059⟩,⟨(R u121 Z2936 121),(R Z7365 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4718,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1369,(R Z5767 u106 106),Z1369,Z1369⟩,⟨(R u124 Z2276 124),(R Z6820 u31 31),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u128 Z3246 128),Z7490,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5352 u26 26),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1760 u106 106),Z5972,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2601,(R Z7003 u31 31),Z2601,Z2601⟩,⟨Z3644,(R (R Z7794 u31 31) u47 47),Z3644,Z3644⟩⟩,⟨⟨(R Z888 u26 26),(R Z5474 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1939,Z6238,Z1939,Z1939⟩,⟨(R u53 (R u22 Z2760 22) 53),Z7191,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4548 u62 62),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,(R Z5667 u106 106),Z1176,Z1176⟩,⟨(R u57 Z2102 57),Z6606,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2979 121),Z7412,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5228 u29 29) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1393,(R Z5796 u112 112),Z1393,Z1393⟩,⟨Z2334,(R Z6871 u47 47),Z2334,Z2334⟩,⟨Z3352,Z7619,Z3352,Z3352⟩⟩,⟨⟨Z595,(R (R Z5376 u26 26) u106 106),Z595,Z595⟩,⟨Z1802,Z6030,Z1802,Z1802⟩,⟨Z2663,Z7038,Z2663,Z2663⟩,⟨Z3710,(R Z7837 u47 47),Z3710,Z3710⟩⟩,⟨⟨Z942,Z5499,Z942,Z942⟩,⟨Z1965,Z6306,Z1965,Z1965⟩,⟨(R u53 Z2819 53),Z7227,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4237⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4616 u62 62),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5688 u112 112),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2198,(R Z6680 u47 47),Z2198,Z2198⟩,⟨(R u121 Z3040 121),Z7436,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5273 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1496 u94 94),(R Z5826 u62 62),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2394 78),Z6911,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3417,(R Z7664 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5401 u26 26) u62 62) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1834 4),Z6102,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2709 124),Z7074,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3758⟩,⟨⟨(R u4 Z982 4),(R Z5533 u29 29),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2001 u47 47),Z6358,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,(R Z7263 u31 31),Z2878,Z2878⟩,(R Z4296 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4308 u26 26) u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R (R Z5542 u29 29) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2011,Z6382,Z2011,Z2011⟩,⟨Z2891,(R Z7275 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z202 65),Z4634,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,Z5698,Z1235,Z1235⟩,⟨Z2219,Z6716,Z2219,Z2219⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7441 u47 47),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5285 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1592,(R Z5833 u62 62),Z1592,Z1592⟩,⟨Z2444,Z6921,Z2444,Z2444⟩,⟨Z3445,(R Z7675 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5410 u26 26) u62 62),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u68 Z1851 68),Z6118,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R Z7079 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4408 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z5561 u29 29),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,(R Z6458 u31 31),Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R Z7304 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4679,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1330,Z5743,Z1330,Z1330⟩,⟨Z2238,Z6781,Z2238,Z2238⟩,⟨(R u128 Z3198 128),(R Z7471 u47 47),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z535,(R (R Z5325 u26 26) u62 62),Z535,Z535⟩,⟨(R u65 Z1692 65),(R Z5862 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6944,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R Z7730 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5449,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u117 Z1907 117),Z6190,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z7176,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4500,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R (R Z5582 u29 29) u62 62),Z1160,Z1160⟩,⟨Z2072,(R Z6576 u31 31),Z2072,Z2072⟩,⟨(R u121 Z2941 121),(R Z7385 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4732 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1375,(R Z5778 u106 106),Z1375,Z1375⟩,⟨(R Z2318 u47 47),(R Z6830 u31 31),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u128 Z3292 128),(R Z7509 u47 47),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5357 u26 26),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1765,(R Z5994 u31 31),Z1765,Z1765⟩,⟨Z2610,Z7010,Z2610,Z2610⟩,⟨Z3675,(R Z7805 u47 47),Z3675,Z3675⟩⟩,⟨⟨(R Z913 u86 86),Z5484,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1949,Z6266,Z1949,Z1949⟩,⟨(R u117 Z2784 117),Z7197,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4572 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,(R Z5673 u112 112),Z1181,Z1181⟩,⟨(R u121 Z2128 121),Z6630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),Z7421,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5248 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1423,(R Z5805 u62 62),Z1423,Z1423⟩,⟨Z2345,Z6886,Z2345,Z2345⟩,⟨Z3372,Z7639,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z633 78),(R Z5385 u26 26),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1814,Z6050,Z1814,Z1814⟩,⟨Z2679,Z7048,Z2679,Z2679⟩,Z3722⟩,⟨⟨Z961,(R Z5508 u62 62),Z961,Z961⟩,⟨Z1970,Z6322,Z1970,Z1970⟩,⟨(R u117 Z2834 117),Z7234,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R Z5546 u29 29) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2016,Z6404,Z2016,Z2016⟩,⟨(R u128 Z2896 128),(R Z7284 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z212 65),Z4648,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R Z5707 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6734,Z2223,Z2223⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7455 u31 31),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5294 u112 112),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1601 u96 96),(R (R Z5841 u62 62) u112 112),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6928,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3488,(R Z7685 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5417 u26 26) u62 62),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u68 Z1859 68),Z6138,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z7114,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4416 u29 29) u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 (R u22 Z1087 22) 30),(R (R Z5566 u29 29) u112 112),(R u30 (R u22 Z1087 22) 30),(R u30 (R u22 Z1087 22) 30)⟩,⟨Z2045,Z6470,Z2045,Z2045⟩,⟨(R u57 Z2929 57),(R Z7334 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4701 u62 62),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1338,(R (R Z5754 u106 106) u112 112),Z1338,Z1338⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,⟨(R (R Z3233 u31 31) u64 64),Z7477,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z5331 u26 26) u29 29),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1703 65),(R Z5871 u62 62),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6968 u47 47),Z2560,Z2560⟩,⟨Z3616,(R (R Z7779 u31 31) u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),Z5460,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),Z6214,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7181,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4520,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,Z5654,Z1165,Z1165⟩,⟨(R Z2080 u112 112),(R Z6584 u31 31),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2945 121),Z7400,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5207 u26 26),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1384,(R (R Z5784 u62 62) u106 106),Z1384,Z1384⟩,⟨Z2322,(R Z6850 u31 31),Z2322,Z2322⟩,⟨Z3317,(R Z7569 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z581 68),(R Z5362 u26 26),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1787,Z6010,Z1787,Z1787⟩,⟨Z2634,(R Z7019 u47 47),Z2634,Z2634⟩,⟨Z3684,Z7819,Z3684,Z3684⟩⟩,⟨⟨Z917,(R Z5489 u112 112),Z917,Z917⟩,⟨Z1955,(R Z6284 u47 47),Z1955,Z1955⟩,⟨Z2806,(R Z7206 u31 31),Z2806,Z2806⟩,(R Z4198 u29 29)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4584 u62 62) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1191 32),(R Z5680 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2151,Z6654,Z2151,Z2151⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7427,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z384,Z5254,Z384,Z384⟩,⟨(R u124 Z1435 124),(R Z5816 u62 62),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2349,Z6901,Z2349,Z2349⟩,⟨Z3380,(R Z7654 u31 31),Z3380,Z3380⟩⟩,⟨⟨Z645,(R Z5392 u26 26),Z645,Z645⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u124 Z2694 124),Z7054,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3733⟩,⟨⟨Z968,(R Z5524 u29 29),Z968,Z968⟩,⟨Z1974,Z6334,Z1974,Z1974⟩,⟨(R u117 Z2844 117),(R Z7245 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4274 u26 26) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4374 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z5552 u29 29) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2023,(R Z6416 u31 31),Z2023,Z2023⟩,⟨(R u128 Z2900 128),Z7293,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4656 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R Z5723 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z6745 u47 47),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7459 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),Z5303,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5846 u112 112),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2469,Z6934,Z2469,Z2469⟩,⟨Z3500,Z7706,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z710 15),(R Z5425 u29 29),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1864 68),Z6154,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z7124,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4480,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1099 22),(R (R Z5571 u29 29) u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2053,Z6486,Z2053,Z2053⟩,⟨(R u121 Z2933 121),(R Z7350 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z317,Z4708,Z317,Z317⟩,⟨Z1344,(R (R Z5761 u106 106) u112 112),Z1344,Z1344⟩,⟨Z2264,(R Z6797 u31 31),Z2264,Z2264⟩,⟨(R u128 Z3243 128),Z7484,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5336 u26 26) u29 29),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1734,Z5962,Z1734,Z1734⟩,⟨Z2582,(R Z6983 u31 31),Z2582,Z2582⟩,⟨Z3620,(R Z7787 u31 31),Z3620,Z3620⟩⟩,⟨⟨Z859,(R Z5469 u106 106),Z859,Z859⟩,⟨Z1928,(R Z6224 u47 47),Z1928,Z1928⟩,⟨(R u53 Z2756 53),Z7188,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4536,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1172,(R Z5664 u106 106),Z1172,Z1172⟩,⟨(R u57 Z2086 57),(R Z6594 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7407,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5225 u29 29) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1390,Z5792,Z1390,Z1390⟩,⟨Z2328,Z6857,Z2328,Z2328⟩,⟨Z3339,Z7586,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z589 68),(R Z5369 u26 26),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1792,(R Z6018 u47 47),Z1792,Z1792⟩,⟨Z2658,(R Z7031 u47 47),Z2658,Z2658⟩,⟨Z3696,(R Z7830 u47 47),Z3696,Z3696⟩⟩,⟨⟨Z938,Z5495,Z938,Z938⟩,⟨Z1962,Z6300,Z1962,Z1962⟩,⟨(R u53 Z2810 53),Z7215,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4596 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1215,(R Z5685 u62 62),Z1215,Z1215⟩,⟨Z2161,Z6666,Z2161,Z2161⟩,⟨(R u121 Z3037 121),(R Z7431 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5266 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R (R Z5821 u62 62) u112 112),Z1485,Z1485⟩,⟨Z2382,(R Z6908 u31 31),Z2382,Z2382⟩,⟨Z3412,(R Z7658 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5397 u26 26) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u4 Z1828 4),Z6086,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2703 124),Z7070,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3739⟩,⟨⟨(R u4 Z976 4),(R Z5528 u29 29),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1981,Z6342,Z1981,Z1981⟩,⟨(R u117 Z2848 117),(R Z7260 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4290 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4390 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R (R Z5557 u29 29) u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2027,Z6430,Z2027,Z2027⟩,⟨Z2904,(R Z7298 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4668 u62 62) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1317,(R Z5733 u112 112),Z1317,Z1317⟩,⟨Z2234,Z6767,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7464,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z5312 u62 62),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5853,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6939,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3536,(R Z7720 u47 47),Z3536,Z3536⟩⟩,⟨⟨Z758,(R Z5444 u106 106),Z758,Z758⟩,⟨(R u53 Z1885 53),Z6174,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),(R (R Z7142 u31 31) u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4493,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1153 u31 31),(R Z5576 u29 29),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2060,Z6518,Z2060,Z2060⟩,⟨(R u121 Z2937 121),(R Z7366 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z330,Z4720,Z330,Z330⟩,⟨Z1370,(R (R Z5768 u106 106) u112 112),Z1370,Z1370⟩,⟨(R u124 Z2278 124),Z6821,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u128 Z3247 128),Z7499,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5353 u26 26) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨Z2602,(R Z7004 u31 31),Z2602,Z2602⟩,⟨Z3645,Z7799,Z3645,Z3645⟩⟩,⟨⟨Z892,Z5476,Z892,Z892⟩,⟨Z1941,Z6242,Z1941,Z1941⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z7193 u31 31),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4552,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,(R Z5668 u106 106),Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6610,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),(R Z7414 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5231 u29 29),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,(R Z5798 u112 112),Z1394,Z1394⟩,⟨Z2336,(R Z6875 u47 47),Z2336,Z2336⟩,⟨Z3353,(R Z7620 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R Z5378 u26 26) u106 106),Z599,Z599⟩,⟨Z1803,Z6034,Z1803,Z1803⟩,⟨Z2665,Z7039,Z2665,Z2665⟩,⟨Z3712,(R Z7840 u47 47),Z3712,Z3712⟩⟩,⟨⟨Z943,(R Z5501 u62 62),Z943,Z943⟩,⟨Z1966,Z6308,Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R Z7229 u31 31),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4238⟩⟩,⟨⟨⟨Z175,Z4620,Z175,Z175⟩,⟨(R Z1231 u86 86),(R Z5689 u112 112),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2210 u47 47),Z6682,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3041 121),Z7437,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5275 u62 62) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1497 u94 94),Z5827,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6912,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3420,Z7669,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5402 u26 26) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1836 4),Z6106,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2710 124),Z7075,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3759⟩,⟨⟨(R u4 Z984 4),(R (R Z5535 u29 29) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2005,(R Z6366 u31 31),Z2005,Z2005⟩,⟨(R Z2880 u64 64),Z7266,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4298 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4310 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z5543 u29 29) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2012,Z6386,Z2012,Z2012⟩,⟨(R u128 Z2893 128),Z7279,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z206 65),Z4636,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1265 121),(R Z5700 u62 62),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7442,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u65 Z431 65),Z5288,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1594,Z5834,Z1594,Z1594⟩,⟨(R Z2448 u112 112),(R Z6923 u31 31),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3462,Z7678,Z3462,Z3462⟩⟩,⟨⟨(R u78 Z700 78),(R Z5411 u26 26),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1853 68),Z6122,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7080,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4413 u29 29) u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z5562 u29 29),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2033,(R Z6460 u31 31),Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z7305,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R Z4688 u62 62),Z281,Z281⟩,⟨(R Z1335 u94 94),(R Z5745 u62 62),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2239,Z6782,Z2239,Z2239⟩,⟨(R Z3209 u94 94),Z7472,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5328 u26 26) u29 29),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1694 65),(R Z5864 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6950 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3581,(R Z7771 u31 31),Z3581,Z3581⟩⟩,⟨⟨(R u1 Z814 1),Z5450,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),Z6202,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z7177,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4508 u62 62),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R Z5583 u29 29),Z1161,Z1161⟩,⟨(R Z2077 u112 112),(R Z6578 u31 31),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2942 121),(R Z7392 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5194 u26 26) u29 29),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1377,(R Z5779 u106 106),Z1377,Z1377⟩,⟨(R Z2319 u47 47),Z6831,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7533 u31 31),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5358 u26 26),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1773,Z5998,Z1773,Z1773⟩,⟨Z2611,Z7012,Z2611,Z2611⟩,⟨Z3677,Z7806,Z3677,Z3677⟩⟩,⟨⟨Z914,(R Z5486 u62 62),Z914,Z914⟩,⟨Z1950,Z6270,Z1950,Z1950⟩,⟨(R u117 Z2785 117),Z7198,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4574 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,Z5676,Z1182,Z1182⟩,⟨(R Z2131 u106 106),Z6634,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3013 57),Z7423,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z377 68),Z5249,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u124 Z1424 124),(R Z5809 u62 62),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2346,(R Z6892 u31 31),Z2346,Z2346⟩,⟨Z3373,(R Z7640 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5388 u26 26) u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1815,Z6054,Z1815,Z1815⟩,⟨(R Z2691 u60 60),(R Z7050 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3726⟩,⟨⟨Z964,(R Z5521 u29 29),Z964,Z964⟩,⟨Z1971,Z6326,Z1971,Z1971⟩,⟨(R u117 Z2835 117),(R Z7235 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z4256 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4344 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R (R Z5547 u29 29) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2018,Z6406,Z2018,Z2018⟩,⟨Z2897,Z7285,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z213 65),(R Z4650 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1274 121),(R Z5713 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z6740,Z2224,Z2224⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7456 u31 31),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5296 u62 62) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5842 u112 112),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6929 u47 47),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3489,(R Z7699 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5419 u29 29),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u68 Z1860 68),Z6142,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z7115 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4418 u29 29),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1088 22),(R (R Z5567 u29 29) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2047,Z6474,Z2047,Z2047⟩,⟨(R u121 Z2930 121),Z7335,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4702 u62 62),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R Z1339 u94 94),(R Z5755 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2243,Z6788,Z2243,Z2243⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7479,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5332 u26 26) u29 29),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1706,Z5954,Z1706,Z1706⟩,⟨Z2575,(R Z6973 u31 31),Z2575,Z2575⟩,⟨Z3617,(R Z7782 u31 31),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z845 65),(R Z5462 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),Z6218,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z7184,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4524,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1166,(R Z5656 u112 112),Z1166,Z1166⟩,⟨(R Z2081 u112 112),(R Z6586 u31 31),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2946,(R Z7402 u31 31),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z346 4),Z5218,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1386,(R Z5785 u106 106),Z1386,Z1386⟩,⟨Z2323,(R Z6851 u31 31),Z2323,Z2323⟩,⟨Z3331,(R Z7575 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),(R Z5365 u26 26),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1788,Z6012,Z1788,Z1788⟩,⟨Z2645,Z7023,Z2645,Z2645⟩,⟨Z3686,(R Z7820 u47 47),Z3686,Z3686⟩⟩,⟨⟨Z924,(R Z5490 u112 112),Z924,Z924⟩,⟨Z1957,Z6286,Z1957,Z1957⟩,⟨(R u53 Z2807 53),Z7209,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4200 u29 29)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4586 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z5681,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨Z2154,Z6658,Z2154,Z2154⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7428,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z387,(R Z5256 u62 62),Z387,Z387⟩,⟨(R u124 Z1436 124),(R Z5817 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2350,Z6902,Z2350,Z2350⟩,⟨Z3382,(R Z7655 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u79 79),(R Z5393 u26 26),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1822 4),Z6077,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2697 124),(R Z7059 u31 31),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3735⟩,⟨⟨Z969,(R (R Z5525 u29 29) u112 112),Z969,Z969⟩,⟨Z1975,Z6336,Z1975,Z1975⟩,⟨(R u117 Z2845 117),Z7246,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4276 u26 26) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4376 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z5553 u29 29),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2024,Z6418,Z2024,Z2024⟩,⟨Z2901,Z7294,Z2901,Z2901⟩⟩,⟨⟨Z225,(R Z4658 u112 112),Z225,Z225⟩,⟨(R u121 Z1280 121),(R Z5725 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z6755 u31 31),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7461,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z493,(R Z5305 u62 62),Z493,Z493⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R Z5848 u62 62) u112 112),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2472,Z6935,Z2472,Z2472⟩,⟨Z3505,Z7707,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z716 15),(R Z5427 u29 29),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1871,(R Z6160 u47 47),Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R Z7137 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4484,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,(R Z5572 u29 29),Z1129,Z1129⟩,⟨Z2055,(R Z6498 u31 31),Z2055,Z2055⟩,⟨(R u121 Z2934 121),(R Z7362 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z323,(R Z4714 u62 62),Z323,Z323⟩,⟨Z1349,(R Z5764 u106 106),Z1349,Z1349⟩,⟨(R Z2266 u60 60),Z6800,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 Z3244 128),(R Z7486 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5338 u26 26) u29 29) u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1744,Z5966,Z1744,Z1744⟩,⟨Z2585,(R Z6989 u47 47),Z2585,Z2585⟩,⟨Z3641,(R (R Z7788 u31 31) u47 47),Z3641,Z3641⟩⟩,⟨⟨Z864,(R (R Z5471 u62 62) u106 106),Z864,Z864⟩,⟨Z1935,Z6226,Z1935,Z1935⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7189,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4540,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1174,(R (R Z5665 u106 106) u112 112),Z1174,Z1174⟩,⟨(R u57 Z2089 57),(R Z6596 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7408 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z5226 u29 29),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1391,(R Z5794 u62 62),Z1391,Z1391⟩,⟨Z2330,(R Z6860 u47 47),Z2330,Z2330⟩,⟨Z3341,(R Z7601 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5371 u26 26) u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1796,(R Z6020 u47 47),Z1796,Z1796⟩,⟨Z2660,(R Z7034 u47 47),Z2660,Z2660⟩,⟨Z3707,(R Z7834 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z940,(R Z5497 u62 62),Z940,Z940⟩,⟨Z1963,Z6302,Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z7220,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4604,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1218,Z5686,Z1218,Z1218⟩,⟨Z2162,Z6674,Z2162,Z2162⟩,⟨(R u121 Z3038 121),Z7432,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5269 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z5822 u112 112),Z1487,Z1487⟩,⟨(R u78 Z2383 78),Z6909,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3413,Z7661,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5398 u26 26) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1831 4),(R Z6090 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2706 124),Z7071,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3741⟩,⟨⟨(R u4 Z978 4),(R (R Z5530 u29 29) u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,Z6350,Z1984,Z1984⟩,⟨Z2859,(R Z7261 u31 31),Z2859,Z2859⟩,(R Z4292 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4396 u29 29) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R Z5558 u29 29),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2028,Z6442,Z2028,Z2028⟩,⟨(R u128 Z2905 128),Z7299,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4669 u112 112),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1322,(R (R Z5736 u62 62) u112 112),Z1322,Z1322⟩,⟨Z2235,(R Z6770 u31 31),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7465 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z5315 u26 26),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1659,(R Z5855 u62 62),Z1659,Z1659⟩,⟨(R (R Z2479 u47 47) u64 64),Z6940,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3538,Z7723,Z3538,Z3538⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5446,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u117 Z1900 117),Z6178,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),(R Z7155 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩,⟨⟨⟨Z88,Z4496,Z88,Z88⟩,⟨(R Z1154 u31 31),(R Z5577 u29 29),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2062,(R Z6524 u47 47),Z2062,Z2062⟩,⟨(R u121 Z2938 121),(R (R Z7367 u31 31) u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4729 u62 62),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1372,(R (R Z5770 u106 106) u112 112),Z1372,Z1372⟩,⟨(R (R Z2290 u106 106) u112 112),Z6823,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3256,Z7501,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z561 4),(R Z5354 u26 26),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1762 u106 106),Z5978,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2606,(R Z7005 u31 31),Z2606,Z2606⟩,⟨Z3649,(R Z7800 u47 47),Z3649,Z3649⟩⟩,⟨⟨Z899,Z5477,Z899,Z899⟩,⟨Z1942,Z6246,Z1942,Z1942⟩,⟨(R u117 Z2780 117),Z7194,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4564 u106 106) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R (R Z5670 u62 62) u106 106),Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z6614,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z7417,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5233 u29 29) u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1399 32),(R (R Z5800 u62 62) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2339,(R Z6878 u47 47),Z2339,Z2339⟩,⟨Z3355,(R Z7627 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R (R Z5380 u26 26) u62 62) u106 106),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1805,Z6038,Z1805,Z1805⟩,⟨Z2666,Z7042,Z2666,Z2666⟩,⟨Z3713,(R Z7843 u47 47),Z3713,Z3713⟩⟩,⟨⟨Z954,Z5502,Z954,Z954⟩,⟨Z1967,(R Z6314 u31 31),Z1967,Z1967⟩,⟨(R u53 Z2821 53),Z7230,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4624 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5691 u62 62) u112 112),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2212 u47 47),(R Z6690 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7438,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5276 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),Z5828,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2438,Z6913,Z2438,Z2438⟩,⟨Z3422,(R Z7670 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5406 u26 26) u62 62),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1837 4),Z6110,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,Z7076,Z2715,Z2715⟩,Z3760⟩,⟨⟨(R u4 Z986 4),(R Z5537 u29 29),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2007,Z6370,Z2007,Z2007⟩,⟨(R Z2881 u64 64),Z7268,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4305 u26 26) u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29559 ok29559)
