import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s23663 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080981567239487574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094042125) (lf 9932922900) (lf 4094042125) (lf 4094042125)) (node (lf 5839151171) (lf 104463671738390) (lf 5839151171) (lf 5839151171)) (lf 8389599349)) (node (node (lf 3154255887) (lf 9298194936729743179822) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 15235416144) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832787611) (lf 7674737335355692335136) (lf 14832787611) (lf 14832787611)) (lf 210014640652382)) (node (node (lf 3825410071) (lf 1080990361923141686) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 107761535320076) (lf 16980091061) (lf 16980091061)) (node (lf 9003074083391570215076) (lf 12348801080) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375457)) (node (node (lf 6509830161) (lf 8855446079352376918102) (lf 6509830161) (lf 6509830161)) (node (lf 14027399367) (lf 6936669407425293664276) (lf 14027399367) (lf 14027399367)) (lf 8389533805) (lf 837768495663366196))) (node (node (node (lf 1089541) (lf 1135030260460388448) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 1022425977399590938) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632852) (lf 87971265249306) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135043461982748852)) (node (node (lf 3288473613) (lf 963869282075836468) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136309) (lf 5903624713299868942348) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338135) (lf 96768029491236) (lf 6510338135) (lf 6510338135)) (lf 3490077)) (node (node (lf 7969822190145161576596) (lf 8855401027962940342330) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104466222612640) (lf 855766402102116366) (lf 104466222612640) (lf 104466222612640)) (node (lf 62129454243941) (lf 127555966140476) (lf 62129454243941) (lf 62129454243941)) (lf 3375473)) (node (node (lf 1026913085091496068) (lf 9150666047623862812768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611341) (lf 96766955749396) (lf 15906611341) (lf 15906611341)) (lf 7449927727) (lf 8926167094))) (node (node (node (lf 1630343) (lf 810743596075876398) (lf 1630343) (lf 1630343)) (node (lf 62125695688721) (lf 124805307940896) (lf 62125695688721) (lf 62125695688721)) (node (lf 972895731106496662) (lf 891817190159335450) (lf 972895731106496662) (lf 972895731106496662)) (lf 2039929)) (node (node (lf 1543675923) (lf 8855464075059188760628) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 5903651734897633214476) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 101166210285606) (lf 53332287299617) (lf 53332287299617)) (lf 3408183)) (node (node (lf 6241345549) (lf 963883575726997582) (lf 6241345549) (lf 6241345549)) (node (lf 15369576645) (lf 87970459942926) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404873) (lf 127556637229126) (lf 132506789404873) (lf 132506789404873)) (lf 3375485)) (node (node (lf 3288670247) (lf 1022418279878557708) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 118757188632596) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510795824) (lf 138547525812278))) (node (node (node (lf 1646737) (lf 1008901980485746734) (lf 1646737) (lf 1646737)) (node (lf 12550824099) (lf 124807321944120) (lf 12550824099) (lf 12550824099)) (node (lf 103972048106303450790821912) (lf 91270202834976) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1121530463204868280)) (node (node (lf 83572884127876) (lf 131948912214070) (lf 83572884127876) (lf 83572884127876)) (node (lf 846779546229620890) (lf 90169349013516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843875) (lf 990896383438061616) (lf 843875) (lf 843875)) (lf 3211591)) (node (node (lf 6375612443) (lf 1008923970718318676) (lf 6375612443) (lf 6375612443)) (node (lf 8486430125394151096454) (lf 104463134867470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909421) (lf 95666437537838)) (node (node (lf 15637815465) (lf 124804099981326) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461298454544) (lf 6493992586751244533782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974899) (lf 1026933973664432206)))) (node (node (node (node (lf 1597573) (lf 1026943869269082208) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1022407285433204758) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 936831192174034966) (lf 1728707) (lf 1728707)) (lf 8389566565)) (node (node (lf 113811198697611) (lf 837768490630168628) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759956) (lf 1859678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14765670554) (lf 936836689732173856) (lf 14765670554) (lf 14765670554)) (lf 3482023)) (node (node (lf 5972959257) (lf 1135039055815114806) (lf 5972959257) (lf 5972959257)) (node (lf 12819341497) (lf 127552744914956) (lf 12819341497) (lf 12819341497)) (node (lf 108203214782563847118798886) (lf 104466221875260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461)) (node (node (lf 11208532131) (lf 8855473100950141190230) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 6936696429023057936404) (lf 14564270277) (lf 14564270277)) (lf 1024109) (lf 963869285229969460))) (node (node (node (lf 565253) (lf 1135032459349426276) (lf 565253) (lf 565253)) (node (lf 131404458745999) (lf 124804905287706) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775721031) (lf 91269800181786) (lf 52232775721031) (lf 52232775721031)) (lf 8121147479)) (node (node (lf 5436219409) (lf 1080962874132299828) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 7231790286609372577804) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376054863) (lf 103365099356196) (lf 6376054863) (lf 6376054863)) (lf 3375405)) (node (node (lf 483355) (lf 8855446063959214129210) (lf 483355) (lf 483355)) (node (lf 4765294659) (lf 5903651735997144842254) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 13960200272) (lf 62129454243913) (lf 62129454243913)) (lf 3359091)) (node (node (lf 1368103) (lf 9298194966416557129828) (lf 1368103) (lf 1368103)) (node (lf 129757137731724) (lf 855787293226008596) (lf 129757137731724) (lf 129757137731724)) (lf 16175194343) (lf 123154362794038))) (node (node (node (lf 79791760605869320014184452) (lf 9297969756748374245422) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702673) (lf 1022418281489170468) (lf 11879702673) (lf 11879702673)) (node (lf 1108003719927611542) (lf 104463940173850) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 13872496543863466033208)) (node (node (lf 14161191059) (lf 9298276004821570879540) (lf 14161191059) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 84671790792716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12986944727638820388896) (lf 882809991709884454) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309881)) (node (node (lf 6241394709) (lf 8412679181188222074958) (lf 6241394709) (lf 6241394709)) (node (lf 56630687948871) (lf 7231862345302922264590) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 13959413840) (lf 132506789388489) (lf 132506789388489)) (lf 3473789)) (node (node (lf 7046766629) (lf 1022435872064864268) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416623758) (lf 127553281785876) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507057660081) (lf 1008908580038639674))) (node (node (node (lf 7379454317793767374980) (lf 8855401021365870575662) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339638579237) (lf 15235252284) (lf 31339638579237) (lf 31339638579237)) (node (lf 136904298930391) (lf 828750298675085344) (lf 136904298930391) (lf 136904298930391)) (lf 1711436585662906428)) (node (node (lf 1237015) (lf 1035945568885194806) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 855780695619272716) (lf 4094124085) (lf 4094124085)) (node (lf 1859747) (lf 936845485825196080) (lf 1859747) (lf 1859747)) (lf 3457359)) (node (node (lf 1812127759) (lf 1035951066443415636) (lf 1812127759) (lf 1812127759)) (node (lf 1646665) (lf 114358739402766) (lf 1646665) (lf 1646665)) (lf 811051) (lf 963865986695086126)) (node (node (lf 385067) (lf 1022407285298987028) (lf 385067) (lf 385067)) (node (lf 123709085573321) (lf 8560036930209727168534) (lf 123709085573321) (lf 123709085573321)) (lf 2023669) (lf 123154228576340)))) (node (node (node (node (lf 1597575) (lf 1080987064931844192) (lf 1597575) (lf 1597575)) (node (lf 11142328842871013425166) (lf 1022435872735952918) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 48933972369429) (lf 120956346138646) (lf 48933972369429) (lf 48933972369429)) (lf 7852564533)) (node (node (lf 927837190414786694) (lf 1135006070465806388) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772796967) (lf 5682236762817187397644) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 990879885260718112) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 12416393367) (lf 9298086856935755857978) (lf 12416393367) (lf 12416393367)) (node (lf 12819308705) (lf 6051198666989325418510) (lf 12819308705) (lf 12819308705)) (node (lf 135805324288167) (lf 8117459208518689669180) (lf 135805324288167) (lf 135805324288167)) (lf 3359079)) (node (node (lf 12013854883) (lf 9298276023513268551766) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 720657310548230164) (lf 15638143177) (lf 15638143177)) (lf 16980484325) (lf 1116991671687872517))) (node (node (node (lf 1613957) (lf 1135033558995271782) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651726) (lf 1022418281220735008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 6936804518712649908250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974903)) (node (node (lf 14026940559) (lf 9150548929844295155764) (lf 14026940559) (lf 14026940559)) (node (lf 12416622761) (lf 81373255860236) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051161) (lf 12752027684) (lf 53332690051161) (lf 53332690051161)) (lf 3408175)) (node (node (lf 2214813717) (lf 9150611983537613340730) (lf 2214813717) (lf 2214813717)) (node (lf 14161584323) (lf 84671925010446) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 1556574) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 56628540203047) (lf 9298240003512342544486) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232238784583) (lf 990896381559013396) (lf 52232238784583) (lf 52232238784583)) (lf 16040911023) (lf 131950321729590))) (node (node (node (lf 1384583) (lf 1035923578652377134) (lf 1384583) (lf 1384583)) (node (lf 1080961229026295952) (lf 15235055652) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769431) (lf 120956614574106) (lf 66526963769431) (lf 66526963769431)) (lf 136905641238713)) (node (node (lf 12013756563) (lf 1035930175722176566) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 6936696424625011425292) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622460577) (lf 118758396592166) (lf 123709622460577) (lf 123709622460577)) (lf 3473723)) (node (node (lf 4093812749) (lf 8855446074954330406990) (lf 4093812749) (lf 4093812749)) (node (lf 118211393167559) (lf 8560081961807954444302) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 127557845188696) (lf 136905372803273) (lf 136905372803273)) (lf 3408255)) (node (node (lf 11342766245) (lf 15234859020) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 6051252714582900473878) (lf 1712209) (lf 1712209)) (lf 8892402629997261095088) (lf 1116994971095728186))) (node (node (node (lf 10403045515) (lf 8855446057362144362542) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 15235317828) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 846764697184600096) (lf 136904298930377) (lf 136904298930377)) (lf 139104597410012)) (node (node (lf 84023517546404981246148614) (lf 1026943867054456886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107771) (lf 855787292689137676) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076773038304280612) (lf 11811930160) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597)) (node (node (lf 1288081172622163990) (lf 1117018059967332436) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 7047028807) (lf 127552879132686) (lf 7047028807) (lf 7047028807)) (lf 1941731) (lf 1035923580733145134)) (node (node (lf 12550791339) (lf 1022420479438716948) (lf 12550791339) (lf 12550791339)) (node (lf 16175079633) (lf 96767089967126) (lf 16175079633) (lf 16175079633)) (lf 2023651) (lf 131950321729620)))) (node (node (node (node (lf 1335443) (lf 1117015861950873696) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 1022405086678351898) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 6789122479731647971354) (lf 48933972254741) (lf 48933972254741)) (lf 16712114357)) (node (node (lf 2214731791) (lf 8855274923874838855732) (lf 2214731791) (lf 2214731791)) (node (lf 11437512780695877238806) (lf 6493893502061884063756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980386013) (lf 6936723459416915230756) (lf 16980386013) (lf 16980386013)) (lf 3326217)) (node (node (lf 14563877013) (lf 1080966172667183162) (lf 14563877013) (lf 14563877013)) (node (lf 12685025441) (lf 6051207674188580175886) (lf 12685025441) (lf 12685025441)) (node (lf 8781695141208057757862) (lf 118759872987196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309929)) (node (node (lf 6778429477) (lf 9298185957018279116896) (lf 6778429477) (lf 6778429477)) (node (lf 14027366541) (lf 90169885884436) (lf 14027366541) (lf 14027366541)) (lf 7584211047) (lf 1135006071204577332))) (node (node (node (lf 581639) (lf 1135043453861691397) (lf 581639) (lf 581639)) (node (lf 3288719401) (lf 1022425977802244128) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 8117414153830718210074) (lf 135804250415303) (lf 135804250415303)) (lf 16712130791)) (node (node (lf 11879587985) (lf 8855446060660679245876) (lf 11879587985) (lf 11879587985)) (node (lf 136901614280857) (lf 6124994649384040972300) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332689952801) (lf 792724800190939174) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 1812111373) (lf 9298194943326812946490) (lf 1812111373) (lf 1812111373)) (node (lf 55531042054213) (lf 6936696425724523053070) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751488355205487591464) (lf 13154107460) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3449251)) (node (node (lf 1035923583082487942) (lf 1022398488668962828) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232104501263) (lf 107762072190996) (lf 52232104501263) (lf 52232104501263)) (lf 62129856716849) (lf 136348368306230))) (node (node (node (lf 1384581) (lf 8486340039101441851438) (lf 1384581) (lf 1384581)) (node (lf 3959873587) (lf 124807321878576) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 7305649331493499338784) (lf 66526426865689) (lf 66526426865689)) (lf 1121531563521933496)) (node (node (lf 5704458261) (lf 1008919572671742006) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 720652912501719052) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709823778976) (lf 101166881374256) (lf 123709823778976) (lf 123709823778976)) (lf 3547567)) (node (node (lf 10478164998020239933460) (lf 9150621001731984375886) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 127007486173379) (lf 101164599672846) (lf 127007486173379) (lf 127007486173379)) (lf 8855486620552901755048) (lf 3539327)) (node (node (lf 11879653541) (lf 1022405085873045518) (lf 11879653541) (lf 11879653541)) (node (lf 12396716473473078771784) (lf 7969714098252183502870) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 974965) (lf 113258623828046))) (node (node (node (lf 1155085) (lf 9150611976940543574062) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 15235334214) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454570648) (lf 12751994912) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 210014640652382)) (node (node (lf 117657878806662) (lf 1135030259721961526) (lf 117657878806662) (lf 117657878806662)) (node (lf 1024061) (lf 972881982512627724) (lf 1024061) (lf 1024061)) (node (lf 9003074085041039229124) (lf 104465953439800) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211609)) (node (node (lf 270361) (lf 1117024657037197396) (lf 270361) (lf 270361)) (node (lf 7047094345) (lf 675621314274443284) (lf 7047094345) (lf 7047094345)) (lf 1859755) (lf 1135002772535476270)) (node (node (lf 837765199679471754) (lf 1022435872601735188) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132506252353681) (lf 101165136543766) (lf 132506252353681) (lf 132506252353681)) (lf 1859763) (lf 138546787287047))))) (node (node (node (node (node (lf 1138821) (lf 1080981567373705302) (lf 1138821) (lf 1138821)) (node (lf 4093943821) (lf 15234924564) (lf 4093943821) (lf 4093943821)) (node (lf 1761491) (lf 12751912982) (lf 1761491) (lf 1761491)) (lf 8121131109)) (node (node (lf 3154239499) (lf 9150666020136072118318) (lf 3154239499) (lf 3154239499)) (node (lf 103915996881045) (lf 124809066037336) (lf 103915996881045) (lf 103915996881045)) (node (lf 1802450) (lf 891800693458386976) (lf 1802450) (lf 1802450)) (lf 3162371)) (node (node (lf 5972893719) (lf 1117019159478976566) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198964) (lf 114358605185036) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 127555697705016) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 15100813465) (lf 9150593984532266614870) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 855768601528057876) (lf 14564270279) (lf 14564270279)) (lf 925805) (lf 837768495797583924))) (node (node (node (lf 106501) (lf 1035953267547095140) (lf 106501) (lf 106501)) (node (lf 105015105904807) (lf 1022431474957811738) (lf 105015105904807) (lf 105015105904807)) (node (lf 102762974726248130400518164) (lf 6936714446720102334490) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2023543)) (node (node (lf 5435957261) (lf 1008905279020630068) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136281) (lf 6789068428839538032652) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510338127) (lf 855785095276462116) (lf 6510338127) (lf 6510338127)) (lf 3408159)) (node (node (lf 1269787) (lf 9298122885732774887482) (lf 1269787) (lf 1269787)) (node (lf 104466222547104) (lf 7969669057857863204878) (lf 104466222547104) (lf 104466222547104)) (node (lf 66527500755045) (lf 108864402604102) (lf 66527500755045) (lf 66527500755045)) (lf 3408241)) (node (node (lf 8412526037914533249156) (lf 9298240000213807661152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129757137731780) (lf 6936804515414115024916) (lf 129757137731780) (lf 129757137731780)) (lf 909391) (lf 9060384822))) (node (node (node (lf 598033) (lf 8264952088618760306734) (lf 598033) (lf 598033)) (node (lf 7583703057) (lf 1044959918857977888) (lf 7583703057) (lf 7583703057)) (node (lf 1108004270019068054) (lf 936853186433122330) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 66527500640313)) (node (node (lf 10134659219) (lf 9150611980239078457396) (lf 10134659219) (lf 10134659219)) (node (lf 1414163272303001642) (lf 6789095450437302304780) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12986944728738600517712) (lf 855787294433968166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424567)) (node (node (lf 6241624091) (lf 1008919572671791182) (lf 6241624091) (lf 6241624091)) (node (lf 1026930679425286276) (lf 6125057700878335901710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 972891875030270032) (lf 132506789404841) (lf 132506789404841)) (lf 3391869)) (node (node (lf 3825541159) (lf 1022420478901846028) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967695) (lf 990873288190951444) (lf 131405666967695) (lf 131405666967695)) (lf 132507192074417) (lf 927843786745823290))) (node (node (node (lf 1384601) (lf 1026916379263664174) (lf 1384601) (lf 1384601)) (node (lf 12550824083) (lf 882806688678707256) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 8560081971703559094304) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072701)) (node (node (lf 810731505810817156) (lf 136347495596086) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855786745484361882) (lf 6936723446222775697420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876195) (lf 104465416568880) (lf 1876195) (lf 1876195)) (lf 3227975)) (node (node (lf 2214780943) (lf 1080981565829988436) (lf 2214780943) (lf 2214780943)) (node (lf 8486466154191170060422) (lf 12751847438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 892971) (lf 95666571755566)) (node (node (lf 15637881001) (lf 15234875406) (lf 15637881001) (lf 15637881001)) (node (lf 12396716473473078722576) (lf 6936714444521079078934) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 811059) (lf 1135020364721520718)))) (node (node (node (node (lf 1138823) (lf 1035951068523839584) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 1022420479572934678) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 114359276273686) (lf 1728659) (lf 1728659)) (lf 8389566549)) (node (node (lf 783705509597364358) (lf 1008905279020384308) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 15570108515) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1720474) (lf 114359947362336) (lf 1720474) (lf 1720474)) (lf 3514795)) (node (node (lf 5973155865) (lf 1135043453861691446) (lf 5973155865) (lf 5973155865)) (node (lf 12819341489) (lf 5534689832924518449166) (lf 12819341489) (lf 12819341489)) (node (lf 108203214782563297027211302) (lf 1044939579771912252) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391845)) (node (node (lf 11476967587) (lf 9298194958719975735382) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 855771900062990356) (lf 15638012101) (lf 15638012101)) (lf 16175177957) (lf 1026919680013271092))) (node (node (node (lf 1155205) (lf 1135032459483644004) (lf 1155205) (lf 1155205)) (node (lf 7010555477762724118670) (lf 1044959918455324698) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 855780696558796826) (lf 52232775720983) (lf 52232775720983)) (lf 8121147447)) (node (node (lf 9731956877) (lf 1116991671688134708) (lf 9731956877) (lf 9731956877)) (node (lf 94300641405253634983526424) (lf 7674512144379207122956) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778327) (lf 972881984123240484) (lf 778327) (lf 778327)) (lf 3440941)) (node (node (lf 12550627475) (lf 9150593969139103825978) (lf 12550627475) (lf 12550627475)) (node (lf 5033730115) (lf 6051225688587089690638) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243881) (lf 118760007254104) (lf 62129454243881) (lf 62129454243881)) (lf 3391859)) (node (node (lf 30239724216359) (lf 9298240002412830916708) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137633420) (lf 8117414150532183326740) (lf 129757137633420) (lf 129757137633420)) (lf 16175194319) (lf 125353251864630))) (node (node (node (lf 1106053) (lf 95663149203502) (lf 1106053) (lf 1106053)) (node (lf 16174686383) (lf 1022420480512458788) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 12751945754) (lf 1777753) (lf 1777753)) (lf 136905775456473)) (node (node (lf 10403111059) (lf 102260219002934) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 6051252709085342334988) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709890961617) (lf 104464745480230) (lf 123709890961617) (lf 123709890961617)) (lf 3359035)) (node (node (lf 4093911053) (lf 8486466157483194499150) (lf 4093911053) (lf 4093911053)) (node (lf 98530627489893313900199942) (lf 7305649321597894688782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388457) (lf 127557308317776) (lf 132506789388457) (lf 132506789388457)) (lf 3539325)) (node (node (lf 3825606697) (lf 1022438071088152588) (lf 3825606697) (lf 3825606697)) (node (lf 130855844044942) (lf 5903651740395191353366) (lf 130855844044942) (lf 130855844044942)) (lf 132506789224625) (lf 1026922978548154426))) (node (node (node (lf 9597722763) (lf 9298122879135705120814) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 118760007295064) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509721) (lf 101165807632416) (lf 123709622509721) (lf 123709622509721)) (lf 1711436585126035516)) (node (node (lf 3691192343) (lf 1080981565829988406) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 96766418878476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 114361021104176) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 6375563287) (lf 1080987063388209236) (lf 6375563287) (lf 6375563287)) (node (lf 4899528773) (lf 972855591146553358) (lf 4899528773) (lf 4899528773)) (lf 614443) (lf 1008901982968873006)) (node (node (lf 483371) (lf 792714904921833492) (lf 483371) (lf 483371)) (node (lf 132506252353743) (lf 91269531746326) (lf 132506252353743) (lf 132506252353743)) (lf 2007267) (lf 123154362794068)))) (node (node (node (node (lf 1204363) (lf 1117015860944044037) (lf 1204363) (lf 1204363)) (node (lf 11142328842320922066958) (lf 82470016630806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51132995625029) (lf 1044917583902130198) (lf 51132995625029) (lf 51132995625029)) (lf 7852433461)) (node (node (lf 927837190347636870) (lf 8264979113515059462196) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772698647) (lf 5903597691702104670220) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 120957017227296) (lf 8389402717) (lf 8389402717)) (lf 3227913)) (node (node (lf 14563877015) (lf 1008908577555513402) (lf 14563877015) (lf 14563877015)) (node (lf 12819243169) (lf 855765302590472206) (lf 12819243169) (lf 12819243169)) (node (lf 128108608413863) (lf 108864268189756) (lf 128108608413863) (lf 128108608413863)) (lf 3408231)) (node (node (lf 8338730055520019054755) (lf 8486529217773582450784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214723) (lf 87970862596116) (lf 5302214723) (lf 5302214723)) (lf 1941733) (lf 1116991672560844852))) (node (node (node (lf 122887) (lf 1117024657909678192) (lf 122887) (lf 122887)) (node (lf 8781505959783715618958) (lf 1022420480244023328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 855785094605373466) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798679)) (node (node (lf 10805715085) (lf 9298122882434240004148) (lf 10805715085) (lf 10805715085)) (node (lf 12416622745) (lf 5682272791614206427148) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 118758262374436) (lf 53332690051105) (lf 53332690051105)) (lf 3440943)) (node (node (lf 2214813709) (lf 9298185936127558189114) (lf 2214813709) (lf 2214813709)) (node (lf 14161600707) (lf 6051252710184853962766) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 15570813032) (lf 66527500738601) (lf 66527500738601)) (lf 3375481)) (node (node (lf 783718705347707014) (lf 9298276032309361573990) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 104463537520660) (lf 44535523106831) (lf 44535523106831)) (lf 16040714415) (lf 131948911968263))) (node (node (node (lf 1646727) (lf 1080959575597170734) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 1022413883576811558) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 10335535130) (lf 66526426882073) (lf 66526426882073)) (lf 136905641107641)) (node (node (lf 14161240211) (lf 1080966172666970166) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 855771899526119436) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823844560) (lf 11140841510) (lf 123709823844560) (lf 123709823844560)) (lf 3506491)) (node (node (lf 6241296397) (lf 9150593980134220103758) (lf 6241296397) (lf 6241296397)) (node (lf 127007486189767) (lf 96766553096206) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803241) (lf 14764720220) (lf 136905372803241) (lf 136905372803241)) (lf 3441023)) (node (node (lf 11879653543) (lf 1022398488803180558) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412361) (lf 6789122477532624715798) (lf 53331750412361) (lf 53331750412361)) (lf 1085498367919390896) (lf 1116994971229945914))) (node (node (node (lf 11476787339) (lf 9150593962542034059310) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 1022431477910601798) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930329) (lf 103364830920736) (lf 136904298930329) (lf 136904298930329)) (lf 139104597409980)) (node (node (lf 83573018345606) (lf 1035951066443415606) (lf 83573018345606) (lf 83573018345606)) (node (lf 499765) (lf 8117414146134136815628) (lf 499765) (lf 499765)) (node (lf 107598678076771388835266596) (lf 127555160834096) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408215)) (node (node (lf 1288081172622163982) (lf 1135032458745249876) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 5973286981) (lf 5903633724897170210836) (lf 5973286981) (lf 5973286981)) (lf 1941675) (lf 1080959577006932014)) (node (node (lf 11745452171) (lf 124807321649172) (lf 11745452171) (lf 11745452171)) (node (lf 15101206673) (lf 855785094336938006) (lf 15101206673) (lf 15101206673)) (lf 2023635) (lf 136348368306260)))) (node (node (node (node (lf 1597587) (lf 1135030259721961477) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 1022418280818081818) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 6936696432321592819738) (lf 51132995510293) (lf 51132995510293)) (lf 16980549861)) (node (node (lf 3288473615) (lf 9297996781644673400884) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 855762003921321996) (lf 1515577) (lf 1515577)) (node (lf 2072797) (lf 855775199671664676) (lf 2072797) (lf 2072797)) (lf 3195157)) (node (node (lf 12416458905) (lf 1135009369000935482) (lf 12416458905) (lf 12416458905)) (node (lf 12416589985) (lf 6124994650483552600078) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 990895278423507004) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391851)) (node (node (lf 125906229436579) (lf 8855473106447699329120) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906611409) (lf 855775198597922836) (lf 15906611409) (lf 15906611409)) (lf 925807) (lf 102263507337270))) (node (node (node (lf 1171591) (lf 1135043454465704056) (lf 1171591) (lf 1171591)) (node (lf 3288719377) (lf 1022431475360464928) (lf 3288719377) (lf 3288719377)) (node (lf 119311441649815) (lf 846761398649716762) (lf 119311441649815) (lf 119311441649815)) (lf 16712130775)) (node (node (lf 14027071633) (lf 9150593965840568942644) (lf 14027071633) (lf 14027071633)) (node (lf 16711622825) (lf 6936651388628737638412) (lf 16711622825) (lf 16711622825)) (node (lf 53332555800657) (lf 8560081975002093977638) (lf 53332555800657) (lf 53332555800657)) (lf 3424565)) (node (node (lf 4093861909) (lf 9150666026733141884986) (lf 4093861909) (lf 4093861909)) (node (lf 11953868501719538221060) (lf 855771899660337166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404901) (lf 114362497499206) (lf 132506789404901) (lf 132506789404901)) (lf 3473785)) (node (node (lf 1035923583015338118) (lf 1022401787203895308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929432590) (lf 891794096388620308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129454063665) (lf 136347495350279))) (node (node (node (lf 1646725) (lf 9297996778346138517550) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 1044959919931719728) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 7969732118148251156512) (lf 66526963769417) (lf 66526963769417)) (lf 1121531563521802424)) (node (node (lf 5704687637) (lf 1080977167783411766) (lf 5704687637) (lf 5704687637)) (node (lf 855787295844221098) (lf 87970325725196) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709555343520) (lf 855787295105056816) (lf 123709555343520) (lf 123709555343520)) (lf 3195205)) (node (node (lf 10478164998020239933452) (lf 9150666037728258162766) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 127008023044291) (lf 855787292823355406) (lf 127008023044291) (lf 127008023044291)) (lf 9150634525732254580904) (lf 8925921287)) (node (node (lf 12416524453) (lf 1022407284896333838) (lf 12416524453) (lf 12416524453)) (node (lf 12396644407632502259728) (lf 720658410059857942) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 958547) (lf 113258758045774))) (node (node (node (lf 139277) (lf 9298185929530488422446) (lf 139277) (lf 139277)) (node (lf 103916265447603) (lf 1022435876628267088) (lf 103916265447603) (lf 103916265447603)) (node (lf 1117012018962432152) (lf 7305793446681575456800) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 25636552814)) (node (node (lf 1253401) (lf 1080989262411497526) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 990896381022142476) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229092) (lf 12752191544) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277145)) (node (node (lf 270353) (lf 1135039055815114836) (lf 270353) (lf 270353)) (node (lf 7047159881) (lf 82473304375316) (lf 7047159881) (lf 7047159881)) (lf 130857723248810) (lf 1135002772669693998)) (node (node (lf 2885984269) (lf 1022438071625023508) (lf 2885984269) (lf 2885984269)) (node (lf 8855446076609906933904) (lf 855787293360226326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1728691) (lf 138547525812308))))) (node (node (node (node (node (lf 1204357) (lf 1135024762768031830) (lf 1204357) (lf 1204357)) (node (lf 11068532865974057386020) (lf 1022401787874983958) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 14430134467) (lf 891795195900248086) (lf 14430134467) (lf 14430134467)) (lf 8121131093)) (node (node (lf 5301985295) (lf 9298239972726016966702) (lf 5301985295) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 1044959922616074328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14765670554) (lf 8560181050895361425440) (lf 14765670554) (lf 14765670554)) (lf 3293443)) (node (node (lf 2214797333) (lf 1135033558256894006) (lf 2214797333) (lf 2214797333)) (node (lf 12819325103) (lf 120955675049996) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 936853188714823740) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 15100813457) (lf 9298167937122211463254) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 84672327663636) (lf 15638012103) (lf 15638012103)) (lf 8389501029) (lf 927840488210939956))) (node (node (node (lf 172037) (lf 1080989263820882020) (lf 172037) (lf 172037)) (node (lf 105015105904783) (lf 1022435873004388378) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 6936723453919357091866) (lf 1761367) (lf 1761367)) (lf 991351)) (node (node (lf 3288604689) (lf 1026919677798547508) (lf 3288604689) (lf 3288604689)) (node (lf 66524279119913) (lf 6936642381429482881036) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 101166076067876) (lf 794719) (lf 794719)) (lf 3490079)) (node (node (lf 221203) (lf 8412724206189379584058) (lf 221203) (lf 221203)) (node (lf 104465954111648) (lf 675618015739559950) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273498665) (lf 13289111622) (lf 57731273498665) (lf 57731273498665)) (lf 3457393)) (node (node (lf 1026919682161262724) (lf 9298276029010826690656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120960239304844) (lf 855785094202720276) (lf 120960239304844) (lf 120960239304844)) (lf 909359) (lf 117656670355510))) (node (node (node (lf 598041) (lf 8412526041208705155118) (lf 598041) (lf 598041)) (node (lf 11216124826914795094032) (lf 15235022880) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 972881983452151834) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 8855473082258443518004) (lf 10403094675) (lf 10403094675)) (node (lf 1414163272303001626) (lf 6936669403027247153164) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12986944728738600517664) (lf 8117414160427787976742) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473719)) (node (node (lf 2214764557) (lf 1135020364117213262) (lf 2214764557) (lf 2214764557)) (node (lf 1630279) (lf 6789140487533087719438) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 118761215164496) (lf 136904835915977) (lf 136904835915977)) (lf 3416479)) (node (node (lf 7046766631) (lf 124807321583628) (lf 7046766631) (lf 7046766631)) (node (lf 130855844044998) (lf 120956211920916) (lf 130855844044998) (lf 130855844044998)) (lf 132507191877809) (lf 102263507550266))) (node (node (node (lf 1646745) (lf 1135002771931168814) (lf 1646745) (lf 1646745)) (node (lf 837768498751226002) (lf 15235219512) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103972048137830297449857048) (lf 96767761055776) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1711436585663037532)) (node (node (lf 98966046916740) (lf 138546787287094) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548349) (lf 855775198061051916) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 12752126000) (lf 1892579) (lf 1892579)) (lf 3342663)) (node (node (lf 6375612439) (lf 1135024762163740756) (lf 6375612439) (lf 6375612439)) (node (lf 8486466157489772093574) (lf 891790797853736974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 909411) (lf 837765197128482862)) (node (node (lf 8560118009301034123428) (lf 1022401787740766228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15101206735) (lf 6494001593950499291158) (lf 15101206735) (lf 15101206735)) (lf 679987) (lf 1135020364855738446)))) (node (node (node (node (lf 1204359) (lf 1035951068658057312) (lf 1204359) (lf 1204359)) (node (lf 11142328842871013457958) (lf 124807321665558) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 51133264076883) (lf 972859989193064470) (lf 51133264076883) (lf 51133264076883)) (lf 8389566517)) (node (node (lf 927820697673220230) (lf 1080962874132054068) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 15571116136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 972865486751203360) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 10268893333) (lf 8265069188806141919290) (lf 10268893333) (lf 10268893333)) (node (lf 12819341473) (lf 5682263785514463297550) (lf 12819341473) (lf 12819341473)) (node (lf 131407277777095) (lf 12752224316) (lf 131407277777095) (lf 131407277777095)) (lf 3424613)) (node (node (lf 12013838499) (lf 9150666042126304673878) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 7674566191972782178324) (lf 14564335817) (lf 14564335817)) (lf 16980517101) (lf 1035926879268028468))) (node (node (node (lf 1220741) (lf 1080990361923141637) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651750) (lf 15234973722) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 8560081968405024210970) (lf 48934106488855) (lf 48934106488855)) (lf 974951)) (node (node (lf 10805715087) (lf 8265105214304626065460) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289750265880) (lf 8117234002149041668108) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778319) (lf 990896382632755236) (lf 778319) (lf 778319)) (lf 3457325)) (node (node (lf 12550627467) (lf 9298167921729048674362) (lf 12550627467) (lf 12550627467)) (node (lf 5570617411) (lf 6936669404126758780942) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755017) (lf 14497071192) (lf 66527500755017) (lf 66527500755017)) (lf 3424627)) (node (node (lf 56628003282983) (lf 9298276031209849946212) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062970472298741900) (lf 846758100114833428) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16175194287) (lf 126452763508790))) (node (node (node (lf 1187975) (lf 963865983540707374) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 124807321780260) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348821) (lf 891797394923503642) (lf 53332287348821) (lf 53332287348821)) (lf 136905775456441)) (node (node (lf 12013723795) (lf 963872580610506806) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 6493974566855176880140) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709890961569) (lf 12752044070) (lf 123709890961569) (lf 123709890961569)) (lf 3391803)) (node (node (lf 6241394701) (lf 8855401038958056620110) (lf 6241394701) (lf 6241394701)) (node (lf 98531217785703672605851654) (lf 91268994875406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 120960775323736) (lf 136904835899593) (lf 136904835899593)) (lf 3359103)) (node (node (lf 7046832169) (lf 124803965763596) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074416623758) (lf 855768601662275606) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1085498367919587536) (lf 1035930177802911802))) (node (node (node (lf 10403029131) (lf 8412724199592309817390) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 1556579) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 855787294031314976) (lf 136903762043081) (lf 136903762043081)) (lf 14020088509751603462204)) (node (node (lf 5838675991) (lf 1117010363385823286) (lf 5838675991) (lf 5838675991)) (node (lf 499771) (lf 6936804511016068513804) (lf 499771) (lf 499771)) (node (lf 57731139018789) (lf 118759067680816) (lf 57731139018789) (lf 57731139018789)) (lf 3244369)) (node (node (lf 6375563279) (lf 1117015860944044116) (lf 6375563279) (lf 6375563279)) (node (lf 5436416071) (lf 120955809267726) (lf 5436416071) (lf 5436416071)) (lf 13355938164704931299370) (lf 1008901983103090734)) (node (node (lf 3959808043) (lf 1022413882368851988) (lf 3959808043) (lf 3959808043)) (node (lf 15101206729) (lf 7674638250666331865110) (lf 15101206729) (lf 15101206729)) (lf 2007251) (lf 125353251864660)))) (node (node (node (node (lf 1335435) (lf 1117015861816655968) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 124804636852246) (lf 97318524510375) (lf 97318524510375)) (node (lf 51133264076869) (lf 10067099670) (lf 51133264076869) (lf 51133264076869)) (lf 16980582645)) (node (node (lf 1187857) (lf 8412553066105004310580) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695334) (lf 6051171644292049518604) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389369941) (lf 10738188320) (lf 8389369941) (lf 8389369941)) (lf 3260681)) (node (node (lf 10805780629) (lf 1026922976333430842) (lf 10805780629) (lf 10805780629)) (node (lf 12685090993) (lf 666610816484802574) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394310) (lf 8117504244514963456060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424615)) (node (node (lf 1351717) (lf 8855464099248444571744) (lf 1351717) (lf 1351717)) (node (lf 5302214667) (lf 6936714443421567451156) (lf 5302214667) (lf 5302214667)) (lf 2072813) (lf 1116991671687872519))) (node (node (node (lf 188423) (lf 1117024658043895920) (lf 188423) (lf 188423)) (node (lf 8781505959233624260750) (lf 124807321747488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038389123694614) (lf 855787293628661786) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986798647)) (node (node (lf 11879456909) (lf 8412724202890844700724) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 5903633720499123699724) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 11006623780) (lf 53332690018385) (lf 53332690018385)) (lf 3457327)) (node (node (lf 4093911067) (lf 8855473085556978401338) (lf 4093911067) (lf 4093911067)) (node (lf 1017928977795809475) (lf 6493974567954688507918) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 108807456308923179341512744) (lf 108864805060676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408249)) (node (node (lf 8486285992611741450374) (lf 9298276037806919712880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232238784527) (lf 12751896596) (lf 52232238784527) (lf 52232238784527)) (lf 1080995317645164718) (lf 131950455947318))) (node (node (node (lf 1187973) (lf 1116988373153005614) (lf 1187973) (lf 1187973)) (node (lf 3691421747) (lf 1022425978204897318) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 127553684439066) (lf 53332287332425) (lf 53332287332425)) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 1116994970222805046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 7674566187574735667212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1013430876934635680) (lf 127554489745446) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522875)) (node (node (lf 6241624085) (lf 9298167932724164952142) (lf 6241624085) (lf 6241624085)) (node (lf 127008023060679) (lf 855785093800067086) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 127558113624156) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473791)) (node (node (lf 12416524455) (lf 1022399588314824718) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192783) (lf 6936696430122569564182) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367650955440) (lf 1135009369605242938))) (node (node (node (lf 11476885643) (lf 9298167915131978907694) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 1022435875957178438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570696) (lf 990896382364319776) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104060407996)) (node (node (lf 963853893275631750) (lf 1080987063388209206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 846753702068322316) (lf 8389107765) (lf 8389107765)) (node (lf 134705812644037) (lf 855787295641927736) (lf 134705812644037) (lf 134705812644037)) (lf 3424599)) (node (node (lf 1288081172622131214) (lf 1080990361923141716) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 7047028805) (lf 6051207677487115059220) (lf 7047028805) (lf 7047028805)) (lf 1958115) (lf 1116988374025961518)) (node (node (lf 12550758563) (lf 1022425976996937748) (lf 12550758563) (lf 12550758563)) (node (lf 16174948497) (lf 7969822184643240591382) (lf 16174948497) (lf 16174948497)) (lf 2023603) (lf 138546787287045)))) (node (node (node (node (lf 1597603) (lf 1135030260326170720) (lf 1597603) (lf 1597603)) (node (lf 105015240155279) (lf 1022420479841370138) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726248130400632900) (lf 855771900465643546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549813)) (node (node (lf 5435957263) (lf 8265069185507607035956) (lf 5435957263) (lf 5435957263)) (node (lf 31339772813353) (lf 78074720927756) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 7305658340891777351716) (lf 16980386013) (lf 16980386013)) (lf 3293461)) (node (node (lf 14563942553) (lf 8265105217603160948794) (lf 14563942553) (lf 14563942553)) (node (lf 855787295642878112) (lf 6789077437138304417806) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9076870067985174806694) (lf 120958896275516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)) (node (node (lf 125906229469349) (lf 9150621011627589025888) (lf 125906229469349) (lf 125906229469349)) (node (lf 14832771213) (lf 6936768486617095995412) (lf 14832771213) (lf 14832771213)) (lf 7584210991) (lf 102263641554998))) (node (node (node (lf 1237127) (lf 1135043453861691399) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 1022435873407041568) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415255) (lf 103364428267546) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975)) (node (node (lf 14027202705) (lf 9298167918430513791028) (lf 14027202705) (lf 14027202705)) (node (lf 16711622809) (lf 855766401967898636) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 96768163708966) (lf 53332555800609) (lf 53332555800609)) (lf 3473717)) (node (node (lf 6241345557) (lf 9298239979323086733370) (lf 6241345557) (lf 6241345557)) (node (lf 11953940559313576148996) (lf 7969714093854136991758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 972886377472131142) (lf 136904835916005) (lf 136904835916005)) (lf 3187075)) (node (node (lf 1384489) (lf 1022405085738827788) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 114359142055956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577312605488510992464) (lf 138547391594550))) (node (node (node (lf 1253521) (lf 7896134300734210031662) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 15235153968) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 90170691190816) (lf 66526963769369) (lf 66526963769369)) (lf 9187586568371679461560)) (node (node (lf 83418980840614172431630340) (lf 123151745450038) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844221082) (lf 6125057699778824273932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1013430876934635680) (lf 7231970450385677025328) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293509)) (node (node (lf 2214813719) (lf 9298239990318203011150) (lf 2214813719) (lf 2214813719)) (node (lf 127008023109831) (lf 846754801579950094) (lf 127008023109831) (lf 127008023109831)) (lf 9150666052579047833768) (lf 138547525812229)) (node (node (lf 15637749925) (lf 1022418280012775438) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226540187664) (lf 87970996813846) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 958515) (lf 963883579015348302))) (node (node (node (lf 79174300680324) (lf 8855473078959908634670) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740197) (lf 124808529166416) (lf 101716973740197) (lf 101716973740197)) (node (lf 9150593986187843141784) (lf 8560172043696106668064) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 25636552798)) (node (node (lf 1677910037) (lf 1117018059967332406) (lf 1677910037) (lf 1677910037)) (node (lf 16980091067) (lf 104463000649740) (lf 16980091067) (lf 16980091067)) (node (lf 8707908163813707907236) (lf 114361557975096) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293529)) (node (node (lf 794657) (lf 1135043453861691476) (lf 794657) (lf 794657)) (node (lf 99135754527527676485877828) (lf 5903651739295679725588) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1941613) (lf 98964972421172)) (node (node (lf 4094042149) (lf 124804502634516) (lf 4094042149) (lf 4094042149)) (node (lf 1728595) (lf 846759199626461206) (lf 1728595) (lf 1728595)) (lf 1108019663920054450) (lf 1008923973335646294))))) (node (node (node (node (node (lf 1335429) (lf 1135024762902249558) (lf 1335429) (lf 1335429)) (node (lf 11068532865973654683660) (lf 1022405086409916438) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14430134419) (lf 108861718052886) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 113811198713999) (lf 9298276001523035996206) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759972) (lf 15235481688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1802394) (lf 108862389141536) (lf 1802394) (lf 1802394)) (lf 3416479)) (node (node (lf 3825475609) (lf 1117024657037197366) (lf 3825475609) (lf 3825475609)) (node (lf 12819316910) (lf 9396011020) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798918) (lf 972881985733853244) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 123156108083344) (lf 8855464093750886432854) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399365) (lf 6789122476433113088020) (lf 14027399365) (lf 14027399365)) (lf 893029) (lf 98964972666932))) (node (node (node (lf 303109) (lf 1117018060839911524) (lf 303109) (lf 303109)) (node (lf 105015105872015) (lf 1022438072027676698) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721043) (lf 855775199000576026) (lf 52232775721043) (lf 52232775721043)) (lf 8121147495)) (node (node (lf 5436088337) (lf 1035926877187506228) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119897) (lf 855765302456254476) (lf 66524279119897) (lf 66524279119897)) (node (lf 6376054863) (lf 855787294299750436) (lf 6376054863) (lf 6376054863)) (lf 3522847)) (node (node (lf 221195) (lf 8486511182484352008250) (lf 221195) (lf 221195)) (node (lf 103366442483872) (lf 82472901722126) (lf 103366442483872) (lf 103366442483872)) (node (lf 66528037642343) (lf 114361960742992) (lf 66528037642343) (lf 66528037642343)) (lf 3482023)) (node (node (lf 1026919682362613892) (lf 8855473108646722584676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 129756332327052) (lf 101165002326036) (lf 129756332327052) (lf 129756332327052)) (lf 7449731119) (lf 123154228576310))) (node (node (node (lf 598057) (lf 8855247898978539700270) (lf 598057) (lf 598057)) (node (lf 11879702697) (lf 1022408385884373028) (lf 11879702697) (lf 11879702697)) (node (lf 1108004270018969750) (lf 990896381961666586) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 13872496543863466164280)) (node (node (lf 12013707411) (lf 9298239976024551850036) (lf 12013707411) (lf 12013707411)) (node (lf 1414163272302936090) (lf 855768600991186956) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12986944728738600452128) (lf 103365233573926) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277113)) (node (node (lf 4093911061) (lf 8265105228598277226574) (lf 4093911061) (lf 4093911061)) (node (lf 56630687899719) (lf 6936714440123032567822) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803301) (lf 120960238452816) (lf 136905372803301) (lf 136905372803301)) (lf 3441021)) (node (node (lf 3825541157) (lf 1022431474018287628) (lf 3825541157) (lf 3825541157)) (node (lf 114363102445710) (lf 9932881940) (lf 114363102445710) (lf 114363102445710)) (lf 132507057856689) (lf 963872583764852794))) (node (node (node (lf 1646761) (lf 8265105211006091182126) (lf 1646761) (lf 1646761)) (node (lf 1482805) (lf 1022438074309378108) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 7969822190140798730272) (lf 123709622509769) (lf 123709622509769)) (lf 1711436585663037500)) (node (node (lf 98966248267908) (lf 1008923970718318646) (lf 98966248267908) (lf 98966248267908)) (node (lf 4094124085) (lf 7231871351402665394188) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 108863462883376) (lf 1859779) (lf 1859779)) (lf 3375433)) (node (node (lf 6375612431) (lf 1026943867054456916) (lf 6375612431) (lf 6375612431)) (node (lf 8486466157489704943750) (lf 108861181181966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 909355) (lf 95666437783598)) (node (node (lf 1400875) (lf 1022405086275698708) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 747680007824130070) (lf 16174948559) (lf 16174948559)) (lf 13651122103079349665842) (lf 117656804573268)))) (node (node (node (node (lf 1335431) (lf 1080987064797626464) (lf 1335431) (lf 1335431)) (node (lf 11142328842871013457934) (lf 1022425977131155478) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48933972369477) (lf 118757322850326) (lf 48933972369477) (lf 48933972369477)) (lf 7852564565)) (node (node (lf 7600842263877932630150) (lf 1116991671687888948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424645268) (lf 5460875833932270125068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725987057749) (lf 118757993938976) (lf 68725987057749) (lf 68725987057749)) (lf 3178761)) (node (node (lf 10805780631) (lf 8486430117691059191866) (lf 10805780631) (lf 10805780631)) (node (lf 12819308721) (lf 5903624714399380570126) (lf 12819308721) (lf 12819308721)) (node (lf 135805324288199) (lf 107764756545596) (lf 135805324288199) (lf 135805324288199)) (lf 3457381)) (node (node (lf 11476983971) (lf 9298239994716249522262) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 8117288049742616723476) (lf 15638077641) (lf 15638077641)) (lf 1974509) (lf 1080962875541815348))) (node (node (node (lf 1351813) (lf 1135033558861054054) (lf 1351813) (lf 1351813)) (node (lf 8781442908838841073806) (lf 1022407286104293408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 96767358402586) (lf 52232641372183) (lf 52232641372183)) (lf 974935)) (node (node (lf 11879456911) (lf 8855401024664405458996) (lf 11879456911) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 666609716973174796) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 104464611262500) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 102264984453258) (lf 8486529196882861523002) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 855768601125404686) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 14765506652) (lf 66528037642341) (lf 66528037642341)) (lf 3539315)) (node (node (lf 30239724199971) (lf 9150666050922397696102) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 103364025614356) (lf 1695823) (lf 1695823)) (lf 16040911055) (lf 131948911968261))) (node (node (node (lf 1253511) (lf 1008901980485500974) (lf 1253511) (lf 1253511)) (node (lf 16174686353) (lf 1044959919126413348) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882133) (lf 114359544709146) (lf 66526426882133) (lf 66526426882133)) (lf 136905641238745)) (node (node (lf 14161207443) (lf 1008908577555300406) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 6789122472035066576908) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890896033) (lf 114360350015526) (lf 123709890896033) (lf 123709890896033)) (lf 3440955)) (node (node (lf 6241624097) (lf 9298122896727891165262) (lf 6241624097) (lf 6241624097)) (node (lf 98531217821732469624815622) (lf 7674638246268285353998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 14496284760) (lf 136904835899561) (lf 136904835899561)) (lf 3383707)) (node (node (lf 7046897705) (lf 1044959917515800588) (lf 7046897705) (lf 7046897705)) (node (lf 130855776862350) (lf 84672461881366) (lf 130855776862350) (lf 130855776862350)) (lf 1085498367919587504) (lf 1080966174076698682))) (node (node (node (lf 11476770955) (lf 8486511175887282241582) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 1859774) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 8117414157129253093408) (lf 136903762043033) (lf 136903762043033)) (lf 139104127525053)) (node (node (lf 5838921751) (lf 1135024762163740726) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 101164465455116) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076773038304280644) (lf 120958090969136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342673)) (node (node (lf 6375530511) (lf 1135030259721961556) (lf 6375530511) (lf 6375530511)) (node (lf 5973286983) (lf 9530228750) (lf 5973286983) (lf 5973286983)) (lf 1958125) (lf 1026916381478387758)) (node (node (lf 11745452195) (lf 1022418280415428628) (lf 11745452195) (lf 11745452195)) (node (lf 16174948553) (lf 8560081966206000955414) (lf 16174948553) (lf 16174948553)) (lf 2007219) (lf 126452763508820)))) (node (node (node (node (lf 1597579) (lf 1117015860944044039) (lf 1597579) (lf 1597579)) (node (lf 105015240155307) (lf 15234940950) (lf 105015240155307) (lf 105015240155307)) (node (lf 51133264076821) (lf 127553416003606) (lf 51133264076821) (lf 51133264076821)) (lf 16712114405)) (node (node (lf 1140973581) (lf 8486340042399976734772) (lf 1140973581) (lf 1140973581)) (node (lf 11437512781245968695318) (lf 6124958620587021942796) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843421) (lf 127554087092256) (lf 1843421) (lf 1843421)) (lf 3293449)) (node (node (lf 12416393365) (lf 1035930175722389562) (lf 12416393365) (lf 12416393365)) (node (lf 12685090977) (lf 5903633721598635327502) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394278) (lf 114361826410556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457383)) (node (node (lf 3557105701) (lf 9150612004428334268512) (lf 3557105701) (lf 3557105701)) (node (lf 14832771269) (lf 855774099086278676) (lf 14832771269) (lf 14832771269)) (lf 1957999) (lf 1135006071070359604))) (node (node (node (lf 319495) (lf 1135039056419192944) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1022424878290599968) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 7305757414586021543962) (lf 119311441748119) (lf 119311441748119)) (lf 7986667575)) (node (node (lf 14026940557) (lf 8486511179185817124916) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280873) (lf 6051207673089068548108) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690018337) (lf 855780697364103206) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 6241394715) (lf 9150620990736868098106) (lf 6241394715) (lf 6241394715)) (node (lf 1613893) (lf 6789122473134578204686) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 120959433146436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424633)) (node (node (lf 1035920284480454790) (lf 666609717308719116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 43435743043599) (lf 882786897133862932) (lf 43435743043599) (lf 43435743043599)) (lf 1974385) (lf 136347495350277))) (node (node (node (lf 1253509) (lf 1135002771930923054) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 1044959919260631078) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 6125057710773940551712) (lf 66526963769429) (lf 66526963769429)) (lf 1121531563521933528)) (node (node (lf 3556974613) (lf 1135009369000722486) (lf 3556974613) (lf 3556974613)) (node (lf 105015911276699) (lf 8117288045344570212364) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709823844512) (lf 8560118009296671146032) (lf 123709823844512) (lf 123709823844512)) (lf 3350935)) (node (node (lf 6241624077) (lf 9150611994532729618510) (lf 6241624077) (lf 6241624077)) (node (lf 118211393151171) (lf 828740403070435342) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579048063144) (lf 15570108510) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506559)) (node (node (lf 15637749927) (lf 1022401787338113038) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412305) (lf 855771900197208086) (lf 53331750412305) (lf 53331750412305)) (lf 1085497268139327664) (lf 1135009369739460666))) (node (node (node (lf 765696608578928779) (lf 8855464071760653877294) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 93091568007182266614972436) (lf 124807858077766) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008925627905540248) (lf 104464342827040) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1139544861982818492)) (node (node (lf 117657945956486) (lf 1117015860944044086) (lf 117657945956486) (lf 117657945956486)) (node (lf 8389107765) (lf 103363488743436) (lf 8389107765) (lf 8389107765)) (node (lf 128108474179749) (lf 103366441533496) (lf 128108474179749) (lf 128108474179749)) (lf 3178841)) (node (node (lf 1318945) (lf 1135033558256894036) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 855766402504769556) (lf 5973352521) (lf 5973352521)) (lf 1958059) (lf 1116988374160179246)) (node (node (lf 12550758539) (lf 1022431474555158548) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353737) (lf 828744801116946454) (lf 132506252353737) (lf 132506252353737)) (lf 1859795) (lf 138547391594580)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135030259721961479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 124807321698330) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762089264516544363790356) (lf 720660609083113498) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443547829)) (node (node (lf 2214731789) (lf 9298086853637220974644) (lf 2214731789) (lf 2214731789)) (node (lf 31339772813337) (lf 5682263784414951669772) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 91270471270436) (lf 6510338135) (lf 6510338135)) (lf 3162391)) (node (node (lf 14564139161) (lf 8486466146488078221370) (lf 14564139161) (lf 14564139161)) (node (lf 104466222612656) (lf 6936651389728249266190) (lf 104466222612656) (lf 104466222612656)) (node (lf 1908841) (lf 12617236540) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 810740302977712260) (lf 9298194964217533874272) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14832672909) (lf 855780696156143636) (lf 14832672909) (lf 14832672909)) (lf 909415) (lf 113258623778870))) (node (node (node (lf 1368199) (lf 1135043454599921784) (lf 1368199) (lf 1368199)) (node (lf 62125695688745) (lf 1022438072430329888) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108004270019068102) (lf 882809990904578074) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136356019618006)) (node (node (lf 1204243) (lf 8486529193584326639668) (lf 1204243) (lf 1204243)) (node (lf 1116994424494424216) (lf 82472767504396) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555735073) (lf 855785095410679846) (lf 53332555735073) (lf 53332555735073)) (lf 3522869)) (node (node (lf 4093861901) (lf 9298276008120105762874) (lf 4093861901) (lf 4093861901)) (node (lf 15369543875) (lf 720654012013346830) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803303) (lf 13288325190) (lf 136905372803303) (lf 136905372803303)) (lf 3219847)) (node (node (lf 2751782949) (lf 1022407284762116108) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967751) (lf 972858889681436692) (lf 131405666967751) (lf 131405666967751)) (lf 13577312605488510992432) (lf 138546787041287))) (node (node (node (lf 1384593) (lf 8265069182209072152622) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 1022420481854636088) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 855775199403229216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1121531562716496056)) (node (node (lf 810731505810817156) (lf 125351037141046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295844155546) (lf 6936714439023520940044) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 827491) (lf 103365904662576) (lf 827491) (lf 827491)) (lf 3162439)) (node (node (lf 2214813711) (lf 9298276019115222040654) (lf 2214813711) (lf 2214813711)) (node (lf 7896134315035445444742) (lf 103363622961166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150666052578913616040) (lf 810743599364210734)) (node (node (lf 12416589993) (lf 1022420479036063758) (lf 12416589993) (lf 12416589993)) (node (lf 12396716473473078771728) (lf 6125057705276382412822) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974947) (lf 1008919575289135182))) (node (node (node (lf 1171471) (lf 9150620984139798331438) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1044959922079203408) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867454455960) (lf 107762877497376) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 25636487262)) (node (node (lf 2214797335) (lf 1135032458745249846) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 12751831052) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003056068993060733092) (lf 118759604551736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3318163)) (node (node (lf 6509830169) (lf 8412724221582542372950) (lf 6509830169) (lf 6509830169)) (node (lf 13490512069) (lf 6789095454835348815892) (lf 13490512069) (lf 13490512069)) (lf 7584194661) (lf 98965106638900)) (node (node (lf 3288637453) (lf 1044959918052671508) (lf 3288637453) (lf 3288637453)) (node (lf 5839167571) (lf 103364159832086) (lf 5839167571) (lf 5839167571)) (lf 2007157) (lf 1035945570965700694))))))
set_option maxRecDepth 524288 in
private def p23663 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a42d1802b005e06c41db8deb03fa07fc57146b180b2012c0038503036a016c00483af06c218b42c3877903d2000c02a808f0b4600bc17287bd03620edc34481991c721e5c17d87d4876f18b42d181b1168632741db86b09cdb138c30b854709f139ae15a828a9cd31c9c3874e678b3e141a1f0c3e11c97392c0244e65822201a2729ce551ca6196a34fc73d0d3d398e23980689ca7046c729472b8e8a1cac2f34e61885a1f7234dc73f0d35397e1fc80689123095c12c88909cbb1d4c72dc7390d853966308872d8e721cb42f34e579c761b4272ac11d1ca702e40344e51871a195a727c0bb00d139360bb83269b9b01246e686fa9c971a4c39886ec9c9302c40344e47823e01a2722c4690885390e127824d00d139062d682309c5f124c7174e278c6e389a71fc7390de938f636c86d49c771c9c38b4e3984b20b0a71bc74d0d9619ec2f082c29c6b366c3a04e339bf615ea718c7450e0538be0be84c69c5b18b42cf86789c5702bc0464e298bee1222713c0ef053138961a485069b2b365416d4e238b1a19ca6aec3e7079135666ac8d5c9c4337340244d5983ea07dc6ac46fd8dfa1b2637f86c89be3163c2e64de98b3619e238ec5ad0ba515b638e856c8f231e4424b8de91be2354a70fc2fd1bed38762f684829c37125c2434e19869234fa70bc62f0cf91a1e34387428d1b1a343a086669c2b07c418282de9c2707c42bd4e099c121bd23cac12d1b2638423c8c79109361e52708c1f7025a0b826ebc06100ca061a3cac7951bd2354a447c5a30cfd1e5645d849111551e4645d88c91bae384c45d8de91a6237a43ca8791111e1c1464a874d06260c443468cf11a021c047084e1382fa22ea382c6310cf91a2e34587049c23072c26384c501520ddc0858dcf8092373c1574e0f8c16199223cc0cb01f111d62268432888f11d403284788883111c2f984409c1b1694705c6310cf5382639c87529bd312ac45884a51bd1381e3328e058e26380e316859f0cf5380638986649bff13842854dfd83ae074427d4dfb89ce13a400f4df98c5e129c33c4df7893a37d62ca86748e4716fc3a187450e451c866b187209be7166c33d4df1892a22aa6f7cc790e372ed40a28afe8e2737543a646b189c215b438d86870d621c4c3a882130a160ee43404ded8cf61d3434687410e2b0be4333468989c21b3436886870d121ac4389871d0426142c1db856c8d671acc39c87149bd71a046e8820c9bd322ec6f3c4031bcb125c2414de3847a37860f4820c9bbf07b412c82ca9bbb044c0794ddb893235f26ecc48d0905375e24788aa9bab1d3c3a042118d0237441084dd38e4e1ad26e8c6b50e4e1d52156c2ad0092373e3638dcd8e3e1a526e5c32f06c10a3e01781d10312068a142c2850bde0a3a063c0c9018e17f26e4c25b05b5371e016861901cd37162fa85fb087d32061b78377190136ee28983851b7532160c481a0934f0bbc4d34c7d8b26163c2ac4c7b98f632141b58c7c98f70dc41ba8c7a9b870dfc1c083a29b8316bc2bd4dbb807e36ea06fc0c501bd36fe0e582a89b7b031408b80de9b7706dc00e83629b7301041c280689b6f325c2dd8c8a9b6b04bc06985fc9b670b3c097407d805601f26d7c03f1b5d36c60e8803f031206da6d7c1b7000e01a26d6c03f03a606e26d5c04906961a3c36fc73d0dbd36a604281729b4f164430d86729b4b0aec15e80689b4718c43404da1818603926cfcd871ada1a026cec05d08ed366e3a786ca9b33096431882cb1b2f35b433d4d958bde19ca6c9c5fb091536460fa81f70aaf155c2454d8f86ae007a6c6c25b0519362e27184f89b1317b42444d8782520bb40f582c69b0b0bcc0cc80db172935de15a828892eb358c3804413882626bc4ba8d77136218546c1c5950ce5360607781709aeb0bc46ba4d7f867e007a6bec403090535de2528d610e821a343a68d769af318342c482f50ccd35862498d6092eb25d449a8d790d1a1d0417e89b109260b946bdc5890cd535e63a684a51aef19f43188900934f269c34687411aee1b3434387510cfa19fc2ec85610ccd35de16285dd1ae135d625281290926269c34687410cd217642ee867d1ae70b146b6c7511ab71d1436649a78d961d3416285e10cf925d66ad86cb0d9a1a3434387010d461d44252867d0c4618bc4c4812902fa05c407484030886120c225848d0989231612b82c2882735b44d884130c0e23141808d6d1362104c30189a70b2217fc3394413882624d46b689b10c4a129433e8975118a18742ca874d0d1a1c046ba8d6d1362129433b848d1ae525d625286250cfa1d34346873312ea192415089009aeb35b417e89b088271894252867d0ea21a1c36684131ab704a41728d5a8827104c25286250cfa1d4434386cd0252356e6ad82c4882704a425286250cfa104c3a6868d0e0235ce0be84c512eb115c4ba4413894a189433e87510d0e1cac366874d0d1a1ccc3848d6d1362123420985950ced104e30e861b118a269c4ba825709be115c2f382cb0c92104c2b1826b09e535b62498d6c9ae30b1c2b186669adb18942528d6d1adf1d04346874d0cf935b63008d6b8b1219926b4c17d0989359e201848a9acb16940f4867b0ada1d443a2871a9ac71d3c3a64d618b12357e17c866a9abb12242fd82e09ab709644804d598912155e204840b003d15562aa80670aad) (q (ReplayFast.packedGroup 6 0x1dc62c4802b00621f2c3b2879b0f9a137c30481b10b4218d428487710e211da60cc8cb089931324344ce310e850eb604780090d7200c4736804b000e01641d681b318361da43af878b0f021e3426f858503da096416181b10c6a168436886890e4e1ffc3c2476980960164003808f00121ae41d681b3183600c473685890ed21dbc3e5882303d2231427081b10c6a168436886890e4e1f843ffc6b50e2e16ac1068e570a111da604780090d720eb412a81990ed21d940f582c30d961d3c4ed87668ed3023c00486b9075a001c2c4860d009601640d9802b00621da446286cb0ee31d3c3a0866d091a0eaa3b4c199183600bc56587cc8e5306c428446c38f9a1f242498e068d730bbc17a87808d67169437443ad80120eb221bc5ed086e196a1d6c77d006239b4306879b0f561d8446285850d961d3c3a0866d091a0eb464f40098012186412d81b48013012c02c80070366306c017802b006239b400486c30d660bd43af878d0362326c1018ae48d67012c02c8007036600ac01780310c621ae43af878b0f1a16940f484df0362332464d8ae509da07fc28486b304191ae60258059000e06cc016802b005e1ae43b788230362326c6618ae5173607fc1378cb7062a32fa361c7ab0efa1ae60cc802f196100260258059000e015c0d98c1b005e00ac0188e6d00aa00140018641011603cc00486310d720bd43af878d0b4a07a40d886c317be2d0c56e816f040237aa361c1e90b4a07f41018deb157205bc54b46b9806239b402c8007009606cc60d86b90ede1e2c41181e904aa06c46bc85a50c621d243a387410e4e1ce43a786b50d861d341098e6b05311ae602c80070096015c01781b3183618c400280f30006015404585850c121ae43af878d0b4a06c462b87290e4e1d24333472983d2137c01580310d6a1c5c106850903fe13b457346b98c62000c02a804b011600bc12a819918ae1da43b885a50d7218ec3ff80ef17c62c64185820b17c11ae6304858509be282435c874f0e521d342f3868107fa12ac4054a098c12137c2f687ef13b61d3c394874d0bce1a041ff880b894a1ffc722880a8ed30954318802d005600bc2cf81b1141218ec3b480ef17c62adc5ba830d028a2f42504c6090b0a137c58886b90e9e1ca43a685e70d020ff42558a088d73137c38486b909e209cc28f829b0cb12c4630484df0bda1d9c4ed874f0e521d342f3868107fe282625287691c8a1daa4edc6090b0a137c38486b90e8213cc13c841b0cd90ede30485850ccd0026017800500ae012c079800300aa022c02c8007036600b401080090062016c3d5875b0efa1d843d685850c12169417a81e9033218b462b81ad13b616ac3cf8361010a2d1c5a48b1916962c44186830901fa0dac1db82ad1689276e01786a919321d3c50489db0e9a39ae0b7868099331aa43a7874d0d0212ac2bd87a505b2359a60dc4e51835315e64c8bdf16860c340b18c568d53137c38486a909e2081472bc51f046e173a356c7270d590eb6015803107e20eb271bc13914313756016802f0c3236321e6c5ab07d60f3264fc4930f4d23160f688c4983714fc31c8de0952b2e4c3f1cadb02723082387c5ab07d6174a386c53f0b52173a374c6671baa38da35ec7270dd11aae3468ad10272306a346c131028a2b12164c68d0d9506d6016802f1cd5023e047853f105e147c0188e6d1052015c02a802d005e1f8c0da85ad0496174c72b8c9f0b3e18b42c384df0c2213c4384870d0e1e1d3c39c87270d961c4435586bd152a14240d4822d03ce07c43ea825705ce0b2272bc05700aa00b40178199193f1e5c30c82b5051617d432d8b3389a2061a164c2c9040e04e413c48918eb2380a3f1c08f0a7e20bc28f80311cda20a426f81b50b5a161c125862d0b3e1f8c3cb8611033213c4384870f0e9e1c9c36587110d7a14240d48a9506460c9411682e5053607c413988910fa92a5618287bd0faa07ac1738e388fc700b40028003005e0ad414282fb0faa04bc3f18d9e836b2a5402c804b011e14fc00381b50ef220bc01787bd159706c464f4a95811e14fc41787790b42147c0188e6d1052137c016802f15961e5c30c82b5050a0a2c3de82e505f6094c31a81b10faa14240f48a94959700c4736819910512a5672b82c28fc712ac6b388048d6315dc2e9408f811e00bc528808f006239b44148a7109da2a320dfc1bf14ad0ede1db802b005e2a5404f8b32876f00ac01783b6894f1d3c36582c2876f026404b8aca811f1ef425385e90096001c02c86b1103a023c41785a91bc2173c12581b2811f18643cb80311cda20a402a805900ae016c2818daf0006012c004802f15c61de41db85cd07d6023a1dbc77900aa016402b805b0a0636bc001804b001200bc2d5808f8fc60d8404781e90b0e06641db46b1894e18643cb85e9006239b441484df00aa000c0258007005e016457187790366378441781b10c6a168404584a50d021d5439386b50e2e1ac428585cf068a16ac0f4858703320edc3f14de18b52145a358c59f046e2b8c3bc81b11bc1129e25387e30b560f9c2e644a78d62128c253881d100a327631d84690cad1ac63588ae38b5a092c2e746b1806239b4414804b000e0164358882f0c7216a40d985168d63161c00183af009601540478779000e016428181b50d621ef402d8009075e012c28183610c5a) (ReplayFast.packedGroup 6 0x5404583c88f77333c5f587b781521d0e07682ac8e3f214c475890106ca236c048808506922d9a366ccc114ca1a560dd818f0af51a0e34180008d2702a41f045b9848223ac3d88907047e14ae23d89010a4623ec27187b10a56190c6688db1037637f465980190c3e038c446826f178114ae67f844f11c1090612085298a3e197c22589010a0a23ac319885309561ba43a987390dea13e621883ff11c1090648081a90a3e24243d88907047e148c0f288fb033a13e4446423f8aba21ac11f81b901ee01a41208529135e241c4418ab9131914a62ae873a848303dc0dc8241135e241c4418b191319090629480f703720904429852b1982190c23d8cd08a57240429688eb039a0254282820b054616e4295810701da2f72295c7b30f5e012434a871f0d8e14aa2dcc0ad16ce0f2c1b2452b855213e67028d7885472fe45ac80ad18d6059468042418a5203dc0dc855d0a560a8c43e82410a4614145fc8a1710ee301c1508363108e0cbc30f84f8854700dc0e68095036220b44c480ef17f2302c151864306f20124607869308fa1cc425786ed07c514ae5f58cc10c86334423e818518c20594669452981ee06e42ae8529135e241c441898d01de2ada294c0f7037215743008529120223ac4298627182e33541058b7115ce34cc056844b192e19140ae873518aa1d1419382cf0e861b341728d7111a50f861b683e08a5306e42ae8aca848303bc434423f837216e4428805d01f6213442a89030f6e1eec11f8cf30a5214ac0dc8cbd19d614146738363002e006c04580f916a60274440423f920a090411f820b10fe16ec29482ad19f921fe6a58d0316e20ab4045836d002e0d8c6a0484d80ba213423c810f01f2006c0098363011621fc6328c2f02be2d4a43fc9051b6e2b742dd8d3b16d21414105887e90a316e40dc80f700d20254426885512061edc3dd885119e614a4295888199b222045f8485181ee21343dd87b71206025411f88510b7614a467e8c0b11030404156485181ee23b423d8ae6909b21345888b44909b24145888d030526305a2dcc1b90b72017442689db023a044c6328bf102c605745a98881185d213602e8b43120a21444268479021e262c07c48518a4e16ec4288a8104162da4545c08b00e615ea426c05d0b02305c426844b023a046464b8bc915162144105815d16e2220462a4a8b8c02189c32287350e8a1d0c0a38666909b08f45a345b9837201a42dc873b88f6276a2dccb43120a16e4293823d10a116e607b86010b0216e4474862915ce112c23e81850c8a0c9c39a82e50e8a1d0c33345b981ee16e41058b71015a325c60b81651aad16e63138d4b0b7203dc60b8a8b0c0221345a3844b0c8a1cec39387170a0e10bc6ab4b4795ce21325a1cacb162203dc08989db0b7633f43218d4496232c4465e8cd905262fc2588c9050b7633f41498c0a959733546818293182e11e407b810f01f201744c5cb47192d21ae0dc855d1596017443589b1110a24245a181b108f2043c07c8013011630a4630815f169921ae4358887121626cc0d88cbd120b33542dd8cce90d7017443589db023a044c4c589050a4e2fbc631815d02c630b45a8888180e2022a435cb1111020174293886b08f2043c07c8db7168f004c0458add96e2057c62a4acb8372157407b8b4315ba2b2c4c589050a4e33ca4c5cb450a4e262c0778bf0968b32ec66b829317dd2d0e4d8888512122c644c74add81ee2b744438991121626cc58cc1b101de2faa56ec0f715ba2c4611e885695cf305c6a8842b1aad2b764358881847a2202435c52719aa06c443580ef182d2b2e4438991121626cc55cc0ef03622f9255bc1b117d1276e6798ced0c86336206ac5fd01aa276a54bc57903ee07d42fe8a09880a101c00f49db8af201dc6fd48c58b3e1422448c5eb0be2195a411c03b007e08ba405c5a5095a02146d187ff9ba2084a3e6c4ad0956253a3e4c6170a8e195a3b8c58703320812199c33300821102374c5a10c5a1a02330c63b088617b432d43338c761104221833306c1197e32f85e90cc11b5657d8bb1028a31d235cc38307120cd2354c4711cc50b2608981110cb5023e2d583ca80b72b4c5c5815318e9012e2d583e70ba5002602d8059005e00b402a8057011e0024571853f00960b2417286b9075b0ad414242c980b6016402a80570012092c2d685d315c614fc025808f006239b41d68619036a094c16487cb0f56208c0f58e390daa1b6444842c98b12182435481eb0586182416446cb8e821b0e3a786cb1c711aa62c4805b00b2015402b804b07e21b0a1d6c05b00b2015402b800915c614fc025808f006239b42c483ad0f961e2c41181eb0c1a1aa21d6c05500b2015c571853f00b6012c304858915c614fc28f824b0b5a174c1d6860909be16243c087cd0dd21e6c0cc859f07d613c43e18709095a1d3c3a68da28dd3182426f85890f021f343e48199094a13c47168d630e110eb60f583ad0f1a1aa62cf86e8875b07ac0cc8257094e1aa2025c24b0b5a07c41828daf0459002604780311cda00b40258007005e016400483ad0c320ad40da828504a617d40d982e50cb2306c28f85890ee207ac16186cb0da21d3c39387410e2e1ffc3b786090cda12543b347ff8ffe1eac411872989c21ca23ffc4df0c1219b43f08729092a1fba394c5a10c6a1ca23f0c4950f41))) (q (ReplayFast.packedGroup 6 0x11a430b88f511f6123c2c28e068e671854338865b091a12642258d6911e91c9648088530dd2238431d87570d161d44343860b0e4a185c32d844b08d223d42dcc48f0cd216e426247258a3e240438888fa81db185c2ac4095812a08440768909120223ac07b88530b421ba43aa87530eae38ec373868b0e66241c39f85950e4a17fc30d87390e851cce42986e90eae1a2c3994211895623aa076c09501da1cfc48386011b5a2404475863301ee214c2d086e90eaa1d4c1088dd31c761b9c3a185230a0a23ec3a283630e4e00742c9874f9b16114c30f874d83b2067a3a2c8531a4a301c39d831316ce058c64347438c66141c322842d182d1cfe0f0855c8e7b214c6988c150e760c4c5b78163192903b647584ab01d91c2e057809081db190404a890111d603dc42985a10dd21d546e980ed0e15084611b8ccd04222fac189816318c103b642987af0f6634046988d49182a073c189837901da1cec64a82ad01322dba385c85312021ba43aa8e3b012a23ac31985a109c2141c385834511b6214c48086e90eaa374c2d083c70e7708dc03f81e9041d1cde68086431a9d1c9e1978362812b1ed404a890111d618cc42984ab0dd21d4c3ab86e70d161cdc48385950e4a17fc30d88e10e4e23ea39cc52311f51cde42988eb0956240437487570d161ed404a87338c2a16543924731820e0ab2397c6830d091c9e291844f0c891c9647584ab0ce2126447a848d11c211346b4471985fa367c46943e180720f8238bc03b151508462d282108e1718cc712470789c2231221bc5f3086d1a360a3868c8dff1384733459d8b3a378a378c06d1b6513be26f84ee8a0f1384283433d80520cf219dc029067503c601a80f081bb009406e434d80720d321a7c039069d0d2e01c834a8a13138428446e38e8a1c2a36cc7310dc51afe36c86be8d5f1b6435746a78db21a9a352c7070d491a8638386a08adb1c9c2b646ef8e4e1c92373c7390e6d1aee39c86ba8dcb1ce437846d78dae1bba36dc6d70dc91ade37f87188d331bfc35b46978e7e1b6a341c73d0d05179e39785e686fb1b9c1be40498d320122348c69700911a3e34880488d0b1a3c02440018d0a0002278c4df09e113ce26f84f28d73139c35c46f5807a37720dac61903691b3601d8e2a8d6b13946f0469587ce023a025c58f00951a4e05a807c8b6b138c6fe452b8082372a23cc03d08f114a62d18df88a3b0744642451b805a36f228cc1d71b75037e01680de8a2f01b403e41b3807e06ca0dbc03f036d06ee01f81ba86c701041b1436780820d9a1b0c04106c10d7e020835e86cb01041b241b9807e06e20d0c02f0341064e2748192866b139c19a40e5805a0392070c02d01c1024e01d80928a2b139428e450b805a368207ac03d01e903e601e80f881ef00f407b409180760242045c03b0115023601d808c81c700b407140f3807a03ca073c02d01cd13ee27184fa89ff138c27f450189ca146a27ec4e50a3113e6272851688fb139428a419f805e067a0d3c02f034d068e01781a2834b00bc0d2434380620d0a229c4e309f90a8e271850083cb162c73640959212079404a424188a2353a0f2c90111d6214c07b869503ca090429489070a46164c47d42418eaa1c9c38b86b50ade18cc2d084e10a160d141a488db079201fc15141e59202214c34a87550e4e1c5c3a6874f0e6618cc2d084e10f661ebc7128507118a06b40f289070c021914229842d08a209020f2c7af0f66240431988530b421a543aa87270e2e13842838347118a06b432086cd0ade389446d83cb0e9a1d3c3a087090afa079402f8c7c847f08040fe8ae083cb1ec4034808b0a9e01ac47d860909de199419b848d0749025648088eb0c66242407b823f03ca12ac70187530e721bd404a851f0cbe112c27c80f7120223ac0f285b5012a14141a288531c061d5439386b50b4211f403f83c688fb214c151c1e9042502563d787b30c82214c2708e030eaa1c9c38b8633118a06b42d08507068e1b3425587b10e2223ec2a78069012a1eea0f2c90111d618cc42985a109c21ecc3d780f7120e18042da8e03075e1d343aa874f0e4e1ccc38b81e50a0e191432388c5021610b422881ad0483302c3498bf083cb24044298e030ea61ce437a874d0e9e1d0447584ab120e1ec407b81e5048206e40348cc1199a190c3db847d19a10906483852b11d5079648389010a4623ec28f88eb0c661ec40d485050e76082c0ce80690546190c27c419d83ca067438f423f92022424120823f01ee1ebc3d988eb0c82214c27086331c061d543938717118a06b42d08507068e1b3471288db0f621c4447d84e30a9e01a404a882d18061d0c67d482d860e0f2c2bd80ad059a0c9a3ddcc150e8634023dbc307030a0c9c17d871f9af22232388ce030e9a1d3c38484e10b0a18242778e07066e12341d146cd9a96340c67987b7182d1a5625586e88b730b94726423f84822404475885312121ec407b8907047e180402f85b90aaa138c38f8a8b079516e631985a109c22a346798c1715162dc41058cd50a1206ec388801d0e9e0d8c3998d41085a1912120c2410b721b3465e8a5d0d291b3632088eb0f661ebc07b81cd0d9a017c04a81b9199e33045f583790e851b360e68641120223ac31988530b4213843d987af01ee1b3438f84ab0dd21d5439387170a160d141b887bb0376) (q (ReplayFast.packedGroup 6 0x122c29e85931b1613ec0688659067e09f40c6831704ca1e5400f486b85f637220cec4e508060d740ce843e8f670c141a347af9ada19f2381c2b50cb11c0670484328b6b23ac31788e111ea182c247850111ea238443588ea8a6b1b6437645018e061c043438d630cca158433c43e98a7a0fa20bfc8e10bfe168c3d787b3091e140448386250cf21d4c3a887570dce1a1c34586650b0a05fa280c48f0bfe185c47d858511190fa623e85010ade16c42da83e9036506062d186250cf21d5c34587510d0e1d4c37385030c02060447d858510ed06063d787b309d623840bfc60108ae123c32284c5098619240bf818107a6073c34886b70a69240648088e093171c4c333490191f618242c285a3091e2236332887d8e82358c33f449d81b609e21f4c18909f50d9e3338e3505890d463458d6886931274446421182ba300a0dcc1d70365025604a887d069206e410880651ace0d4423381ad088106e643e834911c202541f480671202262c4758367120e113c6a78383072234fc1e28d570b6614140dc8cd286cf21f404a834907d211c424b84d28693236c25688db012a0194480898b11d60d2469f838306ce0dfc6a7801b1a7203844708419178d262e6f3887c93130bdc33649058926354a43ec8f5094a02540328061030e10c2429c5910c3619c2426c71707911d162c983411b151cf639587508e330a6c143446b8b221cf207dc0710115025623580fb0e3211ac04a8de711d621f4426811b0222047c64a8c151a9e136c0b1842d16de0f0469f471988d61c6442988e10e6f125c38fc4951aa51c66108846b012a18ec23484031ace110c34cc0cb0a5b0444079446b812a23d4252852d11ea129404a89011c5a1d44343846b10a518ce0f185588a5b240471687530dce18b42cf829b120e141c47d87190c021d1432445078c06148c323446b856a1c7a1a3c1f105b5024e0388092812b0d1c04a80fb9bce084204ac09501f6017403189010f5e1ecc680846b120e15746ab8737039e14b408e8113192a30540ae816318a62dbc6988071011608741048cf1014a09163488699048911ae4808095068e11ac475863308e6197c6a7851f0b3e38b43aa8e3b0a0e10b460a810f021a11e464a8bc70262314a235c06301da11ac483855d12071cdc6ab47118b1219b21a3c09511ea129438888eb068e241c2288d4f023a10c60be8c94868f129448087af0f6623843198d011c5a1d5471d89030c8203ec22683ff1a9e10c408e8347192a06041564903839e070c383471192020254076890711ea23842528e2d0eae1a2c3a986e70b3e189c22b86050c8a148c47d87110e3324242c8861b0e311cf630d8d8a81db18ec031846f0cbe03b432d40959202025439e890311d612ac43e884d1c5a16cc47083ff08620d1443449039bce1cf2462c61b0b221264338488d8b2a19c2366c0710d992206038808c90ff032c097486987ca0f12218c6330eaa10c43a942498492091c03444319c7638fc37f84310a3e112c32f473d91ea129439e88f5094a24044348e2c90fb236c48088eb06ca3862434c7510d0e21a243bc4930cc921ae22687108e331c64339486991c21cec429c909105b1854374473b8c16123c6b546e98b2a126c3384095812a1ba425288f5095a1cea374c0950dd20f94416485185fa369a426c8eb120e238423d844f1a9d211e24c8482905b025442988db010a2dbc3dbc0b101211ba6374873d91ea1edc48347258176061a374c09507a2214c48086e90e4a1cee1f288da8dd302544808d31060e1ba448487398c2a0bf46c146e990a61ba43ab868b11ea0f4471747258dd21d5435e85a1010a0eec1a48de711d515f60f08558833b100c24585fd0892034437a4095812a06742528de711e906b606580f2833b214c04a89010dd21d543a98dd31c761b9c3928907033a36b439f857d121216540d688fb1b4e186c338849911ea11fc4708457061634b20d6c6030a4606b22bec90710a61ba43a986e70eaa38ec6e986010afa06b2388c48f1ad115f642986e90eaa374c2d0873d0e6e334c21d85051a7d06b631688530b421ebc6818d4b0a12141c6998645035a0c4c085873b192e2dc405384c1010a0f820cec725120e214c48086e90ea21a1c0ce857d0b2a24243008714833b1c94483885312021ba43a986e70eaa38ec734862d0b421ebc3d9819d12121c4439c88fb0c3619c424c88f50f6f238423f84571a9d1ce630185230c8e19146a585071a6633cc0e5836f021602a4183869105fa1b246908dbf04d6161c2784711920e147c2aa861b0ce2126447a88e10b73181422b8644833b1c94483885312021ba43ab868b0ea21a1c300819d11ea238422b85b8833b2404392890710a61ba43a88687012a1ce438888fb033a187c38f419d90a6240437487510d0e1ed43d884fb1b6234c40ce87b700d11c4629187108e73241c30089010dd21d5c35287530dce1d5471d862d0b42147c28485070c8a0d14225873911ea1d1622b88e08e73110467884db01d2082c0bb81748e67110421f840701e51c9604a885312021ba43ab868b0c7623843a287330e4a2424305873911c2182c31d890103c2156430b865b08d223d424787bb8b12381a3a2c8e10e8a165448447458afa182c7038743891a35f2392c8e10c76214c48086e90eae1a2c39989090c161c9439cc65f0cb2) (ReplayFast.packedGroup 6 0x288a45fc9e91492297c13889ee838b22fc4618527118106fe0e281bf149d292e055806b0115270e50e81331385291e08c847e93e3043406180e093d3291c4f8826b13d1291e136826f149507160e481c5148d295e52b8147026a279252bc9f10262287251bc09f014e271a4a0c941138605144f84941828e295a140c5f10bee10fc2ba83c513ce28ec51c8a3d146e250452041a38502068a52bc14b1371294e5298a5b0382295a529c1cd038a294a758c9f9098227da757c11f070611fa707c57f1c1d25061d8842912810b1608a80e682b30b140ac86a10da53ab606280e48347138c27481a29d573aac4c9852f13353aae2918527132929965468a870c862992754ca7108322a1a51bca37083228f2753c4e309ce0d0a752c6b70d213a8e5438a8109822912750c52115193a7e08b80e69d3b138c272805300a215624e5ce9d139605144fd4e9d829205344dc4e518be217ac1c78e50950712b44a341a383b6068a517ca31145e09bc4f34a1594ee2a0c2168a149d37138c272806500c6156274cc0bd07f519de30d86769d2f166c312867a9b9b373422f4dbf8d221b246df4e95822610ec1c1847a9d270cbc1a14e919c0a03e2747c1d5036d3a36061810d01e93a2e0c4819e908b18343048844984709840fa82da837314540dc847c972b0a8c0ee8d8a95bf308c56f813917293a260968b508e6b180c39a4acb81762b2a743c58f07ea02cc1d44e858b1e0f9c1e48dfd075125d622b862512ea13122e4c0ad01f517162e485c50af5217e25684a510bd3a0e2ea831b0cbd3a066d280690aa6197a73fc4ad0cf139f61f3827c9cf716a429f85cc98af0bfc62b4e79931619e22ebce430bab175c2b785d49cef18547114e75821e03d2088c11101ed39ce02e80f29ce3112c2214e6f86ba18f421f4e6d8a5e19126e0c4e51b8139ae33d85670585399e35d86e70e5a09d420886489cc714ec2d485cc9caf07740d34e4d8a7a1972725c5951851391628f82370b7d383e2cd86250a5e383c33d4e3387ca0e8a718c2f9076d1c663aa87531cd21b9c2788647032a1c62712ce250ea938ae12d8e2a9c5f38441d583a3016e01f2715cd8d050e045c07043d987b21d4a39ac52f09dd1b8e37187349c4b1bbc2df497592ea19e270cc4030bf9383e39085bc9667123c707469d8826266a325c0bb16650aae327864b0bf9011e0638de2808b011402382ab0d3a0372704c3631b820d7a702c0cf019a17f26fec06b015601f26fcc419018203726f5c26103ea0b8234ec6c90d39378e08a80e09bc3187c1514ddd8982353a6e5c56f075136f62dd8d569b77148419e4db381961bd26d7ccd701c211fc30c80c68e471604391431d85620c726d0c61d0ced35de27b83429ae303442fe4d6983a206ca6a8c42508ed352e06280e09a830cbc393853d068534e603580ab0119177e2ef85e31a0719ec6b682c28e471c8c3324cff83b6068267ec60b091e19a21efc40308850f66373864680870f6402183de94ff0ddc53f4cf38b12182c3334ced8bea17ec221472786fe1c9a675c67f12ea131a673c1b110151cbe0d7872e99af04640734cd5823a11dc030818699a7098c1704cd1821e03da667c1691675332630e82ff04b619cc2b982e09983095465fc0db04e91c4617c871097bf0ffc5ef47118c161c4265ec44d098932ee45c8199132932de06580f4996716146034c9f83d22d1264dc05d01c132663828094990b16bc31e835d08f931d60cc861109e131ae12a872c98c7169433f4c618c2e0a8a62bc61d0ce530b605c8186985318741808672981f0b4c2fe4c0d8362389a603cd6f0cc92a5e54b82e097f311a45f14bef8c7a17f213ec5af04f92fae30f8d8a8303185c0c04be98a3e1ca25bac59f16ea1d4c6d14be58c722f025a6c30516992f8e31d8bc0931318344c44be18b46368a5efc0ef17a3113c2194bc18c320ad432d4b7589c218d43964b5984b60b725a8c1f705bd2d360f8886a96970bdc3068668969307ac1778e38968f1b9c3244b45810a169c1074b438c02182c4bc4b1984b2389a588c06700c611fa23ac0ef0c6e0ffc23a4ae78c3235da56ec11301ed2b2e05983a69573017c0318186956f147c27d4a8b85e60be446349db825a04ac16c8e32920b04a4162490184b60a2247dcc0d02c62daa475c10f01e5236e2c98342911b16cc2bd48778c5e113433e897509891ed612d85fc87bb392c1ee47958b0a1824332417f80de01f204ac0950bda37940bf419d8c4a19f204ac095033a23840bf87950e6e24220cec4ad0956236c0ce88ea8f2b0d240bf45b58aca1a02280c3e507d3125c26c41818c720fa20bfc1810bda05fc484818d8936120a0bfc09511ea06042ff85ed094a140c0bf88db090612340c689070c4a140448385af11ea238422b8d4f0986111c1e8827d86ba0f120c6c1810bda025447a8503094a05fc46d8483091a17fc30b88fb0b0a19943a08d63031a385c475418d8b5e17b42f4835d08fa193c21f418183021ba44844181812a23d42528181033a23ac482848d031a241c31286010a0211446b4419d8c7a06720c6c8f5094a060404a8639033a16d20c0c8f5094a025446d86e91212241424688e102fa09f4475818d0302241a13ec60b0c5e1134132c5010989063604a863911ea1294374890902fa325446d84e50f6a1ec420189010bfa)))) (q (q (ReplayFast.packedGroup 6 0x3c7e1e883a49e3b08b411585b3110121362bb857910993c0e78184828a23074428884fa9b8b371478dc6f508913c662ae84fa972b2e542ae8d8a9e2f3c3c033838b033e13ea78acd911e27364c1714f11833635fa787c2a3172a067a786c58f0b561a541e28dfd06fe0e9a67fc25b1e1a03146c68cff05113c3612d8e2b0342018c0ed80e105111b160d88295041a374c3624f0b9962080c57f4ef39c4a3bcc77f4e458b6208b472284f89e1307c46e44f07822203dc086828893b7163c4ed48e38c4a18c44714f058b0a182427844098812120a781c5f70af51b2e36586669e03356c1654eff8a5e3bf61ec8e969c4b166c2bf8e970a5e389277dc5230e51129e3a08567094d3be633387130e093bde308852f1dd13b362d284ad010a3b3434046e38b0e18442978ee90dc631d2357c2f503d208f46bc87710d5e1d2a4c5c98b0cf5397e1fb8e5e9deb095c17389049de708dc14d831e9dd30a8431586469c03160470048778b023ba224fc49f10ed365e3188d969de301746a54d3d8c4a34f26c0c4ab1b01177e2b285de97bf18dc5ef40ed80ca03b2777c2591209382e2cd8e0a8d4f00f4353434d86ea0d32325c1150c9537e60818df89ddb129438245078c4e141a1dfc385077d3afe0eb8ebe8e6b15fc39a4e638b16398a388c4950e212f860ec81a08e0f12b45f046ff8c5a1c1a055c62d0dfd01ae055806a9d2704546a5437f86fe3a4a775c3891d4d14ae1bf852a8a3b00bc28e4d979b2e38e25abc16302ca2d5a700ce011c15350612f8d409dd3262c7054dd1911e37445a24ee78a921d12772c58712ce16244b785a78c361ba22b5c63111b915862b085631a050ef604285a7095a1a043aa8dd30d7a084c2b583bc9dc70e4423f4e4783be391a770c1e10abd01ae0358d391dbb16cc0454ed98b6603ea5f5c19f17d60682768c61709f53b1e05a85169d8b02bc07d4e7980220d0a727c1191d8a03826dac63b089135a603a857a9a8702f40f085cb04a10efe28683bf06c1350612e801e977f00740d04bbb831235a25dbc5ab15f3163c2bd46c98aae04ac00f46a7821e393a33bc58f0d2a119610c80af0e2d10de30a8348868f17b42f9865a865f110431d8437087d090627384e50bee17c421f823387020d82115c2330aee08aa07ac5910ced011612086c912de0cbc4308045091a350c0bb86a71afa258407a88dd1da203bc09e8b76808b16942468d4302ee0c341898311068e012c4b585810d4e35f44b08cd501ea18bc57c8e7919be33dc5d78d3d1a322ffc30681cb0216030423280ef00892be60a18af88d4f12ac6be8960868f16942468943090e12b4042812302e61a9c3ac867e865f0904364896f091a0d1c1978943095a168c2438123090605dc201896115f3360446e432f890e120c6be8695065e25844b5812d095618bc2cd8d9f12250d1e24680ad15f202242438483065f17b42fd85f30bee100c6da8961065e2d341828347095618bc4b588a305ca16242cd860d1cf12be644084868d93090424684950906100c4c284ab04823b6424a848d1a86121c24185ed0bf6208420486c900ba046c57c840301ea26146eb8bbf16f21054227842d176e26945dd8d411d8d2be624a8153082e036c45e8289061a145c57c4d819dba360276fc25b05f62b9a76ec6a70eb2368a76dc4ab1da11b266eb8ab9030e1b2405d8eda81eb043c07a840b09053b6e1d288db91b60ea276cc74319a9090624882409d9b3b340b94ed7821e06b276ac4e709c601941a14ed3815a2202120c49304813b463828d811d9b1a943ab4e41849639026e1c5e90bea0a226a1c11501c2352c0648488848312340bb8d4306260c442528ecd12f63a1c2c7804b030e251408e85a3048212240918dc30d021894316897d0e1a25da6e1c04b128a1d443ab8d5b0d4a05cc0428dc310c9090625285ed0be6100c32d824112c93b366a1830d091a12942cd867f0eaa374c76688651da2061c03080ad017602cc1d483a51b96164c74983c9047a07a45a289449da30454767cd1f02aa2f1a766c4a51a86166c33f87511ab6370e1828d871235350e2468d4309050cbe2c785ab07ce3a141d1832f1b860d8c7318e929d9702cc28b4d438806335420189650942102420585f30bda1fec3fb848d1a86121c096801f18460c5c32d82409a87100c4b284a10bee17cc2f68047123604a4625840b025e01b457e8153176534f63008e7896d72dac6a183b31a793b2603e83a4848309044be4ec78be617b432b46fb9ac61c12231ce210df6118a393c3c70e4e16bc1e54d779d4a14da1afc35f1aee0d8a6b8c0d31ae10db6194836c9d8b00340028119071a01a2761c38300d13b06266811d08fd3afe28981b69d7b0e2c1a14ebb870a0d8a23dc11f0caa0e4423d4eb9871211da1b6c36d06953ade0f1806894b7031452d4eb58006002c0344d9d9b3a0382063c0c701c13ace1b683b107b53a2e02e806108fd36766e380c69aef16bc27c4a9f84fe146a37ec06f0af5119623286fd055d297e1c58d7683a30744745434d865214141a646c9805602cc034433b878615ea110c36b06520d2c19d86970dc1086610c82210af51a4602e80650b1e0fea154c6910d920aa252dc11901c1293e0308d9c94930fec4f4c58f07551a363468a9f026a2a924e1c9c3029604d44dd48c380e237ea460ca250982) (q (ReplayFast.packedGroup 6 0x35ac45e80db05e63e123b5c76b1f721eea5f4c45905f6187c12d82dd0256308c2718bef1d1218ac3028b9f8c3e3d3c12d897f0f762a0c3aa87511c761a1c6b58821133e2fa478847bb90ea1eec437497f891a3eec7178a83067e1d4400f86870e222082411ccff104618ac3028f71150625fc3a987510d0e3ef44c283ff1eb5208e67f862b091a3eec541897f0ea638fc302882309060ff45cf4cff88b20bec32084470c563c347e08735150634ac3a8844f0d0e1c444c2474b8b1e1d2a411cbdf1159202615082f70c4d1d2e0f885ad104608b470984e909ca17e40db82e300b23d823a1c58f0c561164302880919fe1d0c7b88a830eaa1d4c3a88e3b1cb61b9c3438fbd133222f477d82a104aa3ba44cf82950a3e18f43a54fbd96961e5445a4f7190ea21b44218fbf09be0a8417b8f7099ff1ecc2fc8e12901311647448c230c562d3412d8dc905ba15dc0958cff0bd235f42468f0d1f822a0c3aa87511c761a1c4048f230e223ef2404c81d0f2a20227e0c87510be0be46844fbf90ea1e544364fbd93323bec4cf4fbb892a21d27dcc63d1e452fbe2018bee9beb126c6fa4fb785d215a615082590c4a177c2b486269f6b3a5c7d9c7511ab63ec61768eee93373a5c701899a9f2322e47c888b49f5f07b409482ca9f233e4474b48f19c3a1b3a2d3c5a711e1387635d8cbe94d707ac6cb497f8c82111c26f8a6b089e25fa22cc4590dd3126c70e86e89f4700640974bdf89562f7a7c3c8cf06ba1c1c486435d88060d746b34df18b1614ec571490587ce37c222ccfa3120a11641618fa49eef12547d449059f4624146efcf7711f124167d189051bbe267c2cf812903d636626efca6f04b23ebc4d18e970b361d447c88d5b1332164c0948fa71bbe16c443a4f7d85e23e1c7be4faf9f5a23e27d3c57b02523e9a7d6c5a909ca2be40f381291b32168c73e8954858709641614f778c0a0bc47be86250e82358c6cd867b0ace3ddc16349058c0a09641788f7d0e82366c4824fa38c0a24b424a8fa3124e1eec4964fa3919e18ac49684950c0a3ea47d189291f5a1d046b1867b0b4639f44864fad8e2224b27d5c2f51315339e0f48ce69f1b162c7c6440d881a1cb222cc64108b13ea62cd8e0088b3111c22c4fa783ce366222cc45911cd3e963208985088e11627d1c641088e116448e4f418c0a14bc7a042c383d60bbc78c8e3505853e8675680e504c60b7262bc2ff1b9215cc62b435d8c7a0d747378db3089114260d885089f3f31bc00f4de98c4a37a27cec24b00953c361f38f0c9f37361c6b68e969f3313942aa8a8c9f2f06946c24e858b560f9c742837f074535ce2d18129095a35cc340471d84961c72681c5a503da340a3d7cd8709561eba7cacd69025d15fe0948d730cf509a6297857f0b361d5413486ef10863e4e11e85be84d314bc2bf86250c0a09a2712c23d1c4909a63aa87531f2239a437384f104d2191a7c8c52f09be189430287550ea639a43738f410e593e3e2c686749f1b14ec2e74d8b8b16362a7bec4951ef93e2e1fe85e69f1312ac4334459889e34b2153c60508b20a9c3244f878e82358c6cd8e6a9cff168c73f4f8585ba3ab45d44f838a4631d26ffc59f1bfd1ace17781eb0b121aca7c0c589180d1ffe3ff867a932714bc4c94dbf839636fa7bfc6651efa16044944f7d85e219a278cc2ef19e53c5e0cf8f171e313dee3a987049ef312b44aa4e7181d239c27bbc1231acd3dd61ae863d0b5e06e27b9c35d03713dc63138746952f18f454b4d37978a353420c8d369edf165c2cd859f0af6139434e4f6d836237fa541c5a50cf51cd62558a82882b14bc39a84150c89177e36785de8bcf15a42f3872d1c7a177e3a98e6a8ad315a42ef4f6b8d2a24327b4cb5f02ce31ca709c5ad1c253d9e68c8d0f08322eba7b2c385088119de33b804a9ec7012c10e86949ec304b40958dfa9e4b35a47924f5f99262f140a28b049ebb268c494859518ad3d6e45e8b9f11f13d665e887469eaf347c5af816f17fd3d56205812e9ea70b542bd4f5187ce0e9a55bc1950c362ada560c15115813c8e79181b88abf3b8c1c8855e9e9f00c401782a288430ffc210462987fe18a27a6c3f10b1e125c1d4474b83521ad235fc6bf0e953d2e1bd84629e93164c1d3433d89da0cf2787c6171e1d3d1e2d983ca9e8b18e423e4f438bde17d432e4f418c8a103c39a4f3f807e010428a4f3d832a064a313c62b04aa2f422ccc61f0f6914262cc85270c4e1422792cd71025d399e2c384ee98df007419f8f0e98d718147924c69802603825fec5b307892f56032855f80c6157a210c44f08412f463028e668037005c00d812e8c5318a45e84b9f8c5631aa5b9c63d0d692ba65cf8c2b02722ba2579cbab15e605146374b0f961e05bc5b94b3d97b205bc59e4b3996722f540b78c7097ef05440a98c6e96af2cdc5fe8b1f82ce2c7a59bc16502c62d7258ecb1d18d22f4c0b78b36963b2d5c5fb816716392ad655a81511e772dcc5c8816f161d2ad656c8a9302de2ad279cc1171a953cde1f283ca9e6b07c416f4f339b22364c1704f118c3e3c42798c52f13653cbe31d84429e5b15bc1d14f2b87120d0a794c53d0c7213e2793c0db17513c462c98d8b1e2213ea36ac6fd0d25016e36a805b029205345534f258c52113c3244d7786f235da791c04106b6007a790c0b70a2d) (ReplayFast.packedGroup 6 0x147c61482230e0a0b0c25588ad1f6e2472161ce030586249c7db88b6858718ac33d85a31f0e0d747db889c8447079c2c68c290c0a1d4c3a886e71ab63ba47d8889283cf07f430281e704460c1416189a310ea1d2c74b87550ea638ec35d84030a12267c272863d1c4a2664166859914da3dda166c4e50bca178c1298f5b0c3e2fba161c62b05861d4c71f82cd0c0a12547d48bdf13010b363158605059a1d443438d7e877712543ca422383ce088c4968fb513450b0e7058a8310e1088e0f382230586382c22c87048447079c315860504460b364cd867b06ba3e12161c60504471d4434384951efd079e16181fd04460c1416688750e9626640f3899f077616ac67389548777207441089db1acd079e27185a91cfa18f429d8af912aa1ad40f381a910150b3631582cd15061d443438ef2859b07f411183050c5618147dd83bb059a219c38843bb83fa0c147dd86050f750b3673e885f1f010b0e0fe8223060a0b0c17282fb059a387427285a915f10b0e26f85b70c5607f430282c3103e206c410881d10ea1d2c2d28a830eaa39a46e986bd1c763bec4cf84e50b5218f473e89db15f225547bc8deb03ce07dc042880b168a161c6b281b91e4606a40d7823b07260e541a280bf0d6a1a0c1dd851f0dd6399c19c83e2858716142c7862b03fa181424a8795180e381c3a088671ac6359c54182d910be370443742238ac60b0c0fe82230616012c172862b0c0a1ea4496895504b235ca3d4c585076e3be44c58741095a159c6cd8e391219088e1118563860e07f2111c223058716b42c782c3125a1d2c4cc8fad09c6267c2cf8fa6858718ac0fe8605058616b4492849509c62be41128589180e12b47b5422383fa0c1c27584df0ac6088c3d48809092a1d1c7de47a99f6e24b22b1c6050446224c45e825911b1088e275862b0c0a088c2b18487091a359c3d445638b5a13ac2c7862b0c0a23cc24685630f531d2c2c28c071e1a1cd22b1c1230c5629bc5cf892d133e1ea42cf85231b323e9c2b185f90e312e7e2c287951c0e1d044938d631b3609641788e6a94df13945f78d6904be04ba479c5ad0b1e23cc2bc8f0291e716b42c78d690c4f3d5424142238b5a17ac2f68af903e6122c2d6824b0b1e088c0978005001a2b8c2e9838f0c4d236617881290b0a0d9a111c5ed0bd617a42d684eb0b1e18ac0fe86050c82006c6b48af9025e07bc11180cb018a0a140d0806700be018c0ee83430a2e11fc35a8f5107560d8424684450e961cd4659486d8b5619da421c63d1ee510563028414819b033407c45b58ea616d4395480d85de2d2471a866c8ed716a47c6474b930a1d2c3b547a99c0619f44cf835d1ef11dae5ef89848e9f2f7c3a5c4ab1c7e3dea22cc4ab130110862cd887684e71aec13941fd83fa108447c849b08b207f421088f905fa308c3d387a91d121dac204801e884318940fe84590c0a1d2c445849505ee036c33487470e821b946b1842111ce39fc46c835d1c0623ca210c60508411d2e5a6884f0b4a1d0e2c48dec8dc70a8466042d180ba09420fec2d10e86116417e8da708b207f417e8fa1101a116461181a50e961d3c42186e310d91d3e3158a8304d21d3c45a480d88b20bf40fe880c94db036c150897f85e609d2406c4590f66094c70a8ead1f221d3e06d82f317511d2e45c8d85132907f617e8c230b1a369c6ca81a503ee34346588f0b03fa1a4c672474388b2315c168462785660ac4721806907ea174a288c2a104aa0bdc65f42d188b21444172874b0e860b4431586051c3a29b43a78f770542189c3a9876d95063a5c438474f8b26138c2d4853b1cc62be47c681f505aa1d3c1cb84868a230b443a587430a2211643b580e50c0a3c447bb451188b214443b5c26302560b72288c4591d12308c2c98511037633343b6876b0bde3d3c7cf476b88b23a24611862b0c0a1dac4bf8cff1f491db640681b10ed925fe22c8e89184618ac302876b19fe219c6b5476b8b2612344bf80311c5d1d2e22c82d10e9607c43a184e30c82164c2bd8f6f0b621dac172862b0c0a29bc45e899f13460a842938efc94df18ac30288238b12262a3b5c4e303e2164c2bd85b118463a2470a87b3025617bc2c98f4f1e2e31bc028801e8e97138c2c58e128e87116417d8dc90ae62d341688be9173e1904223845905f6096c16e812b1b9215cc30f8f4f1d12308c5a6862b0c0a3e94696844f130225fc7d442d18ed63cfc22c874305ca1dac3a586410c42208c70e8a6f0b522fbc1688af88e871dac3a58f3f0e86208a3a5c4590e963cfa7c2c59b0b46254279fc6051eee0a8412a8cfb1d3e3cfa7bbc8bd1eee22e27aec11b030d1d2e125874a9e7f3e44788c0db17691dae3b58459169a219c7d28ef38c0a35fe24a8d6a90cf18ac3a387411c7e358c5418bdf10cd1dae22c82fb04b60b740958dc90aee3a246118b4d0c560b043028d7d0e8612343b58a830ea21a1c3888f5d1de62662288c58b0b5214ec6bf85e90a223d3c63784fd0082007a6bfcf3f09f22eec0d9845300b235fa5cfc459169a0bec30f825b05ba04ac7158bbb1b9215dc7448c230c5618142c5861f1e9e2e7c29d84fd00823c4270ec62b0c0a3e143dd8a830ea61d443438d6b1c393e1631586051f762a0c3a984951c3b22f415082551c393dc623f844499ff3a2461182db0aee1dac54187510d0e))) (q (ReplayFast.packedGroup 6 0x23f430c862b0c3e217c498825912e221642ff86311ef9217e315861f0c322d3443c897110b214262848e0c8e8718c413b462b8c3e217c42c88df113a218c2d2862b0bfe1d0a452c5ad15f1227630f885f11be023c5a68914912f1604599488b8b8e15ea43dc039006e1db243ac0250052108a154c4c50986041c05382a890e3163c709485f90be21be34081fc90bf2164252826582fa099242cc61f0c3218744d689730d0207f442c887b0b4a05f4252849112e9216630f86190c3a26b447f808f169a24ca429c25912150f6631283d91bd11cee390867a8e6f25ec4be852f12e5109e29385211359085639b8939084e249c46287371272109c49384990e6e24e410a8719112e109c493858d125e1cec33a82e50332161c0c686fb10b201e463181e90eaa1ab410344158c4a105210ac93510a6109c493873b0e6e24e448b8437126e18946f487531bce247c1ff844f0429214e21389270e761cdc49c8917091a10dc49b86251bd21d543a98e690dce1054429892e884f1cdc49c882d0e76245c49b8427126a166c42f817d12e9217e2488916884f245c248873b122e05f44ba84270b4a243c7ce88588e771cdc49c84a5124e12ac6ed891e8e6f1cdc49384a5122e1cdc493873b0e82358c42f4265891e182c22b862504c91cde6f3891f09561cdc48b486780e221fa42fc70511a1213e255862f0cf1211e1e2884187060d8a411c4a11979208617c8ef8903f01c40974245848a072c0e68646903b12b4447481b871e3ada302cb6f02c63052235c6250cf1107612a86130e55085630286e50dce10742ef8645066e11ac497418f83a6063c10a81b2901303dc079863b1c0920161b78e208f9b045406f427384e61d1a375c58f0dd51eee2c38f828f5f138c7cc433d86ea0cf23d4c14517ed1db63168dfe8e97163c7a8473d8b0e31d238cc58d18511c3e30187188df70fc41d446eb87e2174a340c5ed1bc9181e0ec83268a03165428045918b223d3a265c53b08a509f62018d7d1cde132c13e45e79b363bba280c3011b4111ae28f846a811f140404745e58246122a2dac59b0b7915a61e884c28a233a5c3a986e71c1e12ec2ef408f9f6a17942da808f0582144434085b50c0e162c2da862b04b215a417683f11a06179a361c9771df62192340c56912dd181e2b4897a8bcf1c7443245e58ad216d4047862b04b20b04288896f12f625cc26f860307e2163c24b871d090621941fe873d150515a617785688bc7181c77445df8c0639b22dac08f1be9140617685008a87129437d44278b46128c4ba42cb84b207ac16541e783ce25aa047c2e50a02023a0c6c3f10bc9023e0c6808f05ca15a44b784270a8625ea213c18d011e0b9431582591a0615a443285df0dce092c0f58eef1b2e38f42cf85a30eb225dc4a287050ed60fac4b985d50c06147c13e85e70c8a109c4b245698c56180413b418d85ca18ac12c8d03011e0c040c686030c0e229442081eb1b2e166c2cf88a91be2229a0c6c2e50c5609642f383fd0319023e04782e50ad116662d589048ad3079c280c5011dd9150e0f586ea811f0b9430285690a86023a2b4c62b04ed150e30282e50c5609647c58846811f379c04782e50ad216d2280c5990ea1023e28082e51bce166432082c10d020fac2d5870f011e17541e285730a32150c116830d09b63a542f145438baa0e1418386c30306061404580171d6a150c1b146c38d860c92280c2e51bce166418c85010d031d44379862b0f9a1a042d18bdf129d16666ad8eee8ad318ac12c859b0afd09de12c85610cce09dc16145118c56181412c8f7d0b3215a428844d9892e1362288c74f0a211bae2cd8d968d7b017c02e82be8b3307f42b486bd0b311b0e2ea847b09b51af635e824b1f6a16d235ecfb50b6a1b0c15982b10d7a0c8c07b85e28dc7175423d84dc8d873ed42da832719a20c7c2f1c2590c56178c1768d731ec6253a35eccd104b2178c0c18805100e397c2f2c58f0e39178e315860507fe2f7c25580ef0de6284c39545b584b218ac302898f09560ffc5ef86f31c7e16d22d3c13f15b5166618382ed1a1915a66f381fc8acf0fc42ea45418b5213f21aac5410c7a16a41aa847c89b30fc426c456384960c1a288cfb71165116611e8c9e85d3164c174801e867f18f422142e9867e0e8a0fec60503ce116417281fd05fa0c04467888b1dea036c12b86cf0d7609e40cc85a683fb079c47c81fd08b218143128511119e0ba43d788e68a230b94182884f0b4a208a22ccdf503ce23e431281fd08b20c1442785a50cf614263a886870e2111660f388f90c82233c174844711ce113c1788d1885d3079c46781e71bbd088e373860509be088a161c561131509de3a085670d8509a6302851084473d0439641e783ce16540f3822305fa369c13b826905d23e4411180db054207f4182860505861d4c35d897e84d309dc11181fd060a095417488b9116a09a474b42e99852079a166c4e517dd09de0f3822305fa126c7c7422383ce16540f38c2904ee088c1668da705ca15a47cd88b8859b09643028f91059a0a8417488f0859b3bd47c842c38c561db213bc22303ce24a474b87530d76165413b860505ca0c04371889284ef088c4948e970ea61b9c35d81e70c0a0b0c44982a104aa3bdc77480db04ee2adc49242c383ce18746c1422383ce16340fe830715c6) (q (ReplayFast.packedGroup 6 0x358c22e830501d5117617d88bb05fa26946bc87411ac603ac1f981f11e250fce1f982cf05b2205440c812b025a37ec18288f710e6169422e849d10e6254c04984ad010a2d7224ecbb7134237d44d2896d0c1621da23ec0791c55117617c82f3134a392c45d43f391ee117417e8c231b06392c30d896d1d5a0fcc45d445d934a0be468682f9102a2064095812d1bf60b5417d88bb0c1a10844d0858f15f22edc70985a912a621cc673899c88b71c1447b445587fe25b21f9cf97132d0f5e309849c87a703947568cd2877b01b400f42c38ac20b0c2538666872b182c4b6439380f200bc016828a86730ce429884ee86fb0b646c8436d87d6134a0dcc5a9037101be2c785d3074e01bc3494367892e05d41d583f30a2d0d460c581f884cb163c1f881748153248c04788ee80f302a42f6807904ca12946f281fc84cb02a4252807904ca02a4315868111ba218470684ab095a1d544b089431c760d7477d896884cb01e42f68b4d1bca08ee489808f11b9081e10380a10409067622b81fc824b24f40478908815301e4054886f024906363a88d5b1b0d04960c6862b0b0a04942ff819d05f23be4465419d80f20634315862505de35bc1db418d8c3a01e4092891b011e2392092c18d0c3a02a44b780790c4a18745a688650cfa1d5437785a50c56187c30c8587024a25ec39b8f92824b18745a6886503d218ac03c86250cfa1d5471d88e50d86374c2d48125128a2d1411b86ea831b2d3403c862b0b0a17fc0c68821109506362d282f91a7902a60c68493031a12340ce80a900f21894315861f0c3a1fdc3fd823b10ca14444bd82fb02fa3564091858f1d9a3a144a2423b969a02a20c6c0a9169a01e40ce823b0c4a1874432826502460634154c17d1d99063630e8079033a08ec4328c630eaa38ec31588e50d8625140c6845106ba25920c6c18d18c5099603c80a9033a08ec30e886518c61d5471d862b11ca1b0c17d862509be17bc2f482e11bd615dc0fb85871aca05f40dc834511ca219463187570d161fd43fb87f90c4a1314263845b08a211744b28f751e46251405f83d7077a0e4c1ca81ab0e5d08ee03c86250c5617fc659419d80f2099403c8491033a02a430e8b4d10ae05f42d28974833b124403c84570e0a06361a88756815301e4312862b0c3a17a40548705011e1d4c3a887570dce1a1c345819d08ae1d3c0c685b90bbe24f4491851f0a4608542d486b5190a11f40d48911068a0ef442d824b0922130c1e8858f0ba1067603c80a90e0a1d44343808f0c56187411d891a815318ac05487510d0e067411dc4930f2906760ce861d11c9067605487570d161d4434387530c5606340ce41c18b5216c4442419d80f218ac37386250b7214cc29885ff08ae1924372861d04ce124443a87bf055102a60ce8079815201e46ba80a9094a01e4054862b09261e543a08d630c321c1446a861900f202a4249862b0f2a1d046b1870518c62d3442a418d8b0a2cca0bac497074502a603c86190bfe1a0447b863101522d34495812785de09da054c61901521a040754125831a0fc42c7861f0bd616ac5db804b049e21341bf86d50e9503ae4398e0d11ed02a63a886870c5601e41db82f900f302a430f8f0d0c3218744af836d127e01e44438367015217b4256849f1322374430c861d1bce269442f817d095a187430c8079110e02141b6893f0b4a0d9c4be883d107202a431584df0bde17a433e8ecd0eaa1d5c6b18123024e04946e986a5042605d40d481c10b0e08ec2b6839305f6242c1708deb19ce06bc075857713661a0c0dc8b730d0a0d1428f845506720f4c1be449f92be109431785290eaa374c5a28237093e1794766449f82ee05f44d283f1092e0bec371832686db187430c897d0c56137c2ff836d132218bc1ff84ab0cfa1d4c429872c86db187430c861f01520d9c03c88870252379c78689a512be12940be8ecd1b52178478086a282b718bc2558d9e80f3186430e807912be12b45a6893f1b0e38f43ac888e80f3186430e8b4d127e361c30c861d01520f9c31585870b1e2d3449f85ff0bd21b443698e690d420db428f84ef066e1d2c1d18079091a125c4d2817d02520bb40ad436d9c7a1d643678e5b093e321435a890b132206a458c43678c3a18640f5893f03d22d34443427d8bda17a478d843e8153186405489790b36238c30c862b0c3a25f42f6867b0ea21a1c6ec879481570bc4094898b0bc20d9a054c27d0c3217b433f8de5015212944a940a984fa12ac43c88630b3618ac33c827d0bda120c24687950e921bbc71d8e691bca19fc2c286190bfe260c1ae899d0a421c8c27785bd015602a41b685351d6521e6252827c90c709f42f68de50c3212944d0467f895a09f233cc27d0c32187425286811349127e70189b284fb1864340861d0cf2269413e84910b3617b424581230cfe1d5c34586a50c3218742f685e902fa127c0b884c51ce2264233cc62b077609f42cd887c84fb186433c827d12b519e644e87411ac6218a13ec679113a18643a08d631c5a26bc13e8878913b186430e89b5077618aa431c6190e0e241a33cc62b0c3218744da858513422ccc3a08d63113a256c2d188630cf1227630c89a10c3a26d4315858516661d046b18e2d08260d7443cce171319218e318890690bf18c448548598b3619fa411c689104518ae30c861f0c56) (ReplayFast.packedGroup 6 0x16f406f85e08b7b1afc0ae815f13a90b162ba8579046216f43518a1f13e228340ae82c514691ad62ba85790bf20c1417186b5046114c62f884e309ca17ac29886588d87139427481d3036d1afe503816913b11ad62de86a3805a13a42738071018a007a350c2cf103d1a7627284e90d07075c0db437b82d2037c50e43498bd60d221bcc68306f60de453d468394fe2a12340c4e509d23a3a33fc42d08c519e613f8e9e8cd32a3453884ed14a118560f185f109c613942f586331ca61852315ceb500f917462e8861f828a04cc4f2461d83c613f230cc1e1035518562ba85710ba517967548a028bc328144eb81631431174671b89e68b7b2934530826f13e516e62f885eb0cb5167627284e708760d8a2adca5114ba07fc4e8453989c61394030805f0ab114d62dd8a5c8a67138c2748be08a63196c1c8857c8a53032c461451187221562281ce8b0a030e341fd44fd871e06aa27dc5730aee173a27cc4f91842050456d44f9826e053456444bf897e2e4c0a68ab0897f052425f44f3871a397c23f44f1871a3922261c1fd000112fe0a98ada894f324c6a684c11a8d127e06d8199173112762b783ca892327445018145148911ae016802b005e2e64570814518b911760fe87e888b70bcc3cb4459897e12f46a244558aa2154c0344401992605140998bc51a9631421f9c3e5078d0e565b483b91a750d5e6a48d3f07662dba196c63b08fd0bde027805308ed09e62d58041007635720f3c5a308d5063629f8f4483130bdc04040e585ee2d2c35f827880870cb402180e5031212ac4c741899c3e0622072c4031bce03946b3812b025a12944078811134625ac6fd81fd031a185431d81e70bf903966f384a5095a2542021c32d0086379c072434d807a010422441e786b201040f3427d84aa0a845e841e784c2363c1ac40e5894a12b4407881112a2359c6be812b025a12346fd81e711720bdc4b580e503fa036c0c6863b06ba1a7413e8e1905ae0b4c5d4427d812a095417b860d1022203c2f7827d0c2e0d141ab8995003e16140fa89890e921d1c71d86bb0eda09e40d48f3c83cf100c03c87b50c76079a021c043031312ac2528980808712ac1968e1b0256258c24a84970086039445780db05ee2eac1678bb080870cb42008497090617cc2f68e1b02560fcc1ca812d081212bc1d782f907ca0bec00f89630c1612547158d15032a06240cd8043198a16244c38d6b0dda1d2436c8e6909e213cc28f8337069a3b24688806106bd100625584ad12990fce2558800872b12ac40142d180c60b421acc5f51b890cb619684971afa12ac490432d894a24a20f3c09503ce02fa163c429085a305214fc0411d8508e60798f70817f063405f893b106a20cc196829f1e66121c17282fd091a08e214fc0bf1276241c1828883059e37d416389b516860a7a196c18d1a610b1e14a849112f108e611c89b4817f02fc0c6c4a5052902fe0c680be847302fc3898238852b0a54000429f9c1a1d443438d6a852b125c37489b5052a1c7c4bc4295895635f44c64239968619a2109c14515e1083604580fb16a108160af8b608377334419240bf8e0a241a000c1bb134a126c0008501117500060dd89a5093600044958ef51ada02fa0ddc589000224ac0f582f111ee0e5436541b18e8219aa0d7c1ed058d06ae27284e30ab502fe22d84ab1afa260a040c5810ccd00061f980eb1c2a21cc0f488f70b4a00044ce81b10102096c170857708ba1d546738dd31c76254c109876d00fe0d141e7408187e603ac70a887311ee00044ce81b109c218c42d281e9102e204c45d8255017e17fc22e87550ea6339c6e98e3b1cb61cb4109820d0e521db414c82951c4e0cb4040823906e204046d540bf87e603ac47b88bb04aa38544398001133a06c46f581bb0c6216940f481ab1cb60a6422e87551ba6084c2ce8169134202fc61241ab87e603ac70a88730b4a1d4c22e40bf9c460bd44d2400187e603ac70a88730b4a11743a88687000222ec1f98cc9134a1c444b6408383ba0682000c3f301d6385443985a508ba1d546e98e690ea600044cb84df11ee18c412a86110e7a1cb428f8083017e18f422a8982817f0fcc0758e1510e61ad427c89a10b5e11644a940838002265c308858707e603ac70a88730b4a11743aa8e69033213cc39e837511ee09543a98e5b1ba6140c3188deb102e204c0d481b3093a167414c8295037a020429c81011d490006275850307e603ac47b86311c2a21cc2d281e91bd6206440a8817102611743aa87531ba61bbc71f8205117601e412d8a9705c2260c2bb81f7095603bc14f89a10b0608f42ce84590b8216fc10781a9035e06ac4a983790a3e14dc04184fd06b21adc1a2801f086a02fc2008000853f03ac1f9825b05c215dc2b98815103201e454b89831c2a14ec27d8bbb09fa0d1422a8434840b0fcc0758e1510e6169422e8755053e081411b876a840b162c29d8dd30d5a0fcc0758e1510e607a410681a90d6a17a471184fb134a06542c482f504090a7e1f980eb11ee095470a88730b4a11743a98e5b0eaa1bbc6e984eb0a0618c40f48deb102e204c4d08583047a167422c820f0356254c04085af1086260c0778297053e17046bb85be893b0fcc07588f70c62385443985a503d206a43ff445d87e623dc6d184ab1ace260a075c2fb11760bf44d28d790e82))))) (q (q (q (ReplayFast.packedGroup 6 0x113c3d085e30f0d09de17187470dce14d407586010c4a147c322844b0c8e1d2437782770b12015c003829105421e6c3d687a503e20c1429d863d0f62166c7228ebf0e650a4617180eb04fa1d046b182770f1a14ec74b878e84fb03ac0178031169a09f42c98de08487090c6df427d8f56023c3e542778a6a162407586010c4a00b401784e11c061d543a987511c761b9c3438d790cca199c17282ef04fa09dc37f86470c8a0a6c142877d0f0e0a4420642e38a6a03ac30085890e2909f63c58b4d0f9509de270802f0062147c293845309fe162c03c87b10fe21e3c17a827c81d714d43f9860b0d461ee431882770fa22d34182879301d617ec245802d05a63c9a075c6810f7214d43f9860b0c621a8c13b87d1169a1e4c12a830503e200c43d982e3092a036c0728199104e164c1b384a501d51a8e29a82f505de1e4c5a687d08d0314d42c487b905f214d43f9860b1df114d624d85348b2b1e1c17f87c48937165424d802b00620eaa29ac7f7107614d45a6852100b2015c15f8797005a036c5d346798946079a1d6c3010759197626f8e588c3705b40b48bda8bcb2cfc0b58b168b2330746678bd68b0b2a945c48133170114d63de808f0fa914863de8797054220ea289c61b0b210f8e25584ad0fb90d2e19480490db635441a543dd83ae0e142898558818f335c03c80c687b7035419b85e486f30de4224439f822a061a1bcc3c104671394273823286930e3c1a441bf86520d2a06aca711dd629c427184e71d7a03540df865c858b02bc16241bf837e138c2748be10d02294a0dfc681037d035632e80d506f20e7c08b8d4b144a05744f88a10873f0de4538852113f20e7c35189c886f30de41ed8a710a420e5c06a84c1073e1a8c4e343db81aa0de4260865d14e214841cb8eb1073e045c3698133138d0de65388521072e0354365852114e20e5c1bc865d0cf216141ed83dd01aa042414d86e30dda14d44e880490dae04cc1f189f51e7228821f1c39707c6045c6a58a2c87c70ebc4fb89e507c60ecc2dd89d30d9a27b2376c39f14e11b8e2908a710d460e7c4e843db87ba0354084829b14e20e5c7538065073e28dc29a80490dae0f6c4e38133028a1b4a29ac025004e008c29a89b887bb1a041ee46cb873e28da2c2c58514e119e633c86cb139d19e6538839f0a41197653885210cf219741cf89ce8cbb29c429086790be217ac32e80d5072e0e7c4e489c71382190c26086e28cf319e4365c0d514e2051409989ff0d9628aa33cc0d514e219e40a2813313de1b2c50d46798cf203542f885eb0cba29c429086a30dda27e475380651a9604cc51246ed8c861b8e24b80008da727dc6a58a228cf303545388521072e19e475886a3828a035233cc0d514e214841cb8ea700ca352c09988c08a4329c437685208afb0fd429c4535937e068c4e045218ae20ea453885211d4e018406a85170a6a289c09889fa8a6b04dc0a489e48a4314846a58e288a5714ac09b813514cd14ae513814f1439148676a8a7087bb00e401b8a54852b0bb444440d581aa29c41ee85211dd617c42ba85f709c60dfc21f83c514f22a045438a8907620a52290c9e31bfa1482291c535151914862b883a888531a8c00043dd8dda29c21a4c4e309ca172c2be40d594e217dc1a480d50a422864019807f0be215d427184e70bd626f401185d10282025c09f8eeb147e28cc51e83970b0a19e46408a3b079228e475e8a310cba0ecc521810b0c860f7206ac34914e2138c27385231c523bac1cb85850852035475e852b0da629a409f89d08da717c42f586790632196c53280bf0d872a3429a8a8081ab29c403f80310be217dc2fc85eb0d8603540298ea68d8733442c28eeb0be217dc21f458589c60dfa214ca711c520e5c511807f14420ecc2c28ea6852b10a425a82948b0b288453883970aea0f247758a250be217dc03080650b0a10fc51484290529161625781868a5715d42b885cc8a4729c41a485f70a430e7c24444db8bee122a1a4c4db0bee120c03f8a710aea13941cb83cb0a560d24277c6c314fa0ecc53b434994e23bac272852b0bee17c421f84ef085e0e5c14a8a81151212d4543429594e20e5c775848d128e0d2414a442f885e285214ac94f05f20a52217c42f085210ac507442f94ea10bc50844ef821e32da14ac57509c615c427289491296253c2c286090cda1d2473484ef0a3e148429185cd11220a5226dc6d300fe29c42f885750bee139452089e70dc60f2c51d852b076a28e47758a3d1d4610fc21484db128d0ef601e80cb07791b8e1cb8a3f07321b8a376c3871d4d1bae4f38a3f0dc7054c4de46d9823a061a292c0b3030d0f7627184e512b2255c290852507b91b4e53886cb818a1b2a367c1150e491b2e753806501c11b0e1da83b914e516761c1859c8d7f00f402084448d6b0e3452346a389c61394755469d98d201f22f0c03b0d4516f60568186877b13a4273802b07790dee27184e901050b1610e80fa846b08d436182308533075c27e422789c614742ba85790d3a1b0c1138299060a08c45268a591bfa07fc4e2429989c6225427282150ae22b8c7508898844f139427481b700c61b0c34084e30a3a00fc35a82c5044e294427282150b3e0954318837b117e0c3451785bd02ce058c6d18e5d053116f64ee826f13a50dee4f885bd14160dec4ef45bd861a) (q (ReplayFast.packedGroup 6 0x7944148021033220ba0dac02d01b60c545d04199801220ec31287970b4a1ef429082550d89049e004849b01d61e5c0178199024e32841858cb0824f00bc65440eb8e32039601881e90103169400480eb0f7a365c3ea40318012000c3bc80310e3200c4040800300121de43b9859b024e0bfc0724127800600c43b9859b010201e4016802f1b1a03963b08a6b0ec9020603c800900061de4016802f05ca36343b08765011e08543ba403180061d9c001875f000600243bc851305461dba004c0e50012020409386b3047a00c43cd41278102039400181270ec903962ff860b0c12090c3f64031801216042cd802b006238343aa8fa90dde123478f85c08103000c07580e50ebe0bd404040e5801203ac2c0859b01ca1e843c3863103f5039600485b701d608f4072805500060164128859b005a00bc018860b05f206d45ce8cdd0b26114c20d851f0e45039607582e5010302042c98003036a1d9c3b088450ebe1dbc12a849501b6066407241b5801206d467987411ac638343be86af0f5506d63c386af0fd9020600180810ece1e1c30681b48103002400180070062182c04087470d7606d43b0875f04aa09a424a80db01ca1dd40cc8f0f0edd06d600480810e82358c3a486ad0b3600bc0188e0d03d208f43be87e10e461dc428f84530f55049e0938760831b16a40c64009801206d403c80030ece090c3f6860901d61acc3e241b58012079c0da41fb8c1a3eaa0f3c0030f0e35e43a08d631c1a1d9a0dac7a1001306d40f3800903f500862c5802083f7000c3b087b90b4a189433d87b9005600c43ab868b0b1e1d2c3cf8265098606743f083a7094615a20f3c7b1036b000c0da877303ce02fc0478e0d0f9e1d4c07586bb04d21e3a0f3c003036a1dcc70687510d0e0eec13e41b5800618c428480090eea023c3b280030eea182c02b803100b203ac15f875f1af20bd4150874704ea2d1a075c02d005e01e417d8d8c804300bc01884ca8013198c004400584aa1972001c24503ce12540f3800300ae00b40158031092e0e9469b8b0509a21002001c245000a2d3400187a71aea1e6a001c24503ce182c7d48002800b09140f3860b0006166c0108e0101b61df2001c021048a198c0f380eb00060024113400381d606d45a685fb000a000c097848a8043079c122860b01d609dc15382c105de00840fd82cd17f2049c1228d750f4d094e535877c80430a9c13b8021048a0bbc16081e701d60b340da8253092a0914177858903ce182c406866d0e8e1ec43d2824b0c5e0ffc148872c859b0914331802d00560c0c55282cd03fe06645ce824b0f1d0a9e13b81fb054e0664166c0eb059a09f613e8824859b0914331800901d50a9e15382450cc603ac004878e854f091433180eb169a00243e741fb84ee0086122859b0b12079c30580eb0c8200b4015802100622ac45dc8a01040607fc0fd8baf01022e843a48315063238ec377856d174e2e4c111832b038e041c04f84ed06ea0cf436e86970d6e1a3c43d8536852300b401589b703fe27aa13bc02d005e2e62122c24504ee2d343cb82911052079c151c02d005e127a148c0eb04fb185c1214277848a1ce40754245848a126c3ea4245848a126c3de42738dde16d2122c24501d6126c41b80098b1e0022122cfb31c15049e3188126848700bc01885930545089e06d878e8447166c2df4215805a00bc1d642098352306a0f2c0311052079441b41e783ce03ac01887a10fda144c0f287f70fe2166c104878705ea18342104209969a1f140f5c2f914d5079e0f581e7041238c43fb4209886e03aa103c13302622ac20f3c7a1040e1e840f587511ab6079c3fb8b491af21f145a6878683cf361c075802f0f8a079c182876883d71d046b181eb0f42081e38284a50fd107ae3a08d630f4218c433d80eb0b2e166c2d1859f0fe21f643f78c1b0a7e0fac2ea821b0795079e3c387c50b2a3752075c53501d6180413b81e70f42023c3e28b4d0f0e35e417a81990542095413941e784ee14d42c480eb0c021894104802103ce1d6c10a879b05de3c643a487470e8239a435686e71ac60ce40f582070f62166c29784150bbe191c391810b0485081e01580310e961e7c33c826508b907ae19c86e703d6189412b81990ee20a9c1118207048908560f382770a6a03ac0f88b4d0efa35e43a48e690f761cf43d6852f09ca16c457c87b083cf079c17c853483cf14d4075862504ee137c0478601076e1d243a387411cd2358c10a829104461cb41fe8227169a1f3c13e87c303ce128c6f2845c84fb00ac018874a844f14d4075862504ee137c1db8747042a0a443a48e69044609f404787810f1e07c42d68305049608b40d4822715f10a46075829b04ee14d431284df04fa1624300802b0062094c1c9842113161e3c2d1874b0f09085607582770a6a0edc3a386e70c4a137c13e808f09d6180433185070c9231ac148872d04a608541c986210f1a0b343c4421580ae016415f8b4d00f2085416687c6852300b40188411081e2ee213ecd7905ea0a8412a8f5884ef14d407586010c4a015c018805905c61d1c373827d057e09dc3f687ab0f160a8417a82750c9109de13e82e30e82366c0758277011e3bd43be4277805e00c413b859308a509d635d82a104aa2f4413a841914c509de13e82e30e8e1b9c29a80eb0c02189428f864504ee) (ReplayFast.packedGroup 6 0x2bda323c4ff026219160a28ac88c43305c5f885bb1815187e2dd8d32875715bc1d5461b852633ea30ac2b5050d09b61368cfa805b02d40164211842231e2308caeb161216ec58142118422312a2ffcba1179216ec5de427f80f209fc32c45219a8e33bc2dd8d54876b0ed429085fe8c1316dc27284e30a221b0a2ffcb3102c62f3a290c15f0a41106e20d8db08bcb36dc63245e3874a0e241d2801711b506466d881910331177e2b883a2893709dc24d8284846b15e411a45db86d609da12ec25d0331165608f82be8b232e340a88ad48b0b16542c2859115822df22ebcac3028a2dfa264c14702962aaa213c4270a4e1604264866a8ba317444de861f137204c44dd45c1947e28cc0a18a188b7f041c6e745b58b8216d42df8aa102ae2e3a2e0c5c10296051c0a78aac8b832bcc0a4814d154916fe0aa87a915ad16d656887a91711109e2138f31135100a6012802900462aa2019c035006516a603880e4806700dc0198b1a8b1331945a9816317e113c65b18c7902c6300a269c4d309e1149e2938000815f00ec057456d8ada1622051c1d903be0a1204bc5a9166a025c566409d8146027454945278a4e264a2d4c09f01322a62284c59b0b6a142439d409b8136028454940f1818203c22d0c16702c62de22ccc26d04e2328a2cbc07d0b261bf2207c62f081d16562c2814b0d19164609d813f1541161635585848b132f3460e8163165d15b62c8815f02ba2c82290c15d02c22c921dac3b50a4217921dacb29179605bc60f43b186ae0ed41d88b668ad3324c0ab8ada8aaf324c09e8b9281d7046c05d80ea800700ec001418b8316067a29ec4f70a3914de7028e748a6b047423b45298b623ca2290c15f0c35144e5c18c1d028a2b1a0c8c191036d1426318862d0c5e23a2283c13902662e2a057c0af00d113fe5c98b8502ba2dea279c0ad015e0c920c0c3450301075e01f81d700d10aee0d38e570576197a22dc15102962e42109c21315a631b40a88b8a8427084c0a3845a89e337746a444ed95ea2eb40a28c7089d7052c564406780c2019c12844e1985e313c2dd8c54899718ec26544d3897212dc6a244cb9eca195a263cbf3186605a45aa44c3894a1cd20f3c2250af506ae0d581e710d9128e31784ab0cf9127e6538cf504de2ea2109c2131751126e12e81a0876f12946984359830a060c1ac83c908e213441db4359830a060c1ac83c907ee3a0a235c4c70d1219aa22ec5a11ed9116e5c5814b154d115617e8df4871707740f1819886630e2c198834288a70a1c12e81b2889f138c30b85fc886f046475c442383b20a1a20fc1f1060a08c220dc6390a7a185c32c441985e6226220ac37f00d51046036812e881f12ac07787010956368a001c00309e1103600185288803000c30a43eb800613ca1e4c00308a90a7e001829e8777000c78a437d80060df21dbc0030bad0ba600182e88767000c79943ad8006397a1c9c0030d4d0dae0018d4086cf000c364435980063a021a5c003141109260018248867b000c35443398006390a195c0031ab10bfe001855685c7000c6dc401f8006007a034c00300d10b361b5834a859311a426942a789be184412a872a854717dc2f985ed1d2101be2bb806e847f031411f42918bf60d6211dc1fd04750a360878186848b180c12240e5816203920dfc36b037d0a2e03c8900851301e43da428780f20a1a13ec079051909de03c828884eb01e43104117822e046432f426980f21c3a132c58f0df5094e03c8f06848b189477f424380060e440f08e54847f045406f8b4d025d08b663c8d3102ce2d8a0d7c129035d089e6088b6d02c6324a10ac5e90bda1112107c041007a100c6da41fb980a0ecc60441f3808200ec6448b3f0766320a035c3e510d20f1c0358dca83cf16641f385ab09ce139406a8ebb066e0f246fe874a8357000c2cc804b03c20f9c2d58695078a19dc05783851b7217ac2fb85f1035611bc164844283cb046452381e50c7611da0f2c1191b5d06d60658e7301f5066603c828a8313163c60d84e50e1a39ec0c785c4824f000c6d2408d812202341fd8073114903ae001881a81cb0f0404640c781961bc2040c02500462a8203bc119018d01660018f611c31015e5d7814515ed01560f9808900ed00c621185db083d00be0f8822c805b000c0348e4703c21962015c003007a3992004cab302c62a42003c60d0311000e24d80090056001c0018055005e01641288ca0801300240038837047a00c2015c009000e20dc018823d001200c4016802b00ae2e8457581e90406337c040879704de33640da87f681030204018405780aa001c001805904a1008603c8d8c800f0024016802b000e03ac01080e50f2e015c0ff87f701b62ac2010c021000d03ae003802d00561c64010805703fe2bdc55882fd01d609bc577830915fd03ae01885a504a61e0202bc007004200bc654802f08d60c346584021805600bc11f40078042001c17280eb1cee1c6402b805903320afc0934199805a00bc135826d1731049e016802f194a09c45d3400780420b940758e770e32144c01881e90b4a000c003878b0f261e1c3be8e0d0eaa374c71d820f1df602143c6874f0f0a16a4421878881d700841728009005a00bc075879700f20a146c687bd056a1f54047883a81d70024010826708b5008601881e90b6e0024075849b024e))) (q (ReplayFast.packedGroup 6 0xc2c237846d063202bc1858d671d8a08b2057c247049202bc01e84f0810318344514067856e01a2024c0ad01b100c623780310092012c2c7806715c6175431d84030e4a1edc0408653064a0b3c24540818cb2303c40483090ad9019e024864f0c76100c607848a809300c431d882d060601e415a86590092163c1fa871d0c7619642a3846f10120c1c192837f15950126237820f0791005600a8fa2806318ec00182e50896020417d807700ce041447a88b912d612545a580db04aa1d1c37286bb00620f5c19b8195009232ea082c105115223842498b4b0a861d02082ccfd0e82358c2528c9880cf0bec41680031346231c4bd80db00ce0c342528bb280cf20b44bd80db00ce268a040c00305ca020408281131aea25aa089c60b0e860252082c919125233f43a08d6300861c144694081905a000c49e89a3094a361c71e87591c5a2424209870706ba2572033c17d172501262c98c608073151c73c83c88007000c01c85b7062a0c6418585310092138c27285b7148a1ebc540852709722a22024c5b70a620e342f885f708fe044c0338379046900e6024800306320c0466b8081009220b42db800300ce19bc10c8038810312fc76381368093000c082808100720c5418584f31ace3b1403882470b6608641e2859308720a7c024846f04e9019e03382d108fd041601c80030d9a359a01cc00306160c6401c84f0812f085c10f857a810300e4001838d063235f42db8e9907360e541e18464807336cc6b3402982da2cea001c003005200e43618d7d073a138c2748301034a156a014cd7d000617c401c86c3071a020429184e309ca17ac24682e50896359c0148a8d020a109c04b8a44820b285c0b28a88805316dc361839d1dd615d4212859d081a0f3c3718a5d151a29145018a79020a00a2040c27f148d00e62db80031dd617ac2b884e50cce3a6c1c885391d3a01a42f885f9105a359c52d838b00b20c0a001c08100060474771864f061a00e440482219806181469841cd976a2bfc09c8c4a81b32d8c60181691895020604080d90e22036400180811dc6047c19282cf0b6e0e44031855d0c7a044c2af859308060d7422485030a1a0e9c27a8f2481b3000c0408ee3022619ea040c0030c9e1014001863b0c9e020406c81bd9bfa0ed206cc06d009102061ca863b0006193c37784ff00e20122004c131001101266b8812f05a63862001cd7d009216dc1c680031d1611fc089811f0a063b041ca839b07861a8c192404980921c3c0018e8b0a2e1bfa024c049000627c474586d90c89012600186cb0c423a2c36c81650bc9000e23780030e4a020400180390d9611bc02480a5861a3392024c04902da06b42704097862e1962040c621000600e4365808102de2d4a040c16f009316ec5b4403988de16f2001c46f0c7611b46be84250e2610ec052827f0bca0e741cb8003012e31ec0408b93192e319464a8c8718fe2d040e683b90072036411040038bca000c0de85b70a020ebc0408adb172631946438c7f0442028406c82cc807300e434780490d2e1b6c19442cd80720b32052c5b71afa1c541ce8713087618ec13f842507360e5c39180a5069e00a4678816716a61c84672434f9aae059c5b887211a6500a61b88028814b1b9c3404029839a029401c80290d0a1a3c36f869706520d3a391cd3f02ce2d9c69287218a0202c41e186a2869f2c040a28bb886530ca46dd834e8e2b1c4c23781ad0dfd1c4e6be863b0b6e19ec38a87130bc91c5633d863b1afa16dc3808713872a0e6c28083c300e20cec07282d5089217b4792427f84fe335a388ce8b0a2d1a9e4408395872a1a9a387c0b30db11c364f884be8c0b05bc5b14395872a1812137ccb504de2f1a380c6cb02ca1882300c60113151bfe2f284e102c21b2a2abc0d10aad08d62ba823481e303f407846fb822a149204ec0a701391bc62f98076881b00ec20646ef82323672376c2cf0649187e30f8d288dcf194c202c46f10110886643822118fd0dfe795837f080a1122371c38d0dbb02ec1fd423b84760002280c0b10a011b5e2ba83ca8a0b3014609850517cd1b4e1058ae48d9735246de8cf08d932f1c0a98b068d8b31c4648815517211ade5d6814f1785088e6f9872104451ace27384e50aea211a357c4110b691aae0ec86aa8d5b1bf403e46ab8936069a32ec13d0cb905fe0bf82de8cf719ec6108bdd02d63252354c0b101f519ee33d815d02c2305227cc4f919262c140998c508ccf0e445ca855487630ad4193439582ce0594593435787620e541ab46658cca199c5c9466582921992308c0170685148630885ff02a61482353cbdd192a05bc5a046a383ce1c5a336cbed19d205bc5a7405780ae31ca322c66d0bc9081e54a82070c8a2e12346cc0b1a9205bc5b44009828a002204dc82d0605025e04d80968d131a2455a8b388d131a240a581470b422a3a344cb37163e13b21bac14b028e2ac21b8c37506e234d2340c105020e2e9a33dcbcf02ca314a2ebc5d7026604c4551467998a22f1409c8b048cef2d5c639418b831615ea336c611028a17fa333c14f175d19960aa8c72897f12fc7af464784c2007a2abc06d05a604ba09bc6470aae2f1409b8b848b7716ec5b846638262051c61e409b814a026a323c5570262052462845578aae308227fc4ff0c8e1f8a32ec15302aa2b12324c1390276) (q (ReplayFast.packedGroup 6 0x10ec01886b3098500b601583910b5617c42fb85eb080200c41a6846f08a200b4036853888031acc1edc4c315110a0614381dd0a21078e66b802a80c30774143402b8b7200ac15a8e9e805717c42f5865b0056078c030804d0176100444841e38b5617c42f58f5d0cb500ae2fb848309c617c42f5865709ca196c1408e510c66078c1a4804b0afa00aa140c28101aa0cdc2b883a68503136c2d585f10bee1394273839d077a110c1408ebb11210a062fb85f1077a110c75180d5066e15d414083c5085e34e44a384ef13c205944ea4241897615a4714423389d2139c096836680570904119802b085e17ac2f8865b024e0f6c3f345ab8bee379229cc5750ae2174c29c807c88a3114452b8a190276279a279c9c309e626f409f8a188b4f17c42f58a5b1e72196a2cec0cb08211646006859c828b15d42b885910b9d04c65228a03026205145168ec713a1167602780e08b3315d42b885cf064a164630e85d289832bfc65881ff19c90e1e66880d886a334a42608d2c85cf170c445425d849e15dc2b9833905ce17341c38d8a83f30d4412e81f88ad3035419b8f210bbd156e2ad829315ca317c0998c268abf02e4128455b97ae2af40998bcc8a9725044de8a3302a2279a25dc9cb0dd50d3e17c84ba829b0d3c0a6453587363d4a226cccd0c36300a1bac44d06ea14d45c945499b1219c2235c58108d514c67658154851b02cc14685079bfa0362081ce8b0db1040632e8aa502822e0207fc10301fe04046334503818a1042275c0b9073d121e189830b0b0904d609a848687b3140c1ec430186020bba23ec63b0a0d055e33a86731d8213fa09ac1350b4e308209ac13509d5055623e854b02ae055455841438a9214c40a181551709152e57b8153175d152661e8baf027a34722a2c39d00ad150e67a8bfb0526330a1bac6630276308202bc05706ea2b6c0a88b928a6b04d45c24531978a314409d8d1c8a5f11a4330452780621982291ccad19c207fc57d45138ae61ac224ec5ab093a174a283c4810885140e281813f02a22dfa281caa302762b0a280c441088618f41b043a5874a3cb46fe8f3689ff17a42f6844289db02c427644e185f21382081c109020513b61e084ec89eb11bc2368068899313242c844f3938628ca135c599172e09ac5d244ed87020fea1bfc0b506fd062e72b81dd0b26062a259c2f90965138617982ed1135134e6fe8694894f18bc25340058c6e001225ecd430cbd12ee179889e89670bcc45942318b6208c2253c6250c6223b2243cc7315ee04cc61e40a98152264223ecb051a3a05445e243538b5e0d4c2a28f4488cb0cf432b445b8bea196a215cd1917fe10ac68f40818c16020222cc6390c2e393220cc5d70831115e31b82590e59114652b8a32889b2ebc63981311879053657b814d1a3910ee52089fd028a2732213c5130a0e2b4c0988aa688332e1c56781391831104e20984ec865319941948d1c8827116c56c8147155d098605a862a832707d41308192881b01e413b85f50cb110162f685f30cb10bbe1778cda87b32bb45d1813918610ee61c685348757187c672437f87421ab2046c08d15d10dee0ed819e86bf019402e83fa85eb0bd422b844d11610bd645084511155083679a820c829f0bd4269814e85eb134c64742ef994e07fc57842e78a961524034421798a62f1c09d8d1e840b0f1476c83c68337081462441958ca219342fe414f992a12d4645412b8b422c5207ac217029e03d4416837a81eb085c0a78379105a000431281fd1f1e03d4195812d0256102400f8ee512d6259c1308de90c0614bc46e83d904d20a84451414f842e0ee40ca832b029e04b40958409003e098423c84830f660dec2f9819b17823ab20cdc5b51496089a0a7c14f018a065410b848305ea0dea0a7c3b9032a04b40958409003e098423c87b30b6a292c33b8155029e2c3a0cac3b90656354c1dc821706fe2d34091812d0256102400f848308fa17cc15181951776066c7678d4b00ca01741a1807d01f60e941d58a4913d20f3c177835f05ce147c78287091ac61c1442c809486ff3ab41bf86c502aa1ada1facb611802058c63b43b98772121a1ebcd9304ed0ee6091821707ae0ee424185fb08162b9c7468371025e01c433b43d78906102c75686ae87730dec00081fd12de269c489437f9a3631c4756814917590dee00081fd095625821bcc82d0475042e17c810a86e30be4176892c85eb17cc1a38bc1057a038a0a6c14d18e50bbe4c289a311f2166c0778d81029e053455d42e7892a259a085c2f31179041e08582f5020d042e45e82ef1125041e173892c8207040c0858bd281ff041c07f8bf4869f15a40a5814f16090ca63328c93028e2f12180c2ed08310b4e2c98082820304045ec42cd83e20c1472042b9978217d4573429f870e0e0419a427f845e0c1a10fc573045d086610c84a6842f085c10f40678572019a13ac3c90cad08d61fa83ef00d1087e6498d4d096e354a10cc459191e12ec6454217842e325425e8d4e8073154401c4217896212cc647420b88521eba089cc49176604e457e410598a62c1c09c8bc681b718f40dc408d811a1b4c54d408d811a04e4597820b184d02365cd820b16250166058808c806320b401885f90bd6036c31d820f00b2359a06dc303056a00c42fc85eb0c76359c52d80af83320dec32c40318062) (ReplayFast.packedGroup 6 0x17541fb83f9024d02d623480390cbe077c31d8c9d0bda1afc15e8497075a091201cc49708d20db42a885530a7e0b2426b83930665005e24b858f07e202d40ba8f4d09ba02cc00b8183007102d67a680170a8e0fc42c7846908e605d424b833100723a1c244827f016a155c23d4017802e0d642b3849704ca013c028805304c1005e2b383f1092e099426e847308e2005c0288260802f159c1f8849709ba11c4132858f074602d419e81d91da20d0c00b8692848b197c18d84dc84770a6437a420981aa0e520fec9f1076907ae24b84d683a7074c2294001800207f400341e9811e1dda040c52d1e8501de17e8f8e800f3b940f5896f09461d443438007091a357a003c1eb12de01dc48981e912d6128c3a88687000e228c46e82fb00ee244c3f5832b0246020443085a51afa120c4b083fd1b02103c0bb844b01e907ae03b8455122507a603b891308aa25bc04088610b4a3b940f482f903d507a60d5894311ba020443081e91016339c10441eb80021894300408183d625bc04088a300ee244c0f883c512d6001c3a08d631c1623720f5c07712260bf4040807712262374451882d10a21ecc00089670bde0a841228e2312d5020603b8b4d122501de160807712d6237411d859b105a07ac4b74077858208ec04088a300f201dc4b4853f0c721c0a03bc59f05860bac04088a300f218ec32c865b0aa6151c018807709350bae04082b511450b0e0ad8960841308244b44081810225bc1608378810315ac12b826701020bac16144a39c0620744b4894306ba128c4b044cb892e13520d8c5610bce06c225dc6f30869069617c81a488a72eec22944b980f218ec15a8bc10cb211bc1e443f387e63b7443441d583aa3c72248c321058a0c9a23dc5d508f60c9a23acadd01f703ec33d446d9a6231e40b28c0288b71c042f24451897a0c9a07dc0fb0729007600d801c88931edc11481e688771a6420040ed819606b429680ec869b18ec03c865b04f60d32217c6a9072909ce2c082730e9110a6058888088031bb419343db85f60c8a015c02b0a690b9e01582e6831700ac0c543cf80563d4a1bfc02b06fd06560158194878b00ac45243bd80563e5204bc02b012d0ee6015859683cf00ac0f343a5805614da1c6c02b10e101660158058870700ac37841e58056079203bc02b00ed0d8601586d4869b00ac70c4349805635a219dc02b11190cde0158bb6851300ac144430180561bf215bc02b06750aae01585c4853300ac70240478056011a140c02b1c1109fe01582aa84e300ac38b4253805615ea120c02b0bf908ce15882b30759082e2cd859f1361078e2b985770b99007600b801d05fd049609280be81570bc405585d90bba15fa0e2c2fb05150696176893e834711e4278412b82563cea0cdc19b167a059c0b28b22833723ec64641458ae62faa014c145033600a460e419b82c2059c5974145833631da098c5ef08b5041e1f283a481bf14bc29340d5819a094a033c46d00cd02be250847480cf13fc265402b8bee120c0578067092e13ac09880d501be019c24b802b028a0e740d18106828b15d42b881e2826302bc18c80af062a035406f84970056041e532820b0001035606f80af092e00ac2ba83490c320e141e285f10bee10fc1ed40af80ce02bc08a80d481bf019c24b802b0be217dc2238a47070627c422440d5834a019a057c0af00ce125c01585750ae2173c06a8a450d6a2a245468a87096e10a2057c4e3015e00ac0a240af8056139427185550b3202bc17d802b0aea139427185550ae2174c14c857900ce17dc24585e104fd02be01584e509c6155403385750ae2174c27e80630bee037c245406780ce04c40838533063202ba033c131020e138c2748be1073a0c640e285750ae2173403341c58262041c24b802b1bae1862083c497020e00ac2ba85710b9e2a2454684a50851041e09884970056041c55c84fc826304c40e2420b9512291425b8a8683c7173406a41c5892e07141ce8490838b15d42b885d301ab00ac1058a89150212e45224067951a00ac06a83370bf2138c272866904fa019c0e2414589ca15540a283268347068c05741a58bee352c2454107805615d4271857109ca174c2aa40af94d227441018a5080cf29a4501827114a100c62348030805b0ad4083402b8b5600ac016811d0e4a00b42d581a509d615c42ba85d3015e0ad4033802b0be217e427184e50bd60a0432c40af834a00b42d586fb015d0696015802d023a16ac61685f90b5600ac01680670e1e035419b857109d202bc13b827d0caa0adc5f540af80ce15d42b885d3005a00ac2d585f10af217e427184e509d217ac0d28ab90a22182432c831105b60c02033c02b005a16ac01883b90aea00b42b883190ba600b401585ab0be2138c27285eb15720c5c2888658805b00ac03380af005a296c279402d805a02bc1ce823303c63b1c05783b0846714ac2e041e38056335c03340af8056019c08c802d071a16ac018847680cf019c2a5802d1e421142033c241105a078c21d85d1005a15d427284e7005616ac0188841071a17c42fc85eb09860f3c01d80b104660c0c03380ae83c70e74016c34d0be217ac0168659056a078a1a6c02b0b5617c42fb84e509ce0d34018846d0a9611441de844906c237f436b434d805616ac200402d805a17dc2d3848a805b00ac2d5802d0a96)))) (q (q (ReplayFast.packedGroup 6 0x73c61e420782d630f20f9ce93038f030c0b0cbff18e6059468f409f82ce004204cc09f01322bda061c0c318e6347c7b48161187a1a6424840c38186347c0f98b5f02da071a0f9cbaf1bfa19240e341ed8782344a0e3ced7187905ee67b81c702f632a20e7c16b1a3d026604c8dfd16bd05ee67b81c3039e331c29e8d2082f3097c14341678562181c143415d83ba13dc5df8a5e82970cb423b4133899a1b62089cbb316ee05bc58940df9a122fec0b78b5a809327c406f8049022604cc0b28167157a37f4590413387ea37f457e411398ee2f5c569816f1bfa2cea024c0df13e20124320811314b631e4011817b02f2052c0b28d0907ea34ac54f8cf902ba04cc0e581c319c6332c10d8ec482bb0ddc1b78d270b52348a099c03503e61cc2089cbd702962fec0628c0102ce2c84038812f05f63ab206fce93009301240998507022604cc5e68b8301fa009401a82c900021904563815102a630d46238317063230cc61581cb014204e405686d9188a197c0ae8c4101be309c14982ad06ee0dcc6218397187d037e06f851882bb03f4012803506de19fa09cc0d9026704e41644113822607b421389f118f205740998abc822707b4089813999a223ac203848a82270364056839f0272044a0f9c0ef08c507b61468dfd005104e60b58b77027237f455e404993e20844024839e825b04b400b4163957e2a740b18ada83d3102c00b41d9978e054458341b9912e123c41141af825a01320cfc4a5086103ae28980eb09f5065e2bb8573016209c203ec24f00f9041e20a810680130024175418d801209020bac00902e9056600484b882930024119401d80120072094c00904b903ae00480ea824f002427a41018012119207ac00904e9038e00480f481b7002411a40d78012176a047c0090485023600483ea80fb00241e4407b80120eea03bc00906f901a600482e880a700241d9405180120eb2027c00906d501360048366808300241a5403f8012092201ec009067900ee0048338803f002417f40178012007a008c00900d100360048126801715141944009809a0104005800907e60cc2004c041007a00442208009009e01340298017030e0fec006803b029e1ff201dc4a909421f7a006c04d00a6002400b83fb009e061c020803d0022110401f817d0ffa1f7c0088041001a002c01d803d16d6076421680ef16ca02140b48c4d069a04bc1828762802f010401e8011088200340058e1b092e048c0978051002e387c03b807b0e3e201a03dc05100220d4203bc177008200f400884410fce3b6c3d140178b22010401e8011088200ec113819b0256052420b801680a3010401e801108820f8a00bc7e7190610b45ed40118022013c029847f041e11da008c49700a6013c005804d0022014400b8ec90686164c31583a8802f00ec01e84d10729003e3648d5280130cc400b8077001e0c34004803b007a0be47ab407780ee0cc4020803b079a0f8c69840778662003c0048041007600f40298441079a3b0426883570fb61254697403f808200f46418bdb191a07cc730400f807600f41ca4009809a002c004800f105a0bf403b87191c4601f42f485ed007e1264028804f057e0034071804d0082014c0c3823900020bdc2c28327029e0b64155403f85fa20b4027804d00a20afc24c81870641003e01d8009059a1dec046883f0c4a1694020803f001e01ec2a0833301b606e428f882b100e17d42c3884f0eaa39a439e879905f609a203dc7c10ef601ec418408d80760024166877b0082063441887c100f7339c13c87e4801301ec416800880f70234004c5b7011e1dec03d804d001601f43eb82ed03da003401d803d025e04a40d786d11ba609e43f28085168a2cb45488b2f03fe0c345958b2905060024586407b809a002c03e87d705da1d740278041001a003c01d803d00a2038c1818799033e095c097858502022b7c0948177030e30e40ac8197158a2cb461b8c35095e133c06b807b03fe02141f084870cd90236047871900a2013c15f800d001604bc071804d007e003c01d803d00fa067c10382ed03d21d8c3bf8307093e15b418c808c83d31c64026800b00fa081c1768051009e0afc006812f01c600fc01d803d060e150c1178319011a07a2117c03f007a156c20c420780a2013c15f800d001604bc071803b007a1e743e987830542081c1ec830d098d023e027804d011e061c01d800d001604bc01e83b4811f00ec125803f0b5a08bc2b9800d001604bc00b808f09321522047c7c10fae023c41f4351808200f4163cd4f058e34fa1a6c041007a348c600842d1a550cce020803f0a761502198c04f009a00ec01e818707290cae31a845c8603100c31d844e85d70344323812e859331e462581611a61090603c836b04810b0e3c886e911910a660b58bfa84ff16cc20f426586a231e202ac30100a90986056839e848b00c41a6423b847610f456e423f85f6096c30a413b821e27c4079825f04ed02966fe81348113091463280a517e233c40b78b5319ca37f40448aeb174205441868cde814b029466f8ed7185e030c09d8ba08187030c6f1408982de05ac5a98c2f0b923b4c044823e848b09145f8816519e10916678816702c22d4c61780cb0a5a01c40bb81fb880204ba0ecc1fb164905d60c2818300d102d62e584dc807311a431d8039193a17b435f865f016a) (q (ReplayFast.packedGroup 6 0xbba039c7cd004a138424c815480df01c4313405b80260c4415f882d015a01bc02d8f1d03e200b2037c2bf105a0154016405b857e20b470a802c80ab004c1888c23036606dc0f88e1504623b4c0568353002101360e581c31971012679d85a116160594095403d8026092c127803d13e203ea01ec03d0026092c7638ec500920c2c02b4049802608b201ec013007a0ed44f88013007a00a41858374807b092c127808b0e1601cc19b400d801a0c9201bc1630402022201ac2590c6206c2016c3030141009e00682fb07610036125882d001a00f40138307060600e2013c24d0496009c01e8013049e0034016882d03560244024830b006a00dc261804d0cbe01f40908479021631c45ae815f1875013656e810b0ced00de23a8036806b01241858035049e092c0138013049a003401681ab012200f44168e8d0cee0ed452d814f021501261278013004e06ac1258091034601ea01ac027001a06ac0c480350496350c1cb83ef080a0aac1b281f503ee0cd4026403d801a01240e280270026093c0d5824b00aa003402481c500790156048865f15ba0c1c2784049801a009c009824f049a00b412580550092393c25e4055886e197c1a385470aa205742458343047e006a024c58f049e01bc1d382e7022e1a7201ec24b0b96151c2a882e700de18440fc403b8692015201cc31f00260c8201bc451029d00d60098027049e00d456e824b01f500d6009824f049a0034016802701c6197c18585c30b96171c10c83610092016a016c03d092e02d432f400d849e00342a8802d03c60af41878315006a308c16d82df0bde17d42fd80d101ea1ae40964035856a0c5401a402d857a093406d4027849a093c41681590c76049c01d8315061e003415e80f50bde009c1c08215004a138434c82dc804f18ec127824d024e00ec15e80f50bde092c00683551b5a154418783150f92056415d8039084a20b400981e305b60994320802d1a0a31b46838ca71986342c08480a7004e072401b8f4a80770934127812702b2004c32f85c30b8e00ec03b8321079e026c1904077905a004c01d8321049e0564181807b0077093c12681270cbe092c183807705cd00d641680a080270c6401a808f0076038418d80b900260e7c18c828b007600d4189810b0226028e25281d8807702e4009839f063200d418980a3022600ea051c31b063202e4009839f014600d404782f30529028e05180c281c30bb417c88d681bf106c28e408f802602e41cf808e8187369c24d408f86320c6c189808f018200d4226818f05be3b2c01d40c19dae0382047c0c30496004c18c80b90626061c6eb80df0182023c3208bd50e7e16c401a83b90075030618c8da7105a3b82047c3190182023c05040df8172004c36c80c3048e0c6418d83130cbe054406f8da70183069406040df8d56126c07e40c382f2004c18c80b906360c4c0618da7105a061c6eb8ab90db2043c0b780790002037c5ea815101ce0b0c136854281bf20b418c8da706360c4c7c786ab01be0b0c0a8858d0b860dfc0ab8aff05ea341c1018caa81870c6c1898cfb06320094270831906360c4c0e9813b0185023e18c831b081a023c15c417986262ed2073cda7105a0a3c07e401380260c640bc83130632125c0c1801301ce02e4089815482f337dc050416f8632388c2af40c38186300a0a8ccfb1a5a190c69941139d9605fa07ec0df0585038616e826311d5037e135849e81431384012403b95fe05445da40138142060c18c831b062604ec0098ec51a963b1c00cc0df0226054457e8a9b02de2af2009c07903060c6418d801300760934773801880270c4c18d83190142060c05c813b01b2022c00980e101460942061c293199902860c1803f0186091c18d8319003202841f6859306820e8a050c0c3048e0c6c18c8183003203f41898f0900f2092c01f8237099a03040508101034a05e428f874482f318942c182228203153432f40fd8186091c0c183190636369c00c40c3863237dc06180c081e3342414c8c34818702e4123818301860b8c047831909c21ecc70a8ed70bea17ec22284b301bb12ac16340c3848e0c6405c831b062603042708c230f6638543a68ed70bde17d42fd87cd0202030c22184b309563404481826f0585030e05c81330905030618c80248033126c070801917c205e2050c2ed05f224f204cc3c303ce065c15b40598c7600c432d4025804a00d404c8c72806b07cc6fe802515ee028466f83131a1900960f980f1095e071c68c8d1f096a345c012836906de07b402c4025838e34640788d1f096a345c2588d1d039e00941cb8f66804b071c68c80f11a3e12d468b84b11a3a12dc63980c3085606741d783c11a2600940df83971a1d00960e380c3085634645ff81cf175e030407e8025006a1b8436f869b0dee0374230817b19ee0a94342419d81862ffc769820681e3071c061842b018603c40bd82110ced05ee108820e81e3086c0e38d1901862ffc0e78baf01fa009401a80f11b9a118c20b819d092e3472078ccf7038e34640618bff039e2ebc07e817b1a1e3d9c22f86f70df21a7c34d80f1053a37e210dc1c71a32073c1bb83731a2e343c1cc839702a908461888d0c838f071c0b080c3039e13347ab8dfd02a907ce0618f5682c3030c0f98160841f073c6fe805683e7030c36c80ad1ead073e0618bff03e6) (ReplayFast.packedGroup 6 0x2c4316867d0eae1a943aa8e3b022635f424680951bce0cac071834502fa05cc03f83c707a233aa029cde701c5001605e80c10c6e12ac04680b70cfa1d446ad8005016a046c7d74005815e030404680b70b4a001405f80a507fe103c22582b5038a07ac17d8e9300a502be06084ab0c6e19f43a98e3f01c602bc052408d818212ac05d80b51ef638fc04640bb969a001605f80c101b6029412a84ab01de18dc1ff861316ea001405880b701f602ec0d48e270d82396c20e87530aca368a05dc6390c6e14a428a80bb068a0a9c25d40bf818202fc25586370cfa1d4c0778e3f0c520292002c255095603bc31b867d0ea6396c71f8005181a10d405d81810161023672d8095014a030405780e307fe03bc31b82c104b2023458c8117052e02ec0d4829b012a03040778637095610cc21a844b068a116407980b10a0a153c2a6813681db002c01c4067838a0c1a005c30b0026002c09a806703fa0dd2005c0130616002c0f58a5b092e0ca2005c2c5007a0c2c187801301e2002c02b832906fe03dc6d9814f000211e46d9865f01da143419740f780260e52078c013058a27c41ca4067843a292a02aca5b029d00fe01c80a7064900c609e863b07be019c018846f0072015401f40d9822206ea014c48b0be617b4023803b00520c440a4402980520c3418b800f01e2061c1cf810f09160d1c00080d91bfa129408240f19ace017407b80ad061a0362067c0cf091500a66b3848b0bda17cc02380f1005104367ae803881e300ec2f985ed074a17ec0568f5d04ee043407841498bf60c340a2c277021a0092045cdfd05ca0324045813481330e6c04c408b819227c42368071018a051464d808a828b0b9403880c5025e0b5c3d940c99d26378c064848a80d7370c03540f388f20a8c24540598bde0c9409880590241029e006830b00260b2423c846c801b0034185801308d90036201848b0616004c006824b036a08b2006cd7d001a00041858013014e219c11640a78196004c16a80f31b660194168814f1d320e6c19d400d88060c541858013001a091431d803100b210fc32f8617070a07842ac83dd0a1a0d6c6b3818b014e064c0d7400f8242003c0188102828708142614121801e3352039c4a51f11003e00784cd09a2386c6f280d3025e10442f1400f9bce13340908143001e133400984d10242050c0398409058205240a281ae829317542908042828b061408e839103ae05d40ee81928287050c18681850a2e37f40144143899a0484010c531028500460a484cd030a0c4418b807d056200dc0088467071204840a8886b1846051401041518286055420880d31bc9052618b831102c2047461680890a4a080457f4141856a01f209ec2b505f600e209bc17503d500d61788034825b007475d8bfc811b137c046412b895e05dc02284c4825301e411d4127894a33aa014c387005104860908185149d04861cf8383099a0482092cc53182a05a45b74121822a352c242407380e619e208fc201160d00461c8811f0021046e05a8259017904660f4818c805b1ba401640e18dd2038208bc6e90249044e374820a81531ba4054410d8dd21382085c6e9069d0426374837081fb1ba408540fb8dd2070207ac6e9151503ae37488d681cf1ba442440e58dd22442071c6e91345036e37488c681ab1ba449640c38dd22612060c6e9131d02f6374890881771ba44d540b98dd2257205bc6e9110902d6374893c81631ba44d840a78dd20c0a052c6e912f501ce0398b8502a62b2204fc6e9094a12ac4c240458dd2011204cc0990891026e13d8130811b0ffc307845680f7124c335406180e207ea01fc03f064501464f881cc808302fc2ae81508077014c186807a804f03140cc40038006111a00fc5b30075005e00b801f004e132c0a78000803f00f4013825b002e144c17085d514b609dc08f84d91dc5005e5a6801704b60354708804104ee01442178deb003d0146009831101d63722020c04100c6352c029404180820454028872480832d341f387b7002e082201bc2b30562004200bc0a5002e010405d80b7016202f412d82e1035a00dc012404184b6005c17080410562059c02fce9305150106052825b002e0b840d6808d00220e042204017814a096c03c81f703ea010402f80bd013604a400881a1053e0a1c13e8017061e03145ac405f84b615dc2b980a5014e02d402f80bb0622004403084fa80bf15dc0528573016a036c02f809e816b0e3c2e7409f84b6029404f40a7814a029c02887250645029e052805f063a061c0a48038814b0acc01c80a503e2065c16c82b3038a043408a83b4814b096c17082b3038a04541558400814301c40728440811b096c0508ae704b6028413b811f04fa076c04640a182320284046825b0c96059a050c64b004d026e0ef8422812302941da408f93e204da03ec11b00a901ae144801d031901a66f384970b26386c6f28e3300d60f941d4840900da034c1a0828100d21c9c0f78a4a80ef16dc1af4073828204f4558405b8ade087a02ac05500b602b418b80730622009427080c101b1016e02d8073062e0c4403b4055862e0c4476580550b921f3476b801880ef1384060820d01b101ce18b882d057e37dc55c405b862e009202ac311002601cc0f88077057e016c02a822a80ef017c0ea4073802a004c188837b00e63d7435e882d09c2))) (q (ReplayFast.packedGroup 6 0x1ec003400d811e00b415a800b014e003402c8245064a066406c8177001e00ac06f8bc1089a188c2cd8d9f119e027c075400d80160034167808e801b00b400582450016029c7468e93018a2a7c03083948017008c006802300160ad4285851b0121008e00581151b8e008c31d80468047002c00986fb028204840158089023e0092005c00b007600b4012810901c2129438287570d160ae4225812a80170dd41948025004600a41ce8481001500a6033841280470094194800300520dd42408edf004500a61cd83a10991008e15a801b04ee01b403580d1019a04a42ce808106920a441df84c88017003415a802d011e0b5c00581950bca051c2ff401d806a00b409480cb035a219c0a783bd00c61a4402d835d0321004617c82ed01c9000e00883d10052120400e8001029e01542238b111d16008c094803308723abc144806d000600fc01b8306806708143534023805a1654017401d803a00441e88023011e00b2011c029005a008c34c802e804700a416782d709020034005819508b6010200ec011003a3b7c0148f39005d0076014807904ce190400883d1003a005403e89f114b6140c79c8d4b018a198407f865b0cbe0194031805d103e18e43418363163a13c404e819b02c631f40198143060e025c1bb8023074e01342c48a5f0b7e017a03ec0290192091423c801507a20ad4053803f060e00dc1ca8dfd00e20894114864500fa0b4c129406d80d601b4038868880a30c14047401180220234186803b005a0484014801b1d26014402782b900da00040518024811b02341db8000803300a4036807100310236008803b005a375c55c812107a20504014801b09023a4c046806b15ce0a140368f4314be3d2424d408d9d26004c765809b17ca022c0cc8c7d02ba0e9a008c3d1002100de02980a48023100c01d802d1bae2ae40098011012600a400d8e931dae14046768f2f00a209dc01b808d015a02ea049c403014e0c3455c8dd7007600b45f1802900363b5c280833f011601fc0464011801e004408e81331572375c081803b016607940a5802d00f20a1432c849b02ba3d22033c4a501f900ee01880671d2600ea033c08f061a0c141888067004a00ec76580a301f9023e01a80310072024c0098ed715720504047813d02623b2c06781a7060202ba067c0cf008a148a067c47d00562bf465781ff19c502be0158d308127033c01a843b09e200d406783db01b637f46f7404b815e012c04940cf806200d40678b4d1d8a038a067c031006a039c01880a7006a3b140f88ec707a6084a01cc031006a03a400980a7019e00e2074c0e901d9023e007808e81d300d401880e91dae02b411040ed806200d4074810d006a00c40748ecb1dae0bec16a82210b923c740e884c081d30f6c01f832318f21af454f85170e35039e2788699007d038e0538e890d2613c44f88212819f1a6423640c9856a003203ec2cf003600b400483090331017e15781ff0d8e316c4028c58806303246f38031006a0484749805f1dbe01f41a38de480bf00b400a8bc1056a17d432f81990716020c08081748063379c0648031006a33447698221019e00d41678de7004a00d416780310192048c0bb83050622017c25380c11d9a042a02fc05f0191033e6f380c9006200b401a8cd11da63a4c110830d062209dc2fd8de48193379c0648035006210a41f440c981e60e5205dc0bb0755027e46681b91195023e0088038810f023c0de84f880a30c341888e93028900d601a80cf005a0144043803500a20c3404f80c902d605b459380251bfa04fc55f4051813e03240b581391bfa014460140cf807600d2064c035019227c4698830d042d03266988035061a0094092809f027e37f4583409f989600d4188830d007600b406483d6810f0c44186813a805300a401ac67b019e359c07c402f807e002c200402b868e130c24584830cbe04c4009808d0056027c2618347091602342c0865f0a3e00b400d8be51d7600bc2e483c707a21422017c65f09860d1c241808d005a2f94246809f0a3e04c409683d10d9e09dc17282731af500ae044802b047a00d2015c4c30f660c142d9827f005e146401580870285036e28d87cd0801030617982f901cd02ee05d83cb0b5e01fa045c3ab0081015e6fe808b00ad005e2cd85811316108431788cc800b005c00240bf82b2001201ec03d000902f62b180048177127400240b98b6e13b205bc5b70db902d6269800481630f1400240af871a0012052c71d000902563b58004811b06ac002404b8096001203fc5b70ab901ce2a3800480d316b400240538b1e0012021c58b000901062ea8004806b01cc25584ad00622172002c005012a00d407780f30956305201ac005006a258a002c0951bce00d40038eed0ea21a1c6b08004806b001404a8495006a025400284950c16010c3188f81000900c624b8069020d00360768326800b001402984a5000a100c245808d0172168c04a8da30ea2356c091800d059602d2006c0a5016e048c04680b90b4602546d187570d4a00146f380e302fa05cc0b8807f01d207c46f38b4d060a03d46848c77001a2ae400783171bae08c40188040814b048c0028de701c60254318808d055202e2046c08d016e00141ae81131afa12346b38123012a379c6d180e30eae05f4352817300fe3d1c1e88126811b00146b3812306ba) (q (ReplayFast.packedGroup 4 0x4018803e800300d40d6805d08f21a64002802d0062000c18380bd017e01a400e8000800b002c0018035011e0b3c0028031005e00f406d80510d3200c40018677009203f425280c1028e104c59f80b5010a042a005c003006a023c162804a800f02c418340038062001c0058dd71572004c01d802d00060c3401a8ed7003600541108071015a3b4c08c800d01160814287807e801b001c0018035001600ec1868ed7044201bc246800f05ca00040bb83d1014202e406e84a508d602a2001c00b007600b46eb80351dae006c006800904420c1c1888003016e0e6c367801f01ad000e76b80110005002601d802d00e202b413080091eba09da008c2211e8e0c1a001ced300061a32006c00b007600d476b8007004a00040378221060e00447a38045001900460058725022a0082006cd4707aa0042005c00b006a00341678025005e1a6402b8394801b001c01c800b806a001c000800b02fa005c0068395013211b2006c007001600040be8017001a06b443f80770736007a00bc0031915003635483070459002e005814d0016021c38684bf072a11b406286a08017021c6fe800b045a031c1ca400b810e0ca47788516800f00d4005800d061a0b3c016824505ca166c003819f0186056c06a40078b36160405580170bb2182c6f987510d0e) (ReplayFast.packedGroup 3 0x8005007600060008003006a3b5c00d800b00623a4c004801900ea001a005c00d0062002a006c00f062e000c01a8015005a026c32f807301063a4c0cc400b801600d476b8317061a00340168035002a006c55c812f009e0684013400b800600f4021800b061a003c04a80351dae0034001802d002a006c11081190b9218fc05080a4801b01c4110400b806a3b5c0018043001601c41a48069060e0882005c035003600c4004c0351dae00b4097800901a6031403583110441000601a8005000203144f8881f072900060008395000a002c001830700d208940298252801711b4000c0350d32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23663 : (runProg 6 (evenMask 217) (s23663,get4 s23663 0) p23663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h31 h63 h64 h78 h86 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s23663 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1090 22),(R (R Z6165 u64 64) u128 128),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u57 Z2097 57),(R (R Z7262 u31 31) u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u15 Z289 15),Z5305,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1328,(R (R Z6670 u64 64) u128 128),Z1328,Z1328⟩,⟨(R u109 Z2328 109),Z7468,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨(R u4 Z554 4),(R Z5499 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1539 96),(R (R Z6862 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2611,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2611,Z2611⟩,Z3758⟩,⟨⟨(R u15 Z767 15),Z5798,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1851 68),Z7058,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2755 53),Z4258⟩⟩,⟨⟨⟨Z35,Z4668,Z35,Z35⟩,⟨Z1165,Z6266,Z1165,Z1165⟩,⟨Z2159,(R (R Z7306 u64 64) u128 128),Z2159,Z2159⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z346 4),(R Z5373 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1398,Z6733,Z1398,Z1398⟩,⟨(R u15 Z2408 15),(R (R Z7511 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3456⟩,⟨⟨Z595,Z5555,Z595,Z595⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z6908 u31 31),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2667,(R (R Z7768 u64 64) u128 128),Z2667,Z2667⟩,Z3826⟩,⟨⟨(R Z913 u86 86),Z5847,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1970 102),(R (R Z7117 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u53 Z2819 53),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5198 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1192,(R Z6338 u111 111),Z1192,Z1192⟩,⟨(R Z2237 u111 111),(R Z7363 u31 31),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3052⟩,⟨⟨(R u1 Z389 1),Z5404,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z6764,Z1447,Z1447⟩,⟨Z2472,(R (R Z7587 u64 64) u128 128),Z2472,Z2472⟩,Z3574⟩,⟨⟨(R u14 Z661 14),(R Z5708 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u102 Z1750 102),(R (R Z6945 u64 64) u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2698,(R (R Z7832 u64 64) u128 128),Z2698,Z2698⟩,Z3873⟩,⟨⟨(R u4 Z976 4),Z5986,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,(R (R Z7166 u64 64) u128 128),Z2010,Z2010⟩,(R Z2883 u64 64),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5270 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),(R Z6498 u31 31),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2266,(R (R Z7422 u64 64) u128 128),Z2266,Z2266⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5469 u91 91) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1498 u125 125),(R (R Z6805 u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7656 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3644⟩,⟨⟨(R u15 Z709 15),(R Z5754 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1814,(R (R Z7006 u31 31) u111 111),Z1814,Z1814⟩,(R u53 Z2721 53),(R Z4194 u91 91)⟩,⟨⟨(R u68 Z1015 68),(R Z6090 u111 111),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2055,Z7203,Z2055,Z2055⟩,(R u57 Z2922 57),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4650,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z6178,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7280 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z323,(R Z5313 u91 91),Z323,Z323⟩,⟨Z1337,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1337,Z1337⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),(R Z7476 u111 111),(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,Z3335⟩,⟨⟨(R u4 Z564 4),(R Z5504 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1633 96),(R (R Z6883 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2635,(R (R Z7738 u31 31) u111 111),Z2635,Z2635⟩,Z3775⟩,⟨⟨(R u65 Z840 65),Z5807,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z7072,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 (R u22 Z2762 22) 53),Z4278⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4686,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1175,(R Z6282 u111 111),Z1175,Z1175⟩,⟨Z2194,(R (R Z7331 u64 64) u128 128),Z2194,Z2194⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z353 4),(R Z5378 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1415 u32 32),Z6740,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2419 15),(R (R Z7530 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3527⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5568,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u1 Z1663 1),Z6917,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,(R (R (R Z7786 u31 31) u64 64) u128 128),Z2672,Z2672⟩,Z3833⟩,⟨⟨Z917,Z5855,Z917,Z917⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z7128 u31 31),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R u117 Z2833 117),(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5206,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1216 96),Z6358,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2241 u111 111),(R (R Z7367 u31 31) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z422 65),Z5415,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),(R (R Z6778 u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2480 u64 64),(R Z7597 u31 31),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3586⟩,⟨⟨(R u14 Z665 14),Z5719,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1782,Z6951,Z1782,Z1782⟩,⟨Z2704,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2704,Z2704⟩,Z3877⟩,⟨⟨(R u4 Z986 4),Z6010,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2026 u101 101),(R (R Z7172 u64 64) u128 128),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z2901,Z4394⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5281,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1290,(R (R Z6566 u64 64) u128 128),Z1290,Z1290⟩,⟨Z2274,(R Z7441 u111 111),Z2274,Z2274⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z493,(R Z5476 u91 91),Z493,Z493⟩,⟨(R u14 Z1506 14),(R Z6820 u31 31),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7675 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3684⟩,⟨⟨(R u15 Z716 15),(R Z5769 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1818,(R (R Z7026 u64 64) u128 128),Z1818,Z1818⟩,(R u53 Z2732 53),Z4218⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z6114,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2061,Z7225,Z2061,Z2061⟩,(R u121 Z2930 121),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1154 u31 31),Z6214,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2140,(R (R Z7289 u64 64) u128 128),Z2140,Z2140⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z332 u79 79),(R Z5325 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1343,Z6715,Z1343,Z1343⟩,⟨(R u14 Z2361 14),(R Z7483 u111 111),(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3352⟩,⟨⟨(R u68 Z580 68),Z5540,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),Z6887,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2648,Z7750,Z2648,Z2648⟩,Z3784⟩,⟨⟨(R u65 Z851 65),Z5814,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),(R Z7079 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2784 117),Z4301⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4704,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1179,Z6306,Z1179,Z1179⟩,⟨Z2210,Z7343,Z2210,Z2210⟩,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u68 Z367 68),Z5387,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1431 96),(R (R Z6747 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2455,(R (R (R Z7538 u31 31) u64 64) u128 128),Z2455,Z2455⟩,Z3538⟩,⟨⟨(R u14 Z653 14),Z5574,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1694 65),(R (R Z6931 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),Z2680,Z2680⟩,Z3854⟩,⟨⟨Z935,Z5864,Z935,Z935⟩,⟨Z1982,(R Z7141 u31 31),Z1982,Z1982⟩,(R u117 Z2845 117),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5217 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1231 u86 86),(R (R Z6398 u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2248,(R (R Z7394 u64 64) u128 128),Z2248,Z2248⟩,Z3093⟩,⟨⟨(R u65 Z430 65),(R Z5426 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,Z6783,Z1478,Z1478⟩,⟨Z2498,(R (R Z7626 u64 64) u128 128),Z2498,Z2498⟩,Z3594⟩,⟨⟨(R u14 Z669 14),Z5734,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1796,Z6980,Z1796,Z1796⟩,⟨Z2709,(R (R Z7848 u64 64) u128 128),Z2709,Z2709⟩,Z3882⟩,⟨⟨(R u68 Z999 68),(R (R Z6026 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,Z7188,Z2030,Z2030⟩,Z2908,Z4410⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5294,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,(R (R Z6626 u64 64) u128 128),Z1305,Z1305⟩,⟨Z2285,(R Z7450 u111 111),Z2285,Z2285⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z517,(R Z5488 u91 91),Z517,Z517⟩,⟨(R u14 Z1510 14),(R Z6839 u31 31),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2582,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2582,Z2582⟩,Z3710⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z5776 u106 106),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u4 Z1828 4),(R (R Z7036 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2738 117),Z4234⟩,⟨⟨(R u117 Z1064 117),Z6130,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z2070 102),(R (R Z7237 u64 64) u128 128),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z2936 121),(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4664,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,Z6234,Z1158,Z1158⟩,⟨Z2151,Z7296,Z2151,Z2151⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z339 4),Z5336,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1367 u31 31),Z6719,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u109 Z2377 109),Z7491,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3359⟩,⟨⟨(R u68 Z587 68),(R Z5547 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1646 96),Z6903,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2662,(R (R Z7762 u64 64) u128 128),Z2662,Z2662⟩,Z3799⟩,⟨⟨(R u22 Z882 22),Z5841,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u102 Z1963 102),(R (R Z7094 u64 64) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u53 Z2807 53),Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4721,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 Z1183 22),Z6322,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2223,Z7358,Z2223,Z2223⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z377 68),Z5399,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1436,Z6751,Z1436,Z1436⟩,⟨Z2463,(R Z7575 u111 111),Z2463,Z2463⟩,Z3563⟩,⟨⟨(R u14 Z657 14),Z5579,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1726,Z6936,Z1726,Z1726⟩,⟨Z2691,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2691,Z2691⟩,Z3861⟩,⟨⟨(R Z968 u91 91),Z5958,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1995,(R (R Z7151 u64 64) u128 128),Z1995,Z1995⟩,Z2869,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5230,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1248 57),(R Z6458 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z7404,Z2258,Z2258⟩,(R Z3100 u128 128)⟩,⟨⟨(R u14 Z453 14),(R Z5457 u91 91),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1487,(R Z6790 u111 111),Z1487,Z1487⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7642 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3620⟩,⟨⟨(R u14 Z675 14),Z5744,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1803,(R (R Z6991 u64 64) u128 128),Z1803,Z1803⟩,Z2715,Z3886⟩,⟨⟨(R u68 Z1008 68),Z6042,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2051 u38 38),Z7197,(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u57 Z2914 57),(R Z4514 u106 106)⟩⟩,⟨⟨⟨Z228,Z5300,Z228,Z228⟩,⟨Z1313,(R (R Z6650 u64 64) u128 128),Z1313,Z1313⟩,⟨(R Z2291 u106 106),(R (R (R Z7460 u31 31) u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5492 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u22 (R u14 Z1520 14) 22),(R Z6851 u31 31),(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,⟨Z2607,(R (R Z7702 u31 31) u111 111),Z2607,Z2607⟩,Z3726⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5783 u106 106),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1837 4),(R Z7050 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2748 117),Z4246⟩,⟨⟨(R Z1070 u86 86),Z6150,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2076,(R (R Z7247 u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2943 121),(R Z4583 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4608,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1093 22),(R (R Z6166 u64 64) u128 128),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u15 Z295 15),Z5307,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1331,(R Z6678 u111 111),Z1331,Z1331⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R Z7471 u111 111),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3317⟩,⟨⟨(R u4 Z555 4),(R Z5500 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6873 u64 64) u128 128),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2613,(R (R Z7732 u64 64) u128 128),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R u96 Z803 96),Z5799,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1853 68),(R Z7059 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 (R u22 Z2757 22) 53),Z4260⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4674,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1166,Z6270,Z1166,Z1166⟩,⟨Z2162,Z7310,Z2162,Z2162⟩,Z2999⟩,⟨⟨(R u4 Z347 4),(R Z5375 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1404,Z6737,Z1404,Z1404⟩,⟨(R u63 Z2409 63),(R Z7513 u31 31),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3462⟩,⟨⟨Z599,Z5557,Z599,Z599⟩,⟨(R (R u96 Z1656 96) u128 128),Z6912,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2668,(R (R Z7779 u31 31) u111 111),Z2668,Z2668⟩,Z3827⟩,⟨⟨Z914,Z5848,Z914,Z914⟩,⟨(R u102 (R Z1971 u101 101) 102),Z7118,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R u63 (R u53 Z2820 53) 63),(R (R Z4332 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5201,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u22 Z1198 22),Z6342,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2238 u111 111),(R Z7364 u31 31),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3072⟩,⟨⟨(R u65 Z415 65),Z5405,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6768,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2475 u64 64),(R Z7588 u31 31),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3575⟩,⟨⟨(R u14 Z662 14),(R Z5710 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R Z1762 u106 106),Z6946,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2699,(R Z7834 u111 111),Z2699,Z2699⟩,Z3874⟩,⟨⟨(R u4 Z978 4),Z5990,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2013,(R Z7167 u111 111),Z2013,Z2013⟩,Z2892,Z4378⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5271 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1280 121),Z6501,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,Z7432,Z2267,Z2267⟩,Z3158⟩,⟨⟨(R Z490 u106 106),(R (R Z5470 u91 91) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1499 u125 125),Z6808,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7657 u31 31) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3645⟩,⟨⟨(R u15 Z710 15),(R Z5757 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1815,(R (R (R Z7008 u31 31) u64 64) u128 128),Z1815,Z1815⟩,(R u53 Z2725 53),(R Z4196 u91 91)⟩,⟨⟨(R u68 Z1016 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2056 u38 38),Z7205,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u57 Z2927 57),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,Z6194,Z1135,Z1135⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z328 u79 79),(R Z5320 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1338,(R (R Z6709 u64 64) u128 128),Z1338,Z1338⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R Z7478 u64 64) u128 128),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,Z3337⟩,⟨⟨(R u4 Z566 4),(R Z5506 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1634 96),Z6884,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2639,(R Z7739 u31 31),Z2639,Z2639⟩,Z3776⟩,⟨⟨(R u65 Z843 65),Z5809,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),(R Z7073 u31 31),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2780 117),Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4688,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1176,Z6286,Z1176,Z1176⟩,⟨Z2196,(R Z7334 u31 31),Z2196,Z2196⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z361 68),(R Z5379 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1418,Z6742,Z1418,Z1418⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7534 u31 31),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3530⟩,⟨⟨(R u109 Z644 109),Z5569,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1666 1),Z6918,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2673,(R (R Z7788 u31 31) u111 111),Z2673,Z2673⟩,Z3835⟩,⟨⟨Z922,Z5858,Z922,Z922⟩,⟨(R u102 (R Z1975 u101 101) 102),Z7133,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u117 Z2835 117),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5212 u91 91) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1217 96),Z6362,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2242,Z2242⟩,Z3086⟩,⟨⟨(R u65 Z424 65),(R (R Z5421 u91 91) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1473 u31 31) u61 61),Z6779,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2491,(R (R Z7602 u31 31) u111 111),Z2491,Z2491⟩,Z3589⟩,⟨⟨(R u14 Z666 14),Z5720,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1787,Z6952,Z1787,Z1787⟩,⟨Z2705,(R (R Z7842 u64 64) u128 128),Z2705,Z2705⟩,Z3879⟩,⟨⟨(R u4 Z987 4),Z6014,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2027 u101 101) u111 111),Z7173,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,Z2904,Z4398⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5283,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1299,(R Z6581 u31 31),Z1299,Z1299⟩,⟨Z2275,(R (R Z7443 u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u15 Z499 15),(R Z5477 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1507,(R (R Z6828 u64 64) u128 128),Z1507,Z1507⟩,⟨Z2560,(R (R Z7677 u64 64) u128 128),Z2560,Z2560⟩,Z3689⟩,⟨⟨(R u15 Z718 15),(R Z5770 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1822 4),(R Z7028 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2735 53),Z4226⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z6121,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2064,(R (R Z7226 u64 64) u128 128),Z2064,Z2064⟩,(R u121 Z2932 121),(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1155 u31 31),(R Z6221 u111 111),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2141,(R Z7290 u111 111),Z2141,Z2141⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z333 u79 79),Z5333,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1349,Z6716,Z1349,Z1349⟩,⟨(R u14 Z2364 14),(R (R Z7485 u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3353⟩,⟨⟨(R u68 Z581 68),(R Z5544 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),(R Z6892 u31 31),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2649,(R (R Z7753 u64 64) u128 128),Z2649,Z2649⟩,Z3786⟩,⟨⟨Z859,Z5838,Z859,Z859⟩,⟨(R u53 Z1883 53),(R (R Z7081 u64 64) u128 128),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 (R u102 Z2785 102) 117),Z4302⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4710,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1180,Z6310,Z1180,Z1180⟩,⟨Z2212,(R Z7344 u31 31),Z2212,Z2212⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z371 68),Z5388,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1432 96),Z6748,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2458,(R (R Z7560 u64 64) u128 128),Z2458,Z2458⟩,Z3539⟩,⟨⟨(R u14 Z654 14),Z5575,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1700 65),Z6932,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R (R (R Z7796 u31 31) u64 64) u128 128),Z2681,Z2681⟩,Z3858⟩,⟨⟨(R Z964 u91 91),Z5866,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,(R (R Z7142 u31 31) u111 111),Z1984,Z1984⟩,(R u117 Z2848 117),(R Z4355 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5218 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,Z6402,Z1235,Z1235⟩,⟨Z2252,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2252,Z2252⟩,Z3094⟩,⟨⟨(R u65 Z431 65),(R Z5427 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,(R Z6784 u31 31),Z1479,Z1479⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R (R Z7631 u64 64) u111 111) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3595⟩,⟨⟨(R u14 Z670 14),Z5735,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1797,(R (R Z6981 u64 64) u128 128),Z1797,Z1797⟩,⟨Z2710,(R (R (R Z7850 u64 64) u111 111) u128 128),Z2710,Z2710⟩,Z3883⟩,⟨⟨(R u68 Z1002 68),Z6030,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2035,Z7191,Z2035,Z2035⟩,(R Z2909 u128 128),Z4412⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5295,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1310,Z6630,Z1310,Z1310⟩,⟨Z2287,(R (R Z7452 u64 64) u128 128),Z2287,Z2287⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5489 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u22 (R u14 Z1517 14) 22),Z6844,(R u22 (R u14 Z1517 14) 22),(R u22 (R u14 Z1517 14) 22)⟩,⟨Z2585,(R (R Z7687 u64 64) u128 128),Z2585,Z2585⟩,Z3718⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z5777 u106 106),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u4 Z1833 4),Z7038,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2741 117),Z4238⟩,⟨⟨(R u117 Z1065 117),(R Z6134 u31 31),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z2071 102),(R Z7239 u31 31),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z2937 121),(R Z4578 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,Z6250,Z1161,Z1161⟩,⟨Z2154,Z7297,Z2154,Z2154⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z340 4),Z5338,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1394,(R Z6722 u31 31),Z1394,Z1394⟩,⟨(R u109 (R u102 Z2382 102) 109),(R Z7492 u31 31),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3413⟩,⟨⟨(R u68 Z589 68),(R Z5549 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),Z6904,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,(R Z7763 u111 111),Z2663,Z2663⟩,Z3803⟩,⟨⟨Z899,Z5843,Z899,Z899⟩,⟨(R u102 Z1964 102),(R Z7098 u31 31),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u63 (R u53 Z2808 53) 63),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4722,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u22 Z1185 22),Z6326,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2224,(R Z7359 u111 111),Z2224,Z2224⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z378 68),Z5400,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1438 96),Z6754,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2465,Z7576,Z2465,Z2465⟩,Z3566⟩,⟨⟨(R u14 Z658 14),Z5581,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1734 u38 38),(R Z6937 u31 31),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2693,(R (R Z7822 u64 64) u128 128),Z2693,Z2693⟩,Z3862⟩,⟨⟨(R Z969 u91 91),Z5966,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2002,(R Z7155 u111 111),Z2002,Z2002⟩,Z2878,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5233,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),Z6486,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z7406,Z2259,Z2259⟩,(R Z3101 u128 128)⟩,⟨⟨(R u14 Z459 14),(R Z5460 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1495 u125 125),(R (R Z6792 u64 64) u128 128),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z7643 u31 31),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3633⟩,⟨⟨(R u14 Z676 14),Z5747,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1805,(R Z6992 u31 31),Z1805,Z1805⟩,Z2716,(R Z3915 u91 91)⟩,⟨⟨(R u68 Z1010 68),Z6046,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u38 38),(R Z7199 u111 111),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z2917 57),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u22 (R u14 Z242 14) 22),Z5301,(R u22 (R u14 Z242 14) 22),(R u22 (R u14 Z242 14) 22)⟩,⟨Z1315,Z6654,Z1315,Z1315⟩,⟨(R Z2292 u106 106),Z7461,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z546,(R Z5495 u91 91),Z546,Z546⟩,⟨(R u96 Z1527 96),(R Z6852 u31 31),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2608,(R (R (R Z7704 u31 31) u64 64) u128 128),Z2608,Z2608⟩,Z3729⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5784 u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1838 4),(R (R Z7052 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),Z4248⟩,⟨⟨(R u22 Z1082 22),Z6154,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2081,(R Z7248 u31 31),Z2081,Z2081⟩,(R u121 Z2944 121),(R Z4584 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1098 22),Z6170,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u121 Z2123 121),(R Z7275 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u15 Z301 15),Z5308,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1335,Z6682,Z1335,Z1335⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7472,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3325⟩,⟨⟨(R u4 Z557 4),(R Z5501 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1581 96),(R (R Z6880 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2623,(R Z7735 u31 31),Z2623,Z2623⟩,Z3762⟩,⟨⟨(R u96 Z804 96),Z5800,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),(R (R Z7067 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2758 53),Z4270⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4678,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1169,Z6274,Z1169,Z1169⟩,⟨Z2189,Z7322,Z2189,Z2189⟩,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u4 Z351 4),(R Z5376 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1409,Z6738,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7521 u64 64) u128 128),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3465⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z5566,(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6914 u111 111),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2670,(R (R (R Z7781 u31 31) u64 64) u128 128),Z2670,Z2670⟩,Z3829⟩,⟨⟨(R Z915 u86 86),Z5850,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z7119 u31 31),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R u63 (R u53 Z2821 53) 63),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5202,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),(R (R Z6346 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,(R Z7365 u31 31),Z2239,Z2239⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z418 65),Z5408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6769,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2477 u64 64),Z7593,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3577⟩,⟨⟨(R u14 Z663 14),(R Z5715 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1765,Z6948,Z1765,Z1765⟩,⟨Z2700,(R (R Z7836 u64 64) u128 128),Z2700,Z2700⟩,Z3875⟩,⟨⟨(R u4 Z980 4),(R Z5994 u31 31),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z7169 u64 64) u128 128),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,Z2895,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5275 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1282 u91 91),(R (R Z6530 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2268,(R (R Z7433 u64 64) u128 128),Z2268,Z2268⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5471 u91 91) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1500,(R Z6809 u31 31),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩,⟨⟨(R u15 Z712 15),(R Z5759 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1816,(R Z7019 u111 111),Z1816,Z1816⟩,(R u53 Z2726 53),Z4198⟩,⟨⟨Z1018,Z6106,Z1018,Z1018⟩,⟨(R u102 Z2058 102),Z7215,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u57 Z2928 57),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1151 u31 31),(R Z6198 u31 31),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2137,(R Z7284 u111 111),Z2137,Z2137⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z329 u79 79),(R Z5323 u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1339,(R (R Z6710 u64 64) u128 128),Z1339,Z1339⟩,⟨Z2348,(R Z7480 u111 111),Z2348,Z2348⟩,Z3341⟩,⟨⟨(R u68 Z574 68),Z5535,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1635 96),Z6885,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2645,(R (R (R Z7740 u31 31) u64 64) u128 128),Z2645,Z2645⟩,Z3778⟩,⟨⟨(R u65 Z845 65),Z5811,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),Z7076,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2781 117),Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4693,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1177,(R (R Z6290 u64 64) u128 128),Z1177,Z1177⟩,⟨Z2198,Z7341,Z2198,Z2198⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u68 Z365 68),Z5383,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1419 u32 32),Z6744,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7535 u31 31),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3531⟩,⟨⟨(R u109 Z645 109),Z5570,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u1 Z1674 1),Z6922,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2674,(R (R (R Z7790 u31 31) u64 64) u128 128),Z2674,Z2674⟩,Z3837⟩,⟨⟨Z924,Z5860,Z924,Z924⟩,⟨(R u102 Z1976 102),(R Z7134 u111 111),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u117 Z2836 117),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5213 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1226 96),(R Z6366 u31 31),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2243,(R Z7380 u111 111),Z2243,Z2243⟩,Z3087⟩,⟨⟨(R u65 Z427 65),(R Z5422 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,Z6781,Z1475,Z1475⟩,⟨Z2493,(R (R (R Z7604 u31 31) u64 64) u128 128),Z2493,Z2493⟩,Z3591⟩,⟨⟨(R u14 Z667 14),Z5721,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1788,(R (R Z6970 u64 64) u128 128),Z1788,Z1788⟩,⟨Z2706,(R (R Z7845 u64 64) u128 128),Z2706,Z2706⟩,Z3880⟩,⟨⟨(R u4 Z989 4),(R Z6018 u111 111),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2028 u111 111),(R Z7179 u31 31),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z2906 u128 128),Z4402⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5292,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1300,(R (R (R Z6597 u31 31) u64 64) u128 128),Z1300,Z1300⟩,⟨Z2276,(R Z7444 u31 31),Z2276,Z2276⟩,(R Z3183 u61 61)⟩,⟨⟨(R u15 Z500 15),(R Z5478 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u22 (R u14 Z1508 14) 22),Z6829,(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,⟨Z2576,(R (R Z7681 u64 64) u128 128),Z2576,Z2576⟩,Z3691⟩,⟨⟨(R u15 Z720 15),(R Z5771 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1825 4),(R (R Z7033 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R u53 Z2736 53) u61 61),Z4228⟩,⟨⟨(R u53 Z1038 53),Z6122,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z2067 102),Z7232,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z2933 121),(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4662,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1156,(R Z6222 u111 111),Z1156,Z1156⟩,⟨Z2147,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2147,Z2147⟩,(R u121 Z2973 121)⟩,⟨⟨Z334,Z5334,Z334,Z334⟩,⟨(R Z1363 u31 31),Z6717,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u14 Z2367 14),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3355⟩,⟨⟨(R u68 Z583 68),(R Z5545 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),(R Z6898 u111 111),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2660,Z7755,Z2660,Z2660⟩,Z3787⟩,⟨⟨Z864,Z5839,Z864,Z864⟩,⟨(R u53 Z1887 53),Z7085,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 (R u102 Z2787 102) 117),Z4303⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4712,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,(R Z6314 u31 31),Z1181,Z1181⟩,⟨Z2215,(R Z7353 u31 31),Z2215,Z2215⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z372 68),Z5397,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1433 96),Z6749,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2459,(R (R (R Z7565 u64 64) u111 111) u128 128),Z2459,Z2459⟩,Z3540⟩,⟨⟨(R u14 Z655 14),Z5577,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1706 u101 101),Z6934,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2689,(R (R Z7802 u64 64) u128 128),Z2689,Z2689⟩,Z3859⟩,⟨⟨Z966,Z5869,Z966,Z966⟩,⟨Z1986,(R (R (R Z7144 u31 31) u64 64) u128 128),Z1986,Z1986⟩,(R Z2857 u127 127),(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5219 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1239 57),Z6422,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,(R (R Z7397 u64 64) u128 128),Z2253,Z2253⟩,Z3098⟩,⟨⟨Z436,(R Z5428 u91 91),Z436,Z436⟩,⟨Z1481,Z6787,Z1481,Z1481⟩,⟨(R Z2502 u111 111),(R (R Z7632 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3596⟩,⟨⟨(R u14 Z671 14),Z5736,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1799,(R Z6983 u31 31),Z1799,Z1799⟩,⟨Z2713,(R (R Z7851 u64 64) u128 128),Z2713,Z2713⟩,Z3884⟩,⟨⟨(R u68 Z1004 68),Z6034,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2038,Z7192,Z2038,Z2038⟩,(R Z2910 u128 128),Z4414⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5296,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,Z6634,Z1311,Z1311⟩,⟨(R Z2289 u106 106),(R Z7457 u31 31),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z543 u91 91),(R Z5490 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u22 Z1518 22),(R Z6845 u111 111),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2600,(R Z7688 u31 31),Z2600,Z2600⟩,Z3719⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z5779 u106 106),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u4 Z1834 4),Z7039,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2742 117),Z4242⟩,⟨⟨(R u117 Z1067 117),Z6142,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z2072 102),Z7243,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z2938 121),(R Z4581 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1163,Z6254,Z1163,Z1163⟩,⟨Z2157,(R Z7298 u31 31),Z2157,Z2157⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z341 4),Z5366,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1396,(R (R Z6730 u64 64) u128 128),Z1396,Z1396⟩,⟨(R u102 Z2388 102),Z7494,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3418⟩,⟨⟨(R u68 Z590 68),Z5552,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1653 96),Z6906,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2665,(R (R Z7765 u64 64) u128 128),Z2665,Z2665⟩,Z3806⟩,⟨⟨Z905,Z5844,Z905,Z905⟩,⟨(R u102 Z1965 102),Z7108,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u53 Z2810 53),(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4723,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u22 Z1186 22),Z6330,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2225,(R (R Z7361 u64 64) u128 128),Z2225,Z2225⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z379 68),Z5401,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1439 96),(R Z6755 u31 31),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2467,(R (R Z7577 u64 64) u128 128),Z2467,Z2467⟩,Z3568⟩,⟨⟨(R u14 Z659 14),Z5582,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1735 u38 38),Z6941,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2694,(R Z7824 u111 111),Z2694,Z2694⟩,Z3866⟩,⟨⟨Z970,Z5970,Z970,Z970⟩,⟨Z2003,(R (R Z7162 u64 64) u128 128),Z2003,Z2003⟩,(R Z2880 u64 64),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5259,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),(R (R Z6490 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,(R (R Z7410 u64 64) u128 128),Z2261,Z2261⟩,Z3102⟩,⟨⟨Z464,(R (R Z5466 u91 91) u106 106),Z464,Z464⟩,⟨(R Z1496 u125 125),Z6793,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2506 u128 128),Z7644,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3639⟩,⟨⟨(R u15 Z706 15),Z5748,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1808,(R Z6998 u111 111),Z1808,Z1808⟩,Z2717,Z3966⟩,⟨⟨(R u68 Z1012 68),Z6058,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u38 38),(R (R Z7201 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z2918 57),Z4520⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),Z5303,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1316,(R Z6662 u111 111),Z1316,Z1316⟩,⟨Z2293,Z7466,Z2293,Z2293⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z5496 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1530 96),(R (R Z6853 u31 31) u111 111),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2609,(R (R Z7722 u64 64) u128 128),Z2609,Z2609⟩,Z3730⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5786 u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1839,Z7053,Z1839,Z1839⟩,Z2753,(R Z4254 u91 91)⟩,⟨⟨(R u22 Z1087 22),(R Z6158 u111 111),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2083,(R Z7254 u111 111),Z2083,Z2083⟩,(R (R u121 Z2945 121) u125 125),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1101 22),Z6174,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u121 Z2125 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z317,Z5310,Z317,Z317⟩,⟨Z1336,(R (R Z6686 u64 64) u128 128),Z1336,Z1336⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R Z7473 u64 64) u128 128),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,Z3331⟩,⟨⟨(R u4 Z563 4),(R Z5503 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2634,(R Z7736 u31 31),Z2634,Z2634⟩,Z3763⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5803,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1857 68),Z7071,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 (R u22 Z2760 22) 53),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4682,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1172,Z6278,Z1172,Z1172⟩,⟨Z2190,(R Z7323 u31 31),Z2190,Z2190⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z352 4),(R Z5377 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1410,(R Z6739 u31 31),Z1410,Z1410⟩,⟨(R u63 Z2418 63),(R Z7522 u31 31),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3467⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z5567,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6916 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2671,(R (R Z7784 u31 31) u111 111),Z2671,Z2671⟩,Z3830⟩,⟨⟨(R Z916 u86 86),Z5853,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z7127 u64 64) u128 128),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u53 Z2822 53),(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5204,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1213 96),Z6350,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2240 u111 111),(R Z7366 u31 31),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z421 65),Z5413,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z6770 u31 31),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2478 u64 64),(R (R Z7596 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3585⟩,⟨⟨(R u14 Z664 14),Z5718,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1773,Z6949,Z1773,Z1773⟩,⟨Z2703,(R (R Z7839 u64 64) u128 128),Z2703,Z2703⟩,Z3876⟩,⟨⟨(R u4 Z984 4),Z6006,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R (R Z7171 u64 64) u111 111) u128 128),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,Z2898,Z4386⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5278,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1288,Z6554,Z1288,Z1288⟩,⟨Z2273,Z7439,Z2273,Z2273⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5474 u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u22 Z1505 22),Z6810,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3652⟩,⟨⟨(R u15 Z714 15),(R Z5768 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1817,(R (R Z7021 u64 64) u128 128),Z1817,Z1817⟩,(R u53 Z2729 53),(R Z4214 u106 106)⟩,⟨⟨Z1023,Z6110,Z1023,Z1023⟩,⟨(R u102 Z2059 102),(R Z7224 u111 111),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R u57 Z2929 57) u61 61),(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1153 u31 31),Z6206,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2138,(R (R Z7286 u64 64) u128 128),Z2138,Z2138⟩,(R u57 Z2954 57)⟩,⟨⟨Z330,(R Z5324 u91 91),Z330,Z330⟩,⟨Z1340,Z6713,Z1340,Z1340⟩,⟨Z2360,(R (R Z7482 u64 64) u128 128),Z2360,Z2360⟩,Z3351⟩,⟨⟨(R u68 Z577 68),Z5537,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),Z6886,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2647,(R (R Z7747 u64 64) u128 128),Z2647,Z2647⟩,Z3780⟩,⟨⟨(R u65 Z849 65),Z5812,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),Z7078,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u102 Z2782 102) 117),Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4702,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1178,Z6294,Z1178,Z1178⟩,⟨Z2207,(R (R Z7342 u64 64) u128 128),Z2207,Z2207⟩,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u68 Z366 68),Z5386,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1420 u32 32),(R Z6745 u111 111),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R (R Z7536 u31 31) u111 111),Z2454,Z2454⟩,Z3534⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5572,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R Z6923 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R (R Z7793 u31 31) u64 64) u128 128),Z2677,Z2677⟩,Z3841⟩,⟨⟨Z928,Z5863,Z928,Z928⟩,⟨Z1977,(R (R Z7136 u64 64) u128 128),Z1977,Z1977⟩,(R u117 Z2844 117),(R Z4353 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5215 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1228 96),Z6394,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2245,(R (R Z7387 u64 64) u128 128),Z2245,Z2245⟩,Z3092⟩,⟨⟨(R u65 Z428 65),(R Z5424 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z6782,Z1476,Z1476⟩,⟨Z2495,(R (R Z7622 u64 64) u128 128),Z2495,Z2495⟩,Z3593⟩,⟨⟨(R u14 Z668 14),Z5723,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1789,Z6976,Z1789,Z1789⟩,⟨Z2707,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2707,Z2707⟩,Z3881⟩,⟨⟨(R u4 Z990 4),Z6022,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R Z7187 u64 64) u128 128),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,(R Z2907 u128 128),Z4406⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5293,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1302,(R (R (R Z6598 u31 31) u64 64) u128 128),Z1302,Z1302⟩,⟨Z2278,Z7449,Z2278,Z2278⟩,Z3204⟩,⟨⟨(R u15 Z512 15),(R Z5479 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u22 Z1509 22),(R (R Z6838 u64 64) u128 128),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2581,(R (R Z7684 u64 64) u128 128),Z2581,Z2581⟩,Z3696⟩,⟨⟨(R u15 Z723 15),(R Z5772 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1827 4),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2737 117),Z4230⟩,⟨⟨(R u117 Z1062 117),Z6126,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z2068 102),Z7236,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z2934 121),(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1157,(R (R Z6230 u64 64) u128 128),Z1157,Z1157⟩,⟨Z2149,(R (R Z7292 u64 64) u128 128),Z2149,Z2149⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z335 4),Z5335,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1364 u31 31),Z6718,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u109 (R u102 Z2376 102) 109),(R (R Z7488 u64 64) u128 128),(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,Z3357⟩,⟨⟨(R u68 Z586 68),(R Z5546 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),Z6902,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2661,(R (R Z7758 u64 64) u128 128),Z2661,Z2661⟩,Z3789⟩,⟨⟨(R u22 Z875 22),Z5840,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u102 Z1961 102),(R Z7086 u31 31),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2806,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4714,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,Z6318,Z1182,Z1182⟩,⟨Z2219,Z7355,Z2219,Z2219⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z373 68),Z5398,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1435,Z6750,Z1435,Z1435⟩,⟨Z2461,(R Z7569 u31 31),Z2461,Z2461⟩,Z3550⟩,⟨⟨(R u14 Z656 14),Z5578,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1712,Z6935,Z1712,Z1712⟩,⟨Z2690,(R (R Z7814 u64 64) u128 128),Z2690,Z2690⟩,Z3860⟩,⟨⟨(R Z967 u91 91),Z5957,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1990,(R Z7149 u111 111),Z1990,Z1990⟩,Z2859,(R Z4357 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5220 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),Z6442,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z7398,Z2254,Z2254⟩,(R Z3099 u128 128)⟩,⟨⟨(R u14 Z452 14),(R Z5429 u91 91),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1485,Z6789,Z1485,Z1485⟩,⟨(R (R Z2503 u111 111) u128 128),Z7641,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3613⟩,⟨⟨(R u14 Z672 14),Z5740,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1802,(R Z6989 u111 111),Z1802,Z1802⟩,⟨Z2714,(R (R (R Z7852 u64 64) u111 111) u128 128),Z2714,Z2714⟩,Z3885⟩,⟨⟨(R u68 Z1006 68),Z6038,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2039,(R Z7193 u31 31),Z2039,Z2039⟩,(R Z2911 u128 128),Z4416⟩⟩,⟨⟨⟨(R Z225 u101 101),Z5299,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1312,(R Z6642 u111 111),Z1312,Z1312⟩,⟨(R Z2290 u106 106),(R (R Z7458 u31 31) u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5491 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u14 Z1519 14),(R (R Z6847 u64 64) u128 128),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2602,(R (R Z7696 u64 64) u128 128),Z2602,Z2602⟩,Z3725⟩,⟨⟨Z758,(R Z5781 u106 106),Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z7044 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2745 117),Z4244⟩,⟨⟨(R u117 Z1069 117),Z6146,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2073,(R Z7245 u111 111),Z2073,Z2073⟩,(R u121 Z2942 121),(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4667,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,(R Z6258 u31 31),Z1164,Z1164⟩,⟨Z2158,(R Z7304 u111 111),Z2158,Z2158⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z345 4),Z5371,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1397,Z6732,Z1397,Z1397⟩,⟨(R u63 Z2407 63),(R (R Z7500 u64 64) u128 128),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3422⟩,⟨⟨(R u68 Z592 68),Z5554,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6907,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2666,(R (R (R Z7767 u64 64) u111 111) u128 128),Z2666,Z2666⟩,Z3823⟩,⟨⟨(R Z911 u86 86),Z5845,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u102 Z1968 102),(R Z7109 u31 31),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u63 (R u53 Z2817 53) 63),(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4724,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1189,Z6334,Z1189,Z1189⟩,⟨(R Z2236 u111 111),(R Z7362 u31 31),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z387,Z5403,Z387,Z387⟩,⟨(R Z1444 u91 91),(R (R Z6763 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2469,(R Z7579 u31 31),Z2469,Z2469⟩,Z3570⟩,⟨⟨(R u14 Z660 14),Z5584,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u102 Z1744 102),(R Z6943 u111 111),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2697,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2697,Z2697⟩,Z3868⟩,⟨⟨(R u4 Z973 4),Z5974,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2009,(R Z7164 u111 111),Z2009,Z2009⟩,(R Z2881 u64 64),(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5261,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z6494,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,(R Z7414 u31 31),Z2264,Z2264⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z487 u78 78),(R (R Z5467 u91 91) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1497 u125 125),Z6796,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7651 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3642⟩,⟨⟨(R u15 Z707 15),Z5750,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1813,(R (R Z7000 u64 64) u128 128),Z1813,Z1813⟩,Z2718,Z4190⟩,⟨⟨(R u68 Z1013 68),Z6062,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2054 u38 38),Z7202,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u57 Z2920 57),Z4528⟩⟩,⟨⟨⟨Z281,Z5304,Z281,Z281⟩,⟨Z1326,Z6666,Z1326,Z1326⟩,⟨(R Z2294 u106 106),(R (R Z7467 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z5497 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,(R (R (R Z6855 u31 31) u64 64) u128 128),Z1533,Z1533⟩,⟨Z2610,(R (R Z7726 u64 64) u128 128),Z2610,Z2610⟩,Z3756⟩,⟨⟨(R u15 Z765 15),Z5796,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1848 68),Z7057,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2754 53),(R Z4256 u91 91)⟩,⟨⟨(R u22 Z1088 22),Z6162,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u57 Z2086 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2946,Z4602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23663 ok23663)
