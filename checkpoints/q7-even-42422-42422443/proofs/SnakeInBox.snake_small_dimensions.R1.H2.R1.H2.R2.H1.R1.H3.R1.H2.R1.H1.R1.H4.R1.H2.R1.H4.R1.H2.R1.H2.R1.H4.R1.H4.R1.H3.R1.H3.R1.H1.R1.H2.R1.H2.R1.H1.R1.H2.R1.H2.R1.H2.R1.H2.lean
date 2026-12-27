import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s18004 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 1035945568885194796) (lf 1204357) (lf 1204357)) (node (lf 16174686377) (lf 1022438076188426328) (lf 16174686377) (lf 16174686377)) (lf 12986944728738600517712) (lf 3424599)) (node (node (lf 113811198828687) (lf 1035941170838618164) (lf 113811198828687) (lf 113811198828687)) (node (lf 140200551768223) (lf 6789077440436839301140) (lf 140200551768223) (lf 140200551768223)) (lf 614443) (lf 131951999639664)) (node (node (lf 14563877013) (lf 9371981919621785370682) (lf 14563877013) (lf 14563877013)) (node (lf 100344237589254090412032012) (lf 101165807632416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 974931) (lf 1080981567373705302)) (node (node (lf 55528894341157) (lf 1022398488668962828) (lf 55528894341157) (lf 55528894341157)) (lf 103367511432038389123694614) (lf 1024123) (lf 1117005967889727566))) (node (node (node (lf 1613957) (lf 1080990361923141676) (lf 1613957) (lf 1613957)) (node (lf 3825623079) (lf 6789068428839538032652) (lf 3825623079) (lf 3825623079)) (lf 1876195) (lf 3408231)) (node (node (lf 11879456911) (lf 1135030259721961524) (lf 11879456911) (lf 11879456911)) (node (lf 14161600707) (lf 7969732111551181389844) (lf 14161600707) (lf 14161600707)) (lf 7584194637) (lf 136348368306220)) (node (node (lf 6241394715) (lf 1035951066443415628) (lf 6241394715) (lf 6241394715)) (node (lf 1071970524325265550) (lf 104464611000356) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131109) (lf 10603626540)) (node (node (lf 7046766631) (lf 15234875406) (lf 7046766631) (lf 7046766631)) (lf 103972048137830297584074776) (lf 140204243271870) (lf 1080990365010231398))) (node (node (node (lf 1253509) (lf 1144009971319865390) (lf 1253509) (lf 1253509)) (node (lf 94905178124557991190806554) (lf 720652912501719052) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 108203214782563297027211302) (lf 3473779)) (node (node (lf 14161207443) (lf 927843783054819386) (lf 14161207443) (lf 14161207443)) (node (lf 127007486173379) (lf 118757188632596) (lf 127007486173379) (lf 127007486173379)) (lf 8523735143) (lf 139646903238708)) (node (node (lf 761869) (lf 8855473096552094679118) (lf 761869) (lf 761869)) (node (lf 1008921229322158224) (lf 891817186132803646) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 991351) (lf 1116988375703683118)) (node (node (lf 3959791659) (lf 1022424878290599968) (lf 3959791659) (lf 3959791659)) (lf 14765670602) (lf 3277089) (lf 5100699692))) (node (node (node (lf 10403045515) (lf 1026922976333217844) (lf 10403045515) (lf 10403045515)) (node (lf 1024053) (lf 8117540246923703418892) (lf 1024053) (lf 1024053)) (lf 136905372803303) (lf 3359103)) (node (node (lf 963857191877664902) (lf 8855401027962940342330) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 14564270277) (lf 720660609083113498) (lf 14564270277) (lf 14564270277)) (lf 1974385) (lf 1116994971229945914)) (node (node (lf 1318945) (lf 9372081014206750490710) (lf 1318945) (lf 1318945)) (node (lf 5973254165) (lf 990906273539784784) (lf 5973254165) (lf 5973254165)) (lf 13872496543863466164312) (lf 963872585442574394)) (node (node (lf 91277957943850287122169870) (lf 1022431476434206768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16980386013) (lf 3375437) (lf 1080966172666970156)))) (node (node (node (node (lf 1597575) (lf 1144031961552699436) (lf 1597575) (lf 1597575)) (node (lf 434227) (lf 15235481688) (lf 434227) (lf 434227)) (lf 123709890961617) (lf 3408225)) (node (node (lf 7600842271574514024582) (lf 1144027563506122804) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819243169) (lf 7231817312605183361044) (lf 12819243169) (lf 12819243169)) (lf 1941707) (lf 139648581034110)) (node (node (lf 7969822190145161576596) (lf 9298276008120105762874) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1695823) (lf 891800693458386976) (lf 1695823) (lf 1695823)) (lf 2007267) (lf 1080987064931844192)) (node (node (lf 125355399856260) (lf 1022408384273760268) (lf 125355399856260) (lf 125355399856260)) (lf 972895731106496662) (lf 14020088513050675347548) (lf 1026938373388664918))) (node (node (node (lf 581639) (lf 1135039055815114796) (lf 581639) (lf 581639)) (node (lf 4228177943) (lf 8117234002149041668108) (lf 4228177943) (lf 4228177943)) (lf 1876069) (lf 3359083)) (node (node (lf 14026940557) (lf 1117018059967332404) (lf 14026940557) (lf 14026940557)) (node (lf 109964384813188) (lf 7969822183543728963604) (lf 109964384813188) (lf 109964384813188)) (lf 7315693613) (lf 837765197262700590)) (node (node (lf 221197) (lf 1080990361923141708) (lf 221197) (lf 221197)) (node (lf 62128917192783) (lf 101166210285606) (lf 62128917192783) (lf 62128917192783)) (lf 1024117) (lf 117658348077100)) (node (node (lf 11342766245) (lf 1022405086409916438) (lf 11342766245) (lf 11342766245)) (lf 136903762043081) (lf 3416479) (lf 1135039058096914544))) (node (node (node (lf 1384593) (lf 8855274920576303972398) (lf 1384593) (lf 1384593)) (node (lf 104466155454618) (lf 96766418878476) (lf 104466155454618) (lf 104466155454618)) (lf 9076870068535266394310) (lf 3408249)) (node (node (lf 83572884127876) (lf 1080966172667117626) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486466154191170060422) (lf 9932881940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735087) (lf 1008908577555300357)) (node (node (lf 88521357582479) (lf 9372081009808703979598) (lf 88521357582479) (lf 88521357582479)) (node (lf 1728595) (lf 12751454270) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 10603823156)) (node (node (lf 11745452171) (lf 1022438072430329888) (lf 11745452171) (lf 11745452171)) (lf 14094516378) (lf 3391797) (lf 125351036878892))) (node (node (node (lf 13624369291) (lf 1135009369000722484) (lf 13624369291) (lf 13624369291)) (node (lf 8523341883) (lf 9396011020) (lf 8523341883) (lf 8523341883)) (lf 136904835899561) (lf 3473791)) (node (node (lf 3825410071) (lf 8412724206189379584058) (lf 3825410071) (lf 3825410071)) (node (lf 15638143177) (lf 101165404979226) (lf 15638143177) (lf 15638143177)) (lf 13577312605488510795824) (lf 1144016568994218042)) (node (node (lf 123705863954585) (lf 9371981940512506298464) (lf 123705863954585) (lf 123705863954585)) (node (lf 12544308438262308438036) (lf 990910671586295896) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 13872496542763149099064) (lf 1080966175754420282)) (node (node (lf 7010555477762724118670) (lf 1022435875017654328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 69825498701903) (lf 3490125) (lf 113254932774956)))) (node (node (node (node (lf 1335443) (lf 1117015860944044076) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 127558583386206) (lf 12550824083) (lf 12550824083)) (lf 123709823844560) (lf 3514795)) (node (node (lf 2214731789) (lf 1080981565829988404) (lf 2214731789) (lf 2214731789)) (node (lf 12752126112) (lf 6789122476433113088020) (lf 12752126112) (lf 12752126112)) (lf 1958059) (lf 102263507337260)) (node (node (lf 10671579275) (lf 1117005965339246668) (lf 10671579275) (lf 10671579275)) (node (lf 52232104501263) (lf 118757993938976) (lf 52232104501263) (lf 52232104501263)) (lf 2023635) (lf 1117024657909678192)) (node (node (lf 96218610196643) (lf 124803965763596) (lf 96218610196643) (lf 96218610196643)) (lf 1108003719927611542) (lf 16980476124) (lf 1026943870946803808))) (node (node (node (lf 1630343) (lf 1144052852273938476) (lf 1630343) (lf 1630343)) (node (lf 8120639541) (lf 82472767504396) (lf 8120639541) (lf 8120639541)) (lf 107598678076771388835266596) (lf 3408241)) (node (node (lf 1543675923) (lf 1117019159478976564) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 104463537258516) (lf 1630279) (lf 1630279)) (lf 16175177957) (lf 8926101556)) (node (node (lf 270357) (lf 1144050653250650188) (lf 270357) (lf 270357)) (node (lf 101553310987325458780586000) (lf 7674728336952530599984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 958517) (lf 136350046027820)) (node (node (lf 11879653541) (lf 1022435872735952918) (lf 11879653541) (lf 11879653541)) (lf 1117015867454570696) (lf 3178761) (lf 1144052854421438588))) (node (node (node (lf 1646761) (lf 8412724199592309817390) (lf 1646761) (lf 1646761)) (node (lf 3959857197) (lf 104463000387596) (lf 3959857197) (lf 3959857197)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 1237015) (lf 8265069188806141919290) (lf 1237015) (lf 1237015)) (node (lf 5436416071) (lf 90170020102166) (lf 5436416071) (lf 5436416071)) (lf 16175194319) (lf 1026922978548154426)) (node (node (lf 105014032031887) (lf 9371954913417183887446) (lf 105014032031887) (lf 105014032031887)) (node (lf 1761491) (lf 120959433146436) (lf 1761491) (lf 1761491)) (lf 16712130791) (lf 125354929586228)) (node (node (lf 3288703013) (lf 1022408385884373028) (lf 3288703013) (lf 3288703013)) (lf 794717) (lf 3473719) (lf 138546787024940))) (node (node (node (lf 9664831620) (lf 123151745384500) (lf 9664831620) (lf 9664831620)) (node (lf 12819325087) (lf 7674566188674247294990) (lf 12819325087) (lf 12819325087)) (lf 9150634525732254580904) (lf 10604290100)) (node (node (lf 5972959257) (lf 9371954898024021098554) (lf 5972959257) (lf 5972959257)) (node (lf 13893197963) (lf 114359544709146) (lf 13893197963) (lf 13893197963)) (lf 132507057660081) (lf 963883579015348302)) (node (node (lf 15100813465) (lf 9372081019704308629600) (lf 15100813465) (lf 15100813465)) (node (lf 52232775721031) (lf 14764720220) (lf 52232775721031) (lf 52232775721031)) (lf 136905641107641) (lf 117658348077132)) (node (node (lf 8781505959783715618958) (lf 990896378270679102) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53332690051105) (lf 3260753) (lf 131948912148524)))) (node (node (node (node (lf 565253) (lf 1080989262411497516) (lf 565253) (lf 565253)) (node (lf 3825639445) (lf 639588119208902668) (lf 3825639445) (lf 3825639445)) (lf 1013430876934635680) (lf 3457381)) (node (node (lf 5436088337) (lf 1026943867054456884) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 8117288049742616723476) (lf 13356277955) (lf 13356277955)) (lf 1071986468854513834) (lf 123154228576300)) (node (node (lf 837756402512576650) (lf 1080981565829988428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 936862535504150670) (lf 127554087092256) (lf 936862535504150670) (lf 936862535504150670)) (lf 1728691) (lf 1144046255673950320)) (node (node (lf 1035920284480454790) (lf 1022413881966198798) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8120901719) (lf 14093884496544902398014) (lf 1144037461258649696))) (node (node (node (lf 1253511) (lf 1008901980485484590) (lf 1253511) (lf 1253511)) (node (lf 16711622809) (lf 8559982881516640485388) (lf 16711622809) (lf 16711622809)) (lf 9003074083391570215076) (lf 3506545)) (node (node (lf 12013707411) (lf 1144046255204073524) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 891794096388620308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211047) (lf 125353251864628)) (node (node (lf 761889) (lf 9298122896727891165262) (lf 761889) (lf 761889)) (node (lf 123709085573265) (lf 7231979461982978293816) (lf 123709085573265) (lf 123709085573265)) (lf 2023543) (lf 837765198806204462)) (node (node (lf 15637815465) (lf 1022407286104293408) (lf 15637815465) (lf 15637815465)) (lf 9150593986187843141784) (lf 3326223) (lf 1026916379263352876))) (node (node (node (lf 9597722763) (lf 102259682132020) (lf 9597722763) (lf 9597722763)) (node (lf 8389091373) (lf 891789698342109196) (lf 8389091373) (lf 8389091373)) (lf 66528037642343) (lf 3416479)) (node (node (lf 118208171532435) (lf 9298086856935755857978) (lf 118208171532435) (lf 118208171532435)) (node (lf 14027399367) (lf 120956346138646) (lf 14027399367) (lf 14027399367)) (lf 16040911023) (lf 1035930175722176519)) (node (node (lf 855771900802187414) (lf 9298194958719975735382) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1728659) (lf 120959567364166) (lf 1728659) (lf 1728659)) (lf 16577781975) (lf 138549069316148)) (node (node (lf 90673421184014633310388236) (lf 1022435873809694758) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 8389369933) (lf 3350935) (lf 963872580610506796))) (node (node (node (lf 96217938927759) (lf 136347495530548) (lf 96217938927759) (lf 96217938927759)) (node (lf 17114325151) (lf 108861181181966) (lf 17114325151) (lf 17114325151)) (lf 893003) (lf 117658348478550)) (node (node (lf 12416393367) (lf 9371972912422530613306) (lf 12416393367) (lf 12416393367)) (node (lf 44535388872717) (lf 10335535130) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367919390896) (lf 1008923973335646294)) (node (node (lf 11476983971) (lf 9372081028500401651824) (lf 11476983971) (lf 11476983971)) (lf 103367511432038939215151174) (lf 1121531563521802424) (lf 963883580558852174)) (node (node (lf 11879702697) (lf 15235334214) (lf 11879702697) (lf 11879702697)) (lf 53332555800657) (lf 3473749) (lf 1008919572671741996))))) (node (node (node (node (node (lf 1335429) (lf 1080981565829988396) (lf 1335429) (lf 1335429)) (node (lf 16174686353) (lf 124809066037336) (lf 16174686353) (lf 16174686353)) (lf 12986944728738600517664) (lf 3490135)) (node (node (lf 6420178585566483398790) (lf 1080977167783411764) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1144019321196232862) (lf 675621314274443284) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 109412288176133264657432618) (lf 136350046150776)) (node (node (lf 12416458905) (lf 9150666026733141884986) (lf 12416458905) (lf 12416458905)) (node (lf 100344827939109294114947084) (lf 104464342564896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 679987) (lf 1117010364392734806)) (node (node (lf 92370051022980) (lf 1022399588180606988) (lf 92370051022980) (lf 92370051022980)) (lf 119311441748119) (lf 1040507) (lf 1135020366399242318))) (node (node (node (lf 122887) (lf 1117019159478976556) (lf 122887) (lf 122887)) (node (lf 4228325415) (lf 7231790286609372577804) (lf 4228325415) (lf 4228325415)) (lf 1892579) (lf 3424615)) (node (node (lf 14026940559) (lf 1144037459110920244) (lf 14026940559) (lf 14026940559)) (node (lf 8338874188302428700867) (lf 90169885884436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584194605) (lf 138547391594540)) (node (node (lf 1812111373) (lf 1080987063388209228) (lf 1812111373) (lf 1812111373)) (node (lf 1712209) (lf 114360215797796) (lf 1712209) (lf 1712209)) (lf 991349) (lf 102265185058860)) (node (node (lf 7046766629) (lf 1022413882368851988) (lf 7046766629) (lf 7046766629)) (lf 123709622509769) (lf 17114775742) (lf 1117019162029260902))) (node (node (node (lf 1384581) (lf 7600896323561772761134) (lf 1384581) (lf 1384581)) (node (lf 105015911276699) (lf 87970325725196) (lf 105015911276699) (lf 105015911276699)) (lf 131407277777063) (lf 3506547)) (node (node (lf 12013756563) (lf 963872580610654266) (lf 12013756563) (lf 12013756563)) (node (lf 127008023109831) (lf 990873288190951444) (lf 127008023109831) (lf 127008023109831)) (lf 7449927759) (lf 102263641702458)) (node (node (lf 88521357615255) (lf 9298194954321929224270) (lf 88521357615255) (lf 88521357615255)) (node (lf 1080978823360086160) (lf 114361960628286) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8523800679) (lf 1135002774213197870)) (node (node (lf 3959808043) (lf 1022425977802244128) (lf 3959808043) (lf 3959808043)) (lf 14765670554) (lf 3522861) (lf 113254932578348))) (node (node (node (lf 11476787339) (lf 1035930175722176564) (lf 11476787339) (lf 11476787339)) (node (lf 1024045) (lf 118756651761676) (lf 1024045) (lf 1024045)) (lf 132506789404873) (lf 3383707)) (node (node (lf 963857191810515078) (lf 9150548933142830039098) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15638012101) (lf 87971265249306) (lf 15638012101) (lf 15638012101)) (lf 62129454063665) (lf 1135009369605242938)) (node (node (lf 6509830169) (lf 8855464099248444571744) (lf 6509830169) (lf 6509830169)) (node (lf 12544308438262711205956) (lf 120960238452816) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 13872496543863466164280) (lf 1008908581716361274)) (node (node (lf 97318524477583) (lf 1022435874480783408) (lf 97318524477583) (lf 97318524477583)) (lf 16913268957) (lf 3391821) (lf 1116994970222805036)))) (node (node (node (node (lf 1204363) (lf 1026943867054456876) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 14496522328) (lf 3959857203) (lf 3959857203)) (lf 123709890961569) (lf 3440993)) (node (node (lf 1140973581) (lf 1008923970718318644) (lf 1140973581) (lf 1140973581)) (node (lf 12416589985) (lf 7674539170375017906196) (lf 12416589985) (lf 12416589985)) (lf 1941675) (lf 95666437472300)) (node (node (lf 1269787) (lf 9372062984415078187066) (lf 1269787) (lf 1269787)) (node (lf 52232238784583) (lf 108862389141536) (lf 52232238784583) (lf 52232238784583)) (lf 2007251) (lf 1035953267547095140)) (node (node (lf 125355601207428) (lf 1022421578413490188) (lf 125355601207428) (lf 125355601207428)) (lf 1108004270019068054) (lf 139104597410012) (lf 1080981568917209174))) (node (node (node (lf 1171591) (lf 1144046255204073516) (lf 1171591) (lf 1171591)) (node (lf 11437512784544570687526) (lf 666609716973174796) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 57731139018789) (lf 3457387)) (node (node (lf 11879587985) (lf 1135032458745249844) (lf 11879587985) (lf 11879587985)) (node (lf 1026930679425286276) (lf 101165002326036) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389501005) (lf 1026916381478387758)) (node (node (lf 6241345549) (lf 1117019159478976588) (lf 6241345549) (lf 6241345549)) (node (lf 53331750395977) (lf 108862791794726) (lf 53331750395977) (lf 53331750395977)) (lf 8389566517) (lf 123155906297900)) (node (node (lf 11879653543) (lf 1022418280549646358) (lf 11879653543) (lf 11879653543)) (lf 136903762043033) (lf 3514795) (lf 1144046257351671920))) (node (node (node (lf 1646737) (lf 9297996778346138517550) (lf 1646737) (lf 1646737)) (node (lf 104466155389082) (lf 101164465455116) (lf 104466155389082) (lf 104466155389082)) (lf 9076870068535266394278) (lf 3424633)) (node (node (lf 83572884127876) (lf 1135009369000869946) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486466157489772093574) (lf 127553281785876) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449731119) (lf 1008908580038639674)) (node (node (lf 105014166282391) (lf 8486511197877514797142) (lf 105014166282391) (lf 105014166282391)) (node (lf 712787) (lf 127556100358206) (lf 712787) (lf 712787)) (lf 974951) (lf 113260301500468)) (node (node (lf 12550758563) (lf 124805307940896) (lf 12550758563) (lf 12550758563)) (lf 1810525) (lf 3424565) (lf 126450682724396))) (node (node (node (lf 5167751181) (lf 1144016568389681204) (lf 5167751181) (lf 5167751181)) (node (lf 69823216705583) (lf 127552744914956) (lf 69823216705583) (lf 69823216705583)) (lf 136905372803273) (lf 3506559)) (node (node (lf 2214797333) (lf 8486511182484352008250) (lf 2214797333) (lf 2214797333)) (node (lf 5302231115) (lf 104463939911706) (lf 5302231115) (lf 5302231115)) (lf 132507192074417) (lf 125353251864652)) (node (node (lf 10805829777) (lf 9298240000213807661152) (lf 10805829777) (lf 10805829777)) (node (lf 12544308438262711091220) (lf 120960775323736) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 136905775456473) (lf 1116994972773449786)) (node (node (lf 8781505959783715651750) (lf 12348842040) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 69825364418639) (lf 3359055) (lf 117653516156972)))) (node (node (node (node (lf 1597587) (lf 1135030259721961516) (lf 1597587) (lf 1597587)) (node (lf 102266595197074) (lf 15571116136) (lf 102266595197074) (lf 102266595197074)) (lf 123709823844512) (lf 3375461)) (node (node (lf 3288473613) (lf 1117010363385823284) (lf 3288473613) (lf 3288473613)) (node (lf 104465954111648) (lf 7231844334202947633172) (lf 104465954111648) (lf 104465954111648)) (lf 1859787) (lf 102263641554988)) (node (node (lf 12550660251) (lf 1135020364117164108) (lf 12550660251) (lf 12550660251)) (node (lf 100949364644900102929465414) (lf 990879885260718112) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023603) (lf 1117024658043895920)) (node (node (lf 127005338427555) (lf 1044959917515800588) (lf 127005338427555) (lf 127005338427555)) (lf 1777753) (lf 2089087) (lf 1035951070201561184))) (node (node (node (lf 598033) (lf 837765192095268910) (lf 598033) (lf 598033)) (node (lf 8120639529) (lf 5903651734897633214476) (lf 8120639529) (lf 8120639529)) (lf 9003074085041039229124) (lf 3441009)) (node (node (lf 1812127763) (lf 1135033558256894004) (lf 1812127763) (lf 1812127763)) (node (lf 56630687948871) (lf 7674728321559367811092) (lf 56630687948871) (lf 56630687948871)) (lf 16980517101) (lf 113254932578309)) (node (node (lf 6241394709) (lf 1144052852273938508) (lf 6241394709) (lf 6241394709)) (node (lf 123709085573321) (lf 114361021104176) (lf 123709085573321) (lf 123709085573321)) (lf 16980582645) (lf 138549069316140)) (node (node (lf 12416524453) (lf 1022438071759241238) (lf 12416524453) (lf 12416524453)) (lf 1008925627905540248) (lf 3227913) (lf 837765192095219756))) (node (node (node (lf 7379454317793767374980) (lf 9298167915131978907694) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 483381) (lf 7674728317161321299980) (lf 483381) (lf 483381)) (lf 1908841) (lf 3187075)) (node (node (lf 10256777027746147745798) (lf 8486430117691059191866) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5973286981) (lf 91269531746326) (lf 5973286981) (lf 5973286981)) (lf 16175194287) (lf 1026922978682372154)) (node (node (lf 105014031999119) (lf 8486529212276024311894) (lf 105014031999119) (lf 105014031999119)) (node (lf 14430134467) (lf 13154107460) (lf 14430134467) (lf 14430134467)) (lf 16712130775) (lf 126454441230388)) (node (node (lf 26941055082509) (lf 1044959919126413348) (lf 26941055082509) (lf 26941055082509)) (lf 68725987057741) (lf 3391803) (lf 139646432870444))) (node (node (node (lf 1171471) (lf 125351037075508) (lf 1171471) (lf 1171471)) (node (lf 17114325179) (lf 720654012013346830) (lf 17114325179) (lf 17114325179)) (lf 9150666052579047833768) (lf 102265185689658)) (node (node (lf 5973155865) (lf 8486529196882861523002) (lf 5973155865) (lf 5973155865)) (node (lf 1663171) (lf 118757591285786) (lf 1663171) (lf 1663171)) (lf 132506789224625) (lf 1080977169192976462)) (node (node (lf 15100813457) (lf 9298240003512342544486) (lf 15100813457) (lf 15100813457)) (node (lf 52232775720983) (lf 127558113624156) (lf 52232775720983) (lf 52232775720983)) (lf 136904835801273) (lf 125354929586252)) (node (node (lf 8781505959233624260750) (lf 15235317828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332690018385) (lf 3375445) (lf 136347495530540)))) (node (node (node (node (lf 1155205) (lf 1117018059967332396) (lf 1155205) (lf 1155205)) (node (lf 3557072917) (lf 5682263784414951669772) (lf 3557072917) (lf 3557072917)) (lf 827491) (lf 3506533)) (node (node (lf 5436219409) (lf 1035951066443415604) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 720657310548230164) (lf 13624713411) (lf 13624713411)) (lf 1941613) (lf 125353251864620)) (node (node (lf 2214813717) (lf 1117010363385823308) (lf 2214813717) (lf 2214813717)) (node (lf 8781587041621250719886) (lf 96768029491236) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1108019663920054450) (lf 1144046255808168048)) (node (node (lf 1035923583082487942) (lf 1022425976594284558) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5973401625) (lf 14093884496544365527102) (lf 1035953269224816740))) (node (node (node (lf 1384583) (lf 1026916379263402030) (lf 1384583) (lf 1384583)) (node (lf 136351858360472) (lf 84671790792716) (lf 136351858360472) (lf 136351858360472)) (lf 57731273252903) (lf 3359091)) (node (node (lf 14161191059) (lf 1135043453861691444) (lf 14161191059) (lf 14161191059)) (node (lf 118211393167559) (lf 936830092662407188) (lf 118211393167559) (lf 118211393167559)) (lf 8523751535) (lf 131950321729588)) (node (node (lf 172045) (lf 9371909873022863589454) (lf 172045) (lf 172045)) (node (lf 132506252353737) (lf 114361557975096) (lf 132506252353737) (lf 132506252353737)) (lf 8523817079) (lf 927837191353778222)) (node (node (lf 15637881001) (lf 1022408385615937568) (lf 15637881001) (lf 15637881001)) (lf 1117015867454455960) (lf 3227927) (lf 1080959575597105196))) (node (node (node (lf 10403029131) (lf 927843783054671924) (lf 10403029131) (lf 10403029131)) (node (lf 1024059) (lf 108861046964236) (lf 1024059) (lf 1024059)) (lf 66528037642341) (lf 3441021)) (node (node (lf 711652314142883974) (lf 9371873833230728282170) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14564270279) (lf 10067099670) (lf 14564270279) (lf 14564270279)) (lf 17114718415) (lf 1035930177937129530)) (node (node (lf 855771900802187406) (lf 9298239994716249522262) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5973368901) (lf 13288325190) (lf 5973368901) (lf 5973368901)) (lf 1144050661371723990) (lf 139648580960308)) (node (node (lf 1433647) (lf 1044959919260631078) (lf 1433647) (lf 1433647)) (lf 761933) (lf 3547567) (lf 1008908577555300396))) (node (node (node (lf 113810124972175) (lf 138546787221556) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911243935) (lf 114358739402766) (lf 105015911243935) (lf 105015911243935)) (lf 909411) (lf 125354929872996)) (node (node (lf 14563877015) (lf 8855473085556978401338) (lf 14563877015) (lf 14563877015)) (node (lf 51132727140365) (lf 127553684439066) (lf 51132727140365) (lf 51132727140365)) (lf 1085498367650955440) (lf 1026938371845161046)) (node (node (lf 12013854883) (lf 9372081032898448162936) (lf 12013854883) (lf 12013854883)) (lf 103367511432038939215151126) (lf 9187586568371679461560) (lf 1008919576832639054)) (node (node (lf 132503030849705) (lf 1022435876628267088) (lf 132503030849705) (lf 132503030849705)) (lf 53332555800609) (lf 3490133) (lf 1135020364117164076))))) (node (node (node (node (node (lf 1138823) (lf 1117010363385823276) (lf 1138823) (lf 1138823)) (node (lf 1080961229026295952) (lf 1044959922616074328) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12986944728738600452128) (lf 3277145)) (node (node (lf 7600770206283894702214) (lf 1117005965339246644) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819308721) (lf 82473304375316) (lf 12819308721) (lf 12819308721)) (lf 1958125) (lf 138549069406332)) (node (node (lf 14563942553) (lf 9298239979323086733370) (lf 14563942553) (lf 14563942553)) (node (lf 100344827939107644646129676) (lf 107762877497376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 111830139851395718072385586) (lf 1144031962022789206)) (node (node (lf 1026913085091496068) (lf 1022401787203895308) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 119311441649815) (lf 1007675) (lf 1144027565653999694))) (node (node (node (lf 188423) (lf 1144040757645852716) (lf 188423) (lf 188423)) (node (lf 4228325399) (lf 7305577262904345001996) (lf 4228325399) (lf 4228325399)) (lf 1859779) (lf 3457383)) (node (node (lf 10805715085) (lf 1035953265466703924) (lf 10805715085) (lf 10805715085)) (node (lf 1613893) (lf 96766955749396) (lf 1613893) (lf 1613893)) (lf 8389501029) (lf 139646903238700)) (node (node (lf 221205) (lf 1135030259721961548) (lf 221205) (lf 221205)) (node (lf 53331750412365) (lf 118758262374436) (lf 53331750412365) (lf 53331750412365)) (lf 8121131061) (lf 10603823148)) (node (node (lf 7046832169) (lf 81370505003028) (lf 7046832169) (lf 7046832169)) (lf 136904298930391) (lf 17114710206) (lf 1135033560538775654))) (node (node (node (lf 1646725) (lf 8264979110216524578862) (lf 1646725) (lf 1646725)) (node (lf 105015911211163) (lf 90169349013516) (lf 105015911211163) (lf 105015911211163)) (lf 135805324288167) (lf 3252619)) (node (node (lf 14161240211) (lf 1008908577555447866) (lf 14161240211) (lf 14161240211)) (node (lf 7896134315035445444742) (lf 8560280123490093989908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449927727) (lf 927843786880041018)) (node (node (lf 88521357615247) (lf 9372026966613175435342) (lf 88521357615247) (lf 88521357615247)) (node (lf 1080987069898670224) (lf 118760007204926) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800663) (lf 1144009973467955246)) (node (node (lf 11745452195) (lf 1022431475360464928) (lf 11745452195) (lf 11745452195)) (lf 14765605018) (lf 3457327) (lf 117653515960364))) (node (node (node (lf 13624270987) (lf 1080966172666970164) (lf 13624270987) (lf 13624270987)) (node (lf 1564735) (lf 990868890144440332) (lf 1564735) (lf 1564735)) (lf 136904835915977) (lf 3408255)) (node (node (lf 1677910037) (lf 9298122885732774887482) (lf 1677910037) (lf 1677910037)) (node (lf 14564335817) (lf 90170288537626) (lf 14564335817) (lf 14564335817)) (lf 13577312605488510992464) (lf 1135009369739460666)) (node (node (lf 1297089471455625232) (lf 8855473106447699329120) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12544200349672228290580) (lf 13959413840) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 13872496543863466033208) (lf 1026922980225876026)) (node (node (lf 105015240155279) (lf 15235153968) (lf 105015240155279) (lf 105015240155279)) (lf 53332690001999) (lf 3440973) (lf 1135009369000722476)))) (node (node (node (node (lf 1335435) (lf 1035951066443415596) (lf 1335435) (lf 1335435)) (node (lf 483379) (lf 14764761180) (lf 483379) (lf 483379)) (lf 123709890896033) (lf 3473761)) (node (node (lf 2214731791) (lf 1026938369496236084) (lf 2214731791) (lf 2214731791)) (node (lf 12752191664) (lf 8559982885914686996500) (lf 12752191664) (lf 12752191664)) (lf 1958115) (lf 8925904940)) (node (node (lf 102815008776339) (lf 9372080998813587701818) (lf 102815008776339) (lf 102815008776339)) (node (lf 44535523106831) (lf 936836689732173856) (lf 44535523106831) (lf 44535523106831)) (lf 2007219) (lf 1080989263820882020)) (node (node (lf 1368103) (lf 1022425976460066828) (lf 1368103) (lf 1368103)) (lf 9076770979996205891734) (lf 16980541676) (lf 1117010365936238678))) (node (node (node (lf 1237127) (lf 1135043453861691436) (lf 1237127) (lf 1237127)) (node (lf 11437512784544570687510) (lf 8559955859918876213260) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 107598678076773038304280644) (lf 3285391)) (node (node (lf 14027071633) (lf 1144039658134208564) (lf 14027071633) (lf 14027071633)) (node (lf 125357547602052) (lf 7231979442191768993812) (lf 125357547602052) (lf 125357547602052)) (lf 8389500973) (lf 1135002772535476270)) (node (node (lf 761883) (lf 1144040757645852748) (lf 761883) (lf 761883)) (node (lf 62128917192781) (lf 11140841510) (lf 62128917192781) (lf 62128917192781)) (lf 958565) (lf 125354929586220)) (node (node (lf 12416524455) (lf 1022425977131155478) (lf 12416524455) (lf 12416524455)) (lf 136904298930377) (lf 3547567) (lf 1135043456143425656))) (node (node (node (lf 1384601) (lf 927837185985052718) (lf 1384601) (lf 1384601)) (node (lf 102816283967642) (lf 7231979437793722482700) (lf 102816283967642) (lf 102816283967642)) (lf 8781695141208057757862) (lf 3449251)) (node (node (lf 10000416900) (lf 1144016568389828666) (lf 10000416900) (lf 10000416900)) (node (lf 8486466157489704943750) (lf 6789122477532624715798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194343) (lf 1008908577555300359)) (node (node (lf 87421577519247) (lf 8855446079352376918102) (lf 87421577519247) (lf 87421577519247)) (node (lf 680003) (lf 114362363281476) (lf 680003) (lf 680003)) (lf 974935) (lf 117658348077108)) (node (node (lf 12550758539) (lf 1044959918857977888) (lf 12550758539) (lf 12550758539)) (lf 6510321741) (lf 3408183) (lf 131948911951916))) (node (node (node (lf 79174300680324) (lf 113254932774964) (lf 79174300680324) (lf 79174300680324)) (node (lf 8523341871) (lf 5903624714399380570126) (lf 8523341871) (lf 8523341871)) (lf 136905372803241) (lf 10604306476)) (node (node (lf 3825410069) (lf 8855446063959214129210) (lf 3825410069) (lf 3825410069)) (node (lf 13893198019) (lf 107762474844186) (lf 13893198019) (lf 13893198019)) (lf 132507191877809) (lf 138547391594572)) (node (node (lf 123705863954577) (lf 9372026976508780085344) (lf 123705863954577) (lf 123705863954577)) (node (lf 1761367) (lf 1044953867785846872) (lf 1761367) (lf 1761367)) (lf 136905775456441) (lf 1135009371282964538)) (node (node (lf 8781442908838841073806) (lf 15235219512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1843297) (lf 3457359) (lf 123151745384492)))) (node (node (node (node (lf 1597603) (lf 1144037459110920236) (lf 1597603) (lf 1597603)) (node (lf 31339638579237) (lf 5903597691702104670220) (lf 31339638579237) (lf 31339638579237)) (lf 123709823778976) (lf 3391845)) (node (node (lf 5435957261) (lf 1135024762163740724) (lf 5435957261) (lf 5435957261)) (node (lf 12349472928) (lf 7305631310497920057364) (lf 12349472928) (lf 12349472928)) (lf 1859755) (lf 8926101548)) (node (node (lf 12550627475) (lf 1144027563506122828) (lf 12550627475) (lf 12550627475)) (node (lf 114912858267791) (lf 120957017227296) (lf 114912858267791) (lf 114912858267791)) (lf 1859795) (lf 1135039056419192944)) (node (node (lf 783718705347707014) (lf 15234859020) (lf 783718705347707014) (lf 783718705347707014)) (lf 6510288983) (lf 14093884496544902529118) (lf 1080987066475348064))) (node (node (node (lf 79791760605869320014184452) (lf 95662612316206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8120639513) (lf 7674539165976971395084) (lf 8120639513) (lf 8120639513)) (lf 9003074085041039229092) (lf 3457393)) (node (node (lf 10134659219) (lf 1144040757645852724) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 8117450179329202356244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484325) (lf 113254932578311)) (node (node (lf 270349) (lf 8855401038958056620110) (lf 270349) (lf 270349)) (node (lf 132505178595529) (lf 120958090969136) (lf 132505178595529) (lf 132505178595529)) (lf 16712114405) (lf 139648580960300)) (node (node (lf 15637749925) (lf 124804636852246) (lf 15637749925) (lf 15637749925)) (lf 1117015867454570648) (lf 3260681) (lf 95662612267052))) (node (node (node (lf 1006739467) (lf 8855473078959908634670) (lf 1006739467) (lf 1006739467)) (node (lf 8389091381) (lf 8560172032700990390284) (lf 8389091381) (lf 8389091381)) (lf 62129454243941) (lf 3375485)) (node (node (lf 118207768879251) (lf 8855364999165921312826) (lf 118207768879251) (lf 118207768879251)) (node (lf 5973352521) (lf 101165136543766) (lf 5973352521) (lf 5973352521)) (lf 17114718439) (lf 1035930175722176517)) (node (node (lf 7010483411371519295630) (lf 8855473100950141190230) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14430134419) (lf 114362497499206) (lf 14430134419) (lf 14430134419)) (lf 17114783975) (lf 131951999451188)) (node (node (lf 3288702989) (lf 1022418281623388198) (lf 3288702989) (lf 3288702989)) (lf 6510321741) (lf 3440955) (lf 102259682132012))) (node (node (node (lf 9961448974183116652550) (lf 126450682921012) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819226783) (lf 87970459942926) (lf 12819226783) (lf 12819226783)) (lf 9150666052578913616040) (lf 10604306508)) (node (node (lf 10268893333) (lf 8855464078357723643962) (lf 10268893333) (lf 10268893333)) (node (lf 1663115) (lf 990876586725834778) (lf 1663115) (lf 1663115)) (lf 1085498367919587536) (lf 1080977169327194190)) (node (node (lf 1008894837821472912) (lf 9372026979807314968678) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48934106488855) (lf 15570108510) (lf 48934106488855) (lf 48934106488855)) (lf 1121531563521933528) (lf 131951999451212)) (node (node (lf 1450033) (lf 1022435875957178438) (lf 1450033) (lf 1450033)) (lf 53332690018337) (lf 3391829) (lf 138546787221548)))) (node (node (node (node (lf 1220741) (lf 1135032458745249836) (lf 1220741) (lf 1220741)) (node (lf 93091568007182266614972436) (lf 5903624713299868942348) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 843875) (lf 3539301)) (node (node (lf 9731956877) (lf 1080987063388209204) (lf 9731956877) (lf 9731956877)) (node (lf 14161584323) (lf 87970862596116) (lf 14161584323) (lf 14161584323)) (lf 7584194661) (lf 125353386082348)) (node (node (lf 2214813709) (lf 1144031961552699468) (lf 2214813709) (lf 2214813709)) (node (lf 1071971074416656526) (lf 7231952429390097743908) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2007157) (lf 1135043454465704056)) (node (node (lf 1035923583015338118) (lf 1022431474152505358) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 66526963769431) (lf 115457101795695841518534718) (lf 1080989265498603620))) (node (node (node (lf 1646727) (lf 1035923578652360750) (lf 1646727) (lf 1646727)) (node (lf 1531963) (lf 7674566187574735667212) (lf 1531963) (lf 1531963)) (lf 108203214782563847118798918) (lf 3391859)) (node (node (lf 10403111059) (lf 1144050653250650164) (lf 10403111059) (lf 10403111059)) (node (lf 127008023060679) (lf 114359142055956) (lf 127008023060679) (lf 127008023060679)) (lf 7584211023) (lf 136348368306228)) (node (node (lf 6241296397) (lf 9298167932724164952142) (lf 6241296397) (lf 6241296397)) (node (lf 132506252353681) (lf 120958627840056) (lf 132506252353681) (lf 132506252353681)) (lf 8121147495) (lf 1008901984646594606)) (node (node (lf 1400875) (lf 1022413883174158368) (lf 1400875) (lf 1400875)) (lf 14832787611) (lf 3326231) (lf 1144009971319816236))) (node (node (node (lf 11476770955) (lf 963872580610506804) (lf 11476770955) (lf 11476770955)) (node (lf 434221) (lf 936825694615896076) (lf 434221) (lf 434221)) (lf 132506789404901) (lf 3473789)) (node (node (lf 7895918115861830975622) (lf 8265105217603160948794) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15638012103) (lf 7674566195271317061658) (lf 15638012103) (lf 15638012103)) (lf 17114718383) (lf 1080966174210916410)) (node (node (lf 855771900802154638) (lf 9298276023513268551766) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5570600981) (lf 972891875030270032) (lf 5570600981) (lf 5570600981)) (lf 2039929) (lf 102265185206330)) (node (node (lf 34637770711055) (lf 15235072038) (lf 34637770711055) (lf 34637770711055)) (lf 1024093) (lf 3162439) (lf 1026922976333217836))) (node (node (node (lf 113811198713999) (lf 139646433067060) (lf 113811198713999) (lf 113811198713999)) (node (lf 140200551866543) (lf 9530228750) (lf 140200551866543) (lf 140200551866543)) (lf 909355) (lf 126454441500774)) (node (node (lf 10805780629) (lf 9150620990736868098106) (lf 10805780629) (lf 10805780629)) (node (lf 51132458639373) (lf 90170691190816) (lf 51132458639373) (lf 51132458639373)) (lf 1085497268139327664) (lf 1035945571099918422)) (node (node (lf 8338730055520019054755) (lf 1022395190134030348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103367511405016791359471638) (lf 1121531562716496056) (lf 1026933975342153806)) (node (node (lf 11879702673) (lf 124808529166416) (lf 11879702673) (lf 11879702673)) (lf 53332555735073) (lf 3359063) (lf 1008923970718318636))))) (node (node (node (node (node (lf 1204359) (lf 1135024762163740716) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 14496325720) (lf 1466419) (lf 1466419)) (lf 12986944727638820388896) (lf 3375457)) (node (node (lf 7600842263877932630150) (lf 1135020364117164084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819308705) (lf 5903651739295679725588) (lf 12819308705) (lf 12819308705)) (lf 1941731) (lf 139648581017726)) (node (node (lf 14564139161) (lf 9372026955618059157562) (lf 14564139161) (lf 14564139161)) (node (lf 100344827939109294114897932) (lf 7674737335355692335136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023669) (lf 1080987064797626464)) (node (node (lf 1026913085091496068) (lf 1022407284762116108) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1108004270019068102) (lf 2072701) (lf 1008923974879150166))) (node (node (node (lf 319495) (lf 1117024657037197356) (lf 319495) (lf 319495)) (node (lf 3825524759) (lf 7674512144379207122956) (lf 3825524759) (lf 3825524759)) (lf 1859747) (lf 3539303)) (node (node (lf 11879456909) (lf 1080989262411497524) (lf 11879456909) (lf 11879456909)) (node (lf 6778626117) (lf 7231952420594004721684) (lf 6778626117) (lf 6778626117)) (lf 7315693645) (lf 95666437521454)) (node (node (lf 6241345557) (lf 1144039658134208588) (lf 6241345557) (lf 6241345557)) (node (lf 62127843434573) (lf 127554355527716) (lf 62127843434573) (lf 62127843434573)) (lf 8389566565) (lf 113260301500460)) (node (node (lf 7046897705) (lf 15234924564) (lf 7046897705) (lf 7046897705)) (lf 123709622509721) (lf 140204243271870) (lf 1117024659587399792))) (node (node (node (lf 1253521) (lf 8486340039101441851438) (lf 1253521) (lf 1253521)) (node (lf 104466155454634) (lf 7231916387398939181068) (lf 104466155454634) (lf 104466155454634)) (lf 128108608413863) (lf 3375481)) (node (node (lf 434197) (lf 1035930175722324026) (lf 434197) (lf 434197)) (node (lf 8486430125394151096454) (lf 120956211920916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735119) (lf 963872583899070522)) (node (node (lf 105014166282395) (lf 9298276019115222040654) (lf 105014166282395) (lf 105014166282395)) (node (lf 1080987069898621072) (lf 120959030493246) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1040503) (lf 102265185058868)) (node (node (lf 12550791339) (lf 1022435873407041568) (lf 12550791339) (lf 12550791339)) (lf 120960373571738) (lf 3522863) (lf 123151745187884))) (node (node (node (lf 11476885643) (lf 1116994970222805044) (lf 11476885643) (lf 11476885643)) (node (lf 4228341807) (lf 120955675049996) (lf 4228341807) (lf 4228341807)) (lf 136905372803301) (lf 3441023)) (node (node (lf 2214797335) (lf 9371909862027747311674) (lf 2214797335) (lf 2214797335)) (node (lf 15638077641) (lf 96767358402586) (lf 15638077641) (lf 15638077641)) (lf 13577312605488510992432) (lf 1144016568860000314)) (node (node (lf 10805829785) (lf 9298194964217533874272) (lf 10805829785) (lf 10805829785)) (node (lf 12544308438262711205908) (lf 127557308317776) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 113643491687329514818043960) (lf 1035930179480633402)) (node (node (lf 105015105904807) (lf 1022421581366280248) (lf 105015105904807) (lf 105015105904807)) (lf 69825498701911) (lf 3457357) (lf 1144016568389681196)))) (node (node (node (node (lf 1597579) (lf 1080987063388209196) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 15235514460) (lf 12550824099) (lf 12550824099)) (lf 123709622460577) (lf 3490145)) (node (node (lf 5435957263) (lf 1035945568885194804) (lf 5435957263) (lf 5435957263)) (node (lf 12752191648) (lf 84672327663636) (lf 12752191648) (lf 12752191648)) (lf 1958091) (lf 9060122668)) (node (node (lf 10671579283) (lf 963883575726948428) (lf 10671579283) (lf 10671579283)) (node (lf 52232238784527) (lf 114359947362336) (lf 52232238784527) (lf 52232238784527)) (lf 2023651) (lf 1117018060839911524)) (node (node (lf 6912598055) (lf 1022431474018287628) (lf 6912598055) (lf 6912598055)) (lf 1108004270018969750) (lf 16980541660) (lf 1135024764445753430))) (node (node (node (lf 1368199) (lf 1144050653250650156) (lf 1368199) (lf 1368199)) (node (lf 1515577) (lf 81373255860236) (lf 1515577) (lf 1515577)) (lf 107598678076773038304280612) (lf 3375473)) (node (node (lf 14027202705) (lf 1080990361923141684) (lf 14027202705) (lf 14027202705)) (node (lf 125357748953220) (lf 855765299369590804) (lf 125357748953220) (lf 125357748953220)) (lf 7315497005) (lf 102263507337268)) (node (node (lf 2214764557) (lf 1144046255204073548) (lf 2214764557) (lf 2214764557)) (node (lf 53331750395921) (lf 104465416306736) (lf 53331750395921) (lf 53331750395921)) (lf 7852564533) (lf 131951999451180)) (node (node (lf 15637749927) (lf 1022431474689376278) (lf 15637749927) (lf 15637749927)) (lf 136904298930329) (lf 3383707) (lf 1144050655398183032))) (node (node (node (lf 1646745) (lf 9298122879135705120814) (lf 1646745) (lf 1646745)) (node (lf 855786745484361882) (lf 855760901323079692) (lf 855786745484361882) (lf 855786745484361882)) (lf 9076843046387410583718) (lf 3473785)) (node (node (lf 10201768068) (lf 7896134307331279798330) (lf 10201768068) (lf 10201768068)) (node (lf 4899528773) (lf 87970996813846) (lf 4899528773) (lf 4899528773)) (lf 17114734831) (lf 1008908580172857402)) (node (node (lf 105014032031895) (lf 9298167937122211463254) (lf 105014032031895) (lf 105014032031895)) (node (lf 5839151171) (lf 118760409858116) (lf 5839151171) (lf 5839151171)) (lf 17114800375) (lf 123155906297908)) (node (node (lf 837765199679471754) (lf 15235022880) (lf 837765199679471754) (lf 837765199679471754)) (lf 8389402717) (lf 3424567) (lf 136347495333932))) (node (node (node (lf 9463480452) (lf 117653516156980) (lf 9463480452) (lf 9463480452)) (node (lf 12819325103) (lf 666610816484802574) (lf 12819325103) (lf 12819325103)) (lf 8855486620552901755048) (lf 95668115922990)) (node (node (lf 3825475609) (lf 9298167921729048674362) (lf 3825475609) (lf 3825475609)) (node (lf 1695947) (lf 108861986488346) (lf 1695947) (lf 1695947)) (lf 132507057856689) (lf 139646903238732)) (node (node (lf 15100813471) (lf 9372063005305799114848) (lf 15100813471) (lf 15100813471)) (node (lf 48934106587207) (lf 14496284760) (lf 48934106587207) (lf 48934106587207)) (lf 136905641238745) (lf 1144016570537721914)) (node (node (lf 8781505959783715651726) (lf 972881979761164350) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53332690051161) (lf 3490127) (lf 126450682921004)))) (node (node (node (node (lf 7158066364012550996100) (lf 1035953265466703916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639461) (lf 7674485122781442850828) (lf 3825639461) (lf 3825639461)) (lf 123709555343520) (lf 3424613)) (node (node (lf 3288604689) (lf 1144031961552699444) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 7674566191972782178324) (lf 4765294659) (lf 4765294659)) (lf 1663147) (lf 9060319276)) (node (node (lf 12550627467) (lf 1035945568885194828) (lf 12550627467) (lf 12550627467)) (node (lf 1071971074416656582) (lf 10738188320) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1859763) (lf 1135039056553410672)) (node (node (lf 8486285992611741450374) (lf 1022405085873045518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5973401673) (lf 14093884496544902529086) (lf 1135030262003892320))) (node (node (node (lf 1187975) (lf 963865983540690990) (lf 1187975) (lf 1187975)) (node (lf 16711622825) (lf 8117261023746805940236) (lf 16711622825) (lf 16711622825)) (lf 9003056068993060733092) (lf 3482023)) (node (node (lf 10403094675) (lf 1135039055815114804) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 107762072190996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 123154362794036)) (node (node (lf 6241394701) (lf 9150548944137946316878) (lf 6241394701) (lf 6241394701)) (node (lf 132506252353743) (lf 11811930160) (lf 132506252353743) (lf 132506252353743)) (lf 16980549861) (lf 95668115243054)) (node (node (lf 12416589993) (lf 15234940950) (lf 12416589993) (lf 12416589993)) (lf 1117012018962432152) (lf 3244303) (lf 1008901980485435436))) (node (node (node (lf 1812062219) (lf 9372080992216517935150) (lf 1812062219) (lf 1812062219)) (node (lf 483373) (lf 107761535320076) (lf 483373) (lf 483373)) (lf 66527500755045) (lf 3391869)) (node (node (lf 118208171548823) (lf 9150512904345811009594) (lf 118208171548823) (lf 118208171548823)) (node (lf 13490512069) (lf 114359276273686) (lf 13490512069) (lf 13490512069)) (lf 16040911055) (lf 1035930177802911802)) (node (node (lf 720663361889681550) (lf 9150621006130030886998) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1728707) (lf 972886377472131142) (lf 1728707) (lf 1728707)) (lf 17114783959) (lf 136350046027828)) (node (node (lf 3020201997) (lf 1022425978204897318) (lf 3020201997) (lf 3020201997)) (lf 8389402717) (lf 3473723) (lf 927843783054671916))) (node (node (node (lf 9961593089371192508422) (lf 131948912148532) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 17114325167) (lf 101164599672846) (lf 17114325167) (lf 17114325167)) (lf 909421) (lf 113260301967438)) (node (node (lf 10805780631) (lf 9298185936127558189114) (lf 10805780631) (lf 10805780631)) (node (lf 51132727140421) (lf 120956614574106) (lf 51132727140421) (lf 51132727140421)) (lf 1085498367919587504) (lf 1117005966346223694)) (node (node (lf 11208532131) (lf 9372081023002843512934) (lf 11208532131) (lf 11208532131)) (lf 52232641372183) (lf 1121531563521933496) (lf 138549069316172)) (node (node (lf 62125695688749) (lf 124807858077766) (lf 62125695688749) (lf 62125695688749)) (lf 53332689952801) (lf 3424597) (lf 139646433067052)))) (node (node (node (node (lf 1351813) (lf 1144039658134208556) (lf 1351813) (lf 1351813)) (node (lf 4228325427) (lf 6493920523659648335884) (lf 4228325427) (lf 4228325427)) (lf 811075) (lf 3359079)) (node (node (lf 10805715087) (lf 1117015860944044084) (lf 10805715087) (lf 10805715087)) (node (lf 13624729795) (lf 7231862348601457147924) (lf 13624729795) (lf 13624729795)) (lf 8389533805) (lf 131950321729580)) (node (node (lf 270363) (lf 1026943867054456908) (lf 270363) (lf 270363)) (node (lf 1071971074416623758) (lf 101166076067876) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8389599349) (lf 1144050653720461432)) (node (node (lf 2751782949) (lf 1022435872199081998) (lf 2751782949) (lf 2751782949)) (lf 8120967257) (lf 17114775790) (lf 1117018062517633124))) (node (node (node (lf 1187973) (lf 1080959575597154350) (lf 1187973) (lf 1187973)) (node (lf 4228341787) (lf 8117288045344570212364) (lf 4228341787) (lf 4228341787)) (lf 108203214782563847118798886) (lf 3424627)) (node (node (lf 12013723795) (lf 1144052852273938484) (lf 12013723795) (lf 12013723795)) (node (lf 118211393151171) (lf 972858889681436692) (lf 118211393151171) (lf 118211393151171)) (lf 7584210991) (lf 138547391594548)) (node (node (lf 761877) (lf 9371954909019137376334) (lf 761877) (lf 761877)) (node (lf 1080987069898670280) (lf 12348801080) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8121147479) (lf 1080959578684653614)) (node (node (lf 3154485291) (lf 1022418281220735008) (lf 3154485291) (lf 3154485291)) (lf 14832722075) (lf 3244321) (lf 102258474123308))) (node (node (node (lf 13624254603) (lf 1008908577555300404) (lf 13624254603) (lf 13624254603)) (node (lf 8389042221) (lf 114358605185036) (lf 8389042221) (lf 8389042221)) (lf 136904835916005) (lf 3506557)) (node (node (lf 963853893275631750) (lf 8486466146488078221370) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14027399365) (lf 8117288053041151606810) (lf 14027399365) (lf 14027399365)) (lf 16040714415) (lf 1116994971095728186)) (node (node (lf 855771350710796430) (lf 9372062999808240975958) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6241853509) (lf 118761215164496) (lf 6241853509) (lf 6241853509)) (lf 66527500640313) (lf 927843788423544890)) (node (node (lf 91277957943850287122169894) (lf 1022424879364341808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8389369933) (lf 3342663) (lf 1035930175722176556))) (node (node (node (lf 96217938911371) (lf 1008919572671742004) (lf 96217938911371) (lf 96217938911371)) (node (lf 140200551866527) (lf 5903633724897170210836) (lf 140200551866527) (lf 140200551866527)) (lf 811083) (lf 131951999623280)) (node (node (lf 12416393365) (lf 9298194943326812946490) (lf 12416393365) (lf 12416393365)) (node (lf 100344827939109294114947140) (lf 96767761055776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958547) (lf 1080981567239487574)) (node (node (lf 1351717) (lf 666609717308719116) (lf 1351717) (lf 1351717)) (lf 103367511432038939215052822) (lf 1121530463204868280) (lf 1080977170870698062)) (node (node (lf 16174686383) (lf 15235416144) (lf 16174686383) (lf 16174686383)) (lf 53332287299617) (lf 3408215) (lf 1026938369496236076))))))
set_option maxRecDepth 524288 in
private def p18004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ba218c41b086124a60188928952b109454a4c2b805a30aa5ffc02b17fd30e62118c3884fb137413e4bbf805e2efa623c0a700d92f762108bdc84f7137c13d40e3805a038a5eac4c717a9079e03381e6976f00745db40c9803a0322622c05b00d906560178194832f00bc0cb4199805e06620cec02f03390b2601882c8859b00c416642c780620b1a162c03105890b2e01882ca853f00c414f419b805e066a037c01b00dd05f6213817c8547109415140cd803a0332043c02b010d0226015808888a3108c2284b49803a2d2206ec02d01b9037e01680de81c300b407040838056020a042c02b010901c600d80708197007406540db805a036a21ac421086910de2108436889f108c227444d88461132225c4230895112621184488307007c0c1418b803e062a0c3c01f030d062600f81888553008415442ad80420ab2155c02105550abe01082ae8873108421c4433896210ca314c02f0c510d560ea81d114890196177849880c7020c031806509310d4e1a98355002d2dee260843e8bdf2dec2f74c43805600bc0f64c318a6a119c2ba42a185422b0e01883889573154c1c5850b0af115fe06b83ab0afd0a862a9838905420e2a2bfc55307120e2c16c82a185420b1a2bec57d0a0e15fa54ac2db05c20a8a532c3ad18610ebe1d7841682672994099813714552996561812f14c929b654b8a6d061a2a52537cabb14de0c3455c4c4189a211ac19a84f4987f05141e44c0396fa184a2a5c41d098a152c61f46579806195a149c16f052530fe0c7843e8707142c1c18578987b134419b831e83bf07d40ef45ed8c6e17b24edc49109f1067e0cf89da9877133c2d04c39899a112a61bc3cd172530d62a983a50ae930ce26981ff09ed10ce210853508ce10ca30cc6370c3101de01180768c8b130421e45b38c8a16cc01a4c31875e014a31ec6590c7a1412617c2550fb530b63e982550fcd02c605880d2985703ec06d4c29867a014a2e7c64d0b9d309e297863f8c9a18fc28245c98cb21722612c6250bad308e08280ab00a530860568052983f0a941b14c1d8be60d9a60dc0a300a530660838052982f080c1008052982b134c0f74c138a220f02608c55509aa16825fccbf90b4118063268600981f10ac5914c0d815e014a2e8c5d10c4b18dc3124c0b84d2219a604c41b0c26178421881d7060d301e1e485110b4d30165eb84988bc7178c601c6590c1117ae33185ea979310745e44c018a8613042ca4bff814202125d3cba7048d2ff6259858c97f70f54257806b175d0c1603582a706092e662c785910a1a2e622dac5b5006909f613e85a497f3144c1234bf789761652315c4d309f1120e315848297eb133c2cf4bf387c22fcc244859097e70f842c78bf18a160f025f7c5570b3d2f6e28c820f04222f6c1e44bed8786146412745a98b52195a5f5c1c704de092a5f4c08106392f9e08b82f5174a2f9a2cdc5830b352f9e0e6811704992f96025804f02e9183e26785a48b5716ac30740e3817a038a1dac5470b290ec61d8804f07692f8e0898b80871f06440f94389871e14441c445978992160c2a3826d0b2d0bc617882ed002d2f862c185890b8e2f7e2c185430982165a220c41d08812f760d781a9086918a62118427032d16be2d7862909052f6e179801697b3188c3334bd7884a109c00b4bd58a8a0fac2ca45e78c6e179a5e9c11304952f46251832706070bac0358302979f2df43174bc1897619862c1859684f702040e3827b03dd171e5e086608b5b16b42e346238c9a188a5e6c1bf03ee077a5e5c491048d2f261598440978f070c1068240978712342428bc2978b0d441e045958b0616525e1c53708692f0633186548b8b18dc2e24bbf832a13640cc45b58c5a16d20c2c01f0352061205dc351078502e605d80b90a35033e00e80ce977b144c28c83869777007407f8052830b05dc0c241e783ce09140bc81ce977300bc0d68052819302dc0644bb7816e03fc0644bb580620b740294bb39632138c587406d803601b2001c02f0332000c0294653805e06ac0cd45dd8ca617725d8c54f175b137413b85a0973712d429b858c972f08dc11c8052971b0b9c0294b49816a033242ac04707651e861a5839506f117f63d085fd04e221524bac4df064125560878111002d25061a88b83079224a617982c68bfb1e842fe897484d709ac26481c30ba7160c10685470482174c2cb45fd8bfa044c42acb8d11f520861f48b64868b2e3c200433f867e012c1a245fd8b060f4441085af0bfa19845cd885507920bbc4a084c7172d21565cd858306920d444aa8545072a16541bd84c7099203444a088550102057a410cbad11f6208449485e10c0e12bc0358baf12822e0c5cd8b4912aa09ac1ca8855080602040b0815a975f0c941758302975b20845d5826312e52eae12582491753122c5d3c50d0b192e9628c83c89747093c5d0c497039607345bccb7907912e7e15f8016973b0c942024b4996922e6e1f483e712822e0c4aa4b998916091a5cbc5470b292e560ac81e502ad2e4e1ca84008b77108421945b78b7619142db4b9185c215d25c7cb7d0c0d2e3612b882097170d445c4c2ef07812e1e17783c88ba7199432c85d2970b0c942004b8385de2e061a883c896ff09e42d24b7d8cc619825bdc5ab0cd52de61ab8359002d0a7e14f82cc96ef0f9417582b30625) (ReplayFast.packedGroup 6 0x274e0308bd6834302344ce419f8342067c4e94cd98842109c66c49d182020eea0d1c0a300b201b20d0c1a3034227424c7c0910132263a6a7c005006e01b26a6c5090b19352e02c808698c703f40674a09816e03324fbc421084e27da4f6c00b00d9270621589c081a7039c069455f8a1e14541c541b5942628242af89ec830f06d40c344a7894e0a9c6314d4993e60d845044d47844e26a22dfc0ff019d16ce2d985be9a8b0b6c2ba477b87d61dea501c111021e2f5a4fbc1b3030d26d64fb8a0306ea26d26a1c4bb0a7619826a0c485091607ba1c2c0fb07090aae14c82aa9a7f0bbc18e45bf8b7e059269ec1770305072e10781cb048d34ee21c81b50b7521361968329109932be08b8cae9a7304040644cff8a4233fa69bc0ad015e0a4267cc39f0a7633e42014d3589e213b424c473b8e760fa439e4d33805a00ac0af4d3184e22e8e0898bdb02262e8a5edc51917b534be139860e9a5b13ec145857c9a572e5c029846d0af934a62a3866089fb305c27dc4fd090a13ea693c53317f932062c48c810ac134962ab85a29a47343c2724d2181f2038268fc5f10ca9347619f8b6497b70f2417a8bda9a370d441c34d19858615641c34d1797c6044c24b824e9a2b116c2b04c8b822609225a9cb5319162dba689c2ef062d344667e85609a1f185c3194d0d88ba133427a4d0b82d20e9c20b4d09899e2fba63dc16d18f5341e14e82a905320e1a5c8c2af05c62e42682c1b50315340e17182ae9a0308242d846398bd218e22ecc49f0bb118c6308863099ff116c2164cfd8c22192267dc455085933e65c7859499ef0d4428d4bcf979e13922fec3cf0bb314a42c445bd8bfa25922b5c33f068e028c19043538ade15ac28d40d58022002c06a83528183030405f851a8b7317642dc431f8bb216f218cc319063d33d61ff8b6e99e702bc1a34cf1808e0ee2677c2dd059533b626e82810b4933ae1cf8395100933a608283b899cf02f46154ce583760ba42b9847499c70c540434469855e0aa41d983b7001211a45324ce18c4a18ea66fc0c30a350e161c280de99bb155c2d04cdb81b22e7a66cc1b1030d335e1a8838a99ab16c432349d993ea276421d8a0486a70d4c1c5464d85ae1932669c101019d334608283b3009605d2642c41b1909333e108824c999b0e54063834b06cd332e0528070999303dc0704919813a01c231bc325123117ae1928bfb0c6e17ac2f04cc78492092c28984910b4110c62538430998b02f406e4cc391aa0c944644cc182fe0a9421c45998a76166265fc047019532f626b85590586112265dc1810a5e10ba650c2090c7d2fe61398ca117f2163265cc53d0c7d32c62558cb088630a9c21845c790ee0c9444145998b12171c2cc4cb78b4616942898bca9927135c6494bbf8a6a2efa2ffc5f50bfd32d62a785a2996712b42c443798a6a0de2658c4ad0fe117462e8822a8cc7132c3314caf839a092a656c051009a0eea62fc51f18bd32ae07d80e09953329c45b82531209329e130825b10c93296024804d02e9328e229843497f312142458bf89943141c2868bcb0b4120a6650826104ba20a2650c8b704c61f32602c117022a09146024c9f8b56194264ec047068d326e07b80da993315141ca8599171e100a64bc6650b52162264ac4a50a4e16225dfc551177d324e1618316853b0a741544c918aaa13542cf4c5184de31ca23bc6090c0e16a45be858908ee16525dfc45f089f1124227848509b22f74628819486f3154422f85750aee0e4c11b8379056211242278485177e31460bb84348cbf0a6416243d387a6317c1928c510cbd323e25383950a5a0d2c1e682a706c60bfc2f385f8991b0eb4232857499170d845644c89896a14dc2c54c878be2191a642c63d0cc931c625a8c70990701840414c818b52192263fc0bd18fb03e406d4c7b8672105a63cc52108ae158a63bc1ef03e207140cc4c7581fe032a639c1c7048d02260308088978f115c5bac4a7178d196632c8b7498e314dc2dd4bcd8aa601341d5857d179a15e2637c537096a0f842c5408580c20212636c4890b1531ae2a7859e98d307f40fc805298cf09dc632c4dd0b49318e2168c6186c617ec30d4c5f87a63176255858898b7155c5d64c59864a18da62bc39916dd315617783e10781314e26d8bee95430e7c0638181154131462d5840097270f3c5c94c4f8362062a626c5330aed312e0dc846e989302f406d4c098a460e7c2b04bcd8a6a11ba5e3c2a708592dee1ce856096ef06c40c14b3f837211ca4a0c54f0c95198e0df84828633123c18c4659967e157c5b7464d85320b22325c4db0b3d19161cc85608c8712a460440638056018a2bfc0390afd190601889408ba709a42e9463789862dda1c1c41d16f502c62888382804b0094058462d883a191230fc4bf17990e3e0e2838e8c2b099c5e3442d883610b221ec41d0879034e01280d280eb008c03a42b780520ada15cc02905710ad601482b48b33160c2cc443f883a10fa2fac6590be9184632c86148b63198c2d845f18cc6187a2edc62d0be1170e2ed85c28c07184430145fb8c2217ea2f4c6110bd1120e31b84828c6b18dc31a46178c9a192a2e5c64d0b9517de32685f68bbf193430b45d98bb2177a282c6430a0918ee32085048b6318ec28240358b6200d2120c585048116262c085888b3b160c2ce442f8836)) (q (ReplayFast.packedGroup 6 0x3e406f45af896216ba703c2e7068137362ae83b104b237345a24def8976325a688c5231c0d33fe2ae894f076237ba241c45b1a2233fa0e0c58503820bac2414e0786960e644f7863e978f148c5e34e058ab20b0c68c8ce799ce0e42701c1af0335345e0c7843e97b7044c5ed8d169b57185c6d5821f1b31380629d8bf69b8b217c5fc88a28c8b148c1a586448c8f0d2c6e243a18b6217cc32383a09bff0b641a34dfd84ba22726fdc25d0fb5376e6ed88148c5707fc3154df98a7e10ba60ec067023110be291834b073216c460e421588b6127425d8669042a18d43e3883903ee139a10ac45b093a14ec29186690cce36e430c8617085e08542b14db988b6106c29d85830a4619a433386190c2e36e431f4df78966164266eccdd091e2f122d7c45d09ed132e26582eb0b5d37d6040815c9be712c42dd4df1813a056a6f7c399168912b62c484ad04c21f1a1c1c4570705110626084409bdb01e40f44deb8a4636646db894a9b2b060c6aa8d949bc7378c4384de9958e031c3a74de787b231726f2c48f1701378e44e832710fd37866bd80a709f1377e08980ba9bbb12cc2c5460587ba18126edc25d114537660358a091b1e28a26bfc4cd1afd300e259880f1016350c6018dae9aff11746bf85ba855f340c15782df09e9375e31f820d1b9d375626486608ef71dec3c34dd3818e2b1a6e8c15d02b2018404342e185c20eea59ecb3d0b7e2b1a6e7cca110bd37361cc87fc849f09fc089824e9b97155461c4ca382fe14dc6514a33827628ca6b6c6471a03150468046458a7e33543224c6185c20aba60fc5571ad914061e6839f0a4636bc22d8c1f0c32140432785608873008400f8438983f148c1538c611b5d18e631c84e88ad3148c2fb86170ad215942298501183e16ea1b3c34b06cd372630b8d989b8f063461c4cb9883a32e26e2c399074319141d083629b87124c28d4dab8a5216041a58daa9b5b114c6d64dc1874a154c66b4dbf809e0d0a6dec0c70d810e8622982a50b750b4e16983a09b7715442244db98ac20d6c67f4451805e00c4228461f831e187a21fc4b908b214f421f4db788b214f42b145f18be2139a6d5c41d1b5502e605c80cc9b6b0bbc1e24db385de2fa26d8c3630a0b17ec28246458a4619126ccc5231b31019626f80649b5f0a9c67f46458a7e19126d6c32709c918c625e845b093a0a9c1938cff0c6213926d5c5490c7d0d9e1cc83668027003c00981189b430a9c6d04ca18a8232826d4c5591871120e25784829b4f2e845ed824c980f0f0c1e28519092e0932127c24f0922125c6034da58a220f226d1c05d00d9368624e845b19fe18c42734d9f8b62184a053c0a700e10a6e14d82ac9b3b36446aa82a89b3714d422f8bbf086f0a6421b4d998a7e0e642b24d9780a20eda69dc48f079130ae1598b568be317c43174bff83d607a426f808497db0a642dd82dd1a752f765f6849707891116210849905de0bd41798445055206a421c4435886a2f72222c1eb17fe07ca21ac1a9088a10d25e1cbbd18560e4259fc537096a355459f8b771785365623984349a7734ec23985ba832f06a40cb8bc29aab364402882e3030610d2301cba117b6093a1c0c54d083a0acc6aa85050452180c1c04d938102056a6c8c4391a76060a5f4c4df17d1363e02d806e9b1b2c840eb8a509b170d5c17983c09b13134418e4d87896630ec283858c8b43153c2d045d1831e17446c2c4570a95360e297845b1aad32ee254852f08b6355c67e8cba98530cec6144d8188aa152a6adc16f04ea0a426abc2310a82158a6aac41d1aa911a61708468992f127c64b4c9987ce326206ac04101a92f360278bcc984300b46104057811e015a0cbc1af032d32362a88c8c98f314f463c4d4b820a356a05ac0f5016934362078d5699ff127467f4cb189623432316c49f19610e0e2a18382804b039401246158a8618b216bc5850c2903f607e80c885570b5c155409d813a352a32fc2d70cbd34a626f808103e5325e64b8d2897eb153c5fa4d7f853211226bec11317d5306617483ba8b9b06dc60c42d58c7a1734115409b85aa026c01a4d7b815201c26bcc2e5076d0c6e26f831a9aef029c6224d758922125c1904d7381523112000c1010002032a6b8c5530721286e051808680d306e450d406780d2019c24c4d6f815a0d1a5eecbdd0331308607b8c209adb137414085a09ad7142c288857881630e242a980b1070d33c616c82c683e3012c67841e983e212440f44d6988c215f21acc359078133ee24e8cfa9acf027c0424c1583fe305269ec0a51889337e1e883dd02de18161ed89248b6b14442858574874316d430283a0858b0b1469e82c8818b031466f4001800e000408082e500a501de16d805280af015c03b4d65881604141dd4443863e0ae20cbc443032e134c2394d63814a01b214cc29905ae0aa26a9c5571aa50b4616882b49ac312241904d5f88ce12c427b40dd817a037a05ac0b502a60372344c6890d0e014a6aec4db0b49356e172840f07710cc6168830b06613566023804b0775355e17280ad0681355631e8621088134f626b844a80bb017402f8498835306a469e4077861a01da641c1511905331607d8cc49aa7136c2d34d5180be01b25c6c00f010d215602588548b67025c2d94a1b815e2e32508c131023e286a308c6110c41281650283f51421) (ReplayFast.packedGroup 6 0x10d45ba889b08a6133427a83230c861f1a1a6c2090e9d08ce1a6820d0466120c04d826504a62e6c168434d8466120c04d826511da350c3348619069a148c25a88e9118a116c5ba434d8136099411988ed1a86199c30b85cb0906148c42f82310412360c6ab80c7043a328c47442338a82026c119827509b20d3426944d9908a094c41c434d8b061504291855d0cce0d341d884d906960e645038dd6869b026c2418233069a114c33385cf04ea139c12b82530f8d139e2a0809b04ca211442f8967046208244758563045508ce24184b30b26026c1418c3308a6160c2a08265069a198423d823309b21914106876289b3222c12988dc895b2fc42c54233813609945ef823311d6094c44d4233813609942a08661098e1d8c49e8232869b148c33386171aae0d3442f44838136120c138826f0c0a148c2e884ad0f2d120e30285410136120c477879704ea214c0e184c909a6174c33381251c2617dc103894e8907150404d8523090619545be84d3089a09d412d88448907379c12d88c4885f08342a08523069618fc2ea82d7025a0494217444d8ec6096c3cb44458cce160c291841b042a328444e44359b0a18445e3436785de3694325429d813609943ca82c10f210a6629182a70905081e2918366832f127c2c4409b8136065c5fc83e319ba0a6421a820717b90a66409825d1141081e14c809b0226065c29183dd095a197432d85c50c2e304414e823110721f1c44e889b040e187a21ac09b04fa065a14ecd991bd6253214cc09b1a5e065a116c1b71775081e32d894b1b561e4a0cbc1971bb507360238204832f026c0cb824b0492125c5d241978136139c2ae81cd0c2a065c36484b50a6e072c6c88d550b06150411682070a26146408986cd1a86199c14c83b10e9e344412e87fc85330a646738d06845b026c273855d039a18540cb86c919120f2c25a8537039636446aa842117960a7414c81130a361b3421a8d430cce1d3c30b85cf0a82148c2ae82310412355c116856908a603441c9844d0712156a0cbc537039612d46aa81c717d6044c22284d9167e065c6ca804917fd185604d81cd0c2a1b2448f88390f6e32ec428491f8a82134c10a889904ba202a30ac09b039a2fac0898614901b21c465d891e8d93227412e880e839b072c2598bfd17362e9c2868189039a071c1248a090b5e09b45908ab104361f1c6c681d1188e2cba2d7c83904ba1eda273c5af0d9218141f184e704da2d1a366c26d0e791b2604d8beb0226282430283e31bd118c608181748c2b1e543c8872b19761d3a2e8c5410caa2df4269873c8b5f25c413088a28acf0eec1c645638ab2371a273c85304c220e2269c26d1ba90e861cc85230741113e2dd8299089d111e2d185070b1a12142d2437b9b3e36ba04dc09b04a6026c1a6c2570f8d0b564b18923178e2592168c89d11320b066dc8d42846b20342e887b6846721fc12887f88383004408c409b8382148c2a0809b0b263044475823311da116469288dd0732319c422854b0c4a371432782310acd08ce0e08d870137070429188f1013608cc47584c104da21143b188c5035e23b422c84a1046a18cc2728323064e36cc468423588b215043118617087e088c2b141af896607fc26984f709f201e40d782e712d508ce478809b04da21143b185830d961b3c0e08523046623741a58399046a23b416883eb11a20bbc6d9808112ea0b64160834719e602b40f48d9303262552168c34b1c02199c300861706f508d626c8541096607fc27b85af08a6217c4748231083635b42b3423391e2026c136884509b21d8c0e085230aba33fc61288d1057a0a6446284c7046623b431888e90a6e12d459c85bb0c66114c30b8d5710bd08ce2598446813723c42c185410d9a1b2429182d511da350c25d86690cce189431a861713de0db45de88eb083a11646db843f0c2a158411a8233044218fc1a688c50942139c2728327013617741684cff810237325dec5831a86199c4f786690c6a186425d8bbd038127be291855d076223741a5839913de373a5dec4230aba0d442ac88c51b5e23a429b84b50a362ce42278bbd0722306607d8c189673231425082c3053223446d685ba85ab23c40e084b305aa23ac4b3884503fe134c61984f905ce06bc051876312d702041a04079809201e463b496790be082411885410ba22e6c47442d58382217c10482310b061504291855d099a259c1d888dd06960e644f7863d05aa19240c6856708a6112c2838bfc92cf13340e0885f046215742ac8763184a231414c896711d20a9c59c85bf018e2ab24b3c4b30a6e35fa223c4cd03fe30cc27c84471bda0d0249ec3511c0a2e0a0e0c1c1127a33fa1bdc54107323664112837a927b38346f78585041a183c12d896b129e30444b3841d1279252e32d86170cba18944a5894d087e088c6f5438189860e02706c2691c1725c412c88149bdf096c13482670f2e25c460f88529b9b137c65e82c31aea0c640f782e703fe33ca67fce0b11dd30962ac835107220e1c22480d71831070670781c11a4a33fc6928dcc8383383c0e0825b19fd27c61ee8dee8383383c70689710a82070249ec4590c89249622c82d7184a152a0e0c605124a0f8c4f88b8b127a131c33086690382204a709c10b1c230f8c05d4e0f91de38361ee83e3168d382e13187da835f07a40d78c769c13))) (q (q (ReplayFast.packedGroup 6 0x1f146f0806b14c50d262ae8241042a0ec404d839f030a150421c834b04a621bc448832d09422d7c203833f111e15543254215830a0d2c1208445030a0d2421c83e107821224247858b0a0e167a0c2c25b048215740c28215030a107421c837b19220e8612988b286f706141f08a0c842b026c1d8839f140d061621c82410a4615042ae820d0b0a18f42d886490be6085404d83b1073e30242b283630462061421785230c7a192460484530b6217cc1cf8363074232441bd84cf096613dc100818b164a169421582790ea10dee2ea847c830b0a942298541041a16142f18c71111a113c22b842b111e06145924215841a148c2c285410c7a192421c82150c8a3664118837b085f32444598459116e133c5bf875886f7161410685410872148c31e86450c923664118837b08a60e84308861f085e20ea308c5d5114a13545bf875086f70e64291837b08ae324443a42158872148c1208621042a094c637888c842b090421c82150e7a133c5bf8610842b16142a0820d0a4618f43248241042a360c437473d84a62242310c5850a82083431e86210f1e09e45bf8ced1822133c42789591a2e256a0c2c1851b95178e2a0820d0b0a225411885650c92281c31e45d588b2115c453447d914a1fd4457444f91221fd44464439889e096c0f385d50872148c0f38541041a16141298b9b106d10e612081e7073210e41cf809b03ce09041cc88970462031c1f08b3c889f0d2c12081e704a6225a1d0c537096a0e8221cc25b12c1090612d82411a1209046488439089e09042ab8bad0b3e123c5c0810b0f521e944928742889f211412044398482155c5d6854118a62fbc4228c91091e2f141f0809b04a61d543a98899106a2134250840686bb12d421c42af8bc61002120c47d03ce09041ed844e8483079c129875b0482148c0f38541041a16141ae809b04a62e6c43e839f0966157445682a7101a22d4266873d184a0abc44482bd169e0c941dd8b4d008e0d02406c457178e33f4604435d87c22f1405d8c890536043c5a880cd158e031c1b0835d106d1cf626b873c8d9b0d441778b8b1a32102464945d584a622fa120c24108fb079c12b825b1061113e129887c848309041e88bf3013509060f382530eb620e42c2820d0a82079c406809b073e094c120826710fa2104250832d0532101c45688b50a6e12d42ac844f0d9a114c44485d51811090641c8585041a15040f3880d01360e7c129887d09420cb414c8407115a22d429b84b50ab2113c2298c090c9e185c31a824108fa1392490cd8f00de0bd45c0491f810225d2406c52307c2362c05d8c89055a2d445048ac7018e0d741b0880c9073079c12988b88bab343c48f44078972116441c42418baa182c120811f080d247e25e832909c923c625c84e491d3099c42048dd84f2304244cc54108b2345c6438c0891170a94429c45318e121463d284590f5121162ab883d84f2168a41ccd23181120de456837b10f9203645c88ad0feb106c66a85d28c8f1564323473d8e7a24f23c9c3e31b691e4625d84e48f0f12843fa45af87d22e720f3c1e70b5d1d8e2928d568ba7148468a42c1865a21b20f3c1e704ae094c39041e797e6026c1cf81e71736148c1348541041a1d3c6a182c10cce185c2b2823104ae1f2219aca5102762ac20f3c55d03ce05846fb83cb17fa142c5f9826901360e7c2e9876309a22e1c0a281471a7e2d1419a8d648ba7131c1f48cf883cf2ff428e850b0a1212cc5f982690a8208342c2809b073e1e1c17784d1170e126408581bd0ba6090423d84c90982175430b863f0aca15841a5822f0462114c147861f03ce20dc6d4883c8f0f2fcc04d8df70ec60e7c1e584c707d233e45b78cd302622b223b1c25304ae1f0a3a7c25704a61f320f6c4df03d91cf61618c2483db02040f646cd84ea33fa364c3e91709191e16183908c870fa419484008c3f12cc61943c387860f142858c6c8c2b011c1a1461184a61d322ebc4c707d616722e8c27502b1172e54e811f026a2a3c6228a2e8b5f096c2b1c25304ae1f422adc489091e13da2a5c049008e08ea0e6c04d0399140e2098d790829139e0948a4289b3095c39944d3883a33842a54483840230a468584170746305a231c4630ab2133415e8448889b07fc6ad444584a622521bdc41b054e36c21a6c15702b209d404e42d78ebe32f43b342d582262f8c24b824a85a32f443f3429d97a21f6211ac5230c8d08ce6f28bee842b148c20d837a813708cc5cd8215013608d404d829d04f2113214ec2151c1623c2119c215013608cc11ac2731bb508ce10a809b046609e46ed4233813608cc14182350e7a1e4420d87630b0a10bc3c38bef1922123c5c0810b05ae175c30c862505aa36146d78920846b026c14184cf17de08d420d8790846b1cf43b18585085e1e1a119c215013609dc3cc4215890608cc04d826f04ca085425984b5046a300c14e8d431bf90a7614e85030412111444c429d8136099412e82d0846b248c40687ec842b120c5cd8235042a08cc04d82710539085611a8233013609bc1328209113a226410a8d42846b08cc04d8271069a08cc04d826f0a8208d426985ae846b120c1198bfd0a0e2e6c6fb809b04de150413285230cce173c30b84d90462355c1158453031a097461c8541046a202a26cc6690c322df41e58b9b0a4620e444c8871054e) (ReplayFast.packedGroup 6 0xb0c323814d0641171616c841687070e0c5f045b3997a34643668c190c8d0e0e32e865b0c4a185c1c1822318f116c60358a668b37079c46c456b873e026a254c4a90cc514ae26384c91085149e17785b089df17d4304436386960d8a274c50b0a0e0e421b1c39506c512fe22a87a2896f01ac52b4483872a25721e7c39516dd0ed625d859a87470ca42fe865717250e6e0578342872f127c1ee8588871f13bc24c42d784e2322a15fc1850ec90a4e29e849f08b2320211ac49f087e347c2c441fb864a0bac64741c99c020cb41a241af862e0b6c16440038ece000c463407585de247a001c075000623ac1f083c310c6282406383db158d064626d8b7e8007000c46f8075035e234c0e4894112020f9c0c884b318820fb41ca8b6f0766040456480c710c507261f6800311be23f41ce81c912020f9c0f0c3b116dd07260d788d3032213445bf4191835e234c46380750006237c47d81c90c16181c5be81791202250447e834b072a0f342a681908393231c47d832d035e234c1f680750006237c1778395079a10041f3890109b6250447e854d053223cc25a853717da0c5c2b582df05ce31c20dec32507ca30da0d7c8c705d60c9400188df07ca0c241f68075035e0f2c1ca8c8f080223cc3058607096a14dc2fb861716fa08d45ea88fd12022fd468e41af918e000c46f832507ca0c241f68395079a2da45b08855048105e61f3854517ed01d647f81af11fe01d4475800311be0e5447f807511d606f4480800311be15141f3817911f6127c5fb86650b5217f20bcc8ff00ea23ac0de89010006237c2a283e70392100419181e10caa05e20f0c8ff00ea23ac0de89010006237c2a283e716fa2f542ca88d3099236cc42341c98c0e11dc5be851f0a4e165447e88f3096e13246af81ff108d06f647f81c9093e06f20e4c1a511fa147c00188df0a7e01d4475839d035e162432d86170aca08c443141bd869223ea0d7c07507ae23aa0d2c2791969043e1bb8b5880eb01d423e890080eb231c269865b0caa2df40b780750006237c5ea88d305de180432e863509560d2c2a283ed0db21b54087884701022fa44ba85b106461024158864d11f612ec33084e509d209940d2815d01a22d241be85d7072e0e6c2d9410f83da134a03ac00311be2f5446982ef1b1601d42cb884680eb02045f4897506660b22039c53b0b29000e03988eb108a240403a83e1000623fc46384d30caa2df42cb844d108d01d605d810f118e03341ed8dd310c501ce422890100e60fa403a81af11fa14ec2ca866b0b56231c19283d5073e10020d7c07300ea211448083e9037a0e4c46383cd0d9206bc30341bd86a2154c039884512020fa403a8387118e0ac417583250a8e0c4c2f78594835f2df41da4179879e14a465987de80e7234c0e4890105de05e41a88c5500f2211c13688eb118e2e0c36b86db140601d42cb86690b8a18d40fd807311f60cb40d7407385de13442598d3f09f2126403981f5037a07820fdc8c71ae6218c50480c7145e01ac3ef41af894213a40fb87de80f3137c13a8be9123e06bc16c8cf300f20d1a0bcc8d317160f8c4698b8b02f2000c0b781ef866e105a0e4c2791aa5000e47d800311fd0716082805305b60b9418c41918a4617dc30b83630ba61584152885311e5000e24f800282f3231c1d288fd03223424480840908160e8c1d3839307c205e20c8c8fb118e12843b383e1000505e629d85230dae1b6c47f84ab09a6196c32a861716fa15942b0822f08a605e427e800305ad05e636b86db098e1d9c330800304ca120c149400391fe0644001826511f6211448088ff00ea218c2958c96800723fc0bc88470322000c2958862800723ec0b785890cba179c36b86db118e000c4698bd10fbd000e0408b8305de072426f8db312ea05740e2838f05b20ce406b80031a5105e60bc88fe83db19545be859682f3211448085970cca16a40bc419187be231a0bcc4d3118d01d603a88fb097612fc4808c1f108d01d625b8075108e13245f7890080eb12dc36b86db183e240426388d3010201d40bc82ef1b66280c0e481c51a6a09d463b417980ea307c48084c711a61b5c36d81fb02f207b40c881c981020bbc4aa82bf12e905e660f8901098e234c04086d70db607146ba82bf12a901d660f8901098e234c25b86d70db602040ff827503de07a40af81790392336c6ba405580aa01d22f1c3bd0a35030607080db0aa603022ebcb0516220d8454e43d3873a0f4a2d8c3371b11035601c80d48a8715142eb44318a5a10c2220c5430881134e2948de6895b14b45ba447d98ce21145bf816f04f2123c26d85a305220a3c28883c9021e38246e880a102b9113e12982570fa504ce0998b13153604f4520443987c210e42c584ad0a0e123c2cf4439890a1224609859e885f037c00580bd010e056a1a4c2790c1d09061728340830b150410685850482061421c842f04620d241ed83dd10f50d260f381850b0a08342a08241087210bc118844f19220d2c1e585231912319c1ed8541041a16144398875069220d2227c3db10f910be1cc834b0a46157421744398482061412983db10dd10be6cc86490c7a27ac50381071b2e08ea1bdc25110610d2622b84d2830b096c0c24215809e18520c2c18506960904222855d048208541d8809b073e06141a584390692133c259825310de)) (q (ReplayFast.packedGroup 6 0x10ec05a8983004a261405981a305720c7c06941a3884a26341bb8990804b0ab4212898d052e01844c0899106ee110c01240b58122016404b898f056a264c046897d03c62624212898d0876068c01586c70169068e15684210846007c397870a816b01640488097011a25f40f18989131e0ad44c98425131a10ec01582ad0a1e145424a85170842108c4c281a3003a03d41268003047e262c0a980b5070e19fc0d8879b0e5f10ac4c341a3812201644c280590122046c4c0405980b202340d189a0884b0c54211842519e10ad6173872e83cb0a5c15a4097812e27920d0c0a103c9016604c8097034201644f040278052009c4eb473d81de27a20d0c0990341109e4ea842713cd1bd637a86fc8e5f108421184f318950da61a583688b6f16dc012471b8a1e145428b8509060d0ab615689f286e326d438d837106e626b238dc9f506ee26c238cc14302e91c5e28785150c5300b4018838c80c300ac03044c38846109426141e38356078c31441e583ca320a02cc059188d1c4e015802f03e5109e11489aa8333108c21381ab03311c2638489be80c30074213842500c202dc00b419d833a145c383871318a21c42389c85704c22102388c6e506f51c266a389ba8e0f121c6a6419d83b6121c2118509033a063c2c6897704c620920cec423084e06744ee47019172095448342ad8842109415646ff938626ec21d89cc8deb284c4ee843b13f11b4e36989e28de723a4435437b917e0dec48646e5985a097c12c886a8dbb35244d346d5938226e2369c9a306c2277a367c32d10291b1e05e89d28d8722f4456845711691aa6245849109ed04ae3548ae30256290a354c121026e28ea33fc2e51835198e04d86568b672c545b583ff16c5162e06381811545074e5998b2303a6297a2aac995134e04bc4e743fd84ba1afa1efc3fd07f62d7a1ecc46b08da014a087c5070a16169a000c0010aaa1b3c01b8031005600f408783a50a661b1c1ec86c507be15a41f584390dd10f7e1a184091bb90f6629983190812162c184c4851ac1043e01c803d076e00042aa86cf006200b41f08351178a0e4424485070b15000637285550d9e00c401586c300021b1418c840907be1554367802b00621b1418c8409006200b45c586c707b2043c56c400180021b743618037007a0c24193834316ca00c401582c394f60c445aa42818a3e0a4a000c5550d9e000414086e880031b0c000802b006215543678c3d0d8a0024016803d072616cc1f586c7074a13a41a886e105520e44161851f09a6156432e865b0006186430b8bc70ac21b4c2dec4531be516ce0158031187a1b142b4cb6516b60c3453e43df87be2dc2000c5550d9e103c2048037007600041ef8ac702622c52140c02b006230f4362802f022a183c68480030d8e0acc595818f0ce60a04354455587da00e4018802d007a15541a883910aa60eea2aac3ed09ab00e401e83b288fb0bbc3314441807200f45fa83ba858714ec29e86e9022a000a14dca5f15e2048c55e4073898e01ca08ac4d50aaa114205dc2db05ca0c5a03cc4611b75019623e80790536019405d81150e2a1c5c69887a8822b2fcc08a81130881045660383e10dea0f9c37f87011b4d02ee3d5871b0e3234c2032c0650e361c643d5827117b5019605d86d505de2e0c5c58be3022a045c1e587950d0219fc3d48bd70eea0b0c28385390ab2154c2de86cd0ad620343ce84b50ad2199c2cb873f038e01922b4c4b50ad208c43aa42c385de2f8c3ba8b83022a19fc08b868117ae0d4437986cd0b6614ec2de880d0f3a14dc16146f38a660b0e161851a8dab02ec36a81130de60fa437ac7070e12369a379c1130de61bd46d346d58f2a0fa43bf40bb81761ea438a82710da902ee1f08ddf01761d543ba80c707b6376439746d58f521c5c5ed45a7805a00c41c842c3858600c41078b9f058511063c583e70f290a6e14d85a6874f1e2c1f5877e8587144c5e1429b80f20a6c0898d3317461a7c12e86ba853709c403ccca908fa241c03c83e11b160a6c47083eb11aa36d44328a09018e322447a82ad11920f6c1538ab4853701e41f080bb178a23243b482c3074e14dc43280c911ea0a6c15383db0da90b0e1f08c6d178901e623e890711da0f9c1f488e111aa0d445c182ef088223b41f388e10ed20fa446a88c905861f846c7807900d629441368848888311f448388ed07ce23843b4835107d223541778b830586000c1328151029e09d4424818f17be19a4312844105620e4418c83890aa60b946ac834688fb11f413c876904e611f665b847c8b4f09843aa447d8ed2093c41e85570e22238412783e508fa23b2127c113049e144c28c85a68e23168c2d28511091e136c1e4877f02262352373c37106ea2b6a03bc03100ed036e06d85668d9b1b3448187130e2234c43d346db818e2b2236cc11f19311b5e1a882ef058624f236ac0c715691b3612b88268cc7136c19044c385b20b2223cc54909850c1e6e183c886030c1c23c83008cc3108c21084708caf204412e889e8987130c5e4464d819a282466746138c262df45e046478ad625bc1ca895e8c8b06143b04621830a1f6230ac18511c9169e69d85a68c2309145d0460b8a7e2dea254c41b095117be27a85ef09ed0e9e2858507074e035c1c54609830a1b9a2fec185121917be05783408ba705146b342c389ae) (ReplayFast.packedGroup 6 0x16545c781bc8873006c1728c0c844f0414113435f87a20d7a0eac32703a90b3e07b8718846b147c11a41e5859e079202ac08b00a9101e29e8406884f149468043fd80360ba40dc8c2286cb04a409a813b15d62c0c07e8ab083030d945cd836b07fa0604590818b036606c60d8828c87fb2164035838d803e29421b5c25d10c10d965cd81cb03122c846c681d1165e35dc5d541ed83da31721afc53119990d762998039006200b401e85070a16159a189c031005a0d442a9838c84fb00c401683511ae1093e018802b161a29cc1868b08849b006c5cb422797ca0ee20eac2eb097a0c4a0d1c0a319c50116196832711a1010e52980a716610106299845308aa15d42a88002807f0dac27f83648043006c02985cd037215da00fcccb014e0a4200ec27f049d006e00e868d0036098c35f401d803609841ae401b807e007469381a30086081400f86a70d1a129c00d401f86be00842a785330b1a12142cf401b8036007c24a401d83aa010402283bb00422fe42c3801d003e089c13e86cb0dbe1abc5508690844f089c0c286bc844f075402080450776089c0ea809b003a031c1cf8ac0844f097435040218042089a0eac0210872089a059c4d1066e344a010c443049a075421d83fd01661a7c24e8475094e132400e801b0042086c5178ab708561a5421382f9179d110e21d83fd08ea110c25341d588760ff423a84a7049a075405944a78d7607dc346447587fa00fc0d18043040a006c00f84750d1a125658d81d7149111d601f83fd0346010c102801d003e2c6c10d8aa4816700fc0d18043040a02cc00f870d0d361ae40fb8b1b003a006c0eb821b143d0936126847507fa068c01f801f0086081458d424d849a0ff438a8495087511d612683fd0e2a10ec23a849583ee1a8a23ac24d003611d452481d70d4511d601f83fd0346010c1024443803e00740638aa287fb110c1fe8d2706bf0104021847504760d7a23ac01d003e085c10c8aa2888710ec221801b003e11d4357826d1b1a09c4338447584ae110a1fec24d07fa110e12684430d221a8c3468bfd1bee1434020803f003a0b5c1f08175018e172a221c2530d1910ee0d186a703461a2c0d1824d0d5a02cc0ea86aa884f068c2cb868a884b14a44f843a3818e081a03cc4cd00f1093612681a30d16097c353424d8b2e19942d484d304c61a520d1c1a3049a098c0d1c1a306bb1bb4351835d0d7d068e05981a30d720e8c1ae86ea8347109c0d1853304de2e645fe843b054e110c212869e888710ec153801b004212da21dc6b104ba1a52213c4270d22097435744278346109c21d86a31a4e1a7a21dc43b04a21afa21dc1a30a662ff412886ba884f068c12b86a3074614cc2c78695054e10961f0869509c200fc01080450d320d1c1968b4c87471a8c059869a86bb007400d80c700d628ba182c4af0609068e0d1826303460936130868c834709340d18694849b068c12e86b083ab007400f858a8347093421281a30d42097435e41a3854e010400e801f0042010c0d1823b0d1a08c4553821b1639068e0c282a70166068c020801b0042010c022823b07461abc1378c730a1a2ff423a86bb06ba12ec6d081d514a90e8e00f802104620e8a212c24d01660104021870f04761ae434d8231003a006c03580c714410e8e0c08b1c86ef0f8c530424d849a010c020823b0d7e0d7e00e80c715550d7635c845b0d750c7e36b8b8280e71b245c78072862b0fa403942b98836309a0d1c1a31762089a149c49f0525089e35286c1018e007400d8a2f00d61bba0d1c22718ce068a152c3e518550a5e2ab8cd685270f941d1427d8da202cc371422784fa089a126c6bf04621c72113c71f00820074021804504761b0411882270e0a0edc1cc8dbd1551089e38f86c10462010c020823b04de071c3438ddf044e007400d8dbd1442092c0a181351521089e0218041047601141378c510a2614641c58d65051d068e304871e81a714b425340b58ad60a4a059c53706b9025e017802b092e123c0f940938cf20fac33b405981460b6418a8b8d058d009602c8ccb004900ce15682a50db900964ca8033004a024c04589990a1e145428b8509012e0184183409781260ab415286d2804b025c019855f0986009415682a50842108c15a80b303320a2c4d489c7139a1bfc4e1837512a627dc36a40b3804a066438480b3136e089c4ee40b383320a242134097812e2652019c995012a27fc05989950126022c4cc842500b2041417280330a1e14541c883b2816701640198995011602cc21289a081670a2c15a82e50a1e14542848577072233a202cc025139d00ce4ca80930116025401282ad084600cc02c8097081e130c20489a9132e26f44e189c913960ad40f1837705fa1bfc48b4097812a27fa02cc9ff0a1e14542078997084a0e42019c50f0a2a0e2c4ca8093011600941568059006602cc04b89a9081a0d7c4d940b3855a108c4e3899f13c6103415a81e306e228044ec82fd122d025e049808b004a0ab42108423012e265c4de89c3056a078c1ba86ff122e0a9c4a94097855a10341af8a0e806726540458095004a27144d7899d13f6025c01989fc812f124c28a8c3e80b3265404a8025098627144d789fb13fa05bc019c373055a10843c482a70ee1009601982ad0122023404b8059131e25f415a81e313262624212898d052e)))) (q (q (q (ReplayFast.packedGroup 6 0x12245cd8d27051e083c2a881d30afa312c34a8be5042e36cc022421794be2c8c59d81d7042e1efa0e9c51109fe0b945f282db00ea0b3c0228ad7044a2cea04fc53304ca163424285a10916027c123851303a600ec11b820e83a7349c299858d090a09942d0807f013e081405583571a4e14cc2c6848504ca168400f807f03a6027c0c482b904da1eec3db832d0b17297c09a8b0e86af14cc2c6848b04ca092c0c4825d022610b204fc6a1013e09741da419b8096066a0e9cd3719e6066e028820480ff06c4299858d090a099424584890b1e349c1468291046e08e403f8d37081a1a542e78175067e00f417282d905be162c2ba85b50546066c289817d0b9a0f22060c86b013f09743f340418a66163c1e58b9b080a1834303863516fa300448388cd11f20104351407f80fe099414881b10a66007c2c684850b4212246938357013e05bc0a285c9022617d402281d2813f14cc2c783e10a6616341328d27090a1684148828d047218f40e58189090e030411b848902ea027c6a081950b921924136873a8c932cb41148ada8c7b09945f98175013e35041ad435780fe09940d885330b1a122c693824b06ae122c132824b0522007c24285a102de17d4132829102de122c125828d090a12240e980450b9205ac015824d062e02ec16e86318b6a0f22312c355166d01160228cc311d9011602288c5065223022fac2650faa1f9c3f083b50fb63504040832d10421f5a1abc07f0e4601fc12e874680ff14cc2c783e100fd064e5738af109c62bea03fc265051a0a440d88533003e163424285a10916122469385f5089207ac6a0809f0c62020403f814517020f2425e835703260b3411f874f15ce08fc693833f0c4a12dc577462595e20cb41aa82b88beb0994299858d090a16842e245cf9a6e0d1a167c04b059e0f222e4c31d064234dc6ff45c584ae09aa2c5c0811a8106c61328b9b031608dc0d844b7896e1584159826912a11586134893e896f09a44b4405594f6015452f444b87ee0fd45af444989161214389442d84da1cda1dac26d0f6509ae134826a871b0ae42b0887086b70e34133835a871b1ce4134874486b709b43b7419b833612dc2a884651a8a112215cc22b0faa062413687251afa1ed2115c26904ce0ed20c6c25304120e3433486250cce349c12e87f10faa06242c18b9b0216151c29782b9031a144c2a88c510fde36043da418d831214cc2c6849b090a2e6c69387f10216199c2e786690c4a18642e2822f045606341ad844b0fde11546c08b4b04de1ed21adc10b08a63394216835b0b162d122e2c697041e162e13887248457151c115456184a223121c6c25d071a1fb21dac7f717621ed21c6cd270fe20e343f485610fee0fa41da45618a9e20f4392438d871a25043fb438d82f22f7c3f5831f0fdd0d963bd83e907ce1de2120c409048109ae13387bc8217162c1b282650ac2207c396838d04ea1ee40f3826b1036042c299858f0b1a17141e5848910162e0436c87fe8b8b2fcc1c6c25b10390d962b0881f0b8a1f7413483650719171634e85c50e59162e3ee869d0c7a1cb20b8c17302e2162c00d83ad081e13f22c5c17302e2162c00d833b1a5915862b0881b196a09e439645618ac234bc0c287dc8ac3319c3dc8c91102e206422c8d170c4a193c3b187c886df14fc3118617197210f41b785608a8304c4521410d842204341244429993e10021fec82b0d9e1fda10ec2310a821592107c3fd051906260c48df719121aac5fc858f0b2214cc245864d04ba1fdc415881f105e0f6c06382a708b62b146818ab4807f14c410482310a8200fa0c4c6ab03122fe45cd825d103d00fe2b286490bea172401f8cc1043906263558bf9031209743fb4189854e1aac12e842917f206245fe850d0d5d06265fc83e1102a1aac063819d10560cb435685330d62144c1078b91017206245598a9f1af6085c5118aa7026a04a45498a89015a044c31846b197f21abe16b87348d571aac5fc88b917fa143416b875a8d572fe43558bf311451aae35583cd065a0fb42708b9b17f21f4c456806b054e14b418085e50bbe17dc6d7816d06c622f445a88970a66154418f8b91067e2d32356c81f1056140441746ab97f221f2353c72d04ba1d42352c04f19391a8e250832d11e11a86379826904da20ca039c3e900e50176244848f00ba358a34fc55108be14d42bb469b83fa09341fe469984ba21921fec533189a15e41fe828e8d2b0b9c1a3469182d6059c029468d80de01c40058cbe8d170d7c298834b0a091a1e05483428cff016c08c41d58bda07520b6c52d19f505a60b4816d00a519c60b78c7b082e0ccc12643d9874a0f6223cc26d08f118f613885c487b3154c68d401b80360f6203bc01b00ed180e00d86028c23006c30844fd803613f20e2c01b0389182600d8da68b9b006c4aa45c580362e8a2cfc01b1851165e00d8c2080d3006c034458b803634aa2c3c01b140511a600d84688acf006c634455780363012290c01b14c913fe00d8c2289a7006c60b42f180360bc225ec01b16f112de00d8bb8894f006c5da40178036005a029c01b00a511e60c78478894b1f5c12d87fa870712942908383192912761d285531b82346c0a7814b0b8a190223cc47917b2150a23ac3a50821110e20d852f041218f21d7c169075d10ee1ab8351059906f6263854507ca) (ReplayFast.packedGroup 6 0x48c51e417789c2175422d88a481df1c8c12a873281db03ec06e40eb961a29c41888b0681d3127c2518786811b023453f80e91521039e2708de306520b0204cc31905b60262072c0e50f3e11643cd40e588b612fa04cc4db063a0c6417682c8812b03ac0734091830600540bb82c4811f00bc0d58052808b112c022408d81da03ac0728acc811702340458095011e2852045ca3d011629c2046c0910132023450b40e781de039c54040f981f2037202bc30d00ae16e40f24195835606520fbc135142107d60928129143907ce0f981f514ce0bdc52b41f585f20bec5a841f3969a297c17e8b6283b315a4187830b14f1074e1aa849482ab037c0aa41d1962a049c54e41b9888619920d8c4a10c6a179c17f888b09c9063608283b2831705f400b4181872a05e41f3834480fb137c03e416d84d605b20bfc3ff15e105b61da87e6829b2bc4069c11b15790306564811b162d01f60408c76808716fc2bc401f9a4e14cc2c7858d1736121c1f080430216053403e87c70f9a0a9c196801f0aa62e4405c8ab7169a35ec09d8a56803f14cc2c783e1008605345cd810b00fa0a9c2968d270f9a1f1c00f83cb0f8a0e541a5836301a617cc2a6845516fa1f2c5e08c910fa501f603e817f02da0824060416d8a66163c1f08043029a2e6c08585830b0a06240c040c182fe031c299858f07c2010c0a68b9b02160a9c297801f0b1a121c1e58d270316030420d85390aa206c440088030c2605b20c5c17f0a66163c1f08043029a2e6c085807d0312094c0c0c7d90fce07ec2a7864b0fad05fe06385330b1e0f84021814d1736042c153858d090e154c060cb9101722ada03ecb9b0086042c297841b0a66163c1f0814d003e163424584870796349c40782a7018e094c6fd81890c9a160c104854700fa2e4455681b10ffa33dc1218b8303162a2419f87f9199604a41938a2680fb14e42a981b10ff9010e12e807d0086095c42c4043818201f40dc85330b1e0f842c68b9b1a4e01ac0bf825710d6217c5d8854f065a0a9c4198b910c9607dc19f804282ff01ac1f0849b0796095c42f832d054e0c040f985e503a2177c21840c180fa349c3a7886480fb06e4299858f07c2007c2c6848b1a4e08f40c4864d03a607d40c6807d0302019412e883f099201ac2a3859d0cd21864218817f018101f6137807d051906060e981f7047a007c0c0826f04e2097439b418d83a608f4299858f07c2007c693818d10ee07dc41a826f0301074e11e85330b1e0f8400f81d3031a0604138874883a706240dc85330b1e007c2c6849b0916349c0ec864d00d608f41e582a703a605fc0f9806501832f9c0378a2b0c4a03040988289148107ce25d832d0c720c020ecc1b90a66163c1f0801f0b1a12242428b9b1a4e097435b889d054e01ac0ec85e50bbe12b40b68453113615443048b91189a363c5268285148d076603586b707962f44180887f0646182418b8d3f1b1e0aac52381a11499074e03584310c3618742f485c3060a12040ec41b983722e6c00f823d030209c4353407d891612141378beb18860a446a085d300fa09ec5f2824c83732e6c12b836a83630d2c282836883172e4405c8a89023e2a4a0bdc18b1a0a08dc2be414d803e06343e040c1955e04ec527407f8912121401580310641011667a8b64808309a4432401f8a66163c1f0807f03620994299801f0b1a12142d08b9b1a4e0104022814d018206e412b81d302f6303a0e9c53304ca007c2c684850b422e6c693817b169a31842be828b0b1506e66938b2716ce29ac0eb817b84d20ff2060c07f04ca01140208d270362007c5cd86a519e60b9416f857d0516030458c813514d503060a6823f0182295c09a8b04818310ac060414d84ae042a060cb2515ca03241b08aa2808b010403f85330b1a121413285a11736349c0dc804508de1544228869b0b89011603f82651a4e013c0cd82e905ce0b7417180c10ada0a3c5f280410a66163424480450192051418d814d157a2d341b08b5e829b349c3a785330b1a121413285a1029a0cb41938560829b095c15c40c185c60b9c02085330b1a121c2c780c10a32178c022c23f0362099400f804514762bb457881d705f208aa060c2e905ce0b8c03f803d04ca083c14585330b1a121c02780cf1a4e066c16e84650082121424584890a3603042eb800d002205ec0f985330b1a121413285a1008208f42448d270e9e0f2408c814d062e0e2c5a9844b071a158425b832716a9030601e823d0426002c06184bc813f04d451d4045847e2b92020c07f04ca14cc2c6848b0912027c22480410396091c289851904221a6c06082dd05c60a8c02240c1839615d454a8045995e005a020c07f04ca027c0fe81f90a66163422481b1003e12142d08d2703a608e4145824d008a0c8c34a843905be03040208a45026a2bf2020cb9b0082295c535842b059d010629985750aa2000c2a981d70fb61f6409a83e70081011603f81d30516099400f858b00fe099404f81fd0a66163422481d3049a12142448d27008a02ec69385330b1a121413285a100fe07d40e9809f03fa1124126821709362e6c2ba80c10a72154400184c1059e0d5c15884ff08aa17c421e44ff8d321f821abc5330b1a12142448316859f0dac08542178a661634244848505ba0c5a0e9c07f04ca027c0fe81f90a66163422481b1003e)) (q (ReplayFast.packedGroup 6 0x242426383eb046216546e4866685f3079c45d825110590bb604886e504b60b745ea86650b520bb428f839719510bb613088668373031c6fc409186960bdc048854d05da06e42c2820d04a622fc4558bd50a5a32120dcc90d0b0606e217bc26304c2096c3df41b98a9a243447b81b910d10bb646c8253110d0b76130825b10b506e60dc8bd48123154429a8bbf08be366c34f8c8d03660242110cdb704420dba162c41f069e18fa11bc113046d09be2898578846f09c4124850d17f904e609c81af84e2044c16e413984de0962040c1390cad01f611b808100fa0a2c07c419382761502060c0c115f1056e52e8abb025e2c3208ec193035e047416240f982b603e40ae40ed81da374205dc4d1024e0ba405d84fc85d3122424784f485bb34cc30142c38a1614442bb42b98912123c6d142ab873e24da0fecb1103fa2bca153c39f09050a8e1ca839f123509ee1cf8395112505ce0b98740808b011413d417f82fe2b8a022c045054509ee0228b1081df03bc13d42a3962e0fcc58741fd823a298a077c0ef04a2097c3b64089834209bc0d081f301120a8c6da860503a207f45a4834c854736d4151408983e60222151c3650f3109be00f866284b30964137825f185d0966450885f04b21f1a137c81304a223ba135cb6b15b20dd45ac42558e9e13fa121c6450f19071e0e3826f182906f643d8895037a221a113c2df05b20a8a10bc4f30529084e2fe897a8423098c3df42058a3e16620a9c1530f5907ce5048d8f0129060619683cd030107c61e6839f00e507662778400838307042d941a1834207620f5c01b0ae9076658a8b6b07ea2dc20e0c3df16220fe458741a183422c5c1fd8b6e83430fbc1f88b10831b1ebc0c2876e82e7061439c41658912123c27c415383ce1db20a7c91900de35ec02f831c827b2b24534812f162d04e64b681e711d904c64978325128904b613881588257124c2c38b80824f00ac018831880cb019436d8754801b00340e0408b81162b3a062c0c5155500860158020820b041404a4123844a2aaa082cd7703a103ee29983ba81d712245c04055957a01542db8ad681bf2ac4528812315d5034e5c08b83010f0bd404340c5825e292a02bcb0500ae2c2a02ec05d170102d642887ac8133148c05a408d890a122c0f5408981122b8409c8af48113047c0968b1280c704ac0fe405b99a63244270805b0112018c4a08d5d1956054c0b2406380b632ac031805b013209e46328cab01da37c2044c05b01f602346bc808d0112026602d8063014a03ec4f680de811b016c65a8c6b029e0bb202dc063014e016a044c4150761016e02d806319221384044808d12320592046c05b00c602341158c44811b023402d808909c20ba4648821701a50226031805b011a0264622808d03a1016e4a080630a9e31ac2468cb5011a0224270805b05d203ac06281af02620aaa062c56f018a19fc12183bd06a503ae04681f301a5016e635848f00c632d40448273078a016c1ac8118811b02341448cb50112089c14485a30a22169424782f6811b018c69e84e101d6324410b8d4b0112089c205808c81d7018c0448c6b091e02940828c4502ea102c1e2409d83b20b0c2b4408980c6022413c8ced1aba02740ae4089834a022204cc1f101521052046c2ab054e049c0c9408982de0ec2031c089011a192c28884e100c603ac5c44063992202240b98c67011a192c28784db013208ac031408d811202342708c67042608ac102408d9922022427083b10456085c09e818d01d602320c6c5031b7e105209ec0890762138464882171a96102c16282ab027a0a9a0b9c08919da0ec411582791aba05bc6e880fb085d059604c80eb85ca102415c408d85ba06ba045ca31025e2a12044c173196a09cc270826b01120694144814f050a0234648801f0342250417481e504aa022c1f183ed01d605942e085db042204d4098832714de0cc451240eb94da03ac19380c70e91061e09a8131145d05ce65a808905120252044c17304d62ec44a08cb504f202240c38273003e32440f2818d04a90ba6204833e831b007c1f18409031a0b740f9c573052906360ec80ea830f02540b9ccb504d631ac24684851282153c0a381051a1a0be4174856f031a0314205827302e6362c08c8469001a36740c381f285f309ac635848f196a153c14385770a16051c66882f788160f0212ac74b0ebe09543c1426b84d60bdc20581f484d7028417b41ab83562a2c1358adc835706ac135811d144d06ae0d58a9685ef31ac176c48f078907ce0f981d30e490b8e5358b19025e2b2a16ec2c5025e0aaa13dc759041f1c8412c874681a706bc0c980d3023609ea0e8c1d10272083a0e8c1d115c50b3e546813b1471083e08f8af683fb083c0fe42c5949229ac2718a5e858300f401c83b885570aac55242b98d4a0ee2155cacb09c62af2153cb63166a138c5b940a1803e0f8a010c0a1004109ee55284e3159505360a68b0e81a7064c06981af97662bfa031c0630106122400781ae829f053c662420f823e04e4107426b823604bc51a421380a2084a115c04b008e0eda10bc2e908e6084e02683b683ef041c11d41f583ee07d45198a86842304c409a8a26841f04d451b41fd947e04a456f409583fa025450e8141153107f609a8131027228a204ac13f027628fa046c0950119079616d82ca8357) (ReplayFast.packedGroup 6 0x11c00f8889110a079c42d4047820e02ec00e801f072a0fb41d88047122a2444460858307a203e2023c107003a02ec00f839507da0ec41ea80470a620d7c2f98b7d00f214fc04c858307ce0674503859501da14aa04cc25311b501e612988d6808f0f541f683b1067e011c4a283950d9a23542c180f8808f0fb41d8832d072a2d7a01ac271003a0b5c5d48bd2803b02ec01a8047003a22541eb88dd111e09e41f68349196a224404c8892803b011c01a81070176007446e888711660acc1f28279069232d445b88bb00b60e7422c8b5719de2db200ec035017601e4149801d069232a203cc10701760f5c023803511ba220413c8349196a220c0aa8884808f00d40238261034a00740904047806a011c13088dd00f202ec1f2834912e602ce2a4819080f302ec037c3e506520f441ca81b0808f00d40838261017609e400e8c11196a23644a189470b0a082c20e853d0d1500d60598107026e00d445f81bd017500d608380bb07ae04dc023803500de2f5433486650cd6179c2d485ab01d221e428f8cb30f8101be1f2887d117a147c1e9403587ae160444486b30d6a21b4442854507ce12ac62f851f073a081432d865508ee100420186010c2e2df4197832b02c6182c2b28c01034e00d410f82250bba0b1415b837e808f02ec1eb814f00de2f5433486650cd6179c2d485ab192a03a44398047096210cc233865f186601e441a847910e9011e05d814f00de2f5433485e70cca16a433585ab01d218d41f283ed067e011c12d885881d30f5c2558134808f0f5c1388113008e18b42c4851d10520b5c086851301d1053e16e80bb10da0f5c1f68271008e07943e14135975e04d42d74137820e053c09b8261017624e44b0895d062a199c30b895d0a4a0a9c10e415d82ba233a09bc107017605e4130814f035604dc10941ab820e02ec0bc8261029e06ac09bc13717a906ae05d8947073a09c405d83ed12260f543fd804700d60ec41bb4179829e09844bd80bb073a14941af85fb0ca208720b0c325055e2fea0a7c1af029e09840dc88e4829f06bc0a7826102c2094c05d83e70a8a05e448281ab000606461598190835701e4158819082f305e405d4161820e06bc130825311b103a6263832901d2190c27284050726114c0b0857b18ea06aa0f2c3e30b61076662c8bfb104906c60ec835e83230d7c2ff87a0820f06440834155873a0a0208dc5250439041e0aa81070236224c0d7818510b9046e0d7825d0c422012083c1550176046c083419d89660e7430f862b08a60c8c214860a82370fb41d883e7079d041e0aa819d01760fb403783b1072a041c3e9887d00d6046a083c3d1072a06bc0f281b1020e282c5038a63040e01ac0f9420781da1f9a0f9c193119906c60f283d1072a067408d81b1119a281c0c941b180d606c208dc11b1b1e298a08dc2ef0792142c28880b914c62bcc5608ccb02362c420d8c3d107da20ac1fe87e706be14042c280ed0bf2042c23f847b03610796227890a82f305e409bc1370ccd064e2c280ed126103e650380ec808f363c6658046816703e40594155803e02ec1f68793022605460a881550fa2095c434415584b608420a8c2610ac609743f2406f80de098c13087d2829f06bc38841378bee0d7a088c25d112d041e268814e81f3098413187c481a301b403e40bb835e0082037c8bf04ba20c2023c06f00e22464005804702a902ce44a825d100d024621385f280eb2824622807c80c7025469c8062804304e401083e102de07cc1e14021804201d43f2825d10d101f60c985ca80f7299c09d8ac680eb158c010c0910322024409c802109a20cdc0b78417029e149c059807b05b601d41db8107020205bc0fa8151051d01d619b816f082e049c1d7801b017500863728ca704b604e4048811102de1514010852904c60e5c32d807d0c0209d403a8df50fc60ac4068834b07320df203ec2630a8a19545be816d17810086294816f0a8a09841cb865516fa2f04132828f004201f4350402189ae1544228816f051e0a4433882390ae203e41d68020812302441a48091026e04e20dcc251100d05760f38936826f113417b837b05ee160c2b188e511b2212c465854507d60bac13684790a86000c1a583db0cd2199c2fb8601026e242410380c710d104de1bc88f709521f92090c61512b9044613187d881db082c0dc4091827202440d2816f16fe09e441e8111091e1374288822b01da0f22088c16f16fe09e441e8417091e137428880dd8792044450d815d042a0372048c09105fa024417c829d0123089c09b8091027224344a489770566152420e816f03ca08340908b0a841b08341a5858512f20bb431d8531117d04de113870104b6127c1ee85290b1219742f388db05a22332090c3cb024204dc20a8aef1ae6296a113c227012204e414f88d900060acc1f5858302de079423c884b04ea2d04434834b041214c41c0429f85960fac14f83a08597095c25242278272024412d8003044e0fac14fc2b302de07945ad422784c2216a0f2c1e5059a0a7c165843b044e105a048c09105f60bf64b0825b11cd0bee14e82f9888a239214ec29d04b6238214ec2f905f614a41ee81970cba179c14e88c285f709a421242f984b6233a048c09102710bb64a489330bce2f4441842d187ba0b42109c59b128d024604882ed0426153417c88d910d2))) (q (q (ReplayFast.packedGroup 6 0xcc0594019856a010c1568019084600942af84c30332008c1b8819f12ae0b4c4ec404d8086009c0598033090e123427b833b0cc20134249851501920f22019c409091a124c28a8b490abe0f24261806101920c8410a4027804e00cc04c80a5004d00ce69c871a804f105c01980fd0e35008e01181e3004d00a6062873d138d008e01480231335010e249851500860f0204fc3e707d21bc2021c0a10a1e145428b85090182027c060850f0a12010a062c0f301e226fa060c4930a2a0f04059c099006602962058554813f34e418340999b1e1c6a047c03d006e0d1a043c007010d01e603c8780811b00f401d8660810f00e4065408196860ffc5a2407b89d60e3a03cc75f03ce1e1203bc25d0eb101ce13082630e4101460bf8af2809f013c028823a80c70984107405d89f213ec266847080ab1c8c39a81e70e6101060f3875c806b1b343d581e70ed1007600e8035020e010400f816f07c601dc02a4035822206bc00e8041006a0a1c1458103047601440d680630b7e06cc02e884503a605b419a4063811a07a40a4807280bb010401a80a5003a01e462280ec80830174020806300ba1a346c781d080bb04441f08111008200d400f80cc808300d40208bb700ee01f2020c01d00ee01740fa8b490ba2010202ec077003a01ec2a9805c80f701dc0fa8077024200744228035169231d407f8159071204b4005823b050a09d40dd81a3023a13ec022808080ef248400e40738b2216346b280e680bb007403781f480b72d245048cd3019e013c07c405984522ca202bc05709ce2b8a02bc11f013d015603d8141027e28ba023c0c5160100d6047803502de011c02a8a091aee0f8404a4055803a015405381f480ab2d245ca8040808f00d40b780d3051d01065a480cf01d2334c0378d0b00b20e2201ac1af00ae318c047828902d6059c03b801d108a0db40208143028a054400f805b0b1a163c6bb83350132076c0fc84490d2200d41c483090166011a01ac01d06da00d415d8047808e0152020c057003a059c0b5808f18c6021c00f80c100b60524285850717360a24699807700ba037c0208cad07760b940e280470535010600e8845070e02640fc8567094e0af415d82d902160a6c039804080bb007402b8c63010e1c1c02e405b81ce016c274408787c6021a02bc08f00ee036402b807d830e290c09d8a9c80af007403b808f01b235dc0fa81d1014224646bd866300ae01f206ccb49019e28245ca81cc811f0a34047829502ce05bc00e81470296030407384e905b603ea060c0eb0b19023e047828c810f337c043408f852a051c0b78e110039021e563812515ed01f66bd804480af0db40ab80c1029a036406b838507ee0b84571805714e901662ac805880ef01f4043807702860a3a03bc01d0222023c10082030252059c5fe80e700ee13a2094c07d051d04460d78150811f0a3403ec0871412051c04782031aee01f2069c27102a1014e13e8052811f021c0a38294810f007408881ff0406034c088820303fe00740948167011e0444094828902de080c0ff801d02562e6c5fe8c4f0a1a0d740438b8105e6036424b82f5031504ae088801d02520a2416a8150811f194c231808e82530444053812183ea2d240ab4111803a0a540b7816b0221046e24589da82232e045c181651c0e156a086c4130342198a085c2cf024a04a451641078aa601ba07cc35107120e2c2ac8640810f2e0c5c0808702bd03b65c0812b057103a65a48a0902ad039e283850b0715033665681f681670b946b2404780e6011a04cc16d04ba1a82029c3ab0752014a020c6c3008205dc6054079807600e411d407384a609743ed825506521f5a037c0cf019a334c06a4047808e378a02dccad00ed011e1f680e70b8d00d616c8d6e803b02ec0238349008e00d400e801f00b601bc11b88e280df016c00e801f006a01e202dc01d008e08dc01a8107003a007c02d815d1275016e01a801d07a2007c02d889704f601cc437405b806a016c1f481111011016e01a801d003e0f4403783150cd219ac2f385ab00b60c8c20082a317f633aa02dc05b064a094c461406f87a20fb448e864702c2202202dc3ed0762016a023c0bb008e00d400e801f00de2fe4471807984ae2012037c0bb008e00d400e801f020e24dc366832912be0fa41f68d1c808f15741f683b1006a041c0238935055601bc5af832d121d01be1f6833e808f00d402381070aba0fb41d8833f00b70e7c5af4047865218da01ac01d00b601bc02380bb006a041c00f83ed10f207ec4548079116217ac3e7405b806a02ec037801d003e1b3419483e507da041c1d88098808f007405d8035020e011c0378349003e0f94366832900b602661f6833f072a2d72037c01d017600d41ce801f07ca0fb40f04047803a007c05d8047006a026403786cc8133007400f80bb07da0ec40238035020e02641ce83ed067e2d7c1948130813302ec1ce8035062a199c30b811a808f007411b801d003e02ec01a83ed020e011c1e8807906be17e42f985e716fa02cc04c831504ba1fca059c1fb17f6042a04cc927119a106c0c94079899a12cc22e8cb10a6e17bc16f85ba808f007400f80bb006a011c1af85f90bce01e44958bfb104501e61af85f316fa17e42f685e7062a07644964047817600d41f280b2806b007401a8279088d00d601a801d020e) (ReplayFast.packedGroup 6 0x18c09e809f00e10206018802b013901fe0198039006e00ec01e86890066013408986e904b6018203dc03b007a1a22026c04d00c201d6131866c809b00ac0168156806734bc01983ed1a12183c026806104b619ca026c27f004100ce01c803700660d240ba40338882009c5fa8115006200ac016807502ae0134019867d0d060e74152847d0ced01d600380051a5e0d2408c4071827200ca033c08703e9018e01c8031005a00f413e83bb0711018601b800500c2018c00f8df717fa01b4283850b00ce0f8401d80390476007400380cb006e00c401e817501b6198c26a81f5052a0114122806f877e0312033c01d003e00e401b803b04760f840ba828e80c70074342406180c21a4c129868e80c3095c00e8672809b00ac016804c80bf00c40168b6f0dce2d6a02dc037007a01fc1a1404f806200b4135404d82ae19e2023c01d0ead010e0408b028067198c00f872b04c61e5a017c0bd0286326a014c4f3083100561d28553005e30d428586290afa005427d833b067a093200ac029074a00bc2be81b70aa630d42858629047200342cf801480530e94014402f874a1184235802f00660f646e08641008e02f40214047874a011c235846d08c211d420985970541011e19b84108087326c0064033805e11ac2368461074a05a40f784170afe167a017c3a5062500a601381708027153c0098c3a802b15f414584188027005413c82730052095c009402984f209cc077401584f209cc00a801f01dd00560148279002900a613980291922000a014c27904ee09cc39c827904e61dac262818f050a09e413982890eda2e6c3b28d850c4e16b4052828f052a09940ef4027805a2b0a012c51f1901004e3918185001f007c398400d87c2004c0068349082e004c0068ced04f220f44228b7f1aba144424780dc801b105c0098c91079600940068233001e00a419e8071048600cc05c839903f9003e1398cc6801b105c0098025001e319c64883cb077e009c01784cf006605cc00680b90086030403381ce808712c412d80030eba10d43b2402f804e324410a8c49052e00a6017802900671db40c287ac8053090c12d800300c21daa013cc671a5e009c1a1839b0a960a52013c19b009e0a52012c013196a09cc01284d90ed9009665a801584e6018a007c41700260ccc19c83671aba314c6488c6704e6320c00782c908f9004e00e8027004a004c00a841700521eb43bb80330b06054c02d8759018e18243c18323079635cc04281c70e661d0c257830300d606fc2f0897f099500ce1a8805b0eb2010c1188d730166011a014c027004a004c00a841706460cdc18f87770f521eb405a87a50942148c3c886330c5e188c30b8b7d087e36dc1118d42804f00940098583002a0f2c3c787ad06960e64503875901220e8a012c417004e154c03783d905b200a46e080250065009e20b8029082e00540098027042a038406785830eee1e0c3d4878f0eb20d2c2a383eb0a62031c1048a83157e269431d837503a9009e20b8333067209342be8d6b170e038c03d4013802a1ec2007c013001d00560138417002a0cec1a8804d002a105c19e8074809b02a407c4027809a023402f8417002a0cdc05785bf01a614a4690822f0a8e0f2c6b9813d004e0264659865b0116185c05140af811a017c20b8015066e0cf405780cd04860fac03c40b984b61daa057c099042e1962054cb490085017e00a841700530cec19e824d042e15f2012c3d905b237041a883391a322e1c126805f093a0a3a00ac025082e0d4401480a900b6010c6b9801d042a312441480b90712039c1c582e305b215641a182c701ca012400a8183086d02a60128351082e0ce403a8b8680bf02f46248c7d1799010e0fa83c901523542014c025082e0f646e082d9169200740148033842a1a1c62481f48053105c012801d07b20b646e08351067234645c3824d179a3122012c04307da02ec1e580af00be036425d802500521764019859481b31e2c36683a718ad017e20b8215019e02e406c81f5015201b402f863081b335cc03e40b985ce1a1c03e40af882e02bc5c3850b0a2202e4069cd7b03e902be20b8d73141201f2051c56506e602ba021c3ed0176010a042c0a30109033603a860880f7282408480690529006600c807a8193006460e40b9803202e2033c01900cd031600c8d348183006424c40b3809e152c1a140af84c21d3203bc48b092213d2039c07300ee1cca039c01d00e5003e007801505e612f2052c1c3037e1c8a04cc7ad0eae097c398408d84c61cd2030c51f032e196c30b8581097211641108234809b0fb405d40438eb609843d840298cce19942fb85a90bb200a2019c65b0bee19742f3802700661e043a583a30ef100ce1f58bd10ee100be3d4825b0ed100a63ac878f07461eb2013c72907d61c9a012c53b0a8a1e32011c50d04dd006624985150782010c2878515003200f401180250816169c67440238032008c013402580321c5c021808d006200bc01684230049009e021808d006200bc016850f0a2a108421185a705820dc438186f90df61bf422b8a050dfd008e0218019011a00c4017802d0a1e145421185a700461024012c3710de9008e00c85150a1e169c01c803d00860edc20b40198e0e0f8c1f68027081a102402682b5015e02cc011833b045a134c66c8029036a03d400c4023804e)) (q (ReplayFast.packedGroup 5 0x30c40bd8ab90162035406b8283006200640be80171251004600f81508013318c004400b804e00cc2be4009803a002414480a706690026055828b051200f40048011009a00bc64d800b017e020c1248b2915d229dc11f81dd00750136144828b007a0024008805915a900460ca8653039630441ad4009807a0024145804d04362c7c0d48b77165200441148c9b15a901361458289009e164c026872103962fac5bb8d3d163e075c525404f98ce1d6a01ec0090512089401e8219009e016c0e58beb16ee34f43908ad103ae28c202dc03d18ce002410c804c809f00bc6648beb18b601363a382690eb500f6004821904460894144803d039610b40ca875b198e00bc569403d8e8e099c39b4009809a00f405580f7001101361448ab1150a0a2c091403d82de2fcc0394007822e001a01dc01d0e7100e60f38746801b080c00d40018002003201bc00103d500ce00084388037000400d403180021842016c0010c1100ae000859e804f000403440258002155a010c0010a41005e00082f0800f000400b4005849a000600e80050cee00040404005824e0006010801d0002009c0038005004a2e6408c4021805a0f84000c021004e000401b8031005600f4019866f012e25d41a14033804200cc34283dd007200ec01b803d0d1219d429481ec8067009c0008037007a35741a14021805a009c0108d32805b000404740278002009c047402187da000401b803d02260082013c3ed000200dc01e802d04e20086010802706a210245c48342805b2fcc01c803b006e00f40038025000a0464139868900021a0413284250d0900960008025005a00cc206805b0b2100ce0128039006e0022016c025000200f46b78025006200b41f6840f081a0e2405d86850cf20f740274025806e00140368066800300041ee80608003009401983ed002a02ec000804d081e10340278678809b00940008031005630f404e816f0ced00ce026803300c600c4012802b187a024c00086790cee017c6a5809c806700dc01c804d006601ea031c02500020134018802b005a0e2461e840f013a19da026c02502de0002012c039006e0004004c01d02e90006030800907ba0002004c0310056134417783208003013401b8031005600b46a78063000200241ec8389010e04cc042824114de093c0ad812f14b20c3450c400980c60fb403080bb00e9000603183ed00fe000405d80928003018c026806100620f6400086830226096c370400180fe01340188351005a0e442ac853907120e4c004803d0552043c0308001022619f433a84ab070600942de867a8003079c00040858cee1bdc08981850d89018e6a7807f010e) (q (ReplayFast.packedGroup 4 0x37dc1df80070a9600240684007801a0a540128007194a2f94268834100b9004e00e80648007000c0c4801f003a0632001c017002a06240078c9118ce004c01d84350005005e00e8189001e2e6c15f40158312004c00e875c80270614007c00f003e0974023400f803a003a005c3e7073a0722004c1030012007c008400984760074652800597e60042000c00519a6029c000800901290016000800500120432000c0a70002002403e40018d1a000400480568003002469c8001000a198c5db80091a7202dc1478009008a13c4276800b048a0074064400b808a01bc0d040078096012405680ab00b90016009800b0012080c1008005000e0282008c01d00e500361468009051d002e00580090209002e0088201000a0404006800b05860ba469c83c680230024002857d09e60704101820100e2001e0108001005215f2002c203000a11ac00a807705d208e414280110396091c125850d0a2614640618037152a001a00ac239002a080400f8009005600cc1f18088802b0804101855300a6005c002846b0b6a005416c8386802b154c101820100a6005c11c80370a1a07fc002846b0b6a0a1400a801f001201dc123801904b201440218711047e09b401d4019803a31fc1c5401780120a3c101820100a615f400d8d6903fe380c23580230aa6) (ReplayFast.packedGroup 3 0x44002801d0002001c0078041000500060078003000e026c0f8856b0012164c00f8035007201e425984d105de030402a8de1018e0004354811b00d60b9c53189d1145d00260078003000e026c29d8593003e0cb4250856b03e2101c03c80090532060400686448013001c0078003013615ac01c8537096a0f54063803e800f003c001801f003a198c11e8b9b005a2824003801300120f5400584a1065a14ec2b5829903e2101c3c4877d001b0c7c3cd4009801e08f45cd801d005a282400380130ee61d2465d8724800f007c0168a09003a2f9c5cd84b30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18004 : (runProg 6 (evenMask 217) (s18004,get4 s18004 0) p18004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h30 h42 h64 h78 h86 h90 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s18004 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5160 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1226 96),Z6674,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2475 u64 64),Z3719⟩,⟨⟨Z327,(R Z5368 u90 90),Z327,Z327⟩,⟨Z1599,Z7042,Z1599,Z1599⟩,(R u53 Z2735 53),(R Z4108 u15 15)⟩,⟨⟨(R u68 Z587 68),Z5580,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1946,(R (R Z7443 u64 64) u128 128),Z1946,Z1946⟩,(R u57 Z2921 57),Z4608⟩,⟨⟨Z882,Z5958,Z882,Z882⟩,Z2215,(R u57 (R u53 Z3110 53) 57),(R Z5009 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5183 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u27 Z1343 27),Z6737,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u121 (R u117 Z2538 117) 121),Z3786⟩,⟨⟨(R u68 Z366 68),(R Z5401 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u65 Z1700 65),Z7090,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2756 53),(R Z4178 u86 86)⟩,⟨⟨(R u14 Z656 14),(R Z5688 u102 102),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z2029 u111 111),(R (R Z7538 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2948 57),(R (R (R Z4905 u15 15) u86 86) u90 90)⟩,⟨⟨(R u4 Z980 4),(R (R Z6098 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2267,(R (R Z3259 u125 125) u128 128),(R Z5047 u15 15)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5207 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1473,(R Z6790 u111 111),Z1473,Z1473⟩,Z2639,Z3839⟩,⟨⟨(R u65 Z428 65),(R Z5521 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1803,(R (R Z7166 u64 64) u128 128),Z1803,Z1803⟩,(R u53 Z2817 53),(R Z4310 u90 90)⟩,⟨⟨(R u30 (R u14 Z672 14) 30),Z5743,(R u30 (R u14 Z672 14) 30),(R u30 (R u14 Z672 14) 30)⟩,⟨(R Z2078 u102 102),(R Z7779 u111 111),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4934 u15 15)⟩,⟨⟨(R u53 Z1032 53),Z6318,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3472,(R (R (R Z5076 u86 86) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5334 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u30 (R u14 Z1519 14) 30),Z6874,(R u30 (R u14 Z1519 14) 30),(R u30 (R u14 Z1519 14) 30)⟩,Z2697,Z3880⟩,⟨⟨(R Z544 u91 91),Z5555,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1859 68),(R Z7304 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2859,Z4412⟩,⟨⟨Z758,Z5816,Z758,Z758⟩,⟨(R u42 Z2151 42),(R Z7837 u111 111),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R Z3073 u64 64),(R Z4970 u15 15)⟩,⟨⟨Z1153,Z6470,Z1153,Z1153⟩,(R u109 Z2377 109),Z3671,(R Z5111 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5164 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2491,Z3759⟩,⟨⟨Z333,(R Z5372 u90 90),Z333,Z333⟩,⟨(R u96 Z1640 96),Z7060,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u117 Z2740 117),(R Z4120 u15 15)⟩,⟨⟨Z595,Z5584,Z595,Z595⟩,⟨Z1977,(R Z7471 u111 111),Z1977,Z1977⟩,(R u121 Z2932 121),Z4660⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5978,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R Z2237 u111 111),(R Z3179 u64 64),(R Z5023 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5188 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z1358 27),Z6744,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2560,Z3801⟩,⟨⟨(R u68 Z373 68),(R Z5405 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1760 u102 102) u106 106),Z7123,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u53 Z2760 53),Z4200⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R Z5698 u102 102),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,⟨Z2038,(R (R Z7587 u64 64) u128 128),Z2038,Z2038⟩,(R u57 (R u42 Z2952 42) 57),(R (R Z4912 u15 15) u86 86)⟩,⟨⟨(R u68 Z999 68),Z6174,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2276,Z3331,(R Z5052 u15 15)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5231,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z6828 u64 64) u128 128),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2660,Z3859⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5528 u102 102),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1815,(R (R (R Z7171 u64 64) u111 111) u128 128),Z1815,Z1815⟩,(R u53 Z2821 53),Z4393⟩,⟨⟨Z736,Z5752,Z736,Z736⟩,⟨Z2083,(R (R (R Z7795 u64 64) u111 111) u128 128),Z2083,Z2083⟩,(R u57 Z3013 57),(R (R (R Z4940 u15 15) u90 90) u102 102)⟩,⟨⟨(R u117 Z1065 117),Z6334,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3564,(R (R Z5082 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5338 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u27 Z1566 27),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2707,Z3884⟩,⟨⟨(R u4 Z554 4),Z5566,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1864 68),(R (R Z7352 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2883 u64 64),Z4420⟩,⟨⟨Z791,Z5846,Z791,Z791⟩,⟨(R u42 Z2161 42),(R Z7843 u111 111),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R Z3078 u64 64),(R Z4975 u15 15)⟩,⟨⟨Z1176,Z6514,Z1176,Z1176⟩,Z2409,Z3677,(R (R Z5127 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5175 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R Z6702 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2501 u111 111) u128 128),Z3763⟩,⟨⟨(R u4 Z345 4),(R Z5386 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7071,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u117 Z2745 117),(R Z4134 u86 86)⟩,⟨⟨(R u109 Z640 109),(R Z5660 u102 102),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1995,(R (R Z7482 u64 64) u128 128),Z1995,Z1995⟩,(R u121 Z2937 121),Z4710⟩,⟨⟨Z944,(R Z6018 u111 111),Z944,Z944⟩,(R Z2241 u111 111),(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z5036 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5192 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1398 27),(R (R Z6763 u64 64) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2585,Z3827⟩,⟨⟨(R u1 Z389 1),(R Z5409 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1765,(R (R Z7144 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2780 117),(R (R Z4266 u90 90) u102 102)⟩,⟨⟨(R u30 (R u14 Z664 14) 30),(R Z5706 u102 102),(R u30 (R u14 Z664 14) 30),(R u30 (R u14 Z664 14) 30)⟩,⟨Z2052,Z7661,Z2052,Z2052⟩,(R u57 (R u42 Z2956 42) 57),(R (R Z4918 u15 15) u86 86)⟩,⟨⟨(R u68 Z1008 68),Z6214,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2289 u106 106),Z3351,(R Z5056 u15 15)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5292,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u30 Z1505 30),(R (R Z6855 u64 64) u128 128),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2665,Z3863⟩,⟨⟨Z493,Z5535,Z493,Z493⟩,⟨(R u4 Z1825 4),(R (R Z7214 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2835 117),Z4398⟩,⟨⟨Z745,Z5801,Z745,Z745⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7814 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z3027 121),(R (R Z4946 u15 15) u90 90)⟩,⟨⟨(R u30 Z1087 30),Z6350,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u42 (R u14 Z2361 14) 42),Z3577,(R (R Z5086 u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R (R Z5356 u90 90) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1582 96),Z6940,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2716,(R (R Z4058 u15 15) u90 90)⟩,⟨⟨(R u4 Z564 4),Z5571,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1913 117),(R (R Z7387 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2901,Z4520⟩,⟨⟨(R u96 Z803 96),Z5852,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2194,(R (R (R Z7850 u64 64) u111 111) u128 128),Z2194,Z2194⟩,Z3094,(R (R Z4993 u15 15) u102 102)⟩,⟨⟨Z1180,Z6585,Z1180,Z1180⟩,Z2458,Z3692,(R (R Z5134 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5179 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u30 Z1300 30),(R Z6728 u111 111),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R Z2506 u128 128),Z3780⟩,⟨⟨(R u4 Z352 4),(R Z5397 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1689 65),Z7078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u117 Z2752 117) u125 125),(R Z4162 u86 86)⟩,⟨⟨(R Z646 u78 78),(R Z5676 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z2025 u111 111),(R (R Z7488 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2944 121),Z4718⟩,⟨⟨(R Z967 u91 91),Z6054,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u42 Z2245 42),(R Z3234 u64 64),(R Z5041 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5201 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1439 96),Z6777,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2611,Z3831⟩,⟨⟨(R u65 Z421 65),(R Z5414 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1789,(R Z7155 u111 111),Z1789,Z1789⟩,(R u53 Z2807 53),(R Z4290 u90 90)⟩,⟨⟨(R u30 (R u14 Z668 14) 30),Z5723,(R u30 (R u14 Z668 14) 30),(R u30 (R u14 Z668 14) 30)⟩,⟨Z2065,Z7697,Z2065,Z2065⟩,Z2999,(R Z4923 u15 15)⟩,⟨⟨(R u68 Z1015 68),Z6294,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2293,Z3390,(R Z5067 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5328 u90 90) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u30 Z1509 30),(R Z6866 u111 111),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2671,Z3875⟩,⟨⟨Z532,Z5540,Z532,Z532⟩,⟨(R u68 Z1851 68),(R (R Z7289 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2845 117),Z4403⟩,⟨⟨(R Z754 u111 111),Z5809,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7829 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z3039 121),(R (R Z4950 u15 15) u90 90)⟩,⟨⟨Z1099,Z6430,Z1099,Z1099⟩,(R u42 Z2365 42),Z3613,(R Z5106 u86 86)⟩⟩,⟨⟨⟨Z315,(R (R Z5360 u90 90) u102 102),Z315,Z315⟩,⟨(R u96 Z1589 96),(R (R Z7021 u64 64) u128 128),(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u53 Z2724 53),(R Z4088 u15 15)⟩,⟨⟨(R u68 Z580 68),Z5576,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1937,(R (R (R Z7396 u64 64) u111 111) u128 128),Z1937,Z1937⟩,(R Z2909 u128 128),Z4596⟩,⟨⟨(R u65 Z849 65),Z5871,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2210,(R Z3101 u128 128),(R Z5003 u15 15)⟩,⟨⟨(R u96 Z1213 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2465,Z3712,(R Z5141 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5161 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1228 96),(R Z6678 u111 111),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2477 u64 64),Z3722⟩,⟨⟨Z328,(R Z5369 u90 90),Z328,Z328⟩,⟨(R Z1605 u91 91),(R Z7050 u111 111),(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u53 Z2736 53),(R Z4112 u15 15)⟩,⟨⟨(R u68 Z589 68),Z5581,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1948,(R (R Z7460 u64 64) u128 128),Z1948,Z1948⟩,(R u57 Z2928 57),Z4612⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5962,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2219,(R u57 (R u53 Z3116 53) 57),(R Z5010 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5184 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z1346 27),Z6740,(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u121 (R u117 Z2544 117) 121),Z3787⟩,⟨⟨(R u68 Z367 68),(R Z5402 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1706,(R (R Z7094 u64 64) u128 128),Z1706,Z1706⟩,(R u53 Z2757 53),(R Z4182 u86 86)⟩,⟨⟨(R u14 Z657 14),(R Z5689 u102 102),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z2030,(R (R Z7556 u64 64) u128 128),Z2030,Z2030⟩,(R u57 (R u42 Z2949 42) 57),(R (R Z4907 u15 15) u86 86)⟩,⟨⟨(R u4 Z986 4),Z6122,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2273,(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z5048 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5224,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1485,(R (R Z6792 u64 64) u128 128),Z1485,Z1485⟩,Z2646,Z3840⟩,⟨⟨(R u65 Z430 65),(R Z5523 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1808,(R Z7167 u111 111),Z1808,Z1808⟩,(R u53 Z2818 53),(R Z4376 u102 102)⟩,⟨⟨Z732,Z5745,Z732,Z732⟩,⟨(R Z2079 u102 102),(R (R Z7786 u64 64) u128 128),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u57 Z3010 57),(R Z4935 u15 15)⟩,⟨⟨(R u53 Z1038 53),Z6322,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3534,(R (R Z5077 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5335 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u30 (R u14 Z1520 14) 30),(R (R Z6877 u64 64) u128 128),(R u30 (R u14 Z1520 14) 30),(R u30 (R u14 Z1520 14) 30)⟩,Z2698,Z3881⟩,⟨⟨(R Z545 u91 91),Z5556,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z7306 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2878,Z4414⟩,⟨⟨(R u14 Z771 14),Z5839,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u42 Z2157 42),(R (R Z7839 u64 64) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R Z3074 u64 64),(R Z4972 u15 15)⟩,⟨⟨Z1161,Z6474,Z1161,Z1161⟩,(R (R (R Z2400 u78 78) u102 102) u106 106),Z3672,(R Z5112 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5172 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R (R Z6687 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2493,Z3760⟩,⟨⟨(R u4 Z335 4),(R Z5383 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1649 96),Z7062,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2741 117),(R Z4122 u86 86)⟩,⟨⟨Z599,Z5585,Z599,Z599⟩,⟨Z1982,(R (R Z7473 u64 64) u128 128),Z1982,Z1982⟩,(R u121 Z2933 121),Z4674⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z5994,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,(R Z2238 u111 111),(R (R Z3205 u125 125) u128 128),(R Z5025 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5189 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z1363 27),(R Z6745 u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2576,Z3806⟩,⟨⟨(R u68 Z377 68),(R Z5406 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1762 u106 106),(R (R Z7127 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2761 53),Z4230⟩,⟨⟨(R u14 Z661 14),(R Z5699 u102 102),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z2041,(R (R Z7617 u64 64) u128 128),Z2041,Z2041⟩,(R u57 Z2953 57),(R (R Z4914 u15 15) u86 86)⟩,⟨⟨(R u68 Z1002 68),Z6190,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2278,Z3337,(R Z5053 u15 15)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5233,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z6838 u64 64) u128 128),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2661,Z3860⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5530 u102 102),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1816,(R (R Z7172 u64 64) u128 128),Z1816,Z1816⟩,(R u53 Z2822 53),Z4394⟩,⟨⟨Z737,Z5797,Z737,Z737⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7796 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4941 u15 15) u90 90)⟩,⟨⟨(R u117 Z1067 117),(R Z6338 u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2348,Z3566,(R (R Z5083 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z5339 u90 90),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1568,(R (R Z6883 u64 64) u128 128),Z1568,Z1568⟩,Z2709,Z3885⟩,⟨⟨(R u4 Z557 4),Z5567,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u53 Z1874 53),(R (R Z7369 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2892,(R Z4490 u102 102)⟩,⟨⟨(R u96 Z792 96),Z5848,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u42 Z2162 42),(R (R Z7845 u64 64) u128 128),(R u42 Z2162 42),(R u42 Z2162 42)⟩,Z3086,(R Z4976 u15 15)⟩,⟨⟨Z1177,(R (R Z6529 u64 64) u128 128),Z1177,Z1177⟩,Z2418,Z3680,(R (R Z5129 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5176 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z6710 u64 64) u128 128),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2503 u111 111) u128 128),Z3775⟩,⟨⟨(R u4 Z346 4),(R Z5387 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7074,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u117 Z2747 117),(R Z4136 u86 86)⟩,⟨⟨(R u109 Z641 109),(R Z5661 u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1998,(R Z7483 u111 111),Z1998,Z1998⟩,(R u121 Z2938 121),Z4712⟩,⟨⟨Z956,Z6022,Z956,Z956⟩,Z2242,Z3211,(R Z5037 u15 15)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5194 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u27 Z1403 27),Z6764,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2607,Z3828⟩,⟨⟨(R u1 Z398 1),(R Z5410 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1782,Z7146,Z1782,Z1782⟩,(R u117 Z2781 117),(R Z4269 u90 90)⟩,⟨⟨(R u14 Z665 14),(R Z5707 u102 102),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z2061,(R (R Z7677 u64 64) u128 128),Z2061,Z2061⟩,(R u121 Z2973 121),(R (R Z4919 u15 15) u86 86)⟩,⟨⟨(R u68 Z1010 68),Z6218,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2290 u106 106),Z3353,(R Z5059 u86 86)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5296,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u30 (R u14 Z1506 14) 30),Z6857,(R u30 (R u14 Z1506 14) 30),(R u30 (R u14 Z1506 14) 30)⟩,Z2666,Z3866⟩,⟨⟨(R Z515 u15 15),Z5537,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1833 4),(R (R Z7226 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2836 117),Z4400⟩,⟨⟨Z748,Z5802,Z748,Z748⟩,⟨(R u121 Z2123 121),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3028 121),(R (R Z4947 u15 15) u90 90)⟩,⟨⟨Z1088,Z6394,Z1088,Z1088⟩,Z2362,Z3591,(R (R Z5087 u86 86) u90 90)⟩⟩,⟨⟨⟨Z281,(R (R Z5357 u90 90) u102 102),Z281,Z281⟩,⟨(R u96 Z1583 96),(R Z6943 u111 111),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2717,(R Z4068 u15 15)⟩,⟨⟨(R u4 Z566 4),Z5572,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7391 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z2904,Z4538⟩,⟨⟨(R u96 Z804 96),Z5864,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2196,(R (R Z7851 u64 64) u128 128),Z2196,Z2196⟩,Z3098,(R (R Z4996 u15 15) u102 102)⟩,⟨⟨Z1181,(R (R Z6626 u64 64) u128 128),Z1181,Z1181⟩,Z2459,Z3707,(R (R Z5135 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5180 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u30 Z1305 30),Z6732,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u57 (R u53 Z2512 53) 57),Z3782⟩,⟨⟨(R u4 Z353 4),(R Z5398 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1692 65),(R Z7079 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2753,(R Z4166 u86 86)⟩,⟨⟨(R u14 Z653 14),(R Z5677 u102 102),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z2026,(R (R Z7511 u64 64) u128 128),Z2026,Z2026⟩,(R (R u121 Z2945 121) u125 125),Z4720⟩,⟨⟨(R Z968 u91 91),Z6074,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u42 Z2246 42),(R Z3235 u64 64),(R Z5042 u15 15)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5202 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z6778 u64 64) u128 128),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,Z2623,Z3833⟩,⟨⟨(R u65 Z422 65),(R Z5415 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1796,(R Z7160 u111 111),Z1796,Z1796⟩,(R u53 Z2808 53),(R Z4298 u90 90)⟩,⟨⟨(R u30 (R u14 Z669 14) 30),Z5724,(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,⟨Z2073,(R (R Z7722 u64 64) u128 128),Z2073,Z2073⟩,(R u57 Z3000 57),(R Z4926 u15 15)⟩,⟨⟨(R u68 Z1016 68),Z6298,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2294 u106 106),Z3425,(R Z5069 u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5329 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 (R u14 Z1510 14) 30),(R (R Z6868 u64 64) u128 128),(R u30 (R u14 Z1510 14) 30),(R u30 (R u14 Z1510 14) 30)⟩,Z2677,Z3876⟩,⟨⟨(R Z540 u91 91),Z5541,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u68 Z1853 68),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2846 117),Z4404⟩,⟨⟨(R Z755 u111 111),Z5812,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u42 Z2138 42),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z3050 u91 91),(R (R Z4951 u15 15) u90 90)⟩,⟨⟨Z1129,Z6442,Z1129,Z1129⟩,(R u42 (R u14 Z2366 14) 42),Z3620,(R Z5108 u86 86)⟩⟩,⟨⟨⟨Z316,(R (R Z5361 u90 90) u102 102),Z316,Z316⟩,⟨Z1593,(R (R Z7026 u64 64) u128 128),Z1593,Z1593⟩,(R u53 Z2726 53),(R Z4100 u15 15)⟩,⟨⟨(R u68 Z581 68),Z5577,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1939,(R (R Z7397 u64 64) u128 128),Z1939,Z1939⟩,(R Z2910 u128 128),Z4600⟩,⟨⟨(R u65 Z851 65),Z5872,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2212,Z3102,(R Z5005 u15 15)⟩,⟨⟨Z1215,Z6654,Z1215,Z1215⟩,Z2467,Z3713,(R Z5146 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5162 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1231 u86 86),Z6682,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R Z2478 u64 64),Z3729⟩,⟨⟨Z329,(R Z5370 u90 90),Z329,Z329⟩,⟨(R u96 Z1637 96),(R (R Z7052 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u117 Z2737 117),(R Z4116 u15 15)⟩,⟨⟨(R u68 Z590 68),Z5582,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1949,(R (R Z7467 u64 64) u128 128),Z1949,Z1949⟩,(R u57 Z2929 57),Z4618⟩,⟨⟨(R Z913 u86 86),Z5966,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2224,(R u57 (R u53 Z3123 53) 57),(R Z5011 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5186 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 Z1347 27),Z6741,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u121 (R u117 Z2550 117) 121),Z3789⟩,⟨⟨(R u68 Z371 68),(R Z5403 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1712,(R (R Z7117 u64 64) u128 128),Z1712,Z1712⟩,(R u53 Z2758 53),(R Z4186 u86 86)⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R Z5691 u102 102),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,⟨Z2032,(R (R Z7560 u64 64) u128 128),Z2032,Z2032⟩,(R u57 Z2950 57),(R (R (R Z4909 u15 15) u86 86) u102 102)⟩,⟨⟨(R u4 Z989 4),(R Z6157 u111 111),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2274,(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z5049 u15 15)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5228,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1487,(R (R Z6805 u64 64) u128 128),Z1487,Z1487⟩,Z2648,Z3854⟩,⟨⟨(R u65 Z431 65),(R Z5525 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1813,Z7168,Z1813,Z1813⟩,(R u53 Z2819 53),Z4380⟩,⟨⟨Z733,Z5749,Z733,Z733⟩,⟨(R Z2080 u102 102),(R (R Z7790 u64 64) u128 128),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z3011 57),(R Z4936 u15 15)⟩,⟨⟨(R u117 Z1062 117),Z6326,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3540,(R (R Z5079 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5336 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1553,(R Z6878 u111 111),Z1553,Z1553⟩,Z2700,Z3882⟩,⟨⟨(R u4 Z548 4),Z5557,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1862 68),(R (R Z7319 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2880 u64 64),Z4416⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5843,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u42 Z2158 42),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R Z3075 u64 64),(R Z4973 u15 15)⟩,⟨⟨Z1163,(R (R Z6490 u64 64) u128 128),Z1163,Z1163⟩,Z2406,Z3674,(R Z5113 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5173 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z6697 u64 64) u128 128),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2495,Z3761⟩,⟨⟨(R u4 Z339 4),(R Z5384 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z7066,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u117 Z2742 117),(R (R Z4126 u86 86) u90 90)⟩,⟨⟨Z637,Z5586,Z637,Z637⟩,⟨Z1984,(R Z7476 u111 111),Z1984,Z1984⟩,(R u121 Z2934 121),Z4678⟩,⟨⟨Z917,Z6002,Z917,Z917⟩,Z2239,(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z5026 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5190 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1364 27),Z6746,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2581,Z3823⟩,⟨⟨(R u68 Z378 68),(R Z5407 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1763 u102 102) u106 106),Z7137,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u53 Z2762 53),Z4246⟩,⟨⟨(R u30 (R u14 Z662 14) 30),(R Z5701 u102 102),(R u30 (R u14 Z662 14) 30),(R u30 (R u14 Z662 14) 30)⟩,⟨Z2044,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2044,Z2044⟩,(R u57 (R u42 Z2954 42) 57),(R (R Z4915 u15 15) u86 86)⟩,⟨⟨(R u68 Z1004 68),Z6206,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2285,Z3339,(R Z5054 u15 15)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5247 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6848,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2662,Z3861⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5531 u102 102),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1817,Z7191,Z1817,Z1817⟩,(R u117 Z2833 117),Z4395⟩,⟨⟨Z742,Z5798,Z742,Z742⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z7807 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4943 u15 15) u90 90)⟩,⟨⟨(R u117 Z1069 117),Z6342,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u42 Z2359 42),Z3574,(R (R Z5084 u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5352 u90 90) u102 102),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u27 Z1571 27),Z6886,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2710,(R (R Z4052 u15 15) u86 86)⟩,⟨⟨(R u4 Z560 4),Z5568,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 Z1909 117),(R (R Z7376 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2895,(R Z4506 u102 102)⟩,⟨⟨Z793,Z5849,Z793,Z793⟩,⟨Z2189,(R Z7846 u111 111),Z2189,Z2189⟩,Z3087,(R Z4977 u15 15)⟩,⟨⟨Z1178,(R (R Z6530 u64 64) u128 128),Z1178,Z1178⟩,Z2454,Z3684,(R (R Z5131 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5177 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1290,Z6716,Z1290,Z1290⟩,(R (R Z2504 u111 111) u128 128),Z3776⟩,⟨⟨(R u4 Z347 4),(R Z5388 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z7075,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u117 Z2748 117),(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R u109 Z644 109),(R Z5662 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z2010,(R (R Z7485 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2942 121),Z4714⟩,⟨⟨(R Z964 u91 91),(R (R Z6026 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u42 Z2243 42),(R Z3232 u64 64),(R Z5038 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5196 u90 90) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u27 Z1404 27),Z6773,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2608,Z3829⟩,⟨⟨(R u65 Z415 65),(R Z5411 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1787,Z7148,Z1787,Z1787⟩,(R u117 Z2784 117),(R Z4271 u90 90)⟩,⟨⟨(R u30 (R u14 Z666 14) 30),Z5721,(R u30 (R u14 Z666 14) 30),(R u30 (R u14 Z666 14) 30)⟩,⟨Z2062,(R (R Z7684 u64 64) u128 128),Z2062,Z2062⟩,(R u121 Z2974 121),(R (R Z4920 u15 15) u86 86)⟩,⟨⟨(R u68 Z1012 68),(R Z6222 u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2291 u106 106),Z3355,(R (R Z5061 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5303,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1507 30),Z6861,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2667,Z3873⟩,⟨⟨Z523,Z5538,Z523,Z523⟩,⟨(R u4 Z1836 4),(R (R Z7247 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2843 117),Z4401⟩,⟨⟨Z752,Z5807,Z752,Z752⟩,⟨(R u121 Z2125 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3036 121),(R (R Z4948 u15 15) u90 90)⟩,⟨⟨(R u30 Z1090 30),Z6406,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u14 Z2363 14),Z3593,(R (R Z5103 u86 86) u102 102)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R (R Z5358 u90 90) u102 102),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1587 96),(R (R Z6945 u64 64) u128 128),(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2718,(R (R Z4076 u15 15) u102 102)⟩,⟨⟨(R u68 Z574 68),Z5573,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z7392 u111 111),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R Z2906 u128 128),Z4540⟩,⟨⟨(R Z806 u78 78),Z5865,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2198,(R (R (R Z7852 u64 64) u111 111) u128 128),Z2198,Z2198⟩,(R Z3099 u128 128),(R (R Z4998 u15 15) u102 102)⟩,⟨⟨Z1182,Z6634,Z1182,Z1182⟩,Z2461,Z3708,(R (R Z5136 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5181 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1312,Z6733,Z1312,Z1312⟩,(R u57 (R u53 Z2518 53) 57),Z3783⟩,⟨⟨(R u68 Z361 68),(R Z5399 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1694 65),(R (R Z7081 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2754 53),(R Z4168 u86 86)⟩,⟨⟨(R u14 Z654 14),(R Z5679 u102 102),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z2027 u111 111),Z7514,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2946,Z4722⟩,⟨⟨(R Z969 u91 91),Z6078,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2248,Z3237,(R Z5043 u15 15)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5203 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1447,Z6787,Z1447,Z1447⟩,Z2634,Z3835⟩,⟨⟨(R u65 Z424 65),(R Z5416 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1799,(R (R Z7162 u64 64) u128 128),Z1799,Z1799⟩,(R u53 Z2809 53),(R Z4302 u90 90)⟩,⟨⟨(R u14 Z670 14),Z5736,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z2076,(R (R Z7729 u64 64) u128 128),Z2076,Z2076⟩,(R u57 Z3001 57),(R Z4930 u15 15)⟩,⟨⟨Z1023,Z6302,Z1023,Z1023⟩,(R u109 Z2328 109),Z3430,(R Z5072 u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5331 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u30 (R u14 Z1517 14) 30),(R Z6871 u111 111),(R u30 (R u14 Z1517 14) 30),(R u30 (R u14 Z1517 14) 30)⟩,Z2693,Z3877⟩,⟨⟨Z541,Z5552,Z541,Z541⟩,⟨(R u68 Z1854 68),Z7301,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2847 117),Z4408⟩,⟨⟨(R Z756 u111 111),Z5814,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u42 Z2145 42),(R Z7834 u111 111),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3052,(R (R Z4967 u15 15) u102 102)⟩,⟨⟨Z1146,(R (R Z6446 u64 64) u128 128),Z1146,Z1146⟩,(R u42 (R u14 Z2367 14) 42),Z3642,(R Z5109 u86 86)⟩⟩,⟨⟨⟨Z317,(R (R Z5362 u90 90) u102 102),Z317,Z317⟩,⟨Z1594,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1594,Z1594⟩,(R u53 Z2729 53),(R Z4104 u15 15)⟩,⟨⟨(R u68 Z583 68),Z5578,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1942,(R (R Z7410 u64 64) u128 128),Z1942,Z1942⟩,(R Z2911 u128 128),Z4604⟩,⟨⟨Z859,Z5954,Z859,Z859⟩,Z2213,(R Z3103 u128 128),(R Z5006 u15 15)⟩,⟨⟨(R u96 Z1216 96),(R Z6662 u111 111),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2469,Z3716,(R Z5158 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5163 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R (R Z6685 u64 64) u128 128),Z1235,Z1235⟩,(R Z2480 u64 64),Z3758⟩,⟨⟨Z330,(R Z5371 u90 90),Z330,Z330⟩,⟨(R u96 Z1638 96),Z7053,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u117 Z2738 117),(R Z4118 u15 15)⟩,⟨⟨(R u68 Z592 68),Z5583,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1950,Z7468,Z1950,Z1950⟩,(R u121 Z2930 121),Z4658⟩,⟨⟨(R Z914 u90 90),Z5974,(R Z914 u90 90),(R Z914 u90 90)⟩,(R Z2236 u111 111),Z3158,(R Z5022 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5187 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u27 Z1349 27),Z6742,(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u121 (R u117 Z2551 117) 121),Z3792⟩,⟨⟨(R u68 Z372 68),(R Z5404 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u42 Z1729 42),Z7120,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2759 53),(R Z4190 u90 90)⟩,⟨⟨(R u14 Z659 14),(R Z5697 u102 102),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z2033,(R (R Z7566 u64 64) u128 128),Z2033,Z2033⟩,(R u57 Z2951 57),(R (R Z4910 u15 15) u86 86)⟩,⟨⟨(R u4 Z990 4),(R (R Z6166 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2275,(R (R Z3263 u111 111) u125 125),(R Z5051 u15 15)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5230,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6821,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2649,Z3858⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z5527 u102 102),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1814,(R (R Z7169 u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2820 53),Z4388⟩,⟨⟨Z734,Z5750,Z734,Z734⟩,⟨(R Z2082 u102 102),(R (R Z7793 u64 64) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4938 u15 15) u90 90)⟩,⟨⟨(R u117 Z1064 117),Z6330,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R u109 Z2346 109) u125 125),Z3543,(R (R Z5081 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5337 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1564 27),(R (R Z6880 u64 64) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2703,Z3883⟩,⟨⟨(R u4 Z551 4),Z5558,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1863 68),(R (R Z7342 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2881 u64 64),Z4418⟩,⟨⟨(R u96 Z790 96),Z5845,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u42 Z2159 42),(R (R Z7842 u64 64) u128 128),(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3076,(R Z4974 u15 15)⟩,⟨⟨Z1166,Z6498,Z1166,Z1166⟩,Z2407,Z3675,(R Z5114 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5174 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R (R Z6698 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2498,Z3762⟩,⟨⟨(R u4 Z341 4),(R Z5385 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z7067 u64 64) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R u117 Z2744 117),(R (R Z4128 u86 86) u90 90)⟩,⟨⟨(R u109 Z638 109),(R Z5654 u102 102),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1986,(R (R Z7478 u64 64) u128 128),Z1986,Z1986⟩,(R u121 Z2936 121),Z4682⟩,⟨⟨(R u27 Z935 27),Z6006,(R u27 Z935 27),(R u27 Z935 27)⟩,(R Z2240 u111 111),(R (R (R Z3207 u94 94) u125 125) u128 128),(R Z5027 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5191 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1394,(R (R Z6747 u64 64) u128 128),Z1394,Z1394⟩,Z2582,Z3826⟩,⟨⟨(R u68 Z379 68),(R Z5408 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z7142 u111 111),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u53 Z2763 53),(R Z4258 u90 90)⟩,⟨⟨(R u14 Z663 14),(R Z5704 u102 102),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z2045,(R (R Z7659 u64 64) u128 128),Z2045,Z2045⟩,(R u57 Z2955 57),(R (R Z4917 u15 15) u86 86)⟩,⟨⟨(R u68 Z1006 68),Z6210,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2287,Z3341,(R Z5055 u15 15)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5283,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1499 u125 125),(R Z6853 u111 111),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2663,Z3862⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5533,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u4 Z1822 4),(R (R Z7201 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2834 117),Z4396⟩,⟨⟨Z743,Z5800,Z743,Z743⟩,⟨(R u57 Z2097 57),(R (R Z7811 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3026 121),(R (R Z4945 u15 15) u90 90)⟩,⟨⟨(R Z1070 u86 86),(R (R Z6346 u64 64) u128 128),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u42 Z2360 42),Z3575,(R (R Z5085 u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R (R Z5354 u90 90) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1581 96),(R Z6898 u111 111),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2715,(R Z4056 u15 15)⟩,⟨⟨(R u4 Z563 4),Z5570,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z7382 u64 64) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,Z2898,(R Z4510 u102 102)⟩,⟨⟨(R u96 Z794 96),Z5851,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z2191,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2191,Z2191⟩,Z3092,(R Z4978 u15 15)⟩,⟨⟨Z1179,Z6581,Z1179,Z1179⟩,Z2455,Z3686,(R (R Z5133 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5178 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1299 30),Z6725,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R (R Z2505 u111 111) u128 128),Z3778⟩,⟨⟨(R u4 Z351 4),(R Z5389 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u1 Z1663 1),Z7076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2751 117),(R (R Z4144 u86 86) u102 102)⟩,⟨⟨(R u109 Z645 109),(R Z5675 u102 102),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z2024 u111 111),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2943 121),Z4716⟩,⟨⟨Z966,Z6042,Z966,Z966⟩,(R u42 Z2244 42),(R Z3233 u64 64),(R Z5040 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5199 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1438 96),Z6775,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2610,Z3830⟩,⟨⟨(R u65 Z418 65),(R Z5413 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1788,(R (R Z7151 u64 64) u128 128),Z1788,Z1788⟩,Z2806,(R Z4288 u90 90)⟩,⟨⟨(R u14 Z667 14),Z5722,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z2064,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2064,Z2064⟩,(R u121 Z2977 121),(R (R Z4921 u15 15) u90 90)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2292 u106 106),Z3385,(R Z5066 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5312,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u30 (R u14 Z1508 14) 30),(R (R Z6862 u64 64) u128 128),(R u30 (R u14 Z1508 14) 30),(R u30 (R u14 Z1508 14) 30)⟩,Z2668,Z3874⟩,⟨⟨Z526,Z5539,Z526,Z526⟩,⟨(R u68 Z1848 68),(R (R Z7282 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2844 117),Z4402⟩,⟨⟨(R Z753 u111 111),Z5808,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7824 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z3037 121),(R (R Z4949 u15 15) u90 90)⟩,⟨⟨(R u30 Z1093 30),Z6422,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u14 Z2364 14),Z3594,(R Z5104 u86 86)⟩⟩,⟨⟨⟨(R Z303 u15 15),(R (R Z5359 u90 90) u102 102),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1588 96),(R (R Z6991 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u53 Z2721 53),(R Z4080 u15 15)⟩,⟨⟨(R u68 Z577 68),Z5575,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1935,(R (R Z7394 u64 64) u128 128),Z1935,Z1935⟩,(R Z2907 u128 128),Z4544⟩,⟨⟨(R u65 Z840 65),Z5868,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2207,(R Z3100 u128 128),(R (R Z5000 u15 15) u102 102)⟩,⟨⟨Z1186,(R Z6642 u111 111),Z1186,Z1186⟩,Z2463,Z3710,(R (R Z5137 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5182 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u27 Z1342 27),Z6736,(R u27 Z1342 27),(R u27 Z1342 27)⟩,(R u57 (R u53 Z2524 53) 57),Z3784⟩,⟨⟨(R u68 Z365 68),(R Z5400 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u65 Z1698 65),Z7087,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2755 53),(R Z4174 u86 86)⟩,⟨⟨(R u30 (R u14 Z655 14) 30),(R Z5687 u102 102),(R u30 (R u14 Z655 14) 30),(R u30 (R u14 Z655 14) 30)⟩,⟨(R Z2028 u111 111),(R (R Z7521 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2947 57),Z4726⟩,⟨⟨(R u4 Z973 4),Z6082,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u42 Z2254 42),(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z5044 u15 15)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5204 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u30 Z1450 30),Z6789,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2635,Z3837⟩,⟨⟨(R u65 Z427 65),(R Z5417 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1802,(R Z7164 u111 111),Z1802,Z1802⟩,(R u53 Z2810 53),(R Z4306 u90 90)⟩,⟨⟨(R u30 (R u14 Z671 14) 30),Z5737,(R u30 (R u14 Z671 14) 30),(R u30 (R u14 Z671 14) 30)⟩,⟨(R Z2077 u102 102),(R (R (R Z7731 u64 64) u111 111) u128 128),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u57 Z3002 57),(R Z4933 u15 15)⟩,⟨⟨(R u53 Z1027 53),Z6306,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u109 Z2330 109),Z3471,(R (R Z5074 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5333 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u30 Z1518 30),(R (R Z6873 u64 64) u128 128),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2694,Z3878⟩,⟨⟨(R Z543 u91 91),Z5554,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1857 68),Z7303,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2848 117),Z4410⟩,⟨⟨(R Z757 u111 111),Z5815,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u42 Z2147 42),(R (R Z7836 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3072,(R Z4968 u15 15)⟩,⟨⟨Z1151,Z6462,Z1151,Z1151⟩,(R u14 Z2368 14),Z3651,(R Z5110 u86 86)⟩⟩,⟨⟨⟨Z321,(R Z5366 u90 90),Z321,Z321⟩,⟨Z1595,Z7038,Z1595,Z1595⟩,(R u53 Z2731 53),(R Z4106 u15 15)⟩,⟨⟨(R u68 Z586 68),Z5579,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1945,(R (R Z7433 u64 64) u128 128),Z1945,Z1945⟩,(R u57 Z2917 57),Z4606⟩,⟨⟨Z864,Z5957,Z864,Z864⟩,Z2214,(R Z3104 u128 128),(R Z5008 u15 15)⟩,⟨⟨(R u96 Z1217 96),(R (R Z6670 u64 64) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2472,Z3718,(R Z5159 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18004 ok18004)
