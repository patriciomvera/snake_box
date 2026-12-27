import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s31778 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 1153018272367902752) (lf 90117)) (node (lf 122606352326799) (lf 86866653708318) (lf 122606352326799) (lf 122606352326799)) (node (lf 139650796044446) (lf 1022405085738827788) (lf 139650796044446) (lf 139650796044446)) (node (lf 909355) (lf 1153040261258608652) (lf 909355) (lf 909355))) (node (node (lf 1384593) (lf 1035914784774340638) (lf 7231979452087373643814) (lf 1384593)) (node (lf 7046832169) (lf 1026916380874407982) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1022435873004388378) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 8191210130727875624974) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 131950455947318) (lf 8560289152679581302844) (lf 5570256915)) (node (lf 105015105872015) (lf 6040436790) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 140754334122032) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529118) (lf 6936804515414115024916) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738707979) (lf 1035945571099918422) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307581975) (lf 117656066375756) (lf 34638307581975) (lf 34638307581975)) (node (lf 843875) (lf 5903624713299868942348) (lf 843875) (lf 843875)) (node (lf 3408159) (lf 8191183113528157863958) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1138823) (lf 3539303) (lf 8560145022098342395936) (lf 1138823)) (node (lf 8191210140627843072142) (lf 1035914782559649822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441185969645944864) (lf 1022413881966198798) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 2056395) (lf 6493929531958414721038) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 963865986829303854) (lf 8560118009296671146032) (lf 11476885643)) (node (lf 3959775267) (lf 8855274923874838855732) (lf 3959775267) (lf 3959775267)) (node (lf 6375989319) (lf 1130507970812559392) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 6936651393026784149524) (lf 1859795) (lf 1859795))) (node (node (lf 1243022086067363844) (lf 1026922978682372154) (lf 1153049062854688862) (lf 1243022086067363844)) (node (lf 16174686383) (lf 125352647884854) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061472918) (lf 1130525564877914172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9408965512754617893054) (lf 1153029266679037972) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684845205) (lf 131950321729626) (lf 12684845205) (lf 12684845205)) (node (lf 32439015923739) (lf 117656066375758) (lf 32439015923739) (lf 32439015923739)) (node (lf 1062977070778040484) (lf 6936651388628737638412) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244337) (lf 1153040261929697302) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1153049058693939232) (lf 1220741)) (node (lf 1351717) (lf 95662746550318) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1022420479438716948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723245044522893318) (lf 98965106638900) (lf 8560262124484747264048) (lf 81605370723245044522893318)) (node (lf 11879620749) (lf 8412679166894570913844) (lf 11879620749) (lf 11879620749)) (node (lf 925713) (lf 1022420480512458788) (lf 925713) (lf 925713)) (node (lf 2023639) (lf 6051252713483388846100) (lf 2023639) (lf 2023639))) (node (node (lf 118208171548823) (lf 117656804573260) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 963872580610670650) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825607806998102042) (lf 140752723673156) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 1153006177068728342) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 126452763689062) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1080981565830021206) (lf 68723570860085) (lf 68723570860085)) (node (lf 8781695141208057757862) (lf 8191075021639542636556) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 1153024869035114522) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335889) (lf 131950455947269) (lf 1153029267752779812) (lf 335889)) (node (lf 127005338443943) (lf 95663552036910) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035937878814244998) (lf 1130494776001740822) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577312605488510992432) (lf 6789194530728616263694) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 98964972994612) (lf 8191327247407931654200) (lf 3288604689)) (node (lf 26941189316623) (lf 9372026952319524274228) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777861) (lf 1022435873809694758) (lf 1777861) (lf 1777861)) (node (lf 140753998905528) (lf 8560027921910960783380) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 5972959257) (lf 117656804573262) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447603) (lf 1026922977944174650) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232909873183) (lf 140754334498910) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195157) (lf 6789149499130388987926) (lf 3195157) (lf 3195157))) (node (node (lf 52231030431771) (lf 810734799580200990) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 8855473108646722584676) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404873) (lf 6936804511016068513804) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 6494001599448057430048) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 7305739403486046912544) (lf 548871)) (node (lf 122606218076311) (lf 1144001175227039774) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228358201) (lf 1022424876948422668) (lf 4228358201) (lf 4228358201)) (node (lf 109412288176133264657432618) (lf 5682263785514463297550) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 86870345089054) (lf 1153025969352065062) (lf 1646761)) (node (lf 12416524455) (lf 1144009971320455214) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 140752723329050) (lf 15638143177) (lf 15638143177)) (node (lf 974899) (lf 1153029266276384782) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 139646903238710) (lf 8191246185913173721150) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 139646433083446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 1022425979412856888) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457101795695841518534718) (lf 8560117993903508357140) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671579275) (lf 117656066375685) (lf 10671579275) (lf 10671579275)) (node (lf 1515577) (lf 8322236492) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 6936642381429482881036) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 8191201127926667378710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3285391) (lf 8191237162221244547104) (lf 1204363)) (node (lf 270361) (lf 1080950780309930014) (lf 270361) (lf 270361)) (node (lf 4765294659) (lf 1022424877082640398) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 7231799294908138962958) (lf 1941613) (lf 1941613))) (node (node (lf 1206973497100812292) (lf 1026916381612605486) (lf 8191201142220318539824) (lf 1206973497100812292)) (node (lf 1532075) (lf 963869282075770932) (lf 1532075) (lf 1532075)) (node (lf 100949364644899552838074382) (lf 1130512368859136032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566565) (lf 7969669061156398088212) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 1080966172666970119) (lf 12147957909) (lf 12147957909)) (node (lf 16174686353) (lf 1144040757645852726) (lf 16174686353) (lf 16174686353)) (node (lf 5973401625) (lf 1022424880303865918) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 8560289130689348747284) (lf 3195139) (lf 3195139))) (node (node (lf 1548443) (lf 8322236423) (lf 1548443) (lf 1548443)) (node (lf 94905178124557991190806554) (lf 139646433181774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 8191029985643268849676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 6789122479731647971354) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3473789) (lf 7969741127546529169444) (lf 122887)) (node (lf 12148056227) (lf 95665833558062) (lf 12148056227) (lf 12148056227)) (node (lf 15369576645) (lf 972858890016981012) (lf 15369576645) (lf 15369576645)) (node (lf 7449927727) (lf 7969714093854136991758) (lf 7449927727) (lf 7449927727))) (node (node (lf 711647915559436422) (lf 98964972617780) (lf 7010609525898806263864) (lf 711647915559436422)) (node (lf 15906250893) (lf 1026919677798596660) (lf 15906250893) (lf 15906250893)) (node (lf 6107586627) (lf 1044959919126413348) (lf 6107586627) (lf 6107586627)) (node (lf 17249001705) (lf 6936696429023057936404) (lf 17249001705) (lf 17249001705))) (node (node (lf 963853893275631750) (lf 131950321729612) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482805) (lf 1080966172667134010) (lf 1482805) (lf 1482805)) (node (lf 8523604059) (lf 1130525565549002822) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 6789122477532624715798) (lf 3178765) (lf 3178765))) (node (node (lf 52229017165851) (lf 131950321827952) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685107381) (lf 9371972927815693402198) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243941) (lf 7969732107153134878732) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 8191327230915257237530) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598057) (lf 86870478733342) (lf 7969786164642314584102) (lf 598057)) (node (lf 1035920284480454790) (lf 1144009971320061998) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 1022425977131155478) (lf 1646665) (lf 1646665)) (node (lf 141303419347177) (lf 8191147080333092323342) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805715087) (lf 102263641554998) (lf 7305766440476973973564) (lf 10805715087)) (node (lf 91277957943850287122169894) (lf 102260621656118) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118761350267028) (lf 140752723427366) (lf 118761350267028) (lf 118761350267028)) (node (lf 1024123) (lf 6936723450620822208532) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 125353386082382) (lf 12416393367) (lf 12416393367)) (node (lf 99517816152213) (lf 1144016568390221882) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699579551) (lf 5903597691702104670220) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326229) (lf 8560036930209727168534) (lf 3326229) (lf 3326229))) (node (node (lf 52231030431759) (lf 810734802667208734) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576082975) (lf 1144039658134405220) (lf 34638576082975) (lf 34638576082975)) (node (lf 132506789388457) (lf 7010609501709550452748) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178833) (lf 7969741125347505913888) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 1153022670414479392) (lf 286739)) (node (lf 105014031999119) (lf 1035914782559551518) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228325409) (lf 1130525561656688652) (lf 4228325409) (lf 4228325409)) (node (lf 1941707) (lf 7010429358823966933006) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 95666437537838) (lf 8560262118987189125158) (lf 1812045835)) (node (lf 15637749925) (lf 1026919677798301748) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1130494776672829472) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 1153040261392826382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 102263641702458) (lf 1153043563148984382) (lf 12013756563)) (node (lf 1450033) (lf 117656066375734) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 1130531062167699512) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358887615) (lf 8191201126827155750932) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 1144031961552699397) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825655833) (lf 1144039658134208588) (lf 3825655833) (lf 3825655833)) (node (lf 57731139018789) (lf 7969660049559096819724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 8560145016600784257046) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3359091) (lf 8191246169420499304480) (lf 1597587)) (node (lf 88521290481808) (lf 810743595673223214) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624713411) (lf 140752723230734) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 8559964868217642598414) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155211) (lf 1080959577006932014) (lf 7969849220534656024624) (lf 1155211)) (node (lf 11745452171) (lf 1080962874132234292) (lf 11745452171) (lf 11745452171)) (node (lf 647241) (lf 1130525562998865952) (lf 647241) (lf 647241)) (node (lf 8523800679) (lf 5903651739295679725588) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1144016568994218042) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 102259816497210) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 1130531062570352702) (lf 14564384921) (lf 14564384921)) (node (lf 3326211) (lf 6051225692985136201750) (lf 3326211) (lf 3326211))) (node (node (lf 12684894349) (lf 1035953267547095140) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029098) (lf 1144039658134208590) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407277777095) (lf 7231817308207136849932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522871) (lf 1153009475872096282) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1171591) (lf 3383707) (lf 1153018272636338212) (lf 1171591)) (node (lf 8412526037914533249156) (lf 7896044228741662457902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 1044959918052671508) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 6789140487533087719438) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 1026919680013271092) (lf 7969849224932702535736) (lf 1187857)) (node (lf 1062952877965000868) (lf 1144013269855060020) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1728659) (lf 1022418281623388198) (lf 1728659) (lf 1728659)) (node (lf 16577798329) (lf 8191075026037589147668) (lf 16577798329) (lf 16577798329))) (node (node (lf 1677910037) (lf 8926494796) (lf 1677910037) (lf 1677910037)) (node (lf 29140480991253) (lf 8855401027962940342330) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376054815) (lf 1022439175700070488) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 7969714098252183502870) (lf 3293453) (lf 3293453))) (node (node (lf 34636831121423) (lf 139646903238780) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341815) (lf 1144031961553010774) (lf 4228341815) (lf 4228341815)) (node (lf 62129454227497) (lf 6789149493632830849036) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 1153049058291286042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 86866653331461) (lf 7010591501604692099110) (lf 1253511)) (node (lf 2751782949) (lf 1080959575597367342) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1044959918186889238) (lf 7047028807) (lf 7047028807)) (node (lf 1153054011731837160) (lf 7231952417295469838350) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11879587985) (lf 117656670355510) (lf 1153025970828460092) (lf 11879587985)) (node (lf 97318524510351) (lf 1144016568389681206) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 1022420481317765168) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 131950455947342) (lf 14563877013) (lf 14563877013)) (node (lf 846777897163571364) (lf 126450682937420) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 17047478430) (lf 6936615359831718608908) (lf 17047478430) (lf 17047478430)) (node (lf 3277079) (lf 7010555464011580047382) (lf 3277079) (lf 3277079))) (node (node (lf 88521357615255) (lf 86867458834462) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 1144046255204171888) (lf 69823216672815) (lf 69823216672815)) (node (lf 8855486620552901755048) (lf 7231979437793722482700) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408215) (lf 6789194540624220913696) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 8560136014899087638560) (lf 1138821)) (node (lf 7010483411371519295630) (lf 963857187716382750) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094042145) (lf 1022401787338113038) (lf 4094042145) (lf 4094042145)) (node (lf 1958091) (lf 1153002877996924942) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 95666437718062) (lf 7010591507102250238000) (lf 13624254603)) (node (lf 1400875) (lf 837768491838160948) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 1130504672277626912) (lf 5167996997) (lf 5167996997)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 963872583899070522) (lf 1153049061109858372) (lf 10182836929063844724740)) (node (lf 7583703057) (lf 131948912263222) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571270) (lf 1130507972691607612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106334) (lf 8191210134026410508308) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805797005) (lf 125353251864666) (lf 10805797005) (lf 10805797005)) (node (lf 12416622745) (lf 1144046255204073548) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076771388835266596) (lf 5903633720499123699724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440943) (lf 8191246163922941165590) (lf 3440943) (lf 3440943)))) (node (node (node (lf 172037) (lf 3252619) (lf 8560262115688654241824) (lf 172037)) (node (lf 11476983971) (lf 810743598760230958) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1022407285298987028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941733) (lf 7010456380421731205134) (lf 1941733) (lf 1941733))) (node (node (lf 81604190059559036492267526) (lf 95666572329006) (lf 8560172052492199690288) (lf 81604190059559036492267526)) (node (lf 12685025451) (lf 1080962874132250676) (lf 12685025451) (lf 12685025451)) (node (lf 7583932489) (lf 140754333990944) (lf 7583932489) (lf 7583932489)) (node (lf 7986798647) (lf 7231817312605183361044) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 9060335692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 1035930175722324026) (lf 3691405347) (lf 3691405347)) (node (lf 12765696389844703002698) (lf 1022435875822960708) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))) (node (node (lf 1220749) (lf 1144039658604183652) (lf 1220749) (lf 1220749)) (node (lf 9224227823600260169882) (lf 1144046255204073550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407143297191) (lf 6789122472035066576908) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 7969786158045244817434) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3506559) (lf 8191201135623248773156) (lf 204807)) (node (lf 56628540203047) (lf 837765196524503086) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 1022405086409916438) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911023) (lf 6494001589552452780046) (lf 16040911023) (lf 16040911023))) (node (node (lf 139279) (lf 1035926879402246196) (lf 8560172056890246201400) (lf 139279)) (node (lf 1062952877964951692) (lf 8855473082258443518004) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14564352197) (lf 1130507971215212582) (lf 14564352197) (lf 14564352197)) (node (lf 17248755897) (lf 6789140490831622602772) (lf 17248755897) (lf 17248755897))) (node (node (lf 2214797333) (lf 139646903238732) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 1080966172667232314) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909938767) (lf 140754334449752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 6789140491931134230550) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870935) (lf 783713204902936606) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309039) (lf 126452159529050) (lf 4228309039) (lf 4228309039)) (node (lf 132506789404901) (lf 7305703363693911605260) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 6936714450018637217824) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253509) (lf 86867458637829) (lf 1153022670817132582) (lf 1253509)) (node (lf 3288670245) (lf 8855401021365870575662) (lf 3288670245) (lf 3288670245)) (node (lf 729161) (lf 1022408385213284378) (lf 729161) (lf 729161)) (node (lf 1153054011731804336) (lf 7010609502809062080526) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1812111379) (lf 126452763508790) (lf 1153030368875036732) (lf 1812111379)) (node (lf 105015240155279) (lf 125351037075510) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151126) (lf 1130525564072607792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436586065756220) (lf 7969786154746709934100) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7969822190145161576596) (lf 139647037456462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 117653784674380) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 778273) (lf 8559928838321111941132) (lf 778273) (lf 778273)) (node (lf 3195163) (lf 1153018271696814102) (lf 3195163) (lf 3195163))) (node (node (lf 88521357582479) (lf 837756398149779486) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866527) (lf 1022398488668962828) (lf 140200551866527) (lf 140200551866527)) (node (lf 892971) (lf 8560172032700990390284) (lf 892971) (lf 892971)) (node (lf 3277145) (lf 7305703374689027883040) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 6936804522011184791584) (lf 90119)) (node (lf 122608365609119) (lf 963857187447865374) (lf 122608365609119) (lf 122608365609119)) (node (lf 1144019321196232862) (lf 1130491476795719692) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 811083) (lf 1153043559793541132) (lf 811083) (lf 811083))) (node (node (lf 1646737) (lf 1080950780913909790) (lf 7305766428382346068006) (lf 1646737)) (node (lf 7046897705) (lf 9371972905825460846638) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1022439171539320858) (lf 15638012103) (lf 15638012103)) (node (lf 958515) (lf 8560145012202737745934) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 8926494774) (lf 1153043563014766652) (lf 10134659219)) (node (lf 131403384938639) (lf 125351037091894) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653084887) (lf 1022420481854636088) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544902529086) (lf 7231952420594004721684) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404224882845061103626) (lf 1080981565829988357) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93694038668630720082395158) (lf 1144031961552699468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 811075) (lf 6051198665889813790732) (lf 811075) (lf 811075)) (node (lf 3490079) (lf 8560117995003019984918) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204359) (lf 3309929) (lf 1153025968949411872) (lf 1204359)) (node (lf 8191210140077751713934) (lf 1080950779504443422) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441185969377509408) (lf 1022418280012775438) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 2056363) (lf 6789077437138304417806) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 95666437832750) (lf 1153022671488221232) (lf 13624369291)) (node (lf 3959775243) (lf 837768495059386420) (lf 3959775243) (lf 3959775243)) (node (lf 5302181903) (lf 1022424878290599968) (lf 5302181903) (lf 5302181903)) (node (lf 1859763) (lf 7010438369321756573716) (lf 1859763) (lf 1859763))) (node (node (lf 12147925139) (lf 1035930177802911802) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 1144039658134208566) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 1044959920737026108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067249) (lf 1153030366190682132) (lf 17249067249) (lf 17249067249))) (node (node (lf 1269909) (lf 131950455947354) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550665770) (lf 1144031961552699470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1044961022799544484) (lf 7010438364923710062604) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309873) (lf 8560289131788860375062) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3391869) (lf 6789149506826970382372) (lf 1351813)) (node (lf 10773132748219717271556) (lf 95663551856686) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953940561512800755716) (lf 882786897469407252) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584210991) (lf 6789122473134578204686) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 837768495663366196) (lf 1153040263674527792) (lf 96217938927759)) (node (lf 15906250917) (lf 8855401024664405458996) (lf 15906250917) (lf 15906250917)) (node (lf 12396716463577138528272) (lf 1022424878559035428) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 17114783975) (lf 6125039689778361270292) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171532435) (lf 9060433996) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 102260621819962) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 140754334285892) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 6051252714582900473878) (lf 3260681) (lf 3260681))) (node (node (lf 18144022454295) (lf 126452897906790) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389107765) (lf 117656066408534) (lf 8389107765) (lf 8389107765)) (node (lf 9076843046387410583718) (lf 8560009903114404757516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 8191210137324945391642) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 131950321729543) (lf 1153049058962374692) (lf 598033)) (node (lf 127005338427555) (lf 1026916379263598638) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 1022418280549646358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419363561) (lf 7010555459613533536270) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 270353) (lf 1144013270325116980) (lf 8560289150480558047288) (lf 270353)) (node (lf 61026184060967) (lf 1144013269855338548) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777813) (lf 1022439172344627238) (lf 1777813) (lf 1777813)) (node (lf 135255501242552) (lf 1153011674492731412) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 5973155865) (lf 6040436741) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740197) (lf 9371972912422530613306) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451359) (lf 140753059471464) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227925) (lf 7231871356900223533078) (lf 3227925) (lf 3227925))) (node (node (lf 34636696838159) (lf 810734800385507358) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 1035953266943115364) (lf 8523341855) (lf 8523341855)) (node (lf 15638257865) (lf 7010591487311040937996) (lf 15638257865) (lf 15638257865)) (node (lf 3408207) (lf 6789149504627947126816) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 7969822190140798730272) (lf 155659)) (node (lf 105014032031887) (lf 963857187447881758) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228358193) (lf 1022425976460066828) (lf 4228358193) (lf 4228358193)) (node (lf 1958125) (lf 5903624714399380570126) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 1144001175697211422) (lf 7305793449980110340134) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 98961147215924) (lf 15637749927) (lf 15637749927)) (node (lf 1044953874296258756) (lf 140754333941786) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811091) (lf 7969885230639977381902) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 139646432886791) (lf 1153030369009254462) (lf 10403111059)) (node (lf 8781505959783715651726) (lf 117653784674358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976631495) (lf 1022439173552586808) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358953183) (lf 1153022669609173012) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12550660251) (lf 117656670666838) (lf 12550660251) (lf 12550660251)) (node (lf 3825655861) (lf 139646433181772) (lf 3825655861) (lf 3825655861)) (node (lf 1859779) (lf 7010429357724455305228) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 8560136009401529499670) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3408241) (lf 8560172043696106668064) (lf 1335435)) (node (lf 270353) (lf 1144001175227432990) (lf 270353) (lf 270353)) (node (lf 5033730115) (lf 1022425976594284558) (lf 5033730115) (lf 5033730115)) (node (lf 7584194661) (lf 7305586271203111387150) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 1035923580733145134) (lf 8560136023695180660784) (lf 9887797105876965343236)) (node (lf 1400971) (lf 98962086920244) (lf 1400971) (lf 1400971)) (node (lf 5302231113) (lf 1022435873407041568) (lf 5302231113) (lf 5302231113)) (node (lf 8389566517) (lf 8191029990041315360788) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253525) (lf 1080966174210916410) (lf 1253525) (lf 1253525)) (node (lf 1080961229026295952) (lf 131949717749814) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1549287205854838808) (lf 1022439173955239998) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227907) (lf 1153043560330412052) (lf 3227907) (lf 3227907))) (node (node (lf 10805747853) (lf 139646903238746) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559963) (lf 1035953265466703950) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 8559964867118130970636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 7010483408616565243930) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3506557) (lf 1153012775078117412) (lf 188423)) (node (lf 125906229436579) (lf 1144009971319881774) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 1022435872601735188) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735119) (lf 8191075022739054264334) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 98965106835508) (lf 8191201146618365050936) (lf 783705509597364358)) (node (lf 12684927117) (lf 1035926877187555380) (lf 12684927117) (lf 12684927117)) (node (lf 6107586579) (lf 140752723410980) (lf 6107586579) (lf 6107586579)) (node (lf 17249001689) (lf 7010483405318030360596) (lf 17249001689) (lf 17249001689))) (node (node (lf 963857191877664902) (lf 131948912148487) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339638579237) (lf 102262903521338) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376087583) (lf 1044959921408114758) (lf 6376087583) (lf 6376087583)) (node (lf 3195149) (lf 6936696430122569564182) (lf 3195149) (lf 3195149))) (node (node (lf 18144022421519) (lf 131950456045680) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548475) (lf 9371981935014948159574) (lf 1548475) (lf 1548475)) (node (lf 57731273498697) (lf 8560027917512914272268) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408193) (lf 8560262112390119358490) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869320014184452) (lf 837756401035460638) (lf 8191147093527231856678) (lf 79791760605869320014184452)) (node (lf 1035923583082487942) (lf 963865983540903982) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 1022435872735952918) (lf 4899528773) (lf 4899528773)) (node (lf 132507057856689) (lf 8560081961807954444302) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456911) (lf 8926101558) (lf 7969849227131725791292) (lf 11879456911)) (node (lf 91277957943850287122169870) (lf 1026922976333217846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 140754334040102) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 7010510426915794632724) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 126452897726542) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447589) (lf 117653516173388) (lf 103916265447589) (lf 103916265447589)) (node (lf 17047478486) (lf 6124958620587021942796) (lf 17047478486) (lf 17047478486)) (node (lf 3162391) (lf 1153012774138593302) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572614550798358) (lf 9371756724247253647390) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823216705583) (lf 1080990362728530022) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241449) (lf 7231970430594467725324) (lf 15638241449) (lf 15638241449)) (node (lf 3211601) (lf 8191102054232423186464) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 7010609512704666730528) (lf 548883)) (node (lf 122606218043535) (lf 1080950779504345118) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228259873) (lf 1044959917515800588) (lf 4228259873) (lf 4228259873)) (node (lf 1941675) (lf 7231790287708884205582) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 95666571755566) (lf 1153040263003439142) (lf 1812062219)) (node (lf 12416589993) (lf 1080962874132054068) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 1022413883174158368) (lf 6107521091) (lf 6107521091)) (node (lf 2056439) (lf 1153043559927758862) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 102263507501114) (lf 1153049060707205182) (lf 14161240211)) (node (lf 3288719401) (lf 1144031961552699446) (lf 3288719401) (lf 3288719401)) (node (lf 122609976533143) (lf 140752723574840) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358756543) (lf 8560136008302017871892) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 102815008776331) (lf 1144031962022789206) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825639449) (lf 1080990361923141708) (lf 3825639449) (lf 3825639449)) (node (lf 107598678076773038304280644) (lf 8191020978444014092300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 1153025968278323222) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3391859) (lf 8560181050895361425440) (lf 1597603)) (node (lf 2617548835) (lf 810743596478529582) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 140754333843470) (lf 13624729795) (lf 13624729795)) (node (lf 8389501005) (lf 1153003977508569102) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187981) (lf 1080959575597105159) (lf 8191210149419573297200) (lf 1187981)) (node (lf 12550758563) (lf 98964368621620) (lf 12550758563) (lf 12550758563)) (node (lf 925775) (lf 1044959918857977888) (lf 925775) (lf 925775)) (node (lf 8523800663) (lf 6493947549655459119124) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 5235113989) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 963872580610654266) (lf 3557187619) (lf 3557187619)) (node (lf 1777865) (lf 140752723623998) (lf 1777865) (lf 1777865)) (node (lf 3416479) (lf 6493947550754970746902) (lf 3416479) (lf 3416479))) (node (node (lf 1319053) (lf 1080989263820882020) (lf 1319053) (lf 1319053)) (node (lf 9224227824150620029082) (lf 1080990361923141710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777063) (lf 1153006176397639692) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178809) (lf 8560036932408750424090) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1237127) (lf 3408255) (lf 8560118002699601379364) (lf 1237127)) (node (lf 1368103) (lf 837765194242801710) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1130531059751780372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114734831) (lf 7969732108252646506510) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1026919677798285319) (lf 8191210153817619808312) (lf 1140973581)) (node (lf 1062946280492531852) (lf 8855464075059188760628) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134467) (lf 1130504672680280102) (lf 14430134467) (lf 14430134467)) (node (lf 16577667257) (lf 8560009907512451268628) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214797335) (lf 8322121735) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286629) (lf 963872583160873018) (lf 33538930286629) (lf 33538930286629)) (node (lf 8523604047) (lf 1130525566756962392) (lf 8523604047) (lf 8523604047)) (node (lf 3326221) (lf 8191075027137100775446) (lf 3326221) (lf 3326221))) (node (node (lf 52229017165839) (lf 139647037456508) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 1035953265466703962) (lf 4228341807) (lf 4228341807)) (node (lf 13282128667113555558440) (lf 8560036924712169029644) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195205) (lf 6125057710773940551712) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384583) (lf 86866653331463) (lf 7231952430489609371686) (lf 1384583)) (node (lf 3288670247) (lf 95665833754670) (lf 3288670247) (lf 3288670247)) (node (lf 598085) (lf 140754333909014) (lf 598085) (lf 598085)) (node (lf 9445818464107210014896) (lf 8191183109130111352846) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 792721505079378060) (lf 8926216246) (lf 8560172059089269456956) (lf 792721505079378060)) (node (lf 105015240155303) (lf 5235114038) (lf 105015240155303) (lf 105015240155303)) (node (lf 47834326425623) (lf 1022421580829409328) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056379) (lf 6936768486617095995412) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 8926494798) (lf 12416458905) (lf 12416458905)) (node (lf 846777897163571348) (lf 131948912164940) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 139652943757470) (lf 7010402336126691033100) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293463) (lf 7231916392896497319958) (lf 3293463) (lf 3293463))) (node (node (lf 88521357615247) (lf 1144001175226859550) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 124805308178464) (lf 69823216672799) (lf 69823216672799)) (node (lf 909421) (lf 8191210129628363997196) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 6936768493214165762080) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1153024869437767712) (lf 1204357)) (node (lf 8191075032088930599054) (lf 8855401012569777553438) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3825606689) (lf 1022405085873045518) (lf 3825606689) (lf 3825606689)) (node (lf 1958059) (lf 5682272792713718054926) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 95666437734446) (lf 7231952435987167510576) (lf 10403045515)) (node (lf 3154468899) (lf 837768491972378676) (lf 3154468899) (lf 3154468899)) (node (lf 5167996941) (lf 1022420480244023328) (lf 5167996941) (lf 5167996941)) (node (lf 2056419) (lf 6051207677487115059220) (lf 2056419) (lf 2056419))) (node (node (lf 1243006692703223812) (lf 102263507599418) (lf 1153043563685855302) (lf 1243006692703223812)) (node (lf 11216124826914795094032) (lf 8322236470) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 1022424880169648188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106302) (lf 8560145015501272629268) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684894363) (lf 125353386082394) (lf 12684894363) (lf 12684894363)) (node (lf 101716906541208) (lf 139646433460300) (lf 101716906541208) (lf 101716906541208)) (node (lf 130307766132933) (lf 6051207673089068548108) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457327) (lf 1153030366324899862) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3449251) (lf 1153040262600785952) (lf 303109)) (node (lf 12013854883) (lf 9371756733043346669614) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1022408384810631188) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 1144009971790233646) (lf 1153029268558086192) (lf 81605370651179753903570950)) (node (lf 11879669901) (lf 98964368638004) (lf 11879669901) (lf 11879669901)) (node (lf 925773) (lf 1022408385884373028) (lf 925773) (lf 925773)) (node (lf 7986667575) (lf 8191048004439824875540) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 117653516156933) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 1080966172667117626) (lf 3691405331) (lf 3691405331)) (node (lf 12765696389844703002650) (lf 1022439174357893188) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3383707) (lf 7231817313704694988822) (lf 3383707) (lf 3383707))) (node (node (lf 1548437) (lf 1144039658738401380) (lf 1548437) (lf 1548437)) (node (lf 1548349) (lf 139646433460302) (lf 1548349) (lf 1548349)) (node (lf 135805189808295) (lf 7010483400919983849484) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 1153018271965249562) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3539327) (lf 1153024869706203172) (lf 335879)) (node (lf 88858040197222780681601030) (lf 9371783754641110941742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1130491477466808342) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718383) (lf 7305658328797149446158) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 1080962874132037637) (lf 1153029269094957112) (lf 2214731789)) (node (lf 1433647) (lf 1035926878664048692) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 1022424878693253158) (lf 14564352149) (lf 14564352149)) (node (lf 15638143161) (lf 6936714443421567451156) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825410069) (lf 139646433067015) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 102262903619642) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451415) (lf 1044959923018727518) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 6936714444521079078934) (lf 3260687) (lf 3260687))) (node (node (lf 52228882915351) (lf 9371729702649489375262) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 1144040757645852762) (lf 4228309023) (lf 4228309023)) (node (lf 15638257893) (lf 7969786150348663422988) (lf 15638257893) (lf 15638257893)) (node (lf 3162439) (lf 8191093047033168429088) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384581) (lf 86870344810526) (lf 7010609516003201613862) (lf 1384581)) (node (lf 3825541157) (lf 963865986091106350) (lf 3825541157) (lf 3825541157)) (node (lf 860233) (lf 1022420479841370138) (lf 860233) (lf 860233)) (node (lf 1153054011597586608) (lf 8191201123528620867598) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3422724115) (lf 126452897726518) (lf 8191327249606954909756) (lf 3422724115)) (node (lf 131404458762415) (lf 131948912148534) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038389123694614) (lf 1044959919931719728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065690684) (lf 8191147083631627206676) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269787) (lf 117656670388310) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 1026938369496236108) (lf 34638441930791) (lf 34638441930791)) (node (lf 729121) (lf 1152999579327774732) (lf 729121) (lf 729121)) (node (lf 3244315) (lf 7010591492808599076886) (lf 3244315) (lf 3244315))) (node (node (lf 105014166282391) (lf 8855274911780210950174) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551768223) (lf 1130484879725854732) (lf 140200551768223) (lf 140200551768223)) (node (lf 909411) (lf 7969885229540465754124) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 7969786161343779700768) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 7010591498306157215776) (lf 155655)) (node (lf 87421577519247) (lf 1080950779504328734) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650795946142) (lf 1022407284762116108) (lf 139650795946142) (lf 139650795946142)) (node (lf 811051) (lf 1153049057351761932) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 1080950779503951879) (lf 8191210143922015158310) (lf 1384601)) (node (lf 11342766245) (lf 8855473078959908634670) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1130525562596212762) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 1153025967741452302) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 9060712502) (lf 1153049060572987452) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 131948912164918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 1022421581366280248) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902398014) (lf 7969822183543728963604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404368998033136959498) (lf 1080981567239487574) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93696104730989123407855654) (lf 125351037190220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 811043) (lf 6493920523659648335884) (lf 811043) (lf 811043)) (node (lf 3522847) (lf 1153022669743390742) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335431) (lf 3359083) (lf 7305793446681575456800) (lf 1335431)) (node (lf 1318945) (lf 1144001175227154462) (lf 1318945) (lf 1318945)) (node (lf 1441184869865881632) (lf 1022420479036063758) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1663147) (lf 6936651389728249266190) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 95666572050478) (lf 7010609521500759752752) (lf 7453250302387237781643)) (node (lf 1433771) (lf 9371783757939645825076) (lf 1433771) (lf 1433771)) (node (lf 6375989263) (lf 1130511269347491872) (lf 6375989263) (lf 6375989263)) (node (lf 1728691) (lf 7231799298206673846292) (lf 1728691) (lf 1728691))) (node (node (lf 1220755) (lf 1080966172666970117) (lf 1220755) (lf 1220755)) (node (lf 132503030849681) (lf 1080990361923141686) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777753) (lf 140752723607612) (lf 1777753) (lf 1777753)) (node (lf 17249059056) (lf 8560262109091584475156) (lf 17249059056) (lf 17249059056))) (node (node (lf 12684845197) (lf 8322236421) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 131948912263246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1062975421309026468) (lf 7231799293808627335180) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375413) (lf 1153043560464629782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3416479) (lf 7010510435711887654948) (lf 1613957)) (node (lf 10773348921001831055364) (lf 1026916379263418414) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490495683) (lf 1022424877485293588) (lf 13490495683) (lf 13490495683)) (node (lf 8523735143) (lf 6936696425724523053070) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 98964972601396) (lf 1153043562209460272) (lf 96217938911371)) (node (lf 12685025421) (lf 963869284625989684) (lf 12685025421) (lf 12685025421)) (node (lf 1728595) (lf 1022425978070679588) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 6493974571253223391252) (lf 17114783959) (lf 17114783959))) (node (node (lf 711652314142883974) (lf 125353251864652) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 1026922976333381690) (lf 12550824083) (lf 12550824083)) (node (lf 6376087639) (lf 1022435875957178438) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 6125039690877872898070) (lf 3293449) (lf 3293449))) (node (node (lf 18144022454287) (lf 1144040758115811430) (lf 18144022454287) (lf 18144022454287)) (node (lf 1423205656064114740) (lf 1144031961552732246) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9076870067985174806694) (lf 1153009474932572172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244349) (lf 8560145018799807512602) (lf 3244349) (lf 3244349)))) (node (node (node (lf 335897) (lf 783713205641134110) (lf 6789194543922755797030) (lf 335897)) (node (lf 783718705347707014) (lf 1080959575597350958) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1035945575462789254) (lf 1022420479572934678) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507192074417) (lf 7231916388498450808846) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 401425) (lf 1144013270459334708) (lf 1153043562746331192) (lf 401425)) (node (lf 34637904994319) (lf 102259682132022) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564237461) (lf 1130525563401519142) (lf 14564237461) (lf 14564237461)) (node (lf 140753059381432) (lf 6494001592850987663380) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 10268893333) (lf 8926216270) (lf 10268893333) (lf 10268893333)) (node (lf 101716973740181) (lf 8855473085556978401338) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364418639) (lf 5534662810227242549260) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277077) (lf 7305658333195195957270) (lf 3277077) (lf 3277077))) (node (node (lf 52228882882575) (lf 8412526032412612132894) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576148527) (lf 9371981942711529554020) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175145189) (lf 8560117989505461846028) (lf 16175145189) (lf 16175145189)) (node (lf 3440975) (lf 7231871362397781671968) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 8191183119025716002848) (lf 286731)) (node (lf 122606218076303) (lf 86867459031070) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228358177) (lf 1022435872064864268) (lf 4228358177) (lf 4228358177)) (node (lf 1941731) (lf 6493920524759159963662) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 1144001175831429150) (lf 1153029267886997542) (lf 1138699)) (node (lf 11879653541) (lf 963869282075590708) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1022407286104293408) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1153030365788028942) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 139647037456438) (lf 8191327250706466537534) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 1035945568885194806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631447) (lf 1130525564609478712) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358953151) (lf 7010609506107596963860) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627475) (lf 117656066375687) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813353) (lf 1035953265466703948) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859747) (lf 7231790286609372577804) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 1153024868766679062) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3457393) (lf 1153029267484344352) (lf 1597579)) (node (lf 10805829785) (lf 6862999539014284247086) (lf 10805829785) (lf 10805829785)) (node (lf 5570617411) (lf 1022439170734014478) (lf 5570617411) (lf 5570617411)) (node (lf 8389533805) (lf 7969669057857863204878) (lf 8389533805) (lf 8389533805))) (node (node (lf 1207006482650996740) (lf 1035923580867362862) (lf 1153024870511509552) (lf 1207006482650996740)) (node (lf 11745452195) (lf 1026919677798481972) (lf 11745452195) (lf 11745452195)) (node (lf 647245) (lf 1130522264463933472) (lf 647245) (lf 647245)) (node (lf 7852564533) (lf 8559964871516177481748) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 102263507877946) (lf 12147957909) (lf 12147957909)) (node (lf 1466419) (lf 1144046255204073526) (lf 1466419) (lf 1466419)) (node (lf 1777879) (lf 1130525565012131902) (lf 1777879) (lf 1777879)) (node (lf 3260675) (lf 1153049057888632852) (lf 3260675) (lf 3260675))) (node (node (lf 12684894357) (lf 139646433181703) (lf 12684894357) (lf 12684894357)) (node (lf 103916399648923) (lf 1080989262411497550) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563847118798886) (lf 1153003977374351372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 7969714100451206758426) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3539325) (lf 6789194542823244169252) (lf 319495)) (node (lf 12148088997) (lf 837765193303277614) (lf 12148088997) (lf 12148088997)) (node (lf 1630279) (lf 1022439171136667668) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 8560009904213916385294) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206245908614) (lf 963869285229969460) (lf 8560136028093227171896) (lf 783713206245908614)) (node (lf 15906152589) (lf 1080962874132348980) (lf 15906152589) (lf 15906152589)) (node (lf 1761491) (lf 1022413883576811558) (lf 1761491) (lf 1761491)) (node (lf 17249001657) (lf 7231844334202947633172) (lf 17249001657) (lf 17249001657))) (node (node (lf 963857191810515078) (lf 131950455947340) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661834789) (lf 1144016568389845050) (lf 33538661834789) (lf 33538661834789)) (node (lf 6376054863) (lf 140752723689542) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 7010483406417541988374) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121431) (lf 1144046255204073479) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548469) (lf 1080981566635507798) (lf 1548469) (lf 1548469)) (node (lf 62129454243913) (lf 1153011673955860492) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 1153040262198132762) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1106053) (lf 837756401169678366) (lf 8560081975002093977638) (lf 1106053)) (node (lf 1035923583015338118) (lf 95663552053294) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 598087) (lf 1022439171270885398) (lf 598087) (lf 598087)) (node (lf 141303419347121) (lf 1153018271159943182) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805715085) (lf 8926117942) (lf 8191210156016643063868) (lf 10805715085)) (node (lf 97318524510375) (lf 1080966172666970166) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232775721031) (lf 1022418282294476848) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 8560036929110215540756) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 131950321729614) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447573) (lf 6040436812) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967029918) (lf 6493893502061884063756) (lf 14967029918) (lf 14967029918)) (node (lf 3211543) (lf 6789194535126662774806) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798350) (lf 837756396002263070) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 69823216705567) (lf 9372026979807314968678) (lf 69823216705567) (lf 69823216705567)) (node (lf 16175145161) (lf 8560136003903971360780) (lf 16175145161) (lf 16175145161)) (node (lf 3244369) (lf 8560036935707285307424) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 7969840204539308245024) (lf 548899)) (node (lf 122608365592727) (lf 86869740732446) (lf 122608365592727) (lf 122608365592727)) (node (lf 4094107697) (lf 140752723214348) (lf 4094107697) (lf 4094107697)) (node (lf 1958115) (lf 7969660050658608447502) (lf 1958115) (lf 1958115))) (node (node (lf 2885902347) (lf 837765197128482862) (lf 1153043561538371622) (lf 2885902347)) (node (lf 15637815465) (lf 98964368441396) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 1130500274231050272) (lf 6107521035) (lf 6107521035)) (node (lf 2023651) (lf 1153049057485979662) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 102263641718842) (lf 8560181070686570725444) (lf 7748434236364146507923)) (node (lf 7583703087) (lf 125351037190198) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068439) (lf 140754334187576) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310257855) (lf 1153024868632461332) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 837756402512576650) (lf 1144031961552699399) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511025036863824265240) (lf 126452159529036) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076773038304280612) (lf 8559955859918876213260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 8191237156723686408214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 1153030366995988512) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8412526041208705155118) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1022405086275698708) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 5903651735997144842254) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 1080959577141149742) (lf 1153025970023153712) (lf 1171471)) (node (lf 12550758539) (lf 1144013269854945332) (lf 12550758539) (lf 12550758539)) (node (lf 647185) (lf 1130531060557086752) (lf 647185) (lf 647185)) (node (lf 8523800631) (lf 6936669407425293664276) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650327059) (lf 8926117964) (lf 30238650327059) (lf 30238650327059)) (node (lf 3557187603) (lf 102260621803578) (lf 3557187603) (lf 3557187603)) (node (lf 1777817) (lf 140754334236734) (lf 1777817) (lf 1777817)) (node (lf 3449251) (lf 6789095455934860443670) (lf 3449251) (lf 3449251))) (node (node (lf 1548449) (lf 125353252061284) (lf 1548449) (lf 1548449)) (node (lf 9224227824150619963546) (lf 126452159529038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135805324288167) (lf 6125039685380314759180) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 7010555466210603302938) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3441023) (lf 7010609514903689986084) (lf 1368199)) (node (lf 30239724216359) (lf 8412553062806469427246) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 140752723279892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194287) (lf 8560027918612425900046) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731791) (lf 1026919680147488820) (lf 8560145035292481929272) (lf 2214731791)) (node (lf 1062952877965000844) (lf 1026919679409291316) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14430134419) (lf 1022420480646676518) (lf 14430134419) (lf 14430134419)) (node (lf 17248887001) (lf 1153009475469443092) (lf 17248887001) (lf 17248887001))) (node (node (lf 3825410071) (lf 9060712524) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 9371909862027747311674) (lf 33538930286613) (lf 33538930286613)) (node (lf 6375989279) (lf 1044959922616074328) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 8560009908611962896406) (lf 3162383) (lf 3162383))) (node (node (lf 52231030448159) (lf 783713202621235230) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228341791) (lf 125352647884890) (lf 4228341791) (lf 4228341791)) (node (lf 13282160193960348811304) (lf 6789194529629104635916) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3227973) (lf 6493992592248802672672) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646727) (lf 86870478929950) (lf 8191183122324250886182) (lf 1646727)) (node (lf 3825541159) (lf 1144009971320078382) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1022405086678351898) (lf 5973286981) (lf 5973286981)) (node (lf 1085498367919587504) (lf 8560117990604973473806) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 9060433974) (lf 1153029269363392572) (lf 1204243)) (node (lf 97318524477583) (lf 117653516156982) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 1022424879364341808) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756268) (lf 7010555462912068419604) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 9060712526) (lf 14563942553) (lf 14563942553)) (node (lf 828761849185206420) (lf 8322138188) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778329) (lf 7305550241306580729868) (lf 778329) (lf 778329)) (node (lf 3326231) (lf 7969786155846221561878) (lf 3326231) (lf 3326231))) (node (node (lf 105014166282395) (lf 837756397210255390) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911243935) (lf 124807724097604) (lf 105015911243935) (lf 105015911243935)) (node (lf 893027) (lf 8560145011103226118156) (lf 893027) (lf 893027)) (node (lf 3473751) (lf 7010555469509138186272) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 7969849211738563002400) (lf 1335429)) (node (lf 8191210140627843104918) (lf 9371909846634584522782) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441185969646010416) (lf 1130491476929937422) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859787) (lf 5903633721598635327502) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 95666571952174) (lf 7969822198936891752496) (lf 11476787339)) (node (lf 3959808043) (lf 837768492777685044) (lf 3959808043) (lf 3959808043)) (node (lf 5167947789) (lf 1130506871300915232) (lf 5167947789) (lf 5167947789)) (node (lf 2056403) (lf 6493929535256949604372) (lf 2056403) (lf 2056403))) (node (node (lf 10182836929063844724740) (lf 102263641817146) (lf 1153049061244076102) (lf 10182836929063844724740)) (node (lf 11879702697) (lf 139646433181750) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571222) (lf 1022425979681292348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099733975230) (lf 1153025968144105492) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319067) (lf 126452763508826) (lf 1319067) (lf 1319067)) (node (lf 1531963) (lf 117653784674382) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 6493929530858903093260) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522863) (lf 8191327228716233981974) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3187075) (lf 8560289137286418513952) (lf 565253)) (node (lf 12013887651) (lf 837765192095285294) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 1022413882368851988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584211047) (lf 1153006176531857422) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 1144009971924451374) (lf 1153030368069730352) (lf 81605370723237347941498886)) (node (lf 11476967565) (lf 1144013269854961716) (lf 11476967565) (lf 11476967565)) (node (lf 630801) (lf 1022413883442593828) (lf 630801) (lf 630801)) (node (lf 2089207) (lf 8559982885914686996500) (lf 2089207) (lf 2089207))) (node (node (lf 84023517546404981246148614) (lf 117656670355532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 102262903504954) (lf 12550840499) (lf 12550840499)) (node (lf 12765696389844702937114) (lf 1130525565414785092) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178761) (lf 8191048005539336503318) (lf 3178761) (lf 3178761))) (node (node (lf 1548429) (lf 1080990361923141639) (lf 1548429) (lf 1548429)) (node (lf 4094124085) (lf 1026938369496268886) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394310) (lf 7231844329804901122060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 8560117997202043240474) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335877) (lf 9060139013) (lf 8191210142822503530532) (lf 335877)) (node (lf 88859811084653856798556166) (lf 95662746730542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 1022407285433204758) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974385) (lf 8191102044336818536462) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1080962874132037639) (lf 7969885253729721565240) (lf 3288473613)) (node (lf 26941189349415) (lf 9371981916323250487348) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728709) (lf 1022425978204897318) (lf 1728709) (lf 1728709)) (node (lf 140753999036632) (lf 7231862348601457147924) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 5972893717) (lf 139647037456460) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337364) (lf 1144016568389943354) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909938719) (lf 1130531064717836382) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326223) (lf 7231862349700968775702) (lf 3326223) (lf 3326223))) (node (node (lf 34636696870927) (lf 810734797969588254) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 1144046255204073562) (lf 8523341879) (lf 8523341879)) (node (lf 128108608659625) (lf 8560081960708442816524) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227975) (lf 8560027928508030550048) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646725) (lf 86867458637831) (lf 8560136018197622521894) (lf 1646725)) (node (lf 7046766629) (lf 1080959575597465646) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1022424877887946778) (lf 7047159881) (lf 7047159881)) (node (lf 974965) (lf 8560136005003482988558) (lf 974965) (lf 974965))) (node (node (lf 5570207763) (lf 131950321729590) (lf 8560262131081817030716) (lf 5570207763)) (node (lf 131403519221903) (lf 8322121782) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 140749300326448) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088513050675347516) (lf 8560081965106489327636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738740763) (lf 1026938371845161046) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 1035945568885194828) (lf 34638441930775) (lf 34638441930775)) (node (lf 193520355442720) (lf 5534689831825006821388) (lf 193520355442720) (lf 193520355442720)) (node (lf 3277083) (lf 7231952421693516349462) (lf 3277083) (lf 3277083))) (node (node (lf 122606352326807) (lf 837756400431480862) (lf 122606352326807) (lf 122606352326807)) (node (lf 105015844126878) (lf 1022399588180606988) (lf 105015844126878) (lf 105015844126878)) (node (lf 1007727) (lf 1153030365653811212) (lf 1007727) (lf 1007727)) (node (lf 3359067) (lf 8191147090228696973344) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286727) (lf 3539291) (lf 7231952427191074488352) (lf 286727)) (node (lf 105014032031895) (lf 86869740716062) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196232862) (lf 1022418279878557708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 614443) (lf 5534689832924518449166) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 1080950781048127518) (lf 8560145025396877279270) (lf 1646745)) (node (lf 11879653543) (lf 1035923580129165358) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1044959918455324698) (lf 15638012101) (lf 15638012101)) (node (lf 974931) (lf 8560172033800502018062) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 139646432886789) (lf 1153029269497610302) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 8322138166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 1022424879901212728) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544365527102) (lf 8191183112428646236180) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579283) (lf 1080981567373705302) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 131948912263244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876195) (lf 6789068428839538032652) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 7010609507207108591638) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3457387) (lf 7969876233336327274528) (lf 1597575)) (node (lf 270367) (lf 9371972897029367824414) (lf 270367) (lf 270367)) (node (lf 1597507) (lf 1022421578547707918) (lf 1597507) (lf 1597507)) (node (lf 9224444023323630321834) (lf 7010438366023221690382) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 7231970450385677025328) (lf 1155085)) (node (lf 1400995) (lf 98961281613876) (lf 1400995) (lf 1400995)) (node (lf 52232104501263) (lf 1022425977802244128) (lf 52232104501263) (lf 52232104501263)) (node (lf 1126035161941164210) (lf 7305586274501646270484) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12147925139) (lf 1080966174076698682) (lf 12147925139) (lf 12147925139)) (node (lf 16174686377) (lf 126452159529014) (lf 16174686377) (lf 16174686377)) (node (lf 5973401673) (lf 140754334220348) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 1153040261795479572) (lf 3162371) (lf 3162371))) (node (node (lf 1269901) (lf 8926494810) (lf 1269901) (lf 1269901)) (node (lf 94905178124558541550600218) (lf 8322236494) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 7969669056758351577100) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 6493974574551758274586) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3441021) (lf 7305658340891777351716) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 1080959575597170734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 1022425976996937748) (lf 15369543875) (lf 15369543875)) (node (lf 7449927759) (lf 7010483402019495477262) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 98965106819124) (lf 1153049059767681072) (lf 6420178585566483398790)) (node (lf 15906349233) (lf 9371909858729212428340) (lf 15906349233) (lf 15906349233)) (node (lf 6107619411) (lf 1130525563267301412) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 7895918115861830975622) (lf 126452763508812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 837768498751226002) (lf 1035930175722340410) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6376087631) (lf 1022439174492110918) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121435) (lf 1144040758250029158) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 1026938371106963542) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 6789140486433576091660) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1153025968546758682) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598041) (lf 810734803271188510) (lf 6936768496512700645414) (lf 598041)) (node (lf 8486285992611741450374) (lf 95665833738286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 1022424877619511318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419363505) (lf 7969786151448175050766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731956877) (lf 102263507337270) (lf 1153049060304551992) (lf 9731956877)) (node (lf 34637770711055) (lf 102259816349750) (lf 34637770711055) (lf 34637770711055)) (node (lf 1613973) (lf 1044959919260631078) (lf 1613973) (lf 1613973)) (node (lf 2056315) (lf 6789149498030877360148) (lf 2056315) (lf 2056315))) (node (node (lf 10805780631) (lf 9060433998) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995749) (lf 9372026955618059157562) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641437727) (lf 5682236762817187397644) (lf 52232641437727) (lf 52232641437727)) (node (lf 3293461) (lf 8191102048734865047574) (lf 3293461) (lf 3293461))) (node (node (lf 52231030431767) (lf 8855247890182446678046) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705591) (lf 9372026978707803340900) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789388489) (lf 1153022669072302092) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457359) (lf 7305658338692754096160) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 8560118000500578123808) (lf 548875)) (node (lf 122608365592731) (lf 1026907583170592798) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228325425) (lf 1022439170599796748) (lf 4228325425) (lf 4228325425)) (node (lf 2056429) (lf 6936642382528994508814) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 810743599364210734) (lf 1153030367398641702) (lf 1006739467)) (node (lf 12416524453) (lf 98962086740020) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022408385615937568) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 8191327224318187470862) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 102263507484730) (lf 1153040264614051902) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 1080981565829988406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 1044959920468590648) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887647) (lf 7231970434992514236436) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12550627467) (lf 117656804884566) (lf 12550627467) (lf 12550627467)) (node (lf 3825655849) (lf 125352647884876) (lf 3825655849) (lf 3825655849)) (node (lf 1876069) (lf 7305577262904345001996) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8191210135125922136086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7969885240535582031904) (lf 1335443)) (node (lf 10805829777) (lf 810743595539005486) (lf 10805829777) (lf 10805829777)) (node (lf 13356277955) (lf 1130525561790906382) (lf 13356277955) (lf 13356277955)) (node (lf 8389501029) (lf 8191029986742780477454) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731940491) (lf 1080959575597105157) (lf 7231979457584931782704) (lf 9731940491)) (node (lf 12550791339) (lf 1035926877187440692) (lf 12550791339) (lf 12550791339)) (node (lf 7583948877) (lf 1022439171941974048) (lf 7583948877) (lf 7583948877)) (node (lf 2023543) (lf 1153003977911222292) (lf 2023543) (lf 2023543))) (node (node (lf 1482901) (lf 1144016568860000314) (lf 1482901) (lf 1482901)) (node (lf 3691421747) (lf 139646433460278) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 1044959920871243838) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 5903651740395191353366) (lf 3293443) (lf 3293443))) (node (node (lf 1319061) (lf 139647037456474) (lf 1319061) (lf 1319061)) (node (lf 105015911276699) (lf 125352647884878) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563297027211302) (lf 6493947545257412608012) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 8191075029336124031002) (lf 3473719) (lf 3473719)))) (node (node (node (lf 581639) (lf 3359103) (lf 8560081973902582349860) (lf 581639)) (node (lf 15369412773) (lf 837765193437495342) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 1130525562193559572) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 1153009475066789902) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 98965106933812) (lf 1153024871048380472) (lf 783713206178758790)) (node (lf 846773498378748044) (lf 98964368736308) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1728707) (lf 1130500274633703462) (lf 1728707) (lf 1728707)) (node (lf 16577798361) (lf 7969714097152671875092) (lf 16577798361) (lf 16577798361))) (node (node (lf 1253401) (lf 8322121733) (lf 1253401) (lf 1253401)) (node (lf 33538661834773) (lf 963872580879171642) (lf 33538661834773) (lf 33538661834773)) (node (lf 8523604055) (lf 140754334302278) (lf 8523604055) (lf 8523604055)) (node (lf 3260685) (lf 7231844335302459260950) (lf 3260685) (lf 3260685))) (node (node (lf 52229017165847) (lf 1144046255808168048) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564735) (lf 9372026971011221946454) (lf 1564735) (lf 1564735)) (node (lf 62129454227529) (lf 6494001588452941152268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 1153043560733065242) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187975) (lf 86870344695838) (lf 1153018272770555942) (lf 1187975)) (node (lf 1384489) (lf 1035923578652573742) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1130525562327777302) (lf 5973286983) (lf 5973286983)) (node (lf 141303419314353) (lf 7010591488410552565774) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456909) (lf 9060335670) (lf 8560145037491505184828) (lf 11879456909)) (node (lf 105015240155307) (lf 102262903357494) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775720983) (lf 1130504673351368752) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 1153012774004375572) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 131948912164871) (lf 12416393365) (lf 12416393365)) (node (lf 101716973625493) (lf 125351037091916) (lf 101716973625493) (lf 101716973625493)) (node (lf 139652943757470) (lf 6789041407241773760524) (lf 139652943757470) (lf 139652943757470)) (node (lf 3227927) (lf 6936768487716607623190) (lf 3227927) (lf 3227927))) (node (node (lf 86441664369572614550765582) (lf 86866653528094) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 34638307647519) (lf 1144040757646032998) (lf 34638307647519) (lf 34638307647519)) (node (lf 16175145129) (lf 1153024868095590412) (lf 16175145129) (lf 16175145129)) (node (lf 3260753) (lf 1153012774809681952) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 8191201133424225517600) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 1144001175227056158) (lf 122608365592719) (lf 122608365592719)) (node (lf 4094107681) (lf 140754333827084) (lf 4094107681) (lf 4094107681)) (node (lf 2056431) (lf 8191020979543525720078) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 837765197262700590) (lf 6936804530807277813808) (lf 9597722763)) (node (lf 15637881001) (lf 1144013269854765108) (lf 15637881001) (lf 15637881001)) (node (lf 13624688778) (lf 1022418281220735008) (lf 13624688778) (lf 13624688778)) (node (lf 2023635) (lf 5682272796012252938260) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 963872583764852794) (lf 1153043563551637572) (lf 1220629)) (node (lf 7583703081) (lf 126450683035702) (lf 7583703081) (lf 7583703081)) (node (lf 135804116066455) (lf 1022421581634715708) (lf 135804116066455) (lf 135804116066455)) (node (lf 140203773386943) (lf 7305766418486741418004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805797013) (lf 1144031962157006934) (lf 10805797013) (lf 10805797013)) (node (lf 12416622761) (lf 131949717749836) (lf 12416622761) (lf 12416622761)) (node (lf 107598382910851810972958756) (lf 1153002877862707212) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408175) (lf 7969885235038023893014) (lf 3408175) (lf 3408175)))) (node (node (node (lf 106501) (lf 3539315) (lf 8191327234213792120864) (lf 106501)) (node (lf 12013838499) (lf 8855247898978539700270) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1130491477332590612) (lf 14161633475) (lf 14161633475)) (node (lf 1974509) (lf 6493947546356924235790) (lf 1974509) (lf 1974509))) (node (node (lf 43433863667727) (lf 95666438111278) (lf 7969876242132420296752) (lf 43433863667727)) (node (lf 11879669925) (lf 98962086936628) (lf 11879669925) (lf 11879669925)) (node (lf 630857) (lf 140752723378208) (lf 630857) (lf 630857)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 5235113991) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 1026922976333365306) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 1022425980218163268) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 6936669408524805292054) (lf 3514795) (lf 3514795))) (node (node (lf 12684796045) (lf 125353386279012) (lf 12684796045) (lf 12684796045)) (node (lf 9224218816401005428890) (lf 131949717749838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608413863) (lf 6493974566855176880140) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 7231916395095520575514) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3473791) (lf 7231970443788607258660) (lf 1630343)) (node (lf 30239724199971) (lf 8855274920576303972398) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768226848774) (lf 140754333892628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718439) (lf 1153011674090078222) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 1035926879268028468) (lf 1153025970560024632) (lf 3288473615)) (node (lf 1062952877562298508) (lf 9371972909123995729972) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1777875) (lf 1022421580158320678) (lf 1777875) (lf 1777875)) (node (lf 17248886969) (lf 6493992585651732906004) (lf 17248886969) (lf 17248886969))) (node (node (lf 5972893719) (lf 139646433067013) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 1026922976333479994) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523603999) (lf 140752723837016) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 1153009475603660822) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 8855220868584682405918) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 1144039658134208602) (lf 8523341883) (lf 8523341883)) (node (lf 13282160193960214593576) (lf 7231916387398939181068) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3260741) (lf 6789140497428692369440) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 963857190602063902) (lf 8560118003799113007142) (lf 1187973)) (node (lf 7046766631) (lf 963865983809404974) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1130491477735243802) (lf 7047028805) (lf 7047028805)) (node (lf 1153054011731837104) (lf 1153022669206519822) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 125353251864630) (lf 7969885255928744820796) (lf 1543675923)) (node (lf 131403519221927) (lf 6040420406) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038939215151174) (lf 1022425978875985968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 7231916391796985692180) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 139646433083397) (lf 14564139161) (lf 14564139161)) (node (lf 846776247694688404) (lf 139646433083468) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6376071201) (lf 7969633027961332547596) (lf 6376071201) (lf 6376071201)) (node (lf 3162395) (lf 8191147084731138834454) (lf 3162395) (lf 3162395))) (node (node (lf 122606352326811) (lf 837756397344473118) (lf 122606352326811) (lf 122606352326811)) (node (lf 140200551866543) (lf 1022395190134030348) (lf 140200551866543) (lf 140200551866543)) (node (lf 893003) (lf 1153025967607234572) (lf 893003) (lf 893003)) (node (lf 3211609) (lf 7231916398394055458848) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 8191210140623480274976) (lf 1597573)) (node (lf 8191210140627843104910) (lf 1026907583170691102) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441185969646010400) (lf 1130494775464869902) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859755) (lf 6124994650483552600078) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 963865986695086126) (lf 8191183127821809025072) (lf 13624270987)) (node (lf 3154468875) (lf 8412553066105004310580) (lf 3154468875) (lf 3154468875)) (node (lf 5302214671) (lf 1022421579755667488) (lf 5302214671) (lf 5302214671)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371))) (node (node (lf 1243022085866012676) (lf 1026922978548154426) (lf 1153043564893814872) (lf 1243022085866012676)) (node (lf 11879702673) (lf 1080989262411497526) (lf 11879702673) (lf 11879702673)) (node (lf 9076770979996205891734) (lf 1130522266342981692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099197104318) (lf 7969876226739257507860) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10403094669) (lf 126452897726554) (lf 10403094669) (lf 10403094669)) (node (lf 34638710399003) (lf 1080981565829988430) (lf 34638710399003) (lf 34638710399003)) (node (lf 1062977070778040516) (lf 6789077436038792790028) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211569) (lf 8560262110191096102934) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3219847) (lf 1153043561135718432) (lf 1155205)) (node (lf 8338730055520019054755) (lf 95662612332590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1022418280415428628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523751535) (lf 6125039686479826386958) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723245044590043142) (lf 98964972421172) (lf 8191327243009885143088) (lf 81605370723245044590043142)) (node (lf 12685025445) (lf 963869282344288308) (lf 12685025445) (lf 12685025445)) (node (lf 925769) (lf 1022418281489170468) (lf 925769) (lf 925769)) (node (lf 2023655) (lf 1153006176934510612) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546408279848181766) (lf 117653516156935) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 1144016568389828666) (lf 12148170915) (lf 12148170915)) (node (lf 12765696388194831515674) (lf 1044959921273897028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211529) (lf 8559982887014198624278) (lf 3211529) (lf 3211529))) (node (node (lf 846764701211852940) (lf 1080990363466727526) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8389107771) (lf 1035945568885227606) (lf 8389107771) (lf 8389107771)) (node (lf 9076870068535266394278) (lf 7969714092754625363980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 7010609509406131847194) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 9060335621) (lf 1153025969217847332) (lf 204817)) (node (lf 88859811120682653817520134) (lf 963865983540887598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 1022408384944848918) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584161841) (lf 1153012773601722382) (lf 7584161841) (lf 7584161841))) (node (node (lf 139277) (lf 1080962875676033076) (lf 1153030368606601272) (lf 139277)) (node (lf 34637904994343) (lf 1080962874937835572) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728661) (lf 1130512369261789222) (lf 1728661) (lf 1728661)) (node (lf 140753999036600) (lf 8191093040436098662420) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 3825475609) (lf 117656670355534) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593222676) (lf 8855464078357723643962) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 69825364451407) (lf 140752723886174) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 8560027923010472411158) (lf 3178773) (lf 3178773))) (node (node (lf 52228882915343) (lf 6862999530218191224862) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 139646433460314) (lf 4228243487) (lf 4228243487)) (node (lf 16175145191) (lf 1153018271025725452) (lf 16175145191) (lf 16175145191)) (node (lf 3260743) (lf 1153011675298037792) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253521) (lf 1026907585385365534) (lf 1153024869840420902) (lf 1253521)) (node (lf 3825606697) (lf 1144009971320176686) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1022425977399590938) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 1153024868229808142) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 131948911968263) (lf 1153040264479834172) (lf 1812127763)) (node (lf 96218744414351) (lf 139646433067062) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748119) (lf 140752723509296) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 1153018271562596372) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 1035945570965700694) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 1080981565829988428) (lf 31339772698647) (lf 31339772698647)) (node (lf 827491) (lf 5682263784414951669772) (lf 827491) (lf 827491)) (node (lf 3359007) (lf 7969822184643240591382) (lf 3359007) (lf 3359007))) (node (node (lf 105014166282383) (lf 9371783745845017919518) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796044462) (lf 1022401787203895308) (lf 139650796044462) (lf 139650796044462)) (node (lf 909387) (lf 8560262104693537964044) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 8560081971703559094304) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p31778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c36f85ef0bda349c68a841724112b5605982d4953f109434986f3178e349c54f86e11a2a05d420b8cb8953f17941cc8a9f16c20ef456a4a9f873217941e183bf153d2f1e34986dd02ee1b7a212c693084a1b8466c8bc702ea32e25e3ccd90d26109436f85ed0bde2f1c904ccb90c2e19dc90480f1011645940288d4f1866128c4b44cd9884a1a4c37086f10af23362907c74b107e1db2906c5491779482e29a86e099b314b42b58d609333266c4cc808a8e87096437886f307fe1d0a5c6c06b048a210e3c4873e8e8709ac66c4425884a185c33b47078e86046c4148764884b2f1c90386db1ab20c442ef83890e0e0eec21247ed8e8220e43f646e78652022a212c6e7171a18cc37d8843108a1f2c2bd8424971b1bc43798b8d166e2e441eb920523854826022803f1a86305c24e8944a40f185c338478b90721e2a5f1c9b91376022a5e3c69b0c2e179433982bf0b411c1e37386f117d22f543798b6107ae1a4c38386e10dbe171c2ef8be3175e1ac432285810abe1c2442b882f103e47842968bc68e0f0eec30b867706220e243788be90de62d841eb8bd50c2e19c42ef8be30c8a1c1c902d12b0839480e0bb808aa403157c5d051ff8caa0c2a8fdc3a723f615028fec18b224b0f2c89251c18de2196c8e051fb8f861f4440351f98de21b0c32b871aa3ef1bbc1f38810a3eb0a8412147078dda152438351f381e208c28eed1dd0e351fce41d87f2a3e31f443e151ef905e207a8cac6ef07ce4652383c3d70e0d47b642787b923d71bac3818689074547a65f08840a3cb1bbc1e8919497db1bbc1ea817d23ca0e943038beca3cf131c2a28538a3cb0f5489651998b0246628f1c6b10c8a1c028f0c4510b55477e243808a8eef20f43bb5187a30e01aa3dbc8090f6d13e626384f8a3bb1a641d848278c7e1c02304c8270c11476e3298718a3b31b1438c47338e66210a8d2c6ed091e18cc8d251d78d521bf28eac2af0c4d474e37982af07ee196c1d886990e411ff642887fca3a31bac38351cf8c961c1a8e6c843108a1f2a408c6b50e091cee374884f10a61cec39988410ffe473239bc7371021473629e853b0bee1a0437a51cb82160532290c4cf09a200d228dc5210d2e146a8e4c64d0dd61ad41f88702a38f1bac37a91c58f3a470e37586b10c8a1c0a2d7c5810b5d47061fb871aa37f0a2c14285a0a37b16242c68266904b1ff441285390d1618228ddc73b104a18228dcc6091082214441248058e6e20128dbc633236b157c37591b30dea210439d87fd109e450a8d9c55f0922192c375867d0d021c045b28538a36321143ff4b6596ca1ffa21bc0a3086e044c01a519da33a21528d7c58b0b1a00d28d6c191032600d28d5c6611057210c422882aa353133428f51a7891e1bac8d2c8530e661ffc427873b10821bd43408538a34718fc8d0c6eb0e05464e3799192a31b161c31c91748f3b463c42747398e721e7239ac6eb0e12215439a87ad10a61ccc3dd829d066e46341d1919f882a0e128cec83b1039466e14e82e8a33311442d747f5903e20bc3fa519781de0caa8c6c709231a0ba28cac33707451c063758700a327062c1dc51918ffa463e42888408f3720bc3cd518d8f3620bc42b518b84ca1964134518980aa099432c9152a30f20a43a15185885e118217bc0550b660bdc133518380860a1411a82508213015414382f304c9041e08481070d4d0176030805d012202a28c0c33d0761140e34c86a50a3113f627e85030d4d40be23c846d205d45fe8bf8ff105063ffa8bfc27f0502403a8bec47908f640e28bdc04102de022a8bcc5b7090645aa2dcc5890b72189a8bbc287050a0b42819c47b08e640aa812d025206611ac815502588e211dc81251758de60aa43135167854a459a000c00f000210f27e9cfd31fda09c47ee4fd384ee09f47e9517384e60a047f6516b80aa45aa8b8c28104fa3f528b7c0550512022a8b6c3fd0cb610028b5c2690066118a8b4c5110a161a9a8a6cfe322a6453413c8fd6a2cf1964184516580ae120c04551638bb609428b0c65f2081457e76a87131da145762c486f10d861a9a8adc377073545660cb819b06ed455e1b5839a8f1320fc3c45153850a454a8aac1730461454e02a823504d1454607680f11ba945368028ff11fc6452e179914580aa0a1c13547db907a1f6a37ec73b10821bf289ec6e90f721f0439d87371082201429d853d0d0217dc37e4bed8d1e14fa2fac5f50dfa210439d87b910620e8c30286908beb17d42fc8691074620d441d87bc97d71b04297851897c321443dc4b658e66214a592c38b083d2b665f6914515b2210439d884f16492b665f58bed0dd6452c56c914d16ca0f34097913d17c218bc37a513d849e0ddc19e913c96cb0f343548be1077e093c0978b65229f0cf41bb514d972618cc37d514b8d560f0c37c513da27a2d928a4c5870b3d451e3b788390eb145162a98bb2a2871bac32584910e021a1c29c47cf8e721f3a8a0c13703d544fe37d85f9074544f61df86f8a2771bcc15483b6a2731bac38287070cfa17cc37b5131874a1a0c898513790a644d642287baa2670cc41d15131874e17e437b512f8dd61ff43ff873b0e66210442986f50be61c02592c6eb164944b6376817d074d44ae3e4912990a2213a893c12f06e5449615483b4964b2c9435a87010c962eca891c43308cd) (ReplayFast.packedGroup 6 0x1b400e807b04ca491c40f83dd07c2224240fc06d00f60074132881f114e22ac447862f0d5249241dd923e903f207c40e88d6903f193435891c310ae20bc40f88bf24920eec83848bf91a222fc12c8d42a4930104021914ea0e3470c42b882f103e1ac432688ed04b2350c83f83c911a123b647b86a920e1219e433806d00f600741329247008a167c82286bd23b6411c2a183cf07fa31cc10782030dd2420447688a71122225445588a3113e1aa4909c3370d72131c2fa48eda10201b403e801f08c601ec00e82650dd21bf447689b1124626744bf86a921bf0cdc26388f98d7617d2476d08104b223e44765081808200fc1dd81be91f30f3483f48ed919a2324228908e8dfb1ba447b88f911e623b4473862f0d52192424883bf053a1bf2822c06d00f600741328043008a242445d89b9138a0ffc49783d90afe192435c8259210241141df829d0b22479490985ac90cf01e403b886721be1af482383f90461219e86f86bd208e010402188670fea223a433c06d00f6007413292470082010c92487f511ae09647f783f9044e219a924c04100861fd445f50df8082010c3fa88e28f731e64022859f00da007403d8265248e1ee486f9248a25744ac20f52498dfe01e41a4807b07360ffc35583c3248a41c41c590d6a1bf01e41a4807b07361aac1e190df114e2244455862f07ba48fa86fc3c30d560f84838838b0796433a838c8f711f218bc91f5043938a0f64197838b0afe192435c825920860e142e387b10b5a1f4441047b980da01ec00e8265248e01e41a4839b0f3210944a387b912120ffc45d89c507b241c23dcc6bd208e0f3c1fe8c7300da01f400f846300f20d2403d839b0f722244455889f11360e2c22890de8f730f0c35586e90df22104924885111f2248c3dc924b853a479237cc6e90df149264238841107621443d687b92266239c35c8259247944ce14e9132a48f177c35f8d58a3db094c18882e8a31f1bdc8c791ec8fcf20bc3f3524587c20f5c44a52438ab61c02920c84d0f9e107291fc6e9238a1bda91ac6db09d11e663dd8798a0e70d1c353507184b20e2c8384947807e010c4a3481d8082010c3fac33d07920dda3ddc03f00860c8415282d28f331fd42ef89c1116e19242e380450b3e26d42bf842520e6240c35c82590b5a206c40e881f108a20ec41787bb0f321ebc91e88e1246a22dc01f804306220ba414c829d05ae0f1c496523d865e0e2c1c2523b8c3619da91cc6a509d148de3cd87bea0e70f8483986bd13a148d601f804305a60b6414c82a9077624b48f289028feb1fd40218ccb0fea01142cf89b51a8216446b1522984e2339a630cc6100d5481e17882f9077142360358c610159422e1e5892c928f0aa44a35073879e0f844e890478ca61c6a821c043008a410c83b859120e5356632885be98e715a48ed47f5808a167c4da807900ee006c036842518e6274435e91db0ca61b7438d85250fea22241188227120605146ac81370a5a262a7a1cbe10f91356602180451eaa3d3c2c88f428feb150c2bf806d003a007c021804500f601f42b483fb134e262c4b9845f116e099448184c70c9e16f44e0845104b21fd48238591211531ce63989729a8715fc0218045209616b42c8908c98e7154c6398d158caa19c2639c64b0dd622dc48186b507e21c2442988450f7622dc01f80430ce2186c16b8c73077624b414e91948b3f161c2cf47e5903a20ec3f2459f8bca167a639c03f0086251e1e582d68e87089c81f44258e86109401f804518e62542212c743240e177c212862f0d5200fc02286f1128e31cc4ac4947807e01143798c73128e243c1eb91c6904b14b428c4819905e206237ec6fd104931ce6a1849d182d248632285aa8e8320e43a0806a8fdb1fb403547438d26248490385ef0c2e19dc212874318e648a465c8d590db6185c33b83211a29210e0358843048548ce354862f0afe0dd41b982410776165437b9231902e20ec4234d159a2a1bc437983ff082234d26acc693245232e42bd8d58a45f05a4045522d85e6099a914cbc716c21b823b5c83d0ed5353e8f7880299d71bc49144b6182e62d82639c62f00a2015c67586db18e6353c9164833908a20cc3484d4f9a9e128c619522d8d3a014c02b86930a3e25846ac84f11a9d31ce0298c7299d7014c378922d18e633ac1bf8d1499d70154675522d91ea23bc8da890ca45713c44b047078e0e01aa3b0c83f0ec148a62b592231a91337e03580a918c31d2c39f4c1f80aa01440298c1f18c2337c67284f5094e2582913c0f70275488e3789223244b15142a385491745488e3789221973a487e5e2854d17512e762a78553173948760b58144a42348445b483e114b148461eb9210a4370f44597521986620cdc54a5217870e2154904c83b0f591d0e30b87430ced48063568835907620d43484755907a1d522b2c56524022f0a2b2c55b0aca2e9a3a1d2070bbe17bc37886f30e86482490ac3d707ba2bba909d1ef0f7d1d0e19086f10de62da454483d317de274c3a18b2e8feb1adc27b87f50b5548461e98a888e9720fc3a552099a6a336619083fe978f05d45b0c0f10115109630b8425153f179433844259242185c5b08425136f0a4c2f786729243185c373c5ed0ce1109630b8677153e109437989b71a4e0efc490891f0dcd26de54f89b5136e1b9a5b0ca9f084a)) (q (ReplayFast.packedGroup 6 0x21c04184cd11564594243929aa53f0d342ca529d8136031a94dc4e90a3e4a660818144a52f042c94ac16902894a4e14b85f0a5230f241db51fba3f62c12947c29307354a3639f879504b50ab6185830d055a09a2945c4f70fe62002944c2af07611f0e1f687c30ffd4a1e04d80cea50b3e4c278910ea507464437b412d825a0dca394c7290ead4a0607b813d24ff1dac398527d8d8214c4370527b8136032293cc65b24ef1af438c52758a4a1b92939c48f104549c632d91d8a4df18e4313526d8c661bd292cd1910df148ce3199227245b464437a5227898e481e2478538a3f712b457d51f59c9e073471951e7844e15f28f0c2950be147762488538a38f042c0a251a78c66471a8b1c0eb0199455e2178462a11b00dc84651438dd248ca89fc6ef23f51cd61f58734a2670a3c8b145f58dd217d2898c6e9227d31ce3749130983f1adc8f04b618de24772490c62d234d21462af9142908b160492c483f80ae307a41ec6f3240d20ee37791329073012c91348378b022482418c6f118e520be02a922c905b0a4c5b04829807647d2411c6ed23cd205e0b4839a90231bac408481388ea00023f7c28f22ad0e9e37783a68b2715fc2c945ab8b0216aa122c03b0489091e01d8246848700ec121443f807a10fa21ec03d0879110601e8440815300dc05440ab806e02aa056c037015904f6025813c8277012c09d413f809604fa09cc04b0271047601c811c8173012405c40bd809202f205dc0490175030602480c0817f012405f425d809a097212fc04d04bd096e026825a824300e40904443807a110a08fc039023d046e01c811a88ab013c22a4453809e114a22bc04f08ad1c1637587048b5b16042d6474590a21d123bfc8510efd1cb6414872c8faf20a43eb478d90521e323a7c8290e9d1d6e414875a8fbf20a43f747dd90521f7a395c8390e551f5641c87d48f2720e43c9476f90721dba3b1c8390ec51f4641c87dc8f631f443d847a98fa21ea23c2c7d10f091e0e40987828c1320bc3044809905e20b23d3c83b0f4d1f6641d88168f8f1f1c3ec47fb8f8e1fea3f0c7c70fc11f4e40488228f4720243d1479590121e523c7c8090f1d1ca641f87288f2320fc3e94779907e1de2393c83d0e4d1d1e41e87908d2320dc348474590621a42035c74700d51cfe3a2806a8e7b1cfc03547318e7a01aa00bc731002d1cb639680168e5f1cbc00b472b8e56005a394c729002d1f0e3e187d110b61c223ffc56307da05f41d2868f0dd60e9c30386890c021c2442988450ffe15028e7c6eb239d0e8e37783a287531bbc1d443a58dde0e9237ac6e90de91bee37486fa8e131bac384453d8dda14f22a0c6ed0a8114e637685388a771bb429d453f8dda14fa2cac57f0b29165e2bf85968b3315fc2cc525780ae495a929c05124a54876029921c8f5b1bc43d650478de2411a6acc5891ab144963799124a3fb1bcc8fe51db8de2476a8ecc6f123b10bde14382f6a3130a148c4518b80aa462a8dfc587237d461602b9184a397014c8e551818de646028bcc28b22f1099602a826484cf0154133426980aa09a2136c05504d9118e02b846288cf015c233446180ae118222fc05708bd119602b8464a247015c891471d8de21c7238dc6f10e351c7e378871e8e331bc438c47218de21c82135c05504d50ee637983b8847f163411f44398b1610e2065c0510195033e02880ce8b8b16242e2414780a6051a0a4c05302910536029814c8297014c0a540cd80a20332063c051018d032602880c8828b014c0a245a18b0e16822d1c5870b45170e2c485c28b8316242e045bf8b1216fa2dec5890b79094602182508897011422543b18de60ec21d9c6f307650ed637983b4876f1bcc1db45a58b0e1692923c6e9248d235e02188d68b3f18d42cf47bb8c6e1eea8dec05523791c9e3938016a4d7101485a52698d7a1b7a933c09f0c4d046603581190ec21cfa932c4630b1610d435352638d4e045492e526189a6135401a525fa03615ec87f525d8c3e187405291aea0cf419c84b837f1edd496e80d90cf083642b292cc6450b59495e2198460a4ab1a5436e5253813e0322928c05100aa0c22927c5870b421b7c1478922a49b179436e52478dda1bac5ef5045a08a015c28d5213a1ca106c81f51d79d0a0b84844518f8d8214b437050df8c9a1914543507185520f2c0cc82d4a08b1b0428d851d086a11826a1c4cd09d126c62a98549174d26760b581690dc125fe34c89238dba1b7c0bb839a91db137435348d780e6009412848bf9c22128c78b48ab8a661b72451c5810c921ae412c85ac91231ba48c748678d5218bc37bc6e90ded213e2c492468f5b1af4823406d8f7601b23ccc7bd10761eb41c347038d7a470237ed05b1e2a0d5c867406d8f3201142cf84250e06251c34a858900da411c82292451a6501b6036807b237a1a542c483cf07fe0ff48ed8c730a86080c10786fd114e23dc4d8825919d11bf6840806d00f646f42c486e90d5233a437e8891112a22ac44f921311451bf637486fd04b2248c4ce90df12fd207e1dd82d68f7301040218c4119820d5c68147038f3201142cf84250f72219c40f86ff00da007403d924504ca0ffc92390890e06229c44a88ab0c5e1aa41df923e8e071c0c1df892304b2239a381c64d0dd223b435a82590e0626c4427862f23ad207e43380450b3e) (ReplayFast.packedGroup 6 0x42c90e53c3a4e24ef48ec861b0c1640040d993c1836a0b528d5c62d23554ef69de93bf8af243129dec22b044e19749de832b04de0a4c1438579045608a48729095097612fc20b804d211a440c1628e02a77b03bc07585791c063a4c25984bb27154eee044832aa7731f9c8e693b78c5a1aac1e186f6a76b184431282d0a76709ec01d804b02aa461a9cfc6bf0d4d136626c86a6a7034e7c23c938120394ec608d93af8ec61d629d6c1110d4d4eae07b811a8f431d8c3d053a9846e09429d3c52d08c51d46033806300d2090c3c787670ea24e9608e800b01514e6e0338063001a00449cd53a3a71a090a9d0c50702914e7e23d9020a73b1d34054539b81524e66993811aa72f08cc122539581f2046a9c9c83927231db49c7c76102354e363c78766a717023c9be53898e961d5a9c3c11d267a04ea9c2c34100694e0e04780bca6fb02ec9be8756a7031b54811537f81fe061409d876f0ef54df63a580aaa6f7024405481850eee1d229bcc09701ce03228f5d12917c247aa9bbc6850d1a4dd68d09373a26e0e8a9b8c2a922760f2c19e834305aa0b5c9b7c28d04a146ae8d586f4a6db0cbc1c5835aa6d7080c9b4c0f122a94d9e0e5815326ba03fc3ac876f0275307607180d91839477e02291de97f700e401b8bfaa02b43ec2bc9014a6cb14842745363a462164a344c68907454d862ba8d20a6bf03fc09c535d812602ea9adc0e301b2390285bc47908e642da9acc039007a00ec76e53578c9a0a7444853559a8a33842d48d54a6a71e3c39f45d78e7e1f4c2eb5351a4c214729a7c6b12386467441b534d822a00d29a5c29d05d5455e23f9156a69308cc12153478d562b22906d20d17914d1615483b483df1aec1ed813703de128c27d534382ce052a9a0c0e901994cfe08e933d8ec21db299dc1d71c8d4ce63d3835ca62f0f6c98b5337865e4c0299ac4ad16fd4cce8e58f56a6630abc3bf532f84fa461a099c133265b2e942568b86a6570ecc1da86990c361c6a994c0a9264f1d3c3b2532586620ef41d2532380fe0caa3fcd1870ff14c5e09b86bb25fd2d861fb8b608ff31fe4295480b8c661bea0f5c10b028d04ce5cb813310164c5c0f553218d0e17fc29c4133838204cc2b8480b90162e5e5cb84ad176d4bfe1c5832f070d4b9615792e52511202e402884b100e47c440593192611202e40292ff0382202a98fc2a9261d4bfe42c92fea63b2164425931ba3a21c142f9867d0de94c660be83d518e54c5e0be9309969212b459d4c73877e31ca95ec52525794bfe8fd92f787e620421d4c60707514b4e1e0883aa56719348e8529b854a0b5275bc2a506152c9632d83f70e412b861278376901747ec09983db0ade1c941138b99091e202c29c853d0d0205ec936884d0f9e1f9c5708ab98792299619e92d31305202e31984cd100e20143e7884b0fce49b437d8ae10d520eec360852d067a04bc97d86dd17ce16741bb477f87924602099d1fb0efe1c4c09981eb02f6260c11383db26121a0498c884d0f9e1f9c3c2cab1095a2ae20f5d2f70a7904ce11383db100e1ff43c287cf10161f9c2be8479224a05ec0f5813703d604cc09a852b0fee1d8408f8a651f5606bc75b4a6583460674765498387924bfa3bfd1fb07b6260c0bd856d0d8a47043bf8a71095a29923bfc22723f60f6c98b93090d021dfc94d884d07960aa43e783b7067a2ae43f3c3c316491dfe05b82270d8a13341e582a9076e0cf42969319109221043f3877f25654c6693686f907862ac298bc4cd0d8a200c40388050ffa1f9c3c2884b10164a6c2be80b70a4a4ace0f792b326254c56146832aa627124432784a8a5f3195c2e252e583520ee24c1d1fb25ca4be43fe880b100e1f3c3c282270afa07ac0f6852508f2012c099813701b214ac4c187f90d7a1c0c370918714f20e241898422a5cb4bdc29e880510961b148e091fb044e4a6c25692e514c94a6e3798b7312da49b43558ab9067a4a6a1d6c3ad0d4d4a6e35e84cd2536463c29686a722ba1b742c39292a6231bd43ce87048c07180c29c530f877206a41d8530d8d7a1c72985c09700694c2697b8538a60f1afc2e25305849e0de2941c63325054c0e12785a09147467445153018b021ae441a52ff867a0eca97ec73b0e094bee09784e8a5f314f429d848f098e2dfa97bc491091e2dca972c3ef25c94bd635586f8a5e71d1442052f18e821d62977c25921114bb631282d489f304dc35d84f8a5d70cdc1d252e9a27a0e92973c16b02954b9624880b70a7a07b43c28806a5c70a241354b618cb60abc5b052e18c0e150296fc33d06e544ee1e5913a9d1f3e740e58e8ea5bb059c0a252db849e4b6631c85a4a5af0aa41d852d5867a1a9a969c3b7055e10123f6c7ed09854a660959298a5a318bc35486f4a59f027406752cd85524602965c2b325930ad429052c784920b422e1c6bf0b854b1636186570e3144be89785390bee17fc37a879d0e014b0e89485390bfe1c0295ec5c70db9170e2ed85bd0b86182c32c91bf257a0992960c79d0ded4afe32c85bca57b08d42d052bb86620f0495b52b9885e117a95bc6f723d20e9295ac1c31f254ace22681310a3d4ac681a84a31c9d4abe26686a6a55b0a2c13252ab82de0e6a954c7d508854a9e8d88538a54b10f43e3806aa547120424186dca54340ec81a84f11ead4a6e360852f0112))) (q (q (ReplayFast.packedGroup 6 0xf741c5920523410bc617882fd0c4d529e10481eaa94b03e41ab811ca947120c2db925684bf013423885a90e7e1e5412f54a18076055c025847d265d527e2328467010600b4065549d899a14b4274539382a203dc0ed9392a937027417880caa57311fc95c4de3812602e26f0cde1082e10446f44de19bc210346f14cf1a93633c420d8d02a937105c20c8ceca933026c8d7536781aa4d9a640c57b1901525e30f9496997f0144037830f065530e661c8cbf1a060d6461f4d0b8af2342aa4bc2d726de0b52a4ac49d01be02b2a49c1a7036631d2a48c35502b60472a47c15128ff03dc09c522988f611cc69f4cc9a8fe48a4664548d8022090aa45c3592691312e0b08159189552263b2811aa90f039c04b80c6a90b010c01f82d6a907036ca40c09101514dbe2c3858d26dd3106100830e987352046208353187152061aa8357198151fe13e8277197551f601e803b198551ee11988429a3b16a468e47c58ec61f12a3bd4770e7951e63a0873d0e9a4e963b093a4a8ef1d840905475807200f46224c3b98763132a39c765023951c61b7945ea8df025c065544b8cbe512aa36d46d19f609cc673546d850209dc666544d89025132a35d469195615d465754698af615e46a854678af6312aa32c771027530ee2c48c51187a30ec32f8c4728c712842d48bb2a8c3034c8c3545f8b0e1634a1f545d97c21e92a2dc591194551660a9813aa8af013c0258c68a8ab161c2c6829104a1514e14882d28a771514263853aa8a30ca433b544f8fa61cfaa26c5890b161404231544b85c236caa24d1350745355e6ab857b196d511e6648c5106ae343aa22cd0f083633eaa21ccbf0b22341aa20c17701160a4c14782d2a5471a54951543f851e0942a1ecc97191a0d5c61a543b996e344c20d8cfea873351c6a884f118d950de14b839aa7d7021c04285f0a2d7012c7198c331862013c0268e8d1cbe45ac2db85bb0dba1b7c28393eaa86b08ec1a35433a30649d631c9148a2d7013472f804f1d1a30cc618927504d200bc11d850f22d605229d0c16b274149d60278e8d0112021493a8e910a0e118c0188148a4eb013472f8289051649d228bc4cd09a20522287c50f0a2e1a9a8b5c087010a45aaa18c28904d128d635586a9146950be1a182b307614ab62e292ad0b7950b636686a6a857014c0288222a853131c2a054278d6a4682a12c3b7041e1012a11c6510bbe19c2a10c20f0ae1507e3ad877ca83b1acc263912ea5074a0c9135191a5821c0233dc4c7232119e633d860b0cf1307e2c08c1ea837059c0a351918dea46448ee5419a1661034854424584fa0912a0bc551044e505609b8f52a82705a40a552438d66490a9c2c63905a90aae15382ab270950468f8885b2341503e1ee91a08f3f0a0406e80a906361d2c3cf51e78a96479aa06d1a10c020e8aa05c6c70b7950262ec86510ce1476632991d8a80f121c2255405a3ba500e402884b0df550067a1841ca7ff08d413252c98d4a4f7496483b6a7fb167427453fb849e18e416849218c7e15244908700a7f30d040918372a7ef0b6416a8249055600d29fac6970dc54fce35583c10ded4c0e31c9302a7e31b3c35353ef85ce096a9f6c35704854fae0b486d327d305249f3c10f021a1a9a9f2c0130016128c05d84530ebb1f843ae53e3a79e1cc29f0c0f702394c1e98385f0a7bf0cfc1cd53dd86860acc1db53db81b600dc0ac81210eca1d3c8c3800301554f3e3b587470272096c0e082db018d4cce06d8037009603dc3834f99809e012c7cc52138cae1c826d9c73f0f460c6a38fc3e107a60f6457845cd9b661c7c81f85cd218a484c5b8c57b223d17365b88089010619749ee4245809a00ec11985cd04ba1d1c3c387310b9e09125b8cdb30e3e2dc496286bd24f2119488d903f0456197425d857b097e447c90990c509c24ccc88b8e03085202b49e4c43d24d31f1c3a95213971a1b6c909471f96e21c7c18a927927911c7e25984bb1b66197438f857924d14cce07793daa4d34004077927924d11c7e2608db316e24f3c38f85791b8a4ccc7275323810a4c8a9bec1390022096a999c08f26fa07040ef81e526663ec29eed27906551c7e075865d0e3e49a61958293052a49a238fc65b05f21c7a9e7cdb3278315e48004db38d7a36cc07880ed0e32186c30593c09b671af438e93cf02ea08c40e081f503f607fc6d953db86560a4c9ecc2950dbd4f5e3ab874b015136ce25984c1097606cc0da81af1b6639fc70c8e3d1af638cc07c8151012202ac3a687490ec61ddc9eb4db3a7b24e2c6d953d9a6ba024c3ac87570ec61d2c3bc80ab1b5a37bc6cb80ff02a24f5e08e83bd03054f3e93c865d27aa49c49e753d586560a4c14a86e4a7a7120c23253d18cb60fec38f53cfa18a15d486147698f8e1da29e6c15d27294f2e0d78efea7934f242a2854d14d94f2653b854714d54f1e3e4841ea78706c41694b8d8cbe44822e6c03b0b9a17245c65271862a4ef25b8cb71062a49c49dec4b3097629725b8c4c1096612ec93893c3258a4ef48ec861b0c1619745b880f1036a06cc19593c5851a0b5a5b8c65d207e15d425f903b278a0cac1378293052a0a34143901120823f7c7f78233009a2dc40ad8ed5037606e416b4b7180761cf43c482450b922dc29e2c0ef01d6371472780ad011e1d243aa80bb0382077c0f28fb11eae) (ReplayFast.packedGroup 6 0x572635b8834a8030a7418a9401074508fe19f823eab8f195c36185be847f0a9c11f55c58c22189416b55c3808600fc16755bf83a6398a4ecd5bf13fa0f4c4ec55c182260652adfc3d507be29626acc6c71ab156f61ec8420ab77067c16b4f4b9ea207947244e459c8a3d2c0f29016ab7310647124e7b8862125a712ce7b1f12074c7124e7b839e072c73d4e739ce640347a481e51c8539ce7398f8103a6388aadbce991da2079470555b59b8235a40f28d98ab671f141e252cd878e4b32ad8c1d31c4156be1fb95ad855e0ed2864c6c10a394266864909908324012096d295025a0512ad5c6430cc156a635f85beab4f0fd4ac953ad88f64eb2ad2cb2f07b22a22ad1c05708ba00d2ad0c28904cd567e2e48beea13b427420784111ff5427684e84132015088602980510441140e281921d0a45567601680c8ab37276c1ec89f2ab330f74a1352a7855e0fd41dc5243a486131c2ad92a710a5565e31b8676ab2b0a7419b82590f5f0e14174879b0f5d47b6328867523da3562963c2a7258d564e1579180ab23040c0a3558f8d6a44a45f091a10c024792ac6c62f0d521652a99c6432a65562e01a80572ac908fe124823eab1310141ff95878316561619e913aab0718dcac0c2a905a155fe1df829d10ce47a48f2557d877e1bdc4208be107ae1ad48f28601258155ee32a82a5064218dc183918305a155a642086012ad155e615286370c4d44fe2b1817d23a21c1430085ff0d0e44fa969c48308bd4b0696091a08acf4fcc8f492d283df159c0f747f7852e1fdaabbc6212aed14ae0ae852aa9d70554a75425f84ee097a65fc073197d4e7e2c4939ea80b151ca02526580ae499239ac64d0e6944ce0219132a8231ad4a085571877a55c2934c47324d154ce3169532a28f075c8a3550f81b2543aa5dc09329754f9606c93e4a667054c99953778bf64dda3e1c5630f85559632b9578a84f18fca1344ff82d613faab0c1572ac155260ad9548a94b056ca52551381b2544aa5ec0d92979530606c94c0a91709c4a4549b78c6e26da9c5c0d327154fb613d93ec8267150c09952f78aae4bdaab1c6c32ac955460b59562a6cb0a44aa84127824e4d92a6cc0e729b1532614794c8a987121ca61534984e24d22a4bc60d292d307e3238c1ea81318d4a04538381a64e0a9adc0e526b5211635888449073054441c48378d6220da418c6c5106120be143882ea7ff0a149ff516b809245aaa37c0e728dd484e3619212884b183c2125189846a46228c2c47f230950461f39411232955e636192acaaef044c0518194aaeb0ef418a95709ce7072c0e78e72aae70f0c18a9241276d54f61a0953caae30f4ca0094acaadf0c8494d556da3e2213437c51db8d7a476aab5c22f045a022aab4cbe10745559e2f985f926e955962b49212a4070a4c90155638a12052227fc4ff029149a606f849d088649a4056556189e203fc09e555f8112021c132802f0291557602581570e814e5e13b8591272d526e07580cb2936499aaadc6bf0b7955660348061015a49a421f5557801e02f2aaac2b10606499aaa9c4a503ca02faaa8c59d04a1553e0b18740aa9b18dc33a554b807a1f543a0800908794e6e075929c8ea34e6c3a8554986ae0482aa3c2e11bc555160e28de2aa87182c30d82d0aa831d8c9ca553f81460284313553d867e00d2a2ed45d06b954ee3629046a3b71c8c8ed52d58de64b52a9cc65b07f61c6aa9bd13b22ea54d60c7818d235d54ce18a8660aa63287450b8559144954bea978ba30ac22f12a97c5670aba2ea28a3d4b901fe451a186c7550ed602ec0058138860b0c3430d830485d7190c175552d90b64742a95d1af085e1a9c1a18034aa53212440c8598aa4f06143bb875ea8ff03dca3f54db88e610a425094daa75705449d555258a26051aa91c6350b415486042808104614e8e9d1811ca9d70e54a758138a75b513c2e9411382264eb2a8fc08f01a602aaa8ec42929e1546e119825aaa3300f42399186aa2f10a4235843caa2b12040455513812652f2a88c03701c6054c025873d0e96520aa87c1dd297954360fe8230aa1708049bc5507812252ca630c09101be3184a5953c9893a4f24a5947fb8ff6541a16cc489271d0b3e167861305b14d960148023003600bc9b255098da21a9a9fec06b0f8e11028a3d14702714e3e0ba94ae8fef1b6c9fe82508a5714ac9c787f6aa0f13c429555058b6a09a2a81c48308c5540693a8250a9ff0d2408e54fd811e02a2a7dc17501d253e61008230a9ef196c8fc9431060d52ce06f94b2a9eb07c40a254f3812202aaa78c46d08a553be0ba80e9046153b60ba8230a9d71edc3b9547f82a24e44a3f54e985120e6aa73c0d3093a12949c554e583e207aaa71c0e903e649eaa70c08f01a602eaa6fc6cb27cd1eb639187aca9bb120422f54db89ea114aa6cd37907ea51baa6bc29122c95356446888b0115534e00d80230115534611b8346a99f0d8c35354c5841253129d2c74b27495336218844aa9971b0435f8462a9930d8c1285459839e5162a63c1592729531628294b0a987167422554c1894a074c05d54bf85ce02e2a5ec4a3017552ee0eb82e1017152e60eb935c8e0f00e438354b78072057423c8706a96b082c94e54b3893a02aaa28c63728a152c60b581eaa95f00fc076808aa95b0ef41e9883aa9570fec13254a98d6a)) (q (ReplayFast.packedGroup 6 0x206e02b95148e73193c19b83d10d7609648cc881b104244d439c87b12496467e8cf919a9a9f12444118d4f23315b1611387e48d171bb4a02868b2bc9555e03587410fc21d64aab845487cb19241f248918c9a2242b19c1c51d0146768e1919d1089466635b9198abe715fcb1951b987a642d22c0c0eb06550e8626386ef2b920e842c0468d8dde1bdc42488412be65aea342c57f0c5e46e443345f58d1619fc342868d0be955f6b628840a6e71aa4abe489191225b5c3419372adaf468433e8890adab18b437b56d3900a216440391f12d7d0f961f2924b04b248dc17442b386860acc1dc56d19cf2404c0e58f86acb33e340e58e7ea333191c8cc47e587b61f9a2d7c5af0fca12a2ab4c68f0d0e1a041df83d72ace5964ab486f6ad9f010c0208374a43f062c948472ba44a487a02cc7630e56016408e56cd9cee3e140e59010ad970134a3d56c989061182ab7c6372add5b1e85d859120a12ea62aa8ba8ad8b44a48e452c38ffa4b0ab61c17b157107b60be81ecad830f7440856bf87ae1a22b5ec79d23a11a268e887050c021a22b5dc29d2bc95ae60438230ad6f1ad4384533f81ee054499f56b58f1a1ed2b59d32323e54d2e2ae92268b9f0c5432186e90c5615fc1df83d3053a219c4248841109a1e6c404860917c21f3c8cd934b2b560e9c20e842104ee036424f85cf26ba057c97855d1aba2200ab58c6b52c415abe1df9356a633212c98c466b8cd6189ab51c4912d45513e3298a9e8bab513c2ea56ad8902118ab55c6c10dc54c760d784e8a45b18cc343867d245a481a5a3d1a5263a1c1440286872ccd2ce65a38b38953f18d454f4b47895a2d1a56ac63715a95706a9f95c0ad534c9c9d556a782165a9604d8194ad47192c92148278a9e1acc41356a18ab248caa07c6b5281d5a7e266852d0a3955ce1c59572ad3b1af4390547b84e251ea9bec76f0f264df2b4dc08f01715a660a581450d824f9ab4bc485008a01440759202ad2b0f2caf55693868a0ee2b48c41321ad5a3e0ae80f902315a36396877d030557ae157818b2bd557de0978376a63f4c7cafb913aad170f2409792dead13131c2ac91dcad0b171c918d58d24624b42155c3cd025e4b6cb428ae1088e0aaab43c0f70e0d4fee1528321079a4fea3ffc4c711f10fb61f687fe936f0c9c4db45818dda16028eac6f323a9554e06c9552aa1f024ca8754bb81ae52eaa0ec54928394f9623693e4ac2b18d4b0a45af8d6216bab0cc6c52c3113fe08784fea99308dca6453e3809a4f8aa95c0572a555a1631c83cd025e4b6c12782d715c2111c058953cad0705643835681813e39eab07c6c32c1d1c7638c916d0e394e1e07b9386acff4b6c5eb567d853a0e8ab3dd3ab1e2959e6904940cacef48c437a567586425532982c12f260959ce217844a875344d48d883a89883080c6204d158c6e3452b0ac6512c2959c62a4931087530ea42a0566f8afe18c4377864d053a18225b7c4b309762dbab32c4bb154d2d962a991ce8abf59942af8b64acdb461428f513f88fa1d023ffc7ff226e44fab35c2a50caa0c8418356698caa0c22b33c549240d5996325855f0e11588619b83e72c41598e1528308acc30adc16186268b834ae42e0565f8bc21b1c328965d88b616f22c2c58506721d129c2c2a92709596e0b28148acb3559c960565797c220eaa05c6592815595632886c70bb216f2b29c6190611594631686f4ac9f0a4c8bd52f38afe4bcc968564d80a6014410c5339a672211a4dbc28f2a8626dab25c08101860ab2301c847108220d43fe8602ac934f9c0a6564782d20522b22c2a527f5590e145826aa6eb0fac326829d26e9590641a88010a71579624895e4ac7f15b438e563d8c360b52b1dc635229158e631b82d2ac6f18dc16a45af8c8a16bab0ec3c12c3958d619892f327e558ce3158608ac63582c045562f81d20322aa3c0d72a8d58b611b86a6ac57105c81656298d8a1a9a868d09d21a10d9e1b386a6ac4f010c0208376ab230594ac8562587c2587ab11cff51ee2072c73146eb8d321c82348c6eb0d215886ab3957cabe31bbc89a95f0ac3f19348d04b6596ca4772a06c7bd28191a469bb8691106a47c4a06c85528194dde3029376ac3b55b441d51d58caa4752abcc6552af146ee241851a8b03160424891baac371bc432d91d4a777020c9dd56198ad21c72b0bc18b0ad957c6af88832ac2b176433a5289867a0f24944561384321c4c10d55d981ee0544aec5611ab464ab2944c3f72511583e32b85bcab570c54ad555ff8d8a196caff560d8ad21c82affc5692bfd582e02280430b4958261fc8982ac0f1b1428c5605844e0f6c20f560387f247f2b00c65b2bff0fec39055fd8df257ee3d4884cabf3195420255f7831610124c1c18b130557d6188867491f30efc37483d1066e23e2af9cbe12be3181434683a28e4f1c9c3a455ef8f221faa21fc591087d57b651283db16394a4619e9290abd70fd41da55e984824db2af3c6990dc557963278608abab4d740af95d4abc70e2c1ae55e180aa015c2e255df862a190c1d3934b038a1082aeec1c326fd576e0448266abb34cfc09c55d781f20472aeac47b25e157262c095c88e5f1e543975073806200cc83955d384920dc21d3c3d3053a0e9aae8d1ef183d573e1e892eaab9b125c31351bb8c8e46ea80cc41508364062ae5c3d32149) (ReplayFast.packedGroup 6 0x50945b45255878654da638c63d0cc1317e62f8c710b5231a266bd6850ce92fbe1b686a3224d271694c8d62903f16242c682db04da27141ff8cd704b22fbc2c4858d05b609b44e283ff19ae161c12c8be52afe207a4e2c6a3227616242c682db04da0db44e28cd119ae10141d581f519aa105c64749c585b616244e38259138a54d26b1cc6506fe335240fcb3904b2296a395c08701120e6a339c6a92d410db6339836d2e5e1cac3518589103e2fbc2708d63010e022423f93550af6353427381b522b535366a68ca69ac70db468ec5870b16112a40fc36d09c21cac92a836d0b12461440f4cc588f611e46aa481f8e4a33146b183110526207c68e867306da0e242c3858b2a520e6c043844aaa5354a435183bb2e4e0dda40fc5870ce60db41c4861f0c1a162c22580870736207ca94c5890b0e2f94594861f24820f3c1e8877f1671358e3958d578c2a183433a4cc5ae5e1cac9aa8cc50e4a3474b97872b0ce60db430a86a30c1a19d41498d63010e139c8ad81b51aad358e022882d1aaf15ec6a6cc8f0b5232ca662c7250e5618543068cc5052619d2662c72b0e4a34741b68045198a18543068675105a15ec6534cc58ce6331401d972f19ba01343958d4b08fa33241b686a3010e0e6c1a484e722b6311c0de81a9181631fc06f968e9a3b0db42c3858b00ea112a4ddcd4d1ac519ce1b684e10ce61cac92a4673851e1b64a2f836b04820db421d972f0e56185430685890e4a0e6433989b913a62fbc597971308fe19d49aa8321151209641ec8cd70aea355c67149b98c5e1aa4a9492d08ce7161c147945f06d60db4b97872b0b1226ec5f28be92e2626e423f8d1d1a450db6b7e836d06d6517a1b6d6fd07760e242c3867316465cac08b836d15ae0cbc5f486ab2bfa0d72acfc47708fa34e2339d7212dfa19cc56e92a38d425c6256ec16f2dd119ceacf972f19765cccb9685a90b122ca4395860d2546185414986732dfa0eec1c486a117de18bc35486d9072e13a456e81172e2d5cce04497318b12162c230572f8b121634a18572d9a6e164466257218e56183495186150ce15bf630f860d2e5605bca3896fd07360a4c16856fdadfa5c82b95d6fd2e4554de47183bf2a6d5bf6951872b0c2a183436c86709a9b33a42d48d4cab3f1cac6b186d92b3e187c306828f05260b4435096fcae27183430f94850c2a022c194954cab3f1a84274816f25f60e6a4e3c90d138e096445e4d1d9a3a3352951c72b25461c946b152a38b0e4a8ca2f836f06d616248a980430e561a54351869b0e4a527445592652b3e2f9c5f88b9917ba2f3c3549712ab3f1624acf8d2519d235341df85a9138e509459c559f8b0e1624acf52a38e4a4a8ab8bc32f26714a8eb8b85890b1a0a4c134872b0b0e162c6b18d41199633a42c88be50b5235349518460ae2f1cac2c38d631a82332c67f85910cbe2f9a0c9c191032646bab64c61f0d461834add83b6a84b187c3519716a6d70f444974d578c3e1a8ca1283fe8e575cac36b86db0b12163414b82690c2a187c9b58307061e03ac39591551aad1cae30a861f0d2a1a84b648d5718821464395572583fe45529b5d72f0dae1b6c6ab972502e647cc9b5972d0e555cbeb9586d70db616242c6829704d2185430f970b1aae4554620972f0e571cac6af572bae661b5c36d82972e620e6cb9b97352e565ce652583db13b55cd6b9b9733235a5cd438f51ad8c3e1a8c2c6858b1176292c45e83d114b646b41dc57378dae34ccb99c6d70db60a5c30f83ff2e661012b9ac61f052e1b6c36b9733ae62487c1cd573182e6355ab97c6d70db6355cb96c6950d42080c0fd851cae571b5c30f877f0e3e34cab94c3c3077e2a92b93c03f0162048c8d757258c2a183433a86d70ced54de30a861d0d46183455288e52a6d5c8e35084e8ae431a8497d571f86d60b529a6c28b04cd3426350861f0d4618342c6858b05a606dc05881a52699308e60d8c23082e309267bcd09083633dc2d48ccc9a1333442d48d08a8b716242c5850708c51756078970c84bf0a0ca3e945b02be32ec026825f198a038c2d485d484bf16441198d3701c6097a65dccbb0b22336ab8ed535077126e62c389bb1372185430e86a30c1a0efca9b8b62ae3701b4b8cc6d909d149069208866ae2f54d41db545ba8b63232b8ac1ab032e4972acfd59f17d15c4e2a29232a9af0a44a6b8489260d59deb3b8592ae230cc41e0835aae1f01f403a86950d421a8c34d81af033a498ab86c1fb04615c2e2c385892e13020c04085f0ad9316242c596c8a88b511465956ff8d465bfab83c10324b95c166788c9b192e105464957039966197c64957019a4a344c20b8cb6adff04bc1ba56fd837613a2b7dc6e109124782a4cc10b29315be634a85870b120a2cb7bc6e12cbb12242f84cf39a0a33cc20d8c9e8bc31784b2e56f58c26186c33956f38c5a46d2b78c3e1062a42d2b77c6390bb6168299cd3390ded5bb629686dcadd70efc37d56e986da0e6ab73c5ed0bde022ab72d11b09463a4ab71c6c5099a5b5a488c91112295b868f18b38a40f46c439992070d0249b2488c4ad12211b0e32b86c32bc15b7e2ef955aa9af010ca6b56dd89024e84283803108bd5b6e2a7854917815b6635a83dd24795b5e02980570a4554564b8896d0069140e34c8502a33305c408185050291208620c841321e1)))) (q (q (q (ReplayFast.packedGroup 6 0x9d4026828d05824dbc6048349072a1ed46a0803701e20cac337922901be461a12fcb2d0f0e053c0af81551946319c029810316ce097a3c3c78718e22a2413a804d19d20b0460480370e7a1cc43a5874704b600340544ce9809a330ca3e8233251931c65448b2d008209d4026861d0c3e0dfc1bd8c671a52014c0819299235e31c40e08211040e02946518c2918fa0b040af8ce91bc651f49784a898b0e16242348d41151248a2674c0d501b630a4604821105f2025c06880c6965b0e245f78b2d06fe319c6228cc306ae056ca3a804d0f0e3504a3d85870b1211a46748a891a7d33a6234959f08e23306a2d8d369847059cb864bef8d460afc1b9936e965b31140ad8275198608cc1ab825b0e8e1ecc1ca411981ee0462594c34926de330c1ab8c228f0f09d45948cc304662cb467a8bef0f0e328c3a3882b04b6319c1bd81670baa34a2638c37f06f6319c6948c6582ce07ec0a2478797de328c3c38b29198608cc9a493ed18470d4c62281ad1a352fbe20b80db1a360b146044b6783f247ca594cb2919ea2cb607080dd082a328c60481b11a352ca61c486a3057e0b049b78d1b18120dcc20b840901a6328c6948c2902da07fc8f94a89852a19bc2f84a3d82b20472485d72f1476341c20d8cf4905709d41bf825a903f06248d7479587ba28f21b6c5890b1a0b6c173826d19b5097e020971483271a54b7c86de8247048c12f83cf06da16242c6881f0f2a5ce4415819304d228ec040808504623354b82419384be0f3c30a861f103e1e54b9c830f120e048c0c9836d0d460f6c2e5888b13d60ee41c5949918c60e0466849078c2a187c41e4795903e097c1e786150c3e46b43ca883d80a20154187482b8c2a187c2c4915326de0c1a3cac25f032620ac9b5881f079e46b4091836d0c2a187c2c483d1154a2da41e1838b1a061e54183830b19da454c2098d0903f2325a415c25f079e187c3519192903f064c1ec825e8247064c12f83d90246097c1e791ad2e711ee629686e28247097c1e786150c3e16240919153060e0c843928a888f2b161c5b18b690d5218bc2c48b3906220c845b385c90c7a198441596d482470db435183752d9e064c12f83cf0c2a187c3ca805514760c2c8bb83b902451e561b686a306ea5b3c0c9825f079e185430f8307061e01448bb883d0247048c8d780c50b970f6c1e889fe83271e542e58193103e292a3cac5cb0326319452545cb8c2a18342e585891652161c591836d04be1e542e4867516591e56687840f19f5172e12f83cf0c2a187c49883071496064e484890d04be0f3c30f86a30e3e0f7c1dc819313e5097e2c387b916462cbc3ca85cb04be49542e3886710922064ac6824106da3494a1d861f0c1a4f0a3cac7b9121224341dd8c23165d172e12f8d250f722cbc12f836d0d2a1b7c12f85c70b0e1ee459186a90c5e0afc51d8311120e242c1b68d331a26332c674886704f608cc424884d10321f3c2c9842108e6057c071873f0f2a096c16d83cb07fd097e2c487b91652161c591825f0b8e172c1dd8b2f0c5e219c424880917de0c443378c7116592fbe30f860d0b0e1ee45918b2f04be171c2e583bb10ce212440c958d048233022e5c25f0f722cbc2e385891652161c59186a9246209045f783110cde2cb431e91aa84bf355c12f87b912122434a1287b9165e161c591862f0d521bd442687cf06da162459485c9165a2bc41df8d171ac60ffc1908cf084bf1ee42c48b290b0e2c8c6ab85c9165a2cbc34a836d0dc6162c1dd8867109a1f3c6b1825f22a60afc4e28cf684bf1ee46ab8b2f0f721624594858716461724596869506da1b8c1dd8867109a1f3c6b182250b961854306858b0cea0c4451d924109c2271412f4d638c2a1834afa84209aaf1ee459787b90b0e2c8c6ab83bb10ce212440c958d048206ec2c38b2306da1a8ca239143152d355e3dc8909121a348c611c3bf284a2bc25f7c61f0c1a0b423dccbef18461ee4632c32115130db4541c6950b0e1624b7d86de947716242c6828704d1207e19087248f731ee4611881f0b0e1c9451d82bf06da5bfa51dc31107760c845418a8914760e2c9204c238f720db430a86a10c3e1a8c2c6858b17de49446328d5726aa358c6118401274e0c2410580c5042200d40928114a74f10041b6858922a624c4a2281fb1a114d5630a860d0b8e31ec92a4d57ad9e238a632cc6524aa1c946328d56a4ab0db434a86de98cb171c6118c64a2ef01042c6858b0136041401a4d638c2a187c18389311a5d34160be854b25d1335630f860d198306f41694c7b8cea1c92632c3490f722fbc1c5861f0c2a49441b6860d1a0a343c200945512620b4c184803f042234225f7cbef18470f2c3dc4bef903e1ee41b683ff1a0a0e2c1e68a3a938b12049d349318b121634472c28b04d11ee640f88e51a2e0db4681893117de27143dc9424938b0db44e28d031262238ca1249c58d46187c1db8d0312621624b67837106e6064c8a989c497df2fbc6b18c6506da340c49885890b1a10040e0820703f6084463d97051936308c049882f01aa335405c87590f1645dc9b79349198145de35196cf06e20dcc16097069ac70db4681861f0c1a16242c6837f19aa45dc1344bef86da0e2c681493180a601546b148e586da161c5f7925511ae239461c89d307825b24498525597de49544e88ae3077a) (ReplayFast.packedGroup 6 0x2cb45fc4c19ae5e13b2603c0f90e0d2e7614b91de965b3014a388c0692630714a8944ed809e013466e42c584de46f466440fb858a031c27080fb126206cc0d78d1d010e022423f8cc501d2014402286950c2a16342c58c47046200d40ff81f904020314a2b872109da46f45968ce3173a35446368d5b1a56313413b8381006e037c0ae928081f70b1407d80c7008a1a5430a861d0c3e1a8c0ce81b3036a34746228c19014a30941db80750106021cb878c2b235e08c40fd81fd0286309c6168721073e48942508b4298fb01c4118493198ce031a162c0c7126203ec60d85870b16501c27382c498eb0f5c59c42c5996611ec61a82c51802037c64d8c7502b6057464b9697195531d663e8c8d1a2e323c119804d196609f401d80450e7a1d8464f939518e9327e68b8c8f01d601442c6858b0136526401a8c5901ea4f8c1c08ce9193d326e1628c7d0c3e183416942c5986a0b140ad815d192e1b6465542c580a2162c2c68045012e00d407a8c35196631f4646827d194e03946498d17191e08cc9d18c35191a0d641628c9a994f32cc63e8c8d04fa11ec65380510b1616340228097006a03d43838c34994f161c2c5804f194e11fc2254c7d98fa1a5427086e298fb32cc23d85870b160a3ca2f947106920dac61a803909c232ac0ae8c7d0582112c649847f292603941408ca7009e5a3a63ec03908f6187c3068c0105aa037c9d2837b1a12323a498c0fb196e24c40634c4780a21a84351823118fa07e408a49318b0e162c2258083010e30c430a8695046208040fc8719165a357a07dc0c701f6311c0638589230a129449880b50b0e162c0d9844b2e1e020c043950c994705449c34c7d903e08c2634cc0b094e303a623c589230a128c65340fb818e162407d8c47230a329a40fc187103d311e06381af0366311462380d90b0e162c605808f089612146a2815d033a31fc9949394988b16248c24bf38d2a1b8a5dac16d04612eae0a8968693734554905823081fb11bcaa740fb988a031c2268c670b0e16242c6858b0896022407d80fd175503ee2c3858b018e1134622844b0112139c61a84e118ce32cc6558bf301b201242c4858d01f62ed407ec2691a9903ee0ae803908da1aa496889b9108e09f4a5b806b002603f407d87e108aa5724a784c678b0e162ca034c45818e02d406c861f0b0e18342c581b309c206d422580872e1e0b548f981c103fa2e7404780a9271252f2614c27d0e0d30260768c2297eb18bc354923e973b30342ba8c0e965b048c34a86a10b1246142919225173924c62518d4690871aa4317967689db50e442184ed09de31a2421cd4509ea31aa1b6c16729c90b8e141918684bf1204a2d40c7818e3114020825f06da210c49882e302ca040c0d181b924ba084c0a249318d2a1a8402980570a3d241e07f813a908714b41b6c0c7188a0db4ac882e28d0b04bca4b42e398ce031c62281a3035e31f465182e30d090db612f80c7188a010430e861f06da014c0b2810303fa529c10a8213235e328c69480a5036e103468d436d98ce0db44218c7c86db097c0638c450082041416e8189041e46bc6148d2900aa241c66d836d0702224a421c25f018e3114020861f0d4605ec42181ab035a08041018d1b076e34a41cf812512224972485c0512615210e65181c10d0b03fc0638c45037606e468d8c090122520c3a687490f161ddc0c183bd082e242c6838cdb28e24d2466142e3818e31140e181cb18fa0b74614425f818e31142718d3b018e311469c857704bd0b76028917684bf06bc65140c7818e33dc683811704fe09ec67a8bef1985031e67b8d0702b6031c63380f705ba3024171811d0eca097c3c68b2c85c733dc683835706aa330c1658d1a85bb031c63380f7009633dc683815b022e00e45fa86150b0e183406f825f023a0d241ab835519862fbc8c1945519ea336c69f92290cea0dfc32f908d163e36cc595849b05c60b74342425f81ee012c67b8d0702b600e42c4858b0ebe1d943b5918708d248a42368d3708c613ac09e837f1262336a063ccf71a0e056c01c8cc11a061d94063825f1852012439e87891086330c1ab948d0239210e0638cc119ee341c0ad825f1852340c3b281170d46210c1a48373023a03e40d48c7c908733dc08b8bef19ea0124683815b0072161c8c1945519b6512c69f425f818e340c3b28cc100a633dc683815b0072161c12f8cf51086330c021949918fa03e408e834906aa460ca2a8d1b19b634fc165837b18121d2c67d48439a061d940638cc119ee341c0ad803906ae047400280111085097e0298cf71a0e056c08b8bef19860d5ca52811d18fa03d46789498818f33dc683815b01a2039406c80df01c633d46148c091946097c04b81f919b60bd40634d038f1a340c596c0e501b22cb467a8c2919b6345e1438d0985ea46f2681ccc119ee341c0ad80390d2a461c0278d371a06120424186e29a0700e46608cf71a0e056c8c3804f2e6234da660c46908f211b46608d3899f7024406e80a899ef350408b92a299e301e4102814499d30be4a5a4c7182e64a3a5b3c761298d28f607c8a3c965b039406f80e319ea302465181b10582346ca458cc2965307e41184a8981be1cf21bdc04d04ee1cf212fc0f104be0dfc1bd8c67184634a212fc25f198608cc13a8b29072a5ad4121478782ea1b8a12fc25f05b6)) (q (ReplayFast.packedGroup 6 0x21bcacc88530e664edc468881d2dd6247a437c04500864b62099c043008a4b64099480f80962eaa3ddc6bf0bbe1b7217fc7bb05fe4b4448142ff85fe214c96889a7008a0104a4e898b236249cc4a842ff80320114020949d05fe203a435c6a924d9203eb6080188f770114020949d108244a400c880f11e21eec41388fc901f006435a80450082527442091290f760f7438291a3130a156c4d04647891e490a30cc5530c96464200dc043008a18d42d240198032256400c89ab0032274400c8045008252744c99273100a212c00d863310165bac407892e8bcf15fc900401b80320114020949d1326222c00d8079028e01dc11882270ade160448441338f7626ca00cc6bd02660fecb0087ad003225cc4e484af12a1006600c89650966268200cc6190a860114020949d0bce191c407881d00311866314862f0c5a582c4d940198036006400e801f10d61aac30c95150cf6261230cc6ab0c3212cc4af4619a5061862435c8c9119a218e2639404901f0eecaf54647808a244c49389170c5a19ec35586a911864b6c48f45e7877e179c30cc935127a2524263862d2809179e31996eb10821ff491384bb130904ce30c8543026621ec0228041293a21dc4448133008601142f392d125b221fa2f3c1330bcd186609980450082527443b887b0d7a476c592888310d622242a283bf0c5a1bec2f3c8410ffa489c43745bb83be075c7a945af9c96076c70e44f99fae0d6480141338b5e179c35e8b250a86470439183f7008a0104a4e92e502661a942748525044e13e425d895089f301e403b81c1046213e42dd83db11e513e62be880f101a1fcc90384f911d5179e0228041293a1af42d791c10e46262c4c28227251223349db884d0f9e1f9447845af808a0104a4e81c100f201dc11885af0e46179c48b892d124e18b400d8019032a246c84086fb10821ff4939890e8bcf16bc03c8077038208c40228041293a006c00c819507aa089c2dd817d0a963eac3898fae8b77006c03c81c1028e25ec47981370b021c4c7a645b99f564cec7a645afa4f20114020949d038215b22c0c55128290c0e04780d327ae5a6a17fc5530a9e257a130c05500a2189430c830e847318d42f39630813b08e46d4809d009a3d9c7cc86370c720c0c7d1858105fe09844a54581813a18e47cc96731f2a3e640268f67013a18dc31c83031f4608e46d48261093a252a11cc239009251bc71743038516120c2db85f085ff11fc24e8f9484730124717804d1ece0c047c782f51eee08e42058f8884c70e7c0c14239809238bc0268f6706023e3c17a8f77079a104c2078f531f0205cca74419188fe59ca04ec0491c5e01347b38f9918de31b404e808301d6064417f83010606030c7c786272946495c7d18675242609848fd89cd07e622120c8c0491c5e027407380eb010201347b3826527fe08e4169409d809238bc0268f671f3231bc0c8809c84c3160432f8f76813b032c016802b013a027c2dc95db08c106460248e2f009a3d9c7cc8c6f18da0bfc17a8301060655547bb8f8f0c4e0324a518fa30cbe19d47cc8433091a011c431896f04c216bc8918263242623fc01a89cd07ce24a40c88345254d16be024804d009e116caff89bd139a191c2d7426190c610cc023925708be16ec13082632426022c9a895a311fe27340ba83e7043a064449445818cba01347b380491c5e0bd41438580981700dc024946097ff4fb49c694a497fb462c75b826497f30f8c1ea8a5a97ef0364a8c49c589b61a9a485c0e501b23082031c06301c627140d580d91836049448549c580c6069c03180e30d421a8c08a890b138a036460d49c58366018a485c03f0b1a162c48542dd99ce0dfc687406381be018a091c0c70876164465d944306fe3172031c0e31802048c03182011901018e0318c0b0d2a1a842c4858b05ba303c34a86a30d36162493284810aea303216ec9c50a39048e0718c01035e1a84063843b00c6302c0918c0f289a13a2091c0631816038c60080d10d2a1a842a1812329da1472091c0c708761a5435086a30d361624932848109d1018e5fe80c70d2a1a84226842905ba2fe407b8c6b0a8613d4291812317fe31a45fb81e5094e018a634c0d124f52ffe09184f5018e10a45ff81db00c6151c50c412389ea150c0638429089a038c60086950c2a07040318c6917ee07fc390855302453236063843b2e4531ae16e80e31802303c06c8bf7040231ac063843b0d4205d42744c6b81c63004068823085bb2ff416e84f518d6303a640c0d917ed0b76063842917fa03645fb82dd17fe03fc6358c0f0942076c0314c6b81b22fdc0718c0102da0344a7c40fb89de04ea031c05f00c603ea625c0c708765cb42d48cba81f704ec3b887dd08a5031e06384e101f5311e06d94c7188b4c9ca794c2588da461a5f9c471230d03ee0638c6717e603ec6128d5504ee5cbc6704c2da8da0b046644c278c3e183465e971f28bd2cb60758ce881f730940638cc501f61624a348c27181a2cb48ab851309ce31ac9999466965b2fcc1c48c27165a30946068cc51832351407d80c728d2038c2c3858b0896139c0438c4b28ce1cf40359333180e1d2c3f0870718d632040058013294e02ac27584ad29e1309e07d80c701c62fcc66285870b16139c6259467089611fc60c8c07034e3202612c57b01f52cb601c803b006e) (ReplayFast.packedGroup 6 0x649014bff803254aa5fbc01928812f8e00c93f6978f00649654bab80324b225a3c01926a12c9600c9260942300649314437803210da4e8c019178d20b600c882c8a43006429049cd803245ba4e4c01922c900d600c80348117006404549c1803218dc9fb49bd832e066c4de80ed03ea2704ab78404938307d44da89bd0e4651424dec1f5033626f44e087230d7a455436f49c183ea066c200915525bd26f600c81f5137a5b9c1cc817506e64b7c34c84010e461b824dec1f518f926d632995f88147028c24b49b38032509496a49ab8de258a24d3c26b25c60a2c37249a180324b2c35292c9076205ec1e792fc93271a8434b869d2c911bd62fc86012d7a1bd24c5c65b0cae099a4c2d1f503c607447ab497b82aa04e233dc5450cf5016601c8058921f013c48748cd919a4ffa07ec04f01f9140e352850292e700ecb65496f8a922d1a4b6c6ed2d7524b6354892c9137013c44d496580922fda4afc62f26e5256635597108b970f742e5495181d25c924a5c15127c1252607c9490928f0a2ca82401f8902007a4a2c2712a3524f606a95448bc319442f0493581a65a6a04ec04b013924be1f495de925b1ba497946038dda180a493c6ab2c39247e37695e492370f74ac7461d8c3a55da48bc055197d244e2a4912e8e6b1ad439a401d8032122414a8bc6801f1274aa5874d0156000c007801c921f038c6124909893a21fa481c1e502a203dc27a845328c923fe80d8411219d23f6399913506624fcc2fc83a291ef0064ac283c7025e063c8a782490a4123ce36092ae91e355f493648eb8032187cb8e48e780ae014c360852d2351238e360851e91c307440e68e2e91a301c40378230919b454c2ef8d14919308cc5ff4147842a051a462c09301aa07243af87550eee4d742a381849187141497348bf8d9a4f9a45dc0e922a922de0b481451163052c28a93e6914f11b423c8dfa913f154c2a38a24913711c42d247dd838604ea229c75b0fba02ec0078452913310a42358440912b0a240b7889186ca0e6a447c473007a038c0af873c911700dc0698730904b13343608824910b3c5c78c8e111dd63a8c45f8f1b03ca16a450848838d9a044a43fc0db29e521ee239847b222921be01c80371b01207636096ec8feb18dc16a82cf0c36090466b47cd8f9a408c20790108f9b106cb4846af82d25a622e4c207252d169601d932e87cb0d041bb407d82ce042ca7a407b82ae04ea03cc5f70df501de3fe8be117d901b600c808b24064f62022ce4309464022021c6350bca1682020c01900a648ba00fc507274200c4231401d807a127423992a48037182c30d82d68033006c021801900ee01ec195801f00d9006e00d806d00f201dc022807b00fa4b6c00e8be2803f0f34ae1401d803a007c00d892f003222ecabf8908803f2074036401d80362744036804525b6007402189c8803b006445b83150cba006403b807b0656006c4e886bd136a197400c801d00f601f41f285f10cae4ab4020801f008a01f4a4e845e87cb240c03d8019003a099445b801b13a2571c4e085c904b241b2036c3e5126a01b4259894887cb12b403684bb12d90bfe0e881e31e8d01b600d806d0086238a036c0450b3e006c00c807900ee007403d807d04ca0e6c427806d008624248218be280db006400d88bb00871c8c31b806c807f0a741f2401b85fe169400c8077008601ec00d832b0d5e414200dc01b0b4a272418a803e85ff006c2d289c9007e0c54357801b0b4a272401f801900ee0104021804500f60cac1f08eff0fea23841ac8357083a21bc3e689b5101218acb6382fe8feb006403b807b0b4a0cac01f801b13925bc437f881d07fd1abe2d286ff0e49198619893748b4b169400d95c30c6e0c4403694850cde1984154892c8cc300fc326801b0032010400e804300f60fac33088e106f209944818389109e1ad4aca89c08cc300fc14e83eb0c9a006c19883bd295a4dd43df86af0d621e6c8f689c08b4b00fc326801b0776169414e94111205169600d908a807f006445b801b803200fc00d8841225222648e488ea803700fc00d965125a21aac022894525b6231201fc4bb0037006400d88b10c9a00fc0208045293a261432389a080370104021801b0fea006c02292db0c6e00fc31980190b4a198444a891f0c9a0f8435492c10d6a239a330c03f0c66006492283cd008a4b6c00c94850cc20a6444888a68b4b010402180450776589c1bc86a52e35006e01f86330b4a006c44196af0c6e21ec1dd948505520f0c461487b9106006c01f86330dee210443d887e91071aa435588848037169400c888f0036229c1e18867108244a4441801900820114359949d113d16961eb863700320f844a388948acf1acc2a79190807f00642d289490c6e226446283e10036251431780191132193401f80430ace243c15482d307860c44a5488ea91131944b6f45a58032010c02289490c6e169444c894507c21aa4317888907760f1c9ab890e9113492433083bf121d221600d88d091074684325889a90ff44a400c92450c9a474443f829d077e47aa43fc553122521ee31b894690ef0964b6c479d8f3a5942330c0410086570c1bc83110712490231fc6b5077e588217fc63f0cc104ce35f85df1245006617f8019008a23dc2cf88eb097623f200cc2ff0266010c022801925b226d200cc0190c5a))) (q (q (ReplayFast.packedGroup 6 0xd4626286ab11f22c7219ac6030df104b600b834d0666137426684d10d4a131419a89d317362f1c1a88bdf24e62004597924706be2b8c1e4921f025a28ac2b7941686bf0cbc2f38be90b3e12ec5f8433586660d7c5c58b1d0c660cd437d884d0f9e26bc35288f722762b440c5838b2c0a289219ac9af07860cd21afc3330d4a0d7c23a84fb111911d6352847509f7062c89d44df8c66500c939447586be005c2a28333141248cc35588f713d50d7e00b85450666137426681c1044e15bc4c9835f06a2160481f8aff0e4a48cc2cf86a916450d7e0e0806f00e22434118858086a306d40ce8baa866b23dc5684017866613345898333099a2f145c1848f132e26444ca8bd1069a491c26b84dd09be13141a88ac706be211c42087fd0a7e05ec69f8b55066a161419b817f030220d42bf85830e5a005c3b287c7023e310c624847508810cd6354833486bf18cc26689972dd623dc5aa4351891e18cc2668997098a1aac197835117964c0440088470a7e1bdc0bd83bb07822eac5aa4351865e24b45e485db24e90d3e10f8223045a05221a6c333099a0d3c1a68bc50d762c721a7cbd10d762cba1a6c4cd06660d345c186bb15fd0d36266922524590cd696d8bc8866713342b2867d06660cd43598aa914ee2afa19ac3330aca19f426e84cd0d4a0cd455f8aab0a9e18cc1a68ac90d524b449888841079e44a4380864d14664b94547895f15390d362cf84bb15990cd626284cd09ba159433e83330a92244c354834d12420cd4561859f15810d3626292c3108213744638aad0b3e2ac431686fb077626846534335898a15942a492c31082244c35484dd0cfa0ccc35286330c8e24848d286fb0c9a1c141dd83cf066a2b4cabd8a34866b167c51b92e5154247dc54943338aca491c26b84dd099a1a5c35284c506660cd435886b3069a15249168b7d13362dea1a6cbbf13362ef219ac6ab12260cd42a7834b069a49b4423884122521c042fd8835065e2c642cf8b14869b2e142cf8b8686971e7441343358d56244c5bc8bbd24da167c4208bc10ffa44a48d1834b07ce0cd2199c5650d56133435284c525a221048948333104e0d34489892d06620d2a1a6c4c5099a159496888410ffa44a419988270d6a0cd619a8b0a8667159433e924709ae137426684cf09be1a5c35284c506661ad43598b0b25a221043fe8335acce2bd2199d2d1108244a442387f30b1e1aac489892d065e0cc419986e307120d2c2a791e3066a1c0431d8b170b7a16fc226918309f60d342b781c128fe0f0c7878f130b223b6a1a6c34f069a0d44788434f9dbe0d3c82c4335a5a22104894854f23c618bc3559311125a0cbc48988470fe61e9c1dd81bd036a06a419a835f0ace18ec58b85bd089a13eca3f81c103b207342b78fae869728645a74335866a18bc35583510e4e164478f8ecd1b1a0d2c75c47279b2a3c9475e8ed30697036c2bb937b038e4c42199c92d066a0cc419992d11092206466e88470c5e1aac2e39231108633041a8834b1a7206f40da81a90e4e0f2c5ac47278bbe540c69d8f231b2e3b5475f804f0852036ca4080910e4d34ee36b8ec70af63c1269ccf150dae3c02660d29f0bcd266e2cf85db1a7519f62b284cd098a266c33e86b50d662bd493688410ffa599c5854a778a9248b24cdc56514ee133426f86a5079a2b844cd8841225233042a7920d14322c2c4af8b4e99831c14b6083cf07ae4b34574499b8d4a137c1e68ae125a2266c5c288f70c665bac5ab4a778d4a137c262854912261aa41e68ae11982214c8d2873b236205ec29c85ff14ed33062a48ce92d820f3c1eb92cd15d529de570913b19822cda2b2c4cd0aca34e45c48b8114ee2014b448b749a7f0f245d54d3b8e4a1b7269cc4c514ee2014b3384ad174d34de124837698eb0f348934a77899a216453b88592d822c4253bc6b30e0a1c048f183cf0c761a9453b90df25ca31d253bc3cf0d2e1a94af09215178e4c3a50cca7714324bdc5854a7783164a9cb128a7680b30f5c8d091372649002610a9298800f0a4c14782ce800b0a1c020914508b6557a001c009000e00140018059273934ae1b8833f04c934a607b94909a3b034ca404d1b806e03748c34d0980965584237927e9a0f037ca794d0387ba44acb6048fd878223f267bc5ff0bf6590200ac007002a4ff267ac0ff03ae0612678c5870d4d33a62a489450e0a4744402932099c707f4ac84ce1840647ca4a2c94510b2212c2a4931a928b21642a491d110b215243258811160d24be35f852d08ba147c104882490771a3c1d2468d87a60efc346472f87a60efc1d34639a9c2023c9eb460988423d0c41d45f5809a1cbc4a2449f878e5614154833d15c218e412795ba874f17d414e86e90c5a190c18a86fb10922104426879b101218245f087cf05d60ba4ad583a7125e108420e80d9093e09dcaea4cdd807600f4655c62f1955336e35e86e099af17949814cc59b5a38042788dfc99870a3c1cd4cc1877e0f5c8d08853226a32fe3998cbd8df21a0c8984cbb879226ca659c3d32801157e1ee855e99571aa42cc4ca787860efc54c4c9f81fe07640c14c9b86fe5762640c16918fb07ecb4c481fa9160d643c687651295006600c881e98db0064a124c6b80325b9a634c0192ad5206e00c881a855700641554c5d80325842612c0192b15306e00c953c981b) (ReplayFast.packedGroup 6 0x11e4658810302ca3fac02692990382084472585b502c64034b23928f06ca23ca2dac0df0e621d043aa874d29c212b405542e185c2084494c42e18fa2068c0818165028a070417085751c923fec6df8fad094a33ec9c494e085c300243e8935b28d6068c1708165020605140e08149206e37046588ffd1f5e392c23c8045009233ec3a687490e821d540b195132062403444a850e85c31f4408181bb0b6a4a540e088b10aea37047f58ffd05c2392a458ce491ff636fc7f482e185c20c0a2dac5b50aea1fbe8068ffd082a405a2dacffb202a10548054009807200dc00485b503f61fbc94c803d006e00e460484e11b191fbe3e88c091b211f460fd92988b6b002401b803d0b6a1f4427281b91b7d1f460dc8dbc8b6b002401c8ecf007a00e42708ecc801300e42ba85b518ca00248af8ed1042a15c22eac0b10069002601b81b9001237022dac03d018e00dc01c81030baa059c0fd8c0917f6364c2da82308bab040c01e80c70072457c61b8ed127ce085428a85728b6b085403f88b0821f01340248e3e808b15ec2ba826f008a00bc2ea8d450b6a0e2413a828304fe043c8bf81091a8d043e01787d10212043c7f747d1805e3f846498c95128e4f9a087c10d021e00bc36487d11922323c9f347d1821209a464a939e8b6b0434087810b0b6a1f447f190111a9a351c3648d548fa308541378169102e1f4438986d708023f4c3f78a648fa305a465b8cb92d3116d610a802f04de04241348589199a09e43e886930b6a22dc8bf47d1805e09a42c48cbb005e462c13482152826144c3e885bc999b08547f88c95116d1f4601782690b12043c3e886d7197732649f347d18b123f7c65c9011299e44ca2eac10d021e042c01785d504de09a40fd915d227610022eac1670baa07ec086810f04de014c3e8941312a2205c3608cbb22da10041fe89ab0c3e0c223e8c1670baa07ec66687d1199e09cc669907519a222c2667c1fb02ce17546a08ccd19de33b436493e6999b09d413f8ccd20d6333c458404598ca01126a0cd411aa20a0413990769aa3350483282772141350613a828304fe41b23e8d07904e6428a022c5750af635042758d45042a144c94a8d51028a01148bf82f32296583c202404584a601842bd83cf08f2356c8089009229a355c2d38ff104f23f5c9ff82db0602390c02284570fa21d6405e9383012636e40d38fa89ab701842bd847904f609fc6ad81091aae08d47ef4d5b9ff23f549ff915305b60c042d38e410946115c3e88759017a4e0c0498db7034e3e9a6abc66f05e64c8a6a8c215252a35426aac2751932325c3534d519aaa09d46a890109aab3fbc6a8c7130ae1353613b82831fc5351e7f68275201d351681f8d471a8a3fac13b86d72079351e6a6900d0dae40f413e82811a8d35066a0814d042a591c8068d451a9b09ec13f8d479fb63ff411a81089a8b403413a8fea9a8307eca0d499388e6023c9e447698ed22262286c50d132534fe02484a308da555a69dc81b09124afa69cc6c70a3d16e62dc81dd038e076470e45b98b7207140e18e268b7716bc2dd81c3039238ba2d7cd390b7616ba69cce351e5e07947d74b239d863fac7f38b231fc934ae0ff9340920711b4250890299bb5aa40544cc182b61c1a591c46b164531263058c429647129c5914c438e32080c38d4bf19cda128c85e4be9adca12942508e8c979711cc0074a6b973e0c545354bc9898e4a2cb444bc582fa1ff45f092e122592efe391944e977b4b148fc820f07f92eee35591a6970f161c9374b7d900e2d561e991f12cf9228e45191c8965f1acc2a787049647034c48144558946543c3ae84548143026c050830a962700e4a3c4b0d81d20804ace845e95c7015411d8a6f04ca0c7c2f1808a8ea71f843a94ac785ea526a17bc23505ee121c2ce94cd2cc12b0607b9458957f117c95c8aa1899e13a254bc4f101ee14aa374c6e92c6918261e983bd0c112a4e9ff828b1a5516ee0e285ba94ef38dc7d381cb1e65190e015864294df08ec1344a3782b6057c74c4a359f4a0e0484a4a2586620cdc54b4a198d6a1ac43598b0c935f03ac04549a18876501c06390728f330cdc35a879925d5190e01483468c830154145808a8c7b190c320863d14dd266ea4e81911049265e2a4854f157d26565688545158d264617a907e92431b04b4f4913a612243625d88f989662cc2463cfbb0cbe3f42413c8270aae54ba446c1e71e8120f636091bb0db920d6309860b107920ce35a8384904f54c42ab85530a9e282a400d22524411e762a985490aae2832393c59108ee175a380caf1065e2a92247c48f2cdd1bb62fb86810a7119f64a288052ccd191e35583c12d6118ee9a18f928bf70cc41de83a28b0b06748004583a30a581a2c0c43b018d159e03f839a8acb0f6c19786ed098e04dc41987ab25fd14fe95685bf032248d21afc35f04c913ee222853309d10d7e144828b0dbd0d468df8264869b0f7435a83bf066e246cab3833590825baa199c6bd208e47e4b7b86de802f0ccc00b812d973612b45dd401786a204b400b834d0666137426283350a8a13ec1df84df172218bc1af44fb967e2d8c23ac6a924650d7e199801706a2131426f940516ed0cd62a292db066a5ca426f4335967e329c55a86ab06620cd21a8c12d002e0d3419984dd098a2f7c5ae835115a22c7419b892d2cfd)) (q (ReplayFast.packedGroup 6 0x1bc429140bd81ba02f2458c04f17e520fe3718c011056537c12d482b9b3236f43edc477101d1e1e08581488e8f07347084011879a0042291d4df029100460088523201e106486645238022406228ec761111d116e7c584171ea9096e371853502cb14b40a440118022096c0da812f1e1205940d98f831bca037466e808f012239d4a718fbc84b706d412d8011025e0de49ff81b308b60c0428e93ab0eca1d3c18c84151bda53f473e451d882a3c4a22dc12f033a14749d587650e9e103c22d451d881e3c6a22dcdf519f63f1212dc011036a096a201cdab19f63cfa12dc12f02ca10547c5416582ce01549fc8379028a0524142915327fe08bca05845b01150046b458311025e0d246a0816500223c2483b93ab0ebe1d943aa874f04b6435420183fd08020b6c28e81b10336379467d8fbc8a3b04bc78493ab0ebe1d54893869921ce1c4c871851d01d2554c73a451d8f0e08c2201c1f503fe3ef4a5d8e74802305941888d410692055400893ab0ece1edc18c8415080614661bf8394880741f40d8819b1ba63ecc0488cdc802305940aa83111a825a2c0978eed06fe0c5418c840f082a3c6c7898f2d0362066c6ca8ebd012202a43a6876f0f264df400881db0e263ca2008c37f02aa10041ff81c105b604e4008882a84b74eac3af874707020b7caec825b03b200347de81991bca037466e4165825e05946288c531e123ab40b3840f18fa3c6a0b2d68b069214640b284028a330c641a4840f02b61054090875f0eca1d543a7851d0a323e2c0d8819b1b56520479f451982ce14640fd86bd0f72052a28ed68b0a3a3da47c885230801147628e81fb080114760b390871a6234bc28e96988c434ebc08f45bd82ce03a45944523838207d40ff8f3f2a8e38c228cc1670de2421c69785190a3b07040fc81f11d06551c7e24519829605143628341255d100e6878d1121aa3e0c0b381fb0802052c0a286c527cd05962058319219a06c40cd8de51f7a02f6a4080f90e9a1d8c08f409d9da6203c7aa4009817a15e400480bd189e15ec2718d52801302f404e88b1001215e42bd86d91aa5002605e80090af23432004c009244602f40ac857b1aa6100c0de81a91822321407c93991212138469e4009817a002427585790af6354c2838c6f02ca100e20b8d2082cb03dc0ac81a9190a4e443ee40bd8012027445886f10d3e32c40b280bd0806037c60181a7037206f436c8c77186e32741b98c9912920d543af876b0a3213ac283883918b514664cb8994817b027405e8cb0880732c42018c5b0a0e488a201c7db080611cc28e4403901e138c61b414390724cf49d540bd8aae2ea2004c0bd0d261a7437884031002148c0b596d709d6050c04e88b10de615e465484a10a3218843ed85bd0db232640ad8c37001206ec0d18ca1193a31dc1cf87fb969a15245a147db8daa1b6465a8283193116f625085790b7918860688c1d01be03940458c03192a178618e946e8b7b11b402787310fb6547428ec4e11949146637889630a9225da201c0bd013a22c46588d49009e11b436c8d0d02be1b546ae828301c6138c2708c4f1a7a301c0078c85034e30420a1c533017b027434e86930a32488c658857b1aa5027634e86930c2e050c2f0809d00ea020c043808908d24c7423f91df19d616f4911804f1aa635740ce81b3035e32146088c4f01f2037c0ae870704fa09dc663915319c902760a186f11002147437887250c2e050c2f086210c1e19d42f785df0dae1a746a98cf91a1a11e4072827f02c602f40b3816d013a31bc62784e90072455c03587fb19d502f667c8d0d04fe039437886f3107e022ca5780e9182230bc01b808f08ca01243988ceb0eaa128ca5e80bd03820b6c17284031a5920fe37886230c2e1bcc028802300de494411883ff033a0d3a310c6f10d2603c4392866f0dc605cc4e6882d109e014c02b8ceb244620fc6a98d5d18de16a427889808bc314cc2f0851d0d26185c36a86d91aba343431088f300a6015402b95e118de33946a485a906fe23ea479c9d117f5188628e86f10e4a0c9c5fd45e18286488a28ec1430de220046b04143828606d49b0852d1a3d11668c2931c82870674479851d0d3a1a4cb6b8c0918ca050c63083bb0de2188c30b860f0e4a19d42f794af05a9050e1dd851d0d3a1a4cb6b86f10d3e188c31080f10e4a47cc6358c7b03f2050c044852f17d617843718459251e456c8a9823f0582029401a4c65981223cc28e869d0d265b5c3788c650e4a31ec2978beb08fe4c7263dc0f1064e022a632d29918c21a7434996d70de2185c30787250cea17bc6344c618de2185c3078c6518f5302663081b30a3a47cc6044c618a3a1a7434996d7036608bc630808b18ca14bc36e4c658d3a1a4c24484830a3131861dd86230c1e4f14604c3bb0c46183c16a4bfb8de2185c30787250daa19d228ec69d0d26059c0ba851c97531bc4532c54b1751251e5ae83d1163923ce349969e916332e42bc8d608fa311cc630475d88e610a49e442e18206596a004c4e3001105966588575195900260dc8008808b128ca89875d2a3900263e8810302ca00242ba8dbf028a07041088e4929ce139c81340098fa23704a3581a31f5e024406f8cb105c2040c0b28009021205240a2823b038208442878e4b206202a49c49512801300243e8903728d6068c7d78091008a) (q (ReplayFast.packedGroup 6 0x3f416c82970da21b6c01883cd03660b3c1b1824f049202949ff853f099e13442668017125e01d40418be3189226e2497c5f1157e559229fd2fb0b02121c0c88c5a814b06740d982a505aa182c306860f0c2249443538521002e02944a894f680630b6400886db0da203f4097865d00621a9426784d1125e13741e692db06ee092463e8c85037e14fc0c788f7184a01d4949453f899a14fc29081890e39321616c80310d4a04bc1e68377002203f436d892f18fa4ffc0d389632b0a14fa63ec4cd0da254e42b6927898a7371476a8cdd1ead24be00b8030880715ac4008c5280630b6400886db0da20e6497d8c6700621bc447683410806185cb03851f0ad2051230bc487085e06442ed84608807004416c86d10db64bec633812f00621bc4476833f06c24b54243829701fa0c4432e8403157e55942f882ab0a7f0c5445c8897077e497a201c6d10db64bec63386f111da0d84a6783990cb60b3c15280b324a22e72018c01105b21b4436d92fb18ce121c09780fd0cba100c01888e70a7e06fc15592931336501c49785708a7f0b641cc8011052e1b6c97d84870166022a018c0fd05b2004436886db25f6319c20192d5090e04bc1cc83110cba00c41ff8c7d059e1674a67824927fe4a4c30b853e98fb4bec2438297025e069c0598041173a2724b26856f104e314e88d8f2b1f4a447c32cc46d152d100e097834906c206f40d488ed18ae32e460b8c8b01c2100c51e40318da21b6c97d8c6725aa121c0978399052e0c44b229293280e19640188c53011531d63528c7485b30f3416c4c7790ce1aa49b14c5b8c2e4c1a5fec6590be10b660088bfd091203f4188812f0cba449c9fc83790d320a4429a918f0292316c98285f118fa022c16c80d118ed31f6af0860b0c3606cc16a471d8ada1c7263bc0e918df319420a8f151bde3e345f98e7e98cb3c2c7c28de717e639da4c9c8011325316e07e8c0186223002629c0b3037e03cc04d80c30329264e88b911b1d26380c21489928cb31964af04c01a4b6106420a901097fb03f45d4c6e10d3231d207ec0110dae03f247dd53f0a4103f61e680fc857b0ac4933830881fb004436a865d002204bc1bc91270d4a0a4419f86a30d321a7c9fc968b057a0c441a492fb090e1674a6181910be2009c0168ba900fe1c94ab2865705b64c1c60081952d3206fc0748bfd0e2603f4629831711f605740a88f7e98a709fc0ad88fa9803030c1fd8bfc9753121c32e85f10322022c0a787252aca195c16d93070ea231a40ce81670a3e15b4b4e830101fa0c5c47dc1210eca1d3c0728ba9082a23ea5d4c0e51752012c07b880f296e11b487b4ba99b4233ec79b40fd81ca03f45d484151e0e15d47824ba99d6a3c440ed8ba891f723ec02580f7101e52dc23690dc91f73cd467d8d9e81fb3a7c6be8ea91d4e300413f803701fa1d323a8c1bf02f206541049600857b004436b82bc859b092429040af815e306a05ec6d501790af61e680110daa197400880bd825e0de489386a50d3e0a4435192fb0b3a121ca6685f1057a0b3431386570e490046188812f11f600444638c5b0cbe0d2470280bd1e59100e3b2874f2901004632f8751002223ec09783490cba039462d86d90a2e31bc62987650e9e31942018317101d160697d85810d4d31be0728d951d7a3ab4792803719f6012c0ab84790e960c5c39e45178e4a1bc435e83970db205cc28b8c7b25f605140a4822f03fa30dc4124c6588f212e46ff8d071f95145e0b9851698b706cc3a84c3780ae11fc0454c1d81622ca247dc19d0ea30c44097834911f645843a888c718fa23ec637475191f600440978c1d0cbe45841a48c6506d61d4260ec8fb034a31923a8c0e11c0a3cb40ac831700062c4c3a89062982329bc8a9837697f71bc40a4870d27cd23ee47d86d9002123ee188812f069230dc47d916118ca06a464248fb91f630dc008812f06922fec0df836b183a197c0728c111da530761a4865f18ee314c3b2874f0af637fca418fca97f71974008872511f630dc09781a918b645f432f834901ca3b4c5fd809d183a014404d917306c6454c11a852122b9316e1a4865f01c2316c62987650e9e12ec2bd80ad1bfd23ee61b8011062204bc1a4865d0b06458447d8c85918e31f632f8e051e5a28f43b2874f290523ee32f80110352197461b88fb0b0705a409787250de2160c0df83610d7a31ec0a492af0b02527263dc1270b024f9a63bc57b1e49160e0b487870b92042c266814525f60824ab18582986f30dc637c1bd18cb197c47d4c378cbe0044097865d037a1c943788c6500a605a461b84cd0d8a4bec21d80c713564f9c0a285692c0e11fc2178c1b015e2734ae3918498cb0394632917d062e0272632c57b083243f261bc16902920d04093843b018e30da630c20d2d49316e20c8f12965301545944c538242252c0ae8f9e989f0e5c0454c378e4a1b3437888ec985f01247154c1d9b860374608413d81ee04f2608cfdd1eaa370c13c8751101d3026238880e980758040654c019d2e33ec6be4bfb9eaa39346e180d717e7023c66e4beba07a40e47aa8e4d09de07946514ba99c1e0c0c6c44b29983600d411a83769367074c0e58eaa932f05740a88f50932b054c0b08ea89303072c0e88ea292ef0654a1785211365258e11f80b10a4123ee82084192209004632f801091e7) (ReplayFast.packedGroup 6 0xcac8f9881b0a5a14cc36989af2a7215ac4c946d1817e06740d981b509c2004409786d10f0e1eda479ce9d1d66075c70647b7a15a428c85d8eff1bbe3eec4a480df093a31123c3c6d1017e06d4893869927f25a2c0ce81b309c2004409783490daa14b4299825b0f0e1edc51b8c9511e61d943a78965290252547db496581d225948a84a379dfa36147788ef71d3a11ec65249659bba0a0c63e48f382ea08c404581c100a2015464c8c9a8f6f05d406882310116070406f805519351e1e32e86d50e4a0de40ba8349010209bc14282310382326c06f87871dfa3bc477b8e9d08f605540074787838205d41a4865d192a1d94648874f11e608040ff9601277a244c06583d3011a52cc85746d1817e06d4893869909c204bc32e80f1193a0cac96d86d109122ff400e46d18cba02fc0da812f06f2449c34c8c9d0dbe1c942998cd2817f1384008812f069202fc36c86db0da21edc0978011017e1b6c36c86d11dfe0d24800815902421d8401c80b30f0e25948638d4520dd25960bb853313991e1e07190008da30f3409786d1037e327427080bf0db61b640bb84d70a5a14cc3698787135e242441f89651b2e315c51b8c55299d28de7968f211dc616449344965879a32740bb89af12ca0d240ac81210eca1d3c36986d9111e305c60a94ce92cb0d241e68c9d02ee26bc36d815902421d943a7876100721b644b28e05292a44624b2c47b22d61cf42d285d11b9a49a483046d1825e0f3464e865d09c202fc36d86d902ee0d240d380b30582465c40d837726b20f9416d8699257e29bc296853300da05244d780470da225947968eaf1dc63bbc07181530489259665d815902421d7c3b287610eaa28dc0718964946f3a5449e8fd092cb16941bd904a8da33b547ef8fef2036207c7ab40bf89c24b6c1e68011025e0d2432e968b224e4fe41bc8699049a02fc24486d50be214b4905814912ca1b4477f8c950eca1d3c6ef9495214e58ac84d46d18daa12241e681a701661b44320808b22ce24443619589215a3eec1cf90b492cb0b044d7890918ca20fc4b284171e2925960af81210eca1d3c69e888fa92a02a40478e88907f393c6e2808f18a50e566978bbc817f0f3400880bf199e02fc1e6812f06f20934893869927f25a2c2708011069214cc29a825b072a223c0df4395834e02cc368808b26b6352402380551a820e5477884b9882e3bca1cacc9502b20e543b29519213502fe1e6812f06f2093489386990d3e4fe4b4584e106920b040df80bf0972038c41f8f0b1b2e3cb46888f20907f056409087650e9e34f4a4a90db2c5643d225ccdc51daa037c69040bf8cba1c942998535121226bc12d883f017e316c3a384b91e123c0c23d92690ba2003a25cc2e308e6003c14184171e250b8e20b8f0e817f056409087650e9e02fc00180a9015a5254005808f09723a1c38382831ce102fe0ac81210ec200e405f93ff05c637946a28dd085c7056409087650072259417149af80a226ba4b2c47302b204843b08765007202fc9ff89651b56374c13a880e92cb11cc1bd828312ca35aa171cda51bf2012c23d82e2907f40cc6868a37107e1d943a7949520563d3c656900692130344614805101151ede77f900102b204843b287d70e9e377c000d0c7217611ec24e800129651d9e7dd8ddf121242ea1cac15902421d9c3db8395082e419a447cc491a3e32d4447809b18c2065410585792831223e62480f3111d32d677e8d851de2344477b488f8cba1c9429685330a6a223c1378d4118430154045488f8692056409087650e9e1d8444788f32a3e12e460548f3984223cc65a488f9baa35b46eb8049111d347e6248ff720663fc4762917f1a3e36da6a4cff71fe23b147f9917f1f4e39040ad894912ca1d926a2c47b06f534f66f784171bcd34c664781209a5f54e432d95c09a4340cc82090111b8a40b41418d1f82b6003a658c4b309764e2a62dcd87082e36223edc2830fb502fe0ac81210ebe1d5405f81c1032a02341798d791aca32c46b742f3839653040e88da90e26368a05fc15902421d7c3aa82db0966378405f82f318b528de9d58121146e3d22647c75f0eca1d543a78c8f270520fe6e18db9050620fa688c15f050611dc0074d0da0663b1c74c8d811da63b34652c155194933e634c86de99df0e04a3f4ceb8976311a2d7c2270b5d2a5e6b28d77152e35d2672c15d02a2369a669c17501e20cac4e891f3056e196c02a8c412c01333e80090ad082e428a666cd851bb6367454b8dd8998f1d3c25d80aa997711ec236911c996b39ac53b8e20993736146ef8d9d1b9e1b6464d8dd4996311ec656c283101d32a69d5812102ba3dd2310cdaf1ada36146ec80f901261884a5e4ca58506003a64ec28d05260de264ccc95192239647108c9b1cc132569d5812102b63db2648c75f0eca1d543a794e1191f12bca8f4c8b872e1b8a642cd8518fb35b46ee8d9d01b229da62dcd6b1ade326c6b24c4981c6037c6db4c2981c630a2500c4bb09662802614c0df01b235a2612cfb11c9e075c7ab4abf9ffe3d1c53bc47b101d26060e581cf1cd124be07b847b18511d1e0af81531d3d1b4602880e7011516ee2dd8a768b733fec7208db71d8a3d1c7ff917108fa034c40742d993021d1c70340fd9c823d1c0f28ffc814b16e453b4031a146400420890b4802304bc32e83110022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197400081bd0e4a1af405e83990876031c26e86f10d4e0d040d380a504322ef410f40a58876031c32e87250de21af40008013002206f405e8399034e5a6405240af80ae02ba052c0a51401047e1cc839706821c4c1fe821b00a6591c41280af986e10bc05741158cba1c94009865b2cc502f605e86e28147015c2178191183600d4125837680b72614742902303963e4a020c57916e1004e5d48293000204bc32e8041033a03c40b993690656004c02889af03f2031417a823f0a424bec222803518360452009c65d17520a4c02080f106560a9416d936903820674ac281b3036a00040978349014613a43528697099e133400b83772a72196c1fd82490a2e016c48b852108be023423482cd05e60c0c06f80a90e9a1d8c48993c90026047c7048e0f073e3842179c65d0982244c17980b90eb21d8c17e8d7f1b120e7c6c542fd99ca0482179cd671ae20e7c6b942cd8cba130448982cd060638a466e8e12859b36c46f5839f1be1028e32e8ba905260104078832b054a0b6c9b481c102e606cc0da80010876137461b80c700b60bcc05191df004e501ca61859b05ad028e16680a285e7197414980f106560b6c9b481c10d821af4400856b1d260c0c70140a38d4e305c1818c3280b704bc39286d70cb6583c1fd8c11061d01065d48293000204bc32e805b00820144075832b079a0aac17a82f9047e4cc417981bf0136148497d865d052603ac19582fd05ea0b640c8843b018e0be41ca86dd0d26598421880a2872b08fc028809b0a420ddc1f28699152e31840ca871b0a3e07044008b710f0d0bce17a8051025e21bc164896318ca4bea020c04100b62ea41498001025e197417984030c3a0cac9dd83cd15c201bcb858377037e4a4c16182490d7e0d7c29f869d002e23dc1ca461d88060bcc020805b17520004097834905b6187459184e90d2e1a8400b91c1110a0dac1618d2f037d2c8e26e8c672a11187665c8c1718ae05646988c328807016c000812f08061872571c57b1e4d23ee2bd910e880701040978ba911f60dac0df805b0806042c54bc169103a0522201c12f00b6000440e86dd0d7a1afc8ab840291f70bcc442c12f1931187627486970db90bce020805b17520a4c000865d0d321a941b0833f06c64bec36e82f30656099400d806f05560b62179c65d06c60d8434f82930732006cae28ae3054a2e1c16cc48703224c1a020c05b17520a4c000812f0cba03bc8cb886f01620aec164869f0d321a8c35292fb059a121c0208399186e147c73d84030cb6189a166c6990db9016e5d48001025e197439286cd0de2016c2c0886f19360dac0df82d900a2026c16642d98cba04bc02d886f1752326c1b581bf0e4a1bc436680010b0213441cc84cd0292137426786d705260bcc54b861d06564eec9ff824900de571c22f852111f60624388870f05b222142068f0f1e22383ca738d888c3b04bc0df86a10e4a1bc4944865b054a187448b88fa8c3b196c378861c952f30a48be8d811c163b3c7698e991d9a023c0ab8997893a52cc007874d0ba24aa2179c65d025e016c4378c291752326c1b581bf0e4a1bc436680010b0213441cc84cd0292137426786d705260d245f5832b27764ffc124806f08be148447d808d03121c3c4cb815902421d943a780a9114e2a5c0ac81210ebe1d541798a00932f30a48be8997164631d25f5c65d025e016c4378ba919360dac0df87250de21b3400085810d421b5c14992890cb62fac152865b0de2583c608830f0c3b0fec30e966097d7015c47dc6a10586092447d4b2397d609dc6da8e3f16463d1264dc12f00b632661e6837698eb203c62d80491c3921be0de82c106ed016e5d4865d0dae1b343928293000204bc352834106c20cf41b192fb18ea06fc02d8b2d18c2006c390405b825e00045d4865d0dae0d8c35292fb05261c9463a858300b621bc09780010cba2ea414987250dae1a9497d8c750af6364470a8ea9039632c2437cc2910de45f47608d811c163b3c7698e99011e09f4aae939c80b719745d482930e4a1b5c00086a525f631d4614858306c204bc0df8363067e0cf41a083490072326c9dd82652606112c64c8191005a06540e08c9d00b6173e32e93bd122612ec2598b6f0b9e2dd264ec15902421d940ac80390af6243c25f880f1f2d326e32e8ba905261c9436b80010d4a4bec63a8c290b060d8c1b0812f06920b6c65281912c1e304464c8159024232b42bd8c9b193a09c48484cad82b2048401c87650af6243c7458c8f1bf532965d486d7260532766e48c8f1ca5326e13e8277209132668be8fd3021e265c62d4c758d461bc48cb930301620aec164865b0c4e10c4a66807518353196351869f2d020bc262dc03928ed2ff663a84e8975300045fe8ba898a71a643704c27a75e24f25fec001025e197439286f10d7a1b8c1e6912706f21a8c35292fb090e167417b91e103224be25dec6f12d3215a40a44a3787ca044c1208c269327324c7628fff299e45c455f47db9d8a3f847ff8277157d1e1e76a8f571fde33bc81146d182b605640a88f488b7735346a340a5814a1c4c2dd40bf9baa36146ee8dd70fb63672000c6d10db61e1c36886d9017e06740d984e1002204bc1a48eff1bbe231c07c811f0eca1d3c3eb80008f0f1b4405f81b3036a1384097878692cb0e7c489478782ea197436c80f1193a) (ReplayFast.packedGroup 6 0xbf4807827d1fad02f62609033013a3434368882b101e0e32009c1bd034e03bc00982cd029a3a647608ec91d623b0c1198ec702aa03fc1bf8353017a146404b93cf0f650536368814c880711ec20b90f287cb022c35395af004a0d1a1cac41720ad0e360078f4e86f71e3c9cb42fd84f60a0c7ee42f3a6de0a34b169500859b0154143808a847f4ecc3da84110a323baa0a6c14d09f20d541ab8fd8829b00e409087610982203c04e837b1e89049e0938f0904fa3b62093c27b05063b82087c3531d41032e9d987b50a32105c77440bd817a3a647638ed31d823b0c087815508f616943da8518817b03640718e0a815b3e0c13e8f58814b09ec141838d1ebe029472a40a186aa0d5c7ad40619cde0734711401384de30842dd4011802200040098061014202b42de8114815b0284030865d0b7a1c94050806100260004008812f069219740568583019602f41ca40cb83520b3205ec0bd02ba04843b2874f05e615ec17e8db6817b3fec7dc8ceb1bb502b600080a10de21af463d806100a2039c04b80ad07320e5c0458149099a0532056c0010d7a06f432e80bc81430d240088013000204bc05080ad033a06cc77f8ddf1f7632a406f87650e9e0f92056c0a100260004008811481431974392806100260004008812f0cba1af405081b5033a02b47798eb3019622ec4a8960912ca3bd2065c0e900a204bc89383790dc61a9414892fb090e530c634959c815b04bc050806101d206cc35e8013000200441a48ca90eca02b445d895104025a7cb0092130196527c046812701be331a056c3490022004c0008ca9036606d435e812f224e0de437186a525f6530c21781270eca1d3c06f84bb0159028600980110002018437886bd01423124097865d047e06a416683970dae28dc221820d0416484c60884028887014404d812f0d7a06544bb914f25121c4c9ff8403815e1f6a166c12f01361af437880512d16449c9fc83790dc61a9419f8c1b18c2065414892fb029a10bc2239601059908fe1a48011002600040978061014208fa1f2c4bb29e508fe624839519521d943a7823f29020bca1cacef90af63b12179cfb90af63e9a11fc23f1b6d0286028812f037a039c04b80a107320e5c045814d099e13445948962829b04bc2c084fb18350286097912706f205e437186a5049a477c97d406180c202840ce81b300260004008812f069205348618eff1cda3eec6ef815d0242324464781c103ba0b6c935414d829a0184050819d0366004c0008011025e0d2437890c31dfe33fc7368fbb1bbe05740908c8f19220b6c0e081dd216a3204b4583fc823f047c7da81e31e65053603080a1033a004c008814d05b339b47dd81d71ef1053603080a10366004c0008011025e0d2477f8e6d1bbe32446544061814206d4000812f0cba1c94030805302ce145c89393f906f21a6435281450dc64bec117829123bd047e0ee81d71ee10186050819d00260044097811f11e6004400980a10366067408f82f3025e197400081b505b21b5c030834919521d943a7814c85fb12ec68342f39ada36740eb8dae85b304bc35e83490dc6449c1bc86a5067e0a4497d84872986167421785f12aca195c16d8eb70e26049c06f814d0e9a1d243b18755192a383474e95531df50536a4080a9011e38da093c8a71999047e32e86bd0de202840ce81b3036a004c0008011025e047c36b8061024e30f477c8d851c1a3a7477e8479006e023c0248157132e3bdc26e94cf1dae09f42da41278022004c05081b30cba00040da819d023e1b5c1a480110026000465487650e9e028435e86f1033a06cc09384dd029a35b471b95071cc9053626e83490022004c0008ca90eca1f5c3a7875f0eaa04bc05081b300c20674a7e8ddb18fa37746d78dd708f217449ae84af0885018603080df1909049e05081b50366004c000858106c60b3a08fc12f0d7a0d24371912706f21a9419f829125f6121ca61859d085e17c431095650cae0b6c75b83030e26399c2ba8e68814b072ca3f40a1800200440098115000204bc05284e9002e133426786a5024e00440098349029a1b5c1cc814905b20ddc17981bf05fa2ca49ff918901420b6c38980af1d8a047c65442fda6b61f6c85b82fd1b0a3bdc77289951dfa09dc00742fd995205643b2857b1cce43048348ddb04ee302a179c149034e584c60e935b0fb615b405742d9829a00040528127025e13a4266839902921b5c0088013037a06a41b585b9047f15ec25d8ef91f72311c6ed414d800204bc5fe80a58022004c00080a5022b430c2bd9000814b004c05280f30876031c26e8001025e197439286bd0de21a9c96a8341067e0f340df814d047e1b5c243828b11ca16dc54986410ea205e408a85b30141045638994ab022908fe35e95e719160e6461b960f182105361e6843b018e137432e87250de21af4353833f014a004c0008011025e0534182823f0dae121c1bc94c30522167421782cdaaca17c211fc0130cba000426e80a5079a10ec06387250de21af435395e7299e0b3a0a6c12f0e4a1c4c388814d0dae0de4148859d05b10536097843b018e1bc435e86a726b6579c2c180af1325047e6db8c8f1c810456281814c815f15ec2bc90be814b069c0de843b018e1374000812f0cba1c9437886bd0d4e4b5405e839707321b5c05780a52c1e047c6088114814b)) (q (ReplayFast.packedGroup 6 0x97a15cc08b29a617c4012834719e102fe0a68c290d7a1b7c41f8923251e09bc46380bf24e20e3477f40bd8d7a003ca9c85350a661c6c305861b017a0144a37842a817b003c35e871b0c2a186c30596032a7214d43788499000214d42998225036210ac05e89108143580c000865d001e14d435e83bb0de20204037822f0166135c27080a1042e085438b80f31422190c1cd80a5058e0ae454195cc8143020400795390de21c6c8fc860b0c3618540678499042603ac1698445014208fc9de890d097612cc5798b7507a20e9a24cd3e9043110ae045806d17ee0b4c14886de84bf4ef448680cb16de59f4377862b0f7e097caf98473093210ac95244879fea07647d3445ba2a629bc1ba440f881e3fca0a6c04b0299111611a898a888715145604441a04a325c6608c3488730a544d742c98c1a187c16b42bb85760b2431344038c1a187c16a42f38c224bb2093c60b2c79004e0098126819f1204232409f813e033a166c5cb13da0f5c4f9400f801e05d436a82f3059a1bc400884d709c206cc93a94970d9608c48f986a701024ea416743e589662c1a05ec0bd01950e5625984bb15e50dee25988ee859b003c0ba837b0e1e1c4c11782250022580c299816504023adc15282cd18810dee00786cb2c020894008960302c90bce0da800e84bf1ab42c996571029059632e80cb122602f69de83150c11003e36c800e80cb00d42908438801f003c05e88c30022003c05e850504be05ac36a94c50e160594389943300ca571c37881c104260bcc2c3852285fb0c541de95ca85e7004489286d5286614cc2328305277a1974489831507a60b8c01e90ae84bf1b5400780bd0a0a0b8400780bd0e161c3c0b2871311864d642d1850502d6014c37880110382084cb6e8149021a4f9c306861f11d60bf40de82d314760c3c17141658de210ec06393e70daa096a05ec00f02d61b5405e812502c902f6296800f02d60524973800f09a203d4008825f0cba0dec1ca94332b8e1c343788211003e02f4a6f82f328da48a4b81890b18763304685439582d610ec063852d17f50dee007816b0de214b4b4e86150a45097e007816b0de214b4365825f2d3a18549f442e3921a4ef42e783d3009e0134841425f8daa0b8c2d1852d001e05ac5fd947d04be0dea1c6c159180d0dee2c4858d029607041fd83f904da13b42e742fd9872032a171c6cb0a5a003c0b586f10876031c9f442ad8d565b5205ec04f009a012472d402b805602f2123c3af29a108fe01c803d006e3632087d5012752043a11bc28914dd05360278c2e824f1b4474c81551d8d039e07381c703863dc2073cfb5039a3cca065c4b32cc902fe236887a817b00bc0ca40ad88c202962c59072812f039c04b8c0326f1028602580ca813b196c156406b838607340e78fc2802705643a3400f80221b5436c801309c20274050806b01ca003c05240a1850209e413f80a0801f1b6436a800f08e602b2007c0ad001e106c32f8f82801f054c007841b0cbe3792056c41b0cbe4362052c4e10daa40cc36a86d900d6138404e80e5002602b405e80a50cbe3d52052d17f001e055405240bd8cbe370a056c65f2055027627184e100d6004c36c86d50022312404e8ef121363db485086d1275611dc0258765101e169405e904c813b004c03584e100221b5436c809d015a312468f80bf196a057c093409d817a0272093c80f001e3dca035c1b900d5043e2c686a6817b50cc6a040ad88e611ec85c409d84f60a0c827406b89c2004c36586d90daa004403580a5015a038c368809d0cbe3e0c86c804b01ee11cc383827901433504a199052813b038c3788f6d213602f4676804b01ee11cc26b87070d4e09bc11b950080d701ac04e841b037a12e204ec1bd014101ae8bf9033021e0274072806a821f3b1432f8ed2813b027432f8abe817b3db482690a1009624ba056cef10cbe3c22052cff10cbe403a050c0a501c6197c23d82830141029680c84172155028640784171edd01ae2608abe80cb1bc427084d705e5005623b9353272d004e29a86cb0db214cc29686d50de2004427184d709c20bcc009801500d609bc09389af00ca02b49d580a504fa39440508dc6814b39d40508de480cb019413d8283014a372c72a8f5f024202860e58c9080d7038c9ac80a1017a11cc0358e9f1b3e1b44007406b88e6038c0a9800f00d5028607193590b4600440af80a108e6003c0358d7d1b3636ac1ab859111a6316a035c04b101e1cfc0358d951b061f4c3e385910ba6110444c85a7084e118c6c740a1897e02847528da51eba0d5c25d93da8143057c071880f1dba3634a888eb90352028478780eb165a0d4c166823e802b004437884d709c20bcc271865d037a069c07782cd002a09bc616919729a60f9200ac0ef059a038c9ac8015017a11cc0878e9f1ec23cd4368804d180d043e0258153101e1cfc7848ed906f63b9a05ecf0321b229dc7be401581de0b349ac80bd002a17844d740cb809e01347b2401588e6057c07180cb029a116c00a8e9b180e3cc200ac591002a043a0a6c04d0092387a087d1870e7e1d943c79549021e091a065c15f01c6012c40787310eaa105c2598e0f29723ad205ec0ef059a038c20180bd1d4a3d8c7ae88c91e7502f60af880f072a3c3c1a980ca8143057c07182e3101e0284714804918b5004e8198013017a) (ReplayFast.packedGroup 6 0x2e24bdd21524351a5e34b84e8817f0a741e980be92ef1c34370496582d24fa23cac3e10f29258e3df85f0928b492c53f45eb8afe17aa49ac8051096202a497d0ff1f1a13bc8814911842e598a486c3372cf220ca374c6ab0dd1242e32a83212b2d205640b821a8fdf23fc8784397902a1fba0a6c6df072e0532479c23b06bd23ae48d838b278d234e35f801e8f6733e41b947518ea21ecc80f4815902a432c20d90a8918f1f347d581e71e5d22ee0699146914f08fc0698e4e8e1f04ac097839a8bd31c3c1df83c313bd16ee50085ba808301042f4488b911621ec0ec8e2e913f15ec7d847d38af63712020c0410fa517a6020903a847317a411c48918122024c6bd48859f9e2214862488b83ba21ea442ce031e56440c8728949264e33ea3a8c7b30ea121ee7408fc303ae3e3a437d10d1f3a07647e444b989720b32415c15702ba3a8a410d0d1213a407420d90b0902b106420b909e8fbb1f740e396328fbb3f0c0e88e3a8f671ecc0358f3d03aa3ce23edc1272a991f4e2ba903e8f9b076c0f08f4c8f8f03e4a9395d6881f3ec472781dd204510262049013081e400a3dbc821215a103485a47b5a206106486247b3838e070c7c7479f8666507ca5c437d86fa25ea3cec9b31c2d1e1e7408f8f0396407a3a8cfaf03b23d4a11ec23d0d4d1d1e36486a68e6328643824727811e1e7a38bd4070ce91c461ea8af08e1f27f41de89e88e1b0e646274371abce0dc2385cc6b0db91c0613e872688170a048c344098e02102c2048ff08e03426420a8ff48ddf4c8c94746eda3665072368d273100a25122a0c8050a811b2e1ee8ae88d8f210489496c115d11a7672581e31ea51a4e8c1965522a5197e5cc84ad177116a6329959686cf446c89085a921290d1e0c89615230905961a3836702c911de063847708d6352a32bc0c7181e32bc6268c83093a311a321c3d511fa1f2c3f2464196860d34580463da3e254b2315c22707c6407a191c323064a022a310c3270652022a30ed1110af2408a2aac61d0a9615545d2461d9446151c509461187aa0f4c4eb46098df61bb437c455f8d6a157a2fac5e5249d01e6ab483d70a9233a4b6988530a721ccc03c45f187a659f22f5c8670c5e25b442445e1a3661be442087fd225221422e9c38b1a0517462be87371289173e4298ce88b7728142568a1285f705d48f942ef85de0bec31345b983be391a172d1d705be0b9472f445588da1152260c4c10b7207640ee8e328b7338f40f18f4089833a147c981d71f8d047e08f84c086cf0d9ca6845b38eaa24d22d1c3cd2305166e41c84530ee1148e07f8522807f0c5401f4593913e1e7450b459181be2f2a2c1ce251c8916063178c768a7f2894380400381b6000a27dc4cf09f5148e0a987dc8a3301244454205840a5a9a09ec1510279145e35593388a071b1c62e44f98de62ffa260ce631c42076471b42ff9fde3dac0e58e5e839b588c17f8e21039a390225fc79d14c912be25790b289730f7c5fc44afab7e3fd2244c6c52c19111685a8f7906fa428a203c20700631f3401843ad8de60eb21d3c3a707fd0da61b485530a9229b21b4ca7f0a8e29d2199c09319e90c7606f8c4485c72e3486242d3863e0c74045423da9a20d1c11e82d0852b0ebc2004247875e101a0c9cb4b077a2aea082c0d901ca39b207ec1a905d50006000800f0b9901b607e89812b623dda000c06d0002067c0824171acb2406a082c00102e201b4007865d05c61b6c1998717020a091c306861f2e162a0c0c994d705a5091e007806d00020b8c32e8333020a083c29984db0d7a05c437886a7075e091c0d082cf23c20a54361808b063e0ff2123c36905224ea2082c06d0002136c27286bd020a1bc467892db048e4b62199c2e30db614cc26d86bd0de247e438d860b0c361854353844506664784a29444589ca041496d92d92c2e5342171c6bd0de21b7c0d082e3059351c416442e3800e136c0b888910d4d0ae660d8376847f035406d8d7a81e742d47bc906f19de3bfa000c06d034e15b435e844500da1bc4007820f0e36185408991f90912197426b84e127e2062c00091e125b24b6ca684001801e01b422286bd041e1bc426b818b09c208fc29a91f9019e0834a9c81f70382122432e80f30c82000415c85eb05c51116222856c8933330c1684445801e1af436f806d2a72062c0008389277a2434aba80ca813b47e404e42fd9102096443442a7a18e41bc2d490bc82cb0a9c16940a1846617d2036c56d0a66197427180a102ca06fc29a86bd0002003ca9c806d001e54e406582fd079e0fe422242fd801e54e49de932b05fa2432222c0cb277a243449383e5062a10ae1c5957082cb138427181b30a6a1af400080a1001e0594a7694ef23e6020406892e712461b6c63787b682cb1af4050800f040654e49958225000205921d3d435068e08f4184406d81de465c039806c85f30be48b142eb9802333a163c2c71f623d5c0ec9022858f0b1c7e381cd1e810b1e0e392b484bf071474240a18376028205ecc25017a38f40e58f40829b1a9c36f8361124502fe18a82ea817b07140e18e32814315b435e800f2a720eecb0180a1017a0f3c1018217042a1c5c0de80010cba14d429986bd001e1bc461484d709c2029411f94dd029a02fc2e386db0c82004c2e2863d057201cc13785eb14220cb49de890d053a))) (q (q (ReplayFast.packedGroup 6 0x1b2a41ec6c1164a187a243c10b238e4a5493e40198032121a04fc019013d08f600c823c905f006451147dd803225920a6c01902991f4600c95088f9b0064b24474780321d1a15dc01905751e7600c942c85df00641774165803205921d6c01907591c8600c93e8857b006415e471d80322b1a17bc01905ed1c0600c8c808d5f006435746a7803222da351c01911051a8600c88be8d3700644d5469580322712342c0192d3119c600c91d48caf0064b0d4639803255e2315c0192aa9189e00c949a8c3f006496a42f180320bc2089c0190225185600c94ce8a1f0064287461380324aba306c01927cd17f600c93f089b3006426c45d5803223b2083c019020d16e600c916889fb006427e45b5803245d22d1c0190c4d163600c86a68b171b044bb458980321bcc8c786af12410cd61df83348b0f184c30d86708acb1954b3a452f98a60ee228ec1d11ef5145eae8968889db1aac3548aac822f045c28b433580ee0cd225cc79d2b6d11deac286ee88b70f6c8a0444188823d2c0e981cf1c591106747903686eb006419e942d25bd01ae3a88375118e01ac79c428b8516116a21ec1d5118d07260e4843d03c207540f48e34887b07243ee8faf03ba392a0e4c43d039216e47d541c98392074c71c443d8fba407a207c3cf081d0fae32683ea880705ec445438d8aae18aa1bac1c90f99029e05388a686d7034c31c4079877e01e2063c087018d0c7e297883c860f026473d42dd809216d2169c0d91a7d0b2601c87d0858b1aec2b241238bfa33da087c1571a11031e0448d3a814315645e440638076028201ed5ef087900661b580c700ae015402980190d46161c2c481af007a1b6436a81b506e6235c61c88d511b2230462582dd18bd00f601e86a30032018c0d981af021e0dac063806f00a201cc00c86150c1a1b6c9b4867103820cac60a8c3105b60c0a063c03d00320dac35181af0366018c063810f86e6525a063c0190a6620b2031c0190366100a01ec1b50033043c162801906d60b2436a82d300aa0c1c02b8477018e00f4023805300c62ea439e876109c6015c02a80530d46161c2c48bef06ea30e446088d511b2048c62f8d0f1a4634a462842d385a604bc087949705a616342c581250ba90c1e183828304ee3342183cd0f04ea339a169c36b0592031c21d8019058a043ca4e85330a6a2fbc61c86a306ea161c310872500022b3456f8ad3158628dc23a8ab08593006408797008033006408782c880330dac169810f058a1a5436c86a306ee0b04183838d063e01bc063843b293a06fc636801907fa1c7425c438d86d61b6c36c86150c1a19c42c4858d28620b14149817710361c3400889bb137d0c1e299836a85a70b141b58177251d0b161b582c5021e1b64b8242c5821e2fe465b410f8376043c1b586950c2a16242c6858b0a3a1b7c29696ad060e2fbc342838d00021c8c0de82c50e4213b441780e30d42332422042c58a3a0dac34a810f0dbe0c1c5f7838d0a5a000439181bd0b12162cb5686850c2a187c38989170a6614d416982c509da038c350844089db1a8c1ba869a8883031c21d9229007a1cf43a58beb180a1c04609438d86d614b40d481bd0ad6200432b43078b12162c1b58695021e147436f852d2d5a031c21d92290c2a161c3068675179606a40de8bb9000233542d1946d09da0c1c61d8657071a31e463f9463190d0e36063843b01f20e3422043078c2a187c351871307720c1c50c8cf29773183430a851d0cea1a5408787250dbd1a860ac815f187d1476087836b0daa1a840d4851c8d4318542c3860d0b122fbc14886772cb91476087836b0daa1a842c4858b0a5a5ab434280c7196e332c62a8c891a2609ec28e94a48d43043c1b586d52875043e0d4836b0db6043c36c85890b1614b4b568c19037a5cbc66480c7007a32dc62a8c89182a05643e846859772345c276436b991a0dac0dc86848d3750f43c242c983720b221b5c1bb1919043e063843b0d2a1a8434d8587051e0dac0874bf999fe10646924bf78ada0fe42b54beba92a031a5e5c0e301ca324a5dec215282512e625c8d329773013c0248c2a97532ea464b815518b12ea60a9815f18c5286650c8912930b1dc403d466b89462612243c6650cd5103e20781d1038e38f2179c127059e0bcc8c68250813f027c31340e781ce121c7a3489f913e3f325b8d2a116e12e363298570970f188c16a479987ce1e625b8d02f1daa393c7ab92b10b3640d25b7c27711612dae40e85df0d821334a4e852d2cd92d1e01c803d1e412c8e10a8030957f44442ba910e85cb0b9485a906f05ce39b23e9c7d31c01144685e8e6d217601147dd450b8c2648ea056c5110a1602b23dcc6c10f712a5e2db934c8c7b40542ba863c9527598c1ff451b8a36015c5a34a83894a4d720a0c141073529fe16d83fe94ef15d47fd4a6f8a6214bc0454a6d87ba1ad490b940e847b041c11e479587ae1e52056c48301592996a4e9185104928ee1fc87ac946f2b342a28ac28f0b032c3c24a25895a2a622b3c0810acd288e0b393e894330f441e993bd148d28461ec8b1893fb0c54ade499787fe44424cac6071045264e89a85fa9317262c5b584bb173d262e25993348c7b15ec80b43eb87d618f4b3e4603898e1514301498588da1fb24a2cb5d128a2c724c0d4370db9118e01984628e530f7457340b98e52) (ReplayFast.packedGroup 6 0x17748c240c1810a00541c4813e810b00540e0805f01823de40428e6d03fe42d41be876d0ec21de409d8ddf036206ac85689491dfd04ee85a805f1ef202440f84085802a017c7bc815501820e2413781c10366377c04290c5040642d4222837d11761db43b8874b181612aca8f408580be3de40d78eff12ca024c0aa894906aa1d7c65187c70eaa098a033c067200202140d98dde810b02147dd8091006e005485e80672002017c7bc80ff01e61dc43b6877902aa04ec0698e6d03fe42d40f8c7e512c904ee027826f0416461a079c05f1ef205540e0837d027642d427a82032189019e0e0826f002a42f40428fbb01e6377c1198e6d01b6013c03390c70522414410580db006e057c1128389230e0bac3b294a503e1019e00a8225071209bc23882eb006206ec10880668467057c23682dc827f06f417540f3802a02147dd90bd02be08941c4826f05d606dc77f8039298e243c3b2408581e642f40d38ddf027e4004042820b88de11ac86184e1217504fe6ef820b218a083c09f420b9ef2070427a813f041639b425394e10eb21dbc56081a31dfd04fe1128015071200c2079c0150712017c2034085802a017c7bc8155071209bc0e081f303ea07dc7368445218a034c28c84a70619020685e8bf1094208048624015a1460e7c8008015052e03cc14790510102022404289cd20de09bc09f815903723bfa09fc0e30076013439e8789037206f477f948b215903ce23d90c6803f09bca884015a1460a5c863847b04de428c14b8081011202144e6906f009a0a3c828803b073e40046ef80db002a007c39e874b0a2a3eec10381a300cf3de44078efe803f4004033815302c205647bc90c31dfe08542e48211020643147dd82e1274239b427590bd054e1454253875308ad00561cf90011bbe0a3c828803b0102022404289cd20de08cc14b826f038242d400f8e6d002a09747bc4015838209bc0408089010a273414b828f20a241bc119803b073e40046ef90b5003e39b406d90c702a60e0400a90c329421dc409f87a109de3eec10690c4802b054c0988ddf01b60a5c8638081011202144e6906f051e09bc0799051007601342728015217515662728efe8a2b520c6ef425d84264efa00fc0db20de0134863808f05ce52fc3ac879327de09741c085a7054e3de400f90c302c244fa1cfc1b500be3de414790510102022404289cd20de42b41cf881f1dfd0e7e0d5800684c71564a7041f183763bfa060c05f1ef203fc07b89631f75017e0b3805f03f625042de805f184639b40768ddf01821d3468e40c1835e3bfc680805f0e02428c0ad954080bf16f473681af1dfe059c85a8263038207c40fe8fbb218a03e404981b5215a0e7c0c1877b0efa1d8c3ad894921461294049935d0182017c17395d720de0d24a7442638b7a39b485a81671a02471c0a2823126863eec07a80d104c6431428a860c84c7077404984a526ba1d5c0da877904c642b24afcfbb215a377c4c587632bae25241a48359214617a4828828f27ba257a4c5c74d290125960da90ac92c7065c77f495f86920bca280c47908da11cc86190bd2176140495c4941a38e3eea49fc0f727660d5ca39493b820a2a0a447c2971391164e06f888e897f12fc2c949178af64382476c345031a44ea472c6b52ce1236620289b50611229e47294310dc520ee32d871a9013454c11a918b2ab51f961cf8c9e8f4303fc1c0813885bb023c01b82dc8e7700cc22f46e99cbe0dfc719468d839607947f5467f8c1a487233bc3210e46194c33b4643937203c433b45dba52a579a2e9c4052249170e13c80e106361e84a6343c797c205f41ea883b178902fe1df829d0d1a19fc341891f12c5027e36085db0b86140436e407780222cea01fc03f00ee027c5c08b791706280c1f1855700f233a439d96c31665027e03b8b83007e1ba4ac38b3280ef2e0404f8b33007e0efc4a082ab16f62bd403b8866813f00fc944809e807f2e0405f8b83007e0f1cb018a02813f027c52f43c795520f0c1138af507b60e2cb0293b90f962dfc3998867177e2dea01fcaa917021aac1e18b33007e0f1c50182270c862bd21e3c3fb15ea1eb403b96d516fd02fe05f86e9166502fe5548b81078602fc50182270aae174c57a40bf87961aac1e1969523fa297c1e78af52ae619348e48b7f2952215431b83110f4e57a4ac0409f9702262c39188ed1406089c3d682db07fa2bd45df8b7b0d7a194c37886370552027c05f8aa907861f948e68866817f280c19e83c72b0a229c4de88d902e100fe5c08b33077e297c14e893f12762bd419b91e50f7e47c45f0879b1012216c3e4891716f647245c18bbf16fe32cc01f89fd017e54cc1c7815f01aa4eb248bcaf514be55fc59948ed8d7a54e452f898b0f5a2efc1fc8af516f62cccabf8b8091b325041df83c316662aa447b861e91ab4b3c04f407796f221045f0924b14be1af403b8a032a721c8c4c546e995ea1ba41df8b808dd31ad41f3833712824ddcab38b812ad2257c3748b7b05562aa2309c6c10c2520f6124883c8a730efc92c85388ea30cfcae9471f8e3e1d42441c6670b451d463ca888288a703642518452887b5764795406b8ea210f403548c788a2028245fc2a9079644ec45bc1a72c6d229e94c941306e516d631b85b4858b15fc35682c491170f0c555488394960f4452d46cb87ae)) (q (ReplayFast.packedGroup 6 0x35ec01b80931c3204f41aa87711cfe0afc00a80dd1a3622c42358e9526ca3a22049cd7b006e015402986e91cbe09d402b8e8d1c66138c0d781a31d22029c0878e3c810b0d5c1a98e19037639fa040c0810eca014c719808527563862042c0531c66015c74684f109c63a42040c0571d1a11b402a80530dd221747198e5f04ea05548b59187096a23ba033c20311a1017e195801480934cfc09e403b86b2252a00ac067002a00ec800808100be012416c80e91769020601d900100be012403382d91ef23eec0ed90c50102542c6ef4081807640040da8eff0076400402f804900ce0b647bc8fbb03b242d44a890a3215a34a43af87650ed6020409e84eb0076400402f8f790092019c7dd81db218a0b64074801529de08c486180872ac22c3485e40818076400402f804900ce0b647bc8fbb03b242d44a890a303b643141bf906f06024ffc06f90510a024eca033c03b0b09012601d90010366377c0ce8fbb035e3bfc0da90ad0092428c4a487650e9e037ca404049807640040d981b5033a017c7bc8015035e3bfc0a8915501a2257a01dc57b2186138c9df8eff007600542b6403b8af6430c11384eb0a0a050c7bc401f8b624f4a00ac115003e400401d8f7902a6005473681c10af2431410682171f7642d407f80670eda04e40248ddf01221edc1e881bb193e02743bd406780ce06e4033874b002a39b400f90010af2431410684e50ecd019e3b080151cda007c8008579218a08340338fba8093007c80080151cda15e48628217037a1eda01dc0151cda007c12e9000802b007c80080151f7600ec1038f7901aa068c0d38eff17e6377a01dc0151f76007c80081a90f6d005600a812f01090056060801f200202ec09d8f7902f602d410d808505b600540e08d0103621c5495590a300761dec3b7810520de099411d86950dc100ee00a8085003e400405d813b1ef205ec05a821b035a06c495590a30e2a0fe4060803b0c9e03fc1e7809303820ccc0c18049241e0a7400a92ab2146193c00f900105d6105c079919b0f2e46c489a808123ca52b454640f38382007c00a92ab21460bac14e80ff06fe09d407994ad29d503ce6808cfd0f7e247c31486e1024a06dc26d81650b190206939887f036e377a024c081066e041420b919b246e59f201dc01f200202ec09d8f7902f602d410d854301fe054c1e7808501820b6c04980d5009207049b3935d228e1e7c26387590eae1aec3b78779030603cc21583372146041420b838f20de00ec07e41b1803e04ec0bd80b5043615ac0d6c17b016a007c09d821b0ad23de407f80930382400427585230eda1de40c1839d017629fc060413b8176021410a90c5003e4004271813a81770214060817b016a007c68090b504320b9c8378031020622543099646810b0304049801f2002070477f80f901763de4042875f118a1ddc8628183042a46e205dceff01f2007c800809301aa070404e87590ef602ec0c181ad16ce1db20d6c0c1053a193c0bd80b5003e04c410c83cf01f240040ac80390126035402481c10a46020435d8337085628f43b281ad23361ebc3cb8417289106b6275825504ae461c3968469089e109c22f90bc80771e2c01d88290e820e8c29387bd21861fcc27284f708d642ea08ac01f0229057e08184ff2aa2163209fc16929d104ee2bb90c2820b0dfc04040c1803e400449e80c1020a428c20b81bb2159041600f9001127a030409780f382de00541cd40c18eb202763b18085803e019c800408182a64d7a00fc1c100be3de400f90c503ee08041018fbb1cda42d4049808120de0e0404287590eae1dbc3bc948f1dfe1f940d690ac810b070400f90c5040207dc7dd8203216a02048378e6d05ce04146f14081803e43141018201002a021404e808109d615aa042c055003e431410190b5040239b40fb8fbb002a021486180f304ce169c0608485090204ea079c01f218a07dc10182b3003e431410190b5002a03cc135413ba17a42ec2148454810b007c86281f71f76017c7bc80ff040642d400a81c1010a1dc41be90a304ca4b8c15980f2810b0204275805f1ef213c485e8085218e007c8628201020a528407ed3ff20a103ce8fc871e810b120c54b85b708c5020600f90c503ee3eec0e0805f1ef203fc04090c300f61db41008e6d0ee21d6c0498105017612b404240c1802a31a2040c1c1003e43140fb820101e60054040805718d1020600f90c50402041402f8f7903ee39b40e090bd0a220204236859b0ab1007e02f8f79002a07042ba90c302ea007c736805101d2206c04590bd090a13d485d94db0fc21dd441c93ca803f15d4861805f1ef2005400f84f5217a015c2408c68803f02d400f85752186070406080f3890a120428840c1802a31a400f805f1ef23eec07f80150382015c85e80c10ee220e40798eff0e1e428a060c75b2a25007e4b181f31cda129408281f5216a15d4861817500be3de400a81c102a203dc48190bd00ae120440d938f1bbe53843ac87630ede0df485194ff0acd005600f8fbb002a0e240ce80fc810b1d2c3b08779010a377ca8f8e6d03fe04ea042c1ab279a3bfa00fc085003e4f048624067a98e3bfa00fc01f0182377c042900104de084c7bc85012a21007e04290010182377c00a815f00ce0e2409f801f16463de209fd16b05d606ec77f826f059211ec85d90c70322) (q (ReplayFast.packedGroup 6 0x82c02b910b08da014402480d900aa42240298f9304ae088432e807100de011c0398075007205444a587650fbe2dbc8c384c3222609cc138896f002a48c43328a9f133100f608a820b00ae442c23680510092036402a908900a63e4c12b82210cba011c01e9409033e3c7401c815104d6130c33587eb04e609c43a5801520be547c1608df684d725bc4cf8bbb119d067e08a820b00ae442c23680510092014c7c982210cba067c15f84e7220d067e06c84c30fd21fac3aa874b2972547c7e3819f1bed00f6013807511ae417c01e844b220d00f602a908904e2015c885846d00a2012406c80531f2610a41358f1d057e00f426142bf893a06e46fb426b88da0364407425792ea088608a820b04421eb402880570ad62fa2110d53b04ce0144024805703420b9c48588bd07ba224a0d0c4a322150456105811500ae01442a18be904ae25848ec89790a92259a08ac11512ea082c1338221022a274c361890b138622e412c8904822b0884105807100de01cc03a8115034225e415394d48343045410581a11216099c02b888900a20124038806f04d62194153c231047d09ae05b82fc834321d402b888912d6082c038806f00aa014402981a1122a1c0c44e88ef04b2069611882fe834321d41058051009201c40378053077e08c405e8171044e03640d081a5107d045602b8889079e082c135865310620fe41fd8a9f022a23bc48a889d2afe25a208ac267022a2ce44748259112d04561df81150afe18bc43382a7109223d44b68892822b0efc038806f00e601d44be8999022a22a2153c337077e18bc43386a92afe4adc4238841114222941d088ac84d7088410589791216082c13380571112271a133c0510092015c02a84a3211d08fe02880572562012402981cb09463e6a110c3cf0416015c02a8051111208fc5f4822112d6214c1b387330bca25a49688974847f1bfc11f4221a3c6473c4b5420b8416088411fc8e70ad50886105822111ce15b2110c723041608fc2b4822084c7114435b80471a9e5a240508803100a14a429391ef1096307c96884b3096a09dc43085d68443088411dc37b12010886361823b12e2259c4b589610d7208849db86ab065e180a11dc4b30475097e0118021032909762598974847f2554256897484430044465420b84161b0c028805500a608fc4b5822110ea23442d7825d122a259c2a581a911de474c44e82591cba1a347b3425d80a6014443a85af004600841ce8194844308fc4ba820b2dc6258412e891512ce097c0bd853b100e20148f8884b04c606741104263879e31ca12fc85f008e008c0108025004e50ac1fd889d0e5e1c8ca8a425d804601441fc818b069d095e2a28966847f082c2598723047712b44a6420b841608ec11f82570dda097212bc20b04ae0976256895c84af08ec11f820b11ce46dc01f423f841608fc473898e847f5a8c4e9423b841608ce2568942841725d44bc820b12ce08cc47389608467507435486ab12d2335c465420b92ea25e44b8801111ce232c4b086ab0695017e32e806f00e60b6c18a805e840f085435341f589221a0c34785470a7107c62a391dc836f15e453b41b1983616320d6c6bb0c05060e9d4874682cb0a94190956f26f247fa0aacca7156504f6271812b13021b8209dc0cf27a61b7209cc6350be9049649a934a821f44f408741158a8e124426396890a72201c3418b54820b1244082410f97da201498c4105877e05f41e383d5108231ccb6a87c10d02150207fc8fb204503f6811825f1f8d03ce076823081ab3fd473181c51f69030646a82bd019102ee1ed83d113f5029e401885710a1024e96e93430d8a1832042c67f0a124b9a040c5430b12209a024c073009239dc0408e7f0126029c7278227014e393c1158084814f02040da8e7e81272b7470c408580a638cc0a98039009239dc02b8e8d00aa397c0298e3300e201cc1cd83491296328c3b284f116de3a4436d8e948103020472781b30126012473b80551cbe014c71980711c32207c72b80851986009c03a844b1c32014c71980551cbe207c72b80491cee0d8c1dd8ae0810b02141a480a6810b014c71980551cbe207c72b808511ad029e0298e331af6252c3b2874f0b25021674480531c66054407b80571d1a163c3b4811a8103015c7468081010a395c46b858f018235ec11f80a71c3202ec744842901aa1274aac40d580ae3a34744846b00a64ccc71940bb80aa397c2ce8e9504ee02ea053c8d70b1e014c7198153014e139c74440a780ae3a34053803722d622643c887d50e7a1d3402e81a31c7903060428e570582106400a40bb80ae3a340298e330b3a302474a4085810a3864049c0491cee01cc387408580aa397c029881f1c65020602a8e5f00a638cc0978e19010208fc07080150582207c72b40818692014c719812f1c32252c3b2874f0ec200e40a980491cee015c74680551cbe009c8b58b6f1d2a020472b8363010a1cf4a6180551cbe09cc00a82c10b2635ea042c0571d1a30cc235846f1d123a4436784d881030d240298e33025e38644a587650f1a01549a48e5e809301540298e330dd20204042809300923862053c46b08de3a242728e90812704bc042805500a61ba44604085810a395c04982cb058239fc04ec4150029024e1a48025010a395c040805500a61ba472f82751c66055402b8e8d22d6) (ReplayFast.packedGroup 6 0x3d60b3814925ce0db47e081b31bde040c78a8d27038207e473f80d3023a4d743ac80f5219e1b4c417411d80ba440c25396dd21f103d63b180f502b6046a02ec11d03fa230c02e814701bf037c6f741478366047202ed0ff023a01746f781ab04263f0478a80f9047e433c0b1814721f2013c237870704fe09ec85682c120b5051e1098fc101f20474076823f219e058c0b3950b08f245ac383826f05062724882405d847e433c87f816304263f0408e816703fa051c87c851308f2549467180f51e2a0c7424e90f500ba02ac3834147847e433c87f816308de00dc0278147230e1d941098fc1023a07f49ca8f152b2213ac17b414784263f04048823f0156051a17bd0ff08de013c01b90cf02c61fe211fc11d03fa349c353421380fa04720a3c75d21e9047692f811d0426230a08ed4c51f8205ac11f901b1cfe07140a390f923323c540ac80f905ee2ef48788413215a544c3ac8763023a0d2494742f791fe43c410a88c2828f08fc69382f711a605ac11f8d270c1a051c3f742f78da61f72055d0cf04f602ac82d423f8a0a497a055d0cf1a4e09d413f828320fe42b417b910480bb013c95c90f8800b37bc0b980f10fae0014882888f047e0f1c87c40058fae1d6c6f780df1a4e01cc02e905b0742001487f8f1529423e340818701032e43c47e08091015643d423f90f92a1e39fc0fc929481571d3ca59405d9bde01cc05587d71bde01cc87c805d090a0f1e87a849d2a2d017687c829300ba3c5417ac36f2555017687f8def01be00dc0ae88b104fa1d3c02e8dee84fb06747e040ab8fae1d3c06f848108fe43fc87a849d102602aa002c7d701be01cc23480f104fa0e8487f815d2942302c2d2889b1f1a39fc02690f920fe0bd400243a188d2120424290f921ea10a424e843e873f057401c847915110c7618e939480eb0a3403a439785020384407439380e21632143c28700e90e069b2803329850dee78c8ebb03b23aaa1abc87b03bf0d5c0ef81db1c4d0d5e71c81e51e710d4e353918e869f1c8c485434b8a9a124426385388657004454c43238c0e4794579430d872608a420f43018526205a17fc321054a58e217ec72d291109c61e59582840f13441a2858c813f027c3918912815b09c40438262813f02b459c865b0d7a1c6ca9c92770d7a1bc42b6809f099a463c29682071a720644a4e813d825e04f2056c65b24ee1af438d95390de2169c2b684cd231e20742968613040e147c056918506ca527208aca5314b20bf442091290ffa045452d8851149d0bf6526926d10d61aac25d8a55145a335c52b4115822a293a174c3fd0f59045652981150f5a476c5df8a5514b218bc35483fd0ad219ec52841158966295a016c55315e500a6016802901620452173c06d1ce610542c14107820e044c0df42dd897e15c41cb405f80be402c2ba900c85b320842bd840885975b6c5ee8545179d0b263d686370cee0ff215fc331077a0faa15cd68d0a7906c618a8014804300840d842ab804220f2153c0210b1509c6010897684d700845374239804208e2133c0212c9d098e010870a84c30084386425f80420c8a12ec0210c41095e01082b880cb0084032423f80422e7211dc02111ed08ce01089c0803b008400e4221804231aa105c02118d106de01082aa834b0084606411580422f8a05ec021178d02de0108baa8117008421b407580422742039c021105901c6010852080df00848bd4035804200d2033c0210115017e2bc891680ab01547d0405795c6457a02ac57b1ead014e29482290af901461e983d1148101260db8ffc808f078c79e403d839e391a013cf6b211e13c484940258c9a0ba420a883280471ed481f4021841600f40238021004612cc4bc4023841600f4023802104ba082c01e80470042008c25d89388047082c01e804700425bcc11940219396273c0118021004a009ca8a8049134601e42f0892b0786062cac288de809301c403782a7110d011e01e820b0092015402380b712e2173402b805300a1015e2b4887480a701c403782310ad2000402b805300ce3e4c885922b221d0146000807310ea0144029821907f6017a039c04100e2015c028805300e601d412f81a70346083c48488fb16e102de02a807100de014402981c10462097c05e4049841600f402380b700ae0144024823f17d2019c0d040b7841600f402a804700ae014402481a100ae01445f486c3096626fc49588870ad20fec05b898680bf017c44e40b7916a1ce44804055816e04540d28221034a1b0c02a84b312d5015605b823b008e015497741a5816e045411d80470d8601544df92ef116902de11d86c307f20fdc05b89bf116a0964443807100de01540288053034902de03783f707f201c402f8865046208fc44e404784ae011c028826107de23bc05b804884c30f3c8fe86c3110221d4434825904cd095e1e78047022a22d4110c4b31139045613088350cad011e08a8047079e088412b826307aa2192131c89d0d8622b4b0c88a104c6229212bc047022a0f4c110c3cf0d86225c59c891507be21b4b0c891d04c6246208ac047022a225c02f892a822b011c1e988b8808f0f3c3788261106a196c15285a2807b0454110803d0f5a011a0cfc19d0981011e4bc83e1113a098441a867107ae245201ec1150f5a08844bc8115041600f4023812f1e39011e01e8349022a))))) (q (q (q (ReplayFast.packedGroup 6 0xedc8c0818b1369052e097833d0296194c1b9832904c218dc373414b867a0ddc0a582c1037d052e19e837702960adc8c0414ba842010419e83730de6052a06bc0d729f9073e3918cda82530e6409492de823315ac5fb87ac8073012c01c811883573c741ac905e8343088433c40fd881e03f20ccc56d23b5060e12e959682e30ac415e862b0615058e0ef81e703d2078470d40d1a85e0bca036c1b300d902060b98cc280db0204068806d055258dc39282a9059e062cac3853527ba0edc66182f3052233e2068c2a9059e4e14b1b806d010212fc37980d12992052e36980170b190346392800501a20052040c2a9270a0b3c0b194c9076e01b4b1b81270e4a53240c58081230608d4a1880170295020637980810346005c27487d1032256a4171836715b1058e154963702c601b439282ea82c701b415496370e4a314c0ce83b682bb1afc8a9414b8d7e187a071c2910de6187c0c140d1882a4392036c6bd024e0b3c38c80e30de64e140a5815d0f3a0fe40b882a9059e4e140939637029605741db80e3000e0bd48e993ff0e321b5c1fc86f30d5e1b640b182490baa159c94e80d100da16ea068c5bb24e256e4ada8441030a15548b980d1205105c68aa823b0acd038e9c28127059e474c9ff814b0e3205740b895a90de61d1c2e284350de6184c0714185ab6e26cc70381cf097105c609382a9059e4e140a5815d076e067409382a9059e4e14b1b814b02ba0edc1fc91d302e24facb8491c7253a0b9c2dd41718de6163426b86e282c71bcc0c7839282bb0fe41d7833d2752532414895212bce138c0df414b8dd64b5a0a3c147174a15145cf41478a9a151c5e0411d976e2eb4abf8b04821b11f4295410583423a1207bc71f132d03d635984c72586210437d85f30bee490a071c5c525a616fa06fc31f04c1036635488f081a7158408240d182ba1642063c6f306e902ae1ce897a810b1ad40424029879a00a2050c2851011024e378809281371bcc10340838106031a042c3e7121901f6379868480f714cc29a806680eb063c01a405d889208e4b1d401d98a61a6400e86de808b05140a584d5021a1a6a00fc6f10e460d4c5b54005800a007c071901a803f01a4022801f125e01d473f950b00b901d606c8004803f00140228f8d003e01d473f80d303ae01f46f74075803e07049bc805d81be001200fc045028e3e32002c0451f1a017478a80f702a2046c03490ff008a3e3403a84f121f213ac23c805d1e2a054401c804b1a4e1d948c38005219e24fc13a827f0506416c83f90ad220a08d42db8a97003e0b0c89182ed0b4500160228f8d0096017478a803902a201a487f84790eca461c03a84f121f213ac92f8005002a0a0413980f480eb01a487f925f010a39fc0228f8d00ba3c5407b80750ebe1dac03d81d704f9021603490ff010a440c2bb901b008a24bc02e8f15008a3e34a7193931f81021603490ff08f201a492f8201033a03a47e081b31bde026c042805d1e2a01147c6880f04de02ac0b98066813703a4b5c4085808a3e3402e8f1502a243d424e831c80eb01147c6805d2cf501a60228f8d00ba3c5407b8151023601a488180451f1a026c7e081db014215e480d808500ba3c543af87650ed620e427a854d21f212040b1807513c102860228f8d00d2440c04d8fc103b6017478a80f702a215e480d811b028651fc3af876509ea1d543b590f90902058c867837d06fe43c483f81ff050e24ec73f4085808a3e34034910301363f040ed805d1e2a0d244a58ca30ebe1d9427584f50ed643e4a47848102c6433c3d9837f0109026e03491030af2067480d40698136067404d8069008a02840e0928702e1028604d8069008a3e3402e8f15028651fc275856d041e43c41ec83d10316045204dc0690a4a01147c6805d1e2a3f0404d901b0386531c0a1947f0ebe1aec3aa8777014239fc08e821701a243c40bb88fe823b521c0df40d1a036085c87887b707b223fc1e8928f2b0e0452050c1c301c624c419980a126b9026e7e080690a4a03447e08543013503460228f8d03ae076473f8d2b21e1026e0228f8d00ba3c5407b815102361d7c3bb8143044a06cc2be8def101a0c7404891b10936208c0c2406985b6017478a80451f1a047403480d1203606ac04d8fc1038651fc1c790cf0db644141cb8277132242b204dc2db01a2066416d81ab0136083402e8f15008a3e34693814309d615bc35e8b61022606520d5c0d1203601147c6805d1e2a03dc0a88e7f02e206ac7e0811b034e1d7c2d98dee8357309ca6340d181a201147c6805d1e2a03dc0a894fb1cfe06ac0e081f71f824ec46f141ab80ba3c540228f8d29da03b45f98dee81a3038c068901a823b06ac06880451f1a017478a80f702a2012c08e870681a3034406c94ed040239fa0d5d01b01c601147c6805d1e2a03dc0259683023b11cc08e4199844e406a002c1b30009058e0228f8d00ba3c540a88039009601cc36d8015220a039423d840a80eb0d240228f8d00ba3c540a880390096433c37e8075002a039413f91872a3211ec87a83812209056e2368452828f01740a18f1481eb4414042d17920fd01760d7805c80fb06647e0405d89c6497a022c045203601742bc9102808b011402e90ff0aea440a022c07d1f8203d428390f909d602140e081f91cfe011408e40859a4e021208ec4e121e9) (ReplayFast.packedGroup 6 0x63c15488ed0de60d141938321263e0d0c629897f006a4aac00c843124710d1615488b686530ca456a42fb868a01b4190936905f6314c98f43458c6e15cc5c686c10c8508ee163823b23b61eb41fc801f0ad908ee16386bd04ae08ec30f42e9ad6601b2163c3bf068a0ba416385530ff50b1e1ab83bf058e06dc5ab92d1077e0d5c363834486af0d142a48345077e01dc8db91a52d822b9a1a2c3bf00ee0efc17484ad16990bb64008a3505d9020e35f85e301061b72174c34506ae0efc04f82e882b704bc0ad4357877e244a1a2c3bf12260efc03b83bf068a12b439191db177e20c42a18b4508ea2d021a2c4ad16850b1e1df83c3058d0cce2bd8e90865700147c387131f110a9e043807f0a620a9a18fc4eb026e18ea18cc8fd10a60f0434491e922710c5e0d78eae838b404c0e08e792da207148e38fbe85fb17ec20f82a104520bf2156d1b10e6618220eec7ad0b75006e00d8126838f4a5cb49929481ab03540e38fa701aa071c0ee8e4084970f240a540c18182598a03bcae504962cdc0db8053167e2cc42a9807716722cf48f188530e662a643558ca70df1092e59e862f1662014c59f91b5166901de598824b167a01dc54c86ab062e2cec1568b3d0d56014c59f86b50c3218bc59b85d90ac90c5e0298b3f0d6a2cf4316861880ef01dc12582ad00a62cfc598864b167a503c429873310ce4fec59b424b855a014c59f8b310c962cf41258b3b0632503c429873327f60c5a18ccca71679092e1258b3c855b014c59f811507e20c6459d942710a61ccc1568b3d04962cea156cb3d055a0caa18cc5df00a62cfc08a83f10d6a2cc43258b3d2342214c39983170ca218d4b1d85a127fe35642e04053966a0a644fa8227063200fc2a886bd167a23e459d87230f5a2efc1e78b3725a22124420884b109a20648f787fd0e6e1f3c411805323ce17fc292852719b61eec36e83891672171c20f84230d6e16b4ac683c301ca25ca18cc8f9003e2cea14ccb35167a0a6401f84c7166207c4402884b11f22cec5df8317a5a22cda14cc56911f2476c59d424b8022329a124c0f127a90916097824a8387070c56881b703862b441228bdf04922d741df8bd70d5218bc4338849108220645f08317087616641208b1d128a479414c83cd0c6e0c84168431797be09245ae83bf062e2f5c433884117c209140e18ad104ea1b542998535128a195412f954c862f09245ae8bdf077e070c13e8ad08493070c5688249067a4c7a124c1c315a20f2412282af2522069cab742458492070e5ef83c303860f2c1228725000909161228bdf03862e2c31983c30d561bdc423884d0f4e1f3c58e82b587164db420e8241062209c2122c1c3079e47f4af641c3963a070c5ed8bdf16ba0cc415a85f90d560f0c18f82b7256e2f749db884d0f9e211c90487a705460a744d6838b26da0acc9dc841d048203e40ac8319062e5bbc5eb8333048a0e141c186bb2bb90cce2c084732d05070e5ef8b5d06620ad42fc86ab07860c7c15b92b717ba4edc42687cf108e48243d3884923de0a8c14e8601248e2c741c5936d05664ee499b86b9083a0e1c0ac83850632070c9bf84f3048a16aa18fc2b7063e0e2c58e431f97be0f0c35582b50bf21bdc42387a716ba23f43e58331256e197414e841d083e25642e1835c856b2d745ef83c30d560adcab685fa85670cbcaf14285856656b41da83b30c360ad41a2850283af3f3c7d281d71d2509be329818284af0f0c3c241e58c1e188c168403d83ca00f2104c2af259d06a6379818b02d6086a08ec2850efd028e08e8a7080431b64366831f01461c942b4820d041e08240d4812f0022260c0c4802102b71a9469b807080431bc40e084e900424ae42238257172e056c5a88b5916be09bc5a4415b87a20efc0ad4257960a2c6457d81ff161e19cc59540a3863e082436686d90e4615ac199851f035204bc27481870312028a125c24b04ad0cce39184cd0ad50c7e2b8831f099a15b218fc6d726060e6402286cd0db24bec0c8851f0ad90c7633382ba82b739e47c390eb02b643a2185c0dd19bd0bde1a2803482b713c40ad42f584064552179c57721d907260e4806b03824a649bc81be85db10f47d242e7877e249c00283cd13cd056e0ad93e5130902be1de838b28ba4792024c0af009109265ee801115a1074620481d10492104420d90a485c7220c16a42cd86c2314a163ca25153502ee05d91fa8583172c16683e30e210af63ce837282d705ac390405180a204541ec8ae6856f1b2c4a34291866e0964324919e84f7089c13d428780b64a1c16341e3866257c2030c0611e92390c0f19004850b487c2024283a40a1c1213fc6b7118d09f61e6800484f70cdc1ed84c70aba05f41d4878108b5006e32d9315003509d600b92fa84df19cc59d424987120eec20b8408808f100c1ab80471c7508fe218803483a3102484c840d0826425a0e3c1d1038e38da0e5c4af039607a40ea8e40839739a40e88ffc80c301840e5851c846b11e4aae421386c21632087c17d0a960efc0874207840e2c7c3918207163e1eb435e86370ca62c8458a82130c860b241e5800502960f0c54842139642580c1fd8b0315d62914b4483bf03ea2df2103c4b3160507fe57c84ad1605007e36291db0e4615a409e801e83bf198c33485a28073054401c414b8296565c0a5833d0a16)) (q (ReplayFast.packedGroup 6 0x1c401a844709d21b6ca804069834e00ec0128f1d1bee0674811815901b64e943b68acf044e27a409087650e9e02a40478e85041a081488884431f2500ee01b83bb0076435c20b9023003a4b5a01dc3bb006e4b340c5942f073a3c7401292d70552071c7c9806920be06acad9803a80d31a6414989230d4a1fda01bc08d002a020c6fb80dd006e01a41dd87b72046008488781731a6a4554074916b1d0a035c3a687490e961d54048809d020a02841cf82351e3a3e4c0819524814334d41408273222642242db93d3046e16e204ed16b002a037401b938306260e7c11a86a7062d024603483bb0f6e408c0108abe811b00540418df700d20eec3db90230042443c0e0822f011a444404881f903e63e4c7e384ef02ae33ec907890681233a14252836a811b07046fb80370042443c0b9801503ee08040fe8fc722d63a144488f930606055c18982e5061611a44e6408387761edc0d9902280d3027486b404f897601362598b7480733f3c0ec8fa48043013429681af0db61b640ba803923e619e4010952129de0e6c00891fb009e0b9453c89d707b60c7a027c39b0da64ffc47983cd22b5013636c8021009a1af441d404d836a1b6416d8175007247cc00a86db00420134ac980f329de0b046fb8e8500221c9c889404d82ea00e48f98021009a53bc182404d82ea53a201cc6d30db21b6c455807304160a3c0da81b3059d008601086d9036a01a2010c6d900420eec4a8817500720bd461182312b0e013402781af0db60984044848509020ffc0418c1105b62d1c40090951d263e94795912106ce446c13b815105a5013e010803905ea308c06f404d804200e417a81750462561c611895127a2037c96286db04c20004067848523b649dc305914917d2028a025c5490ba100e6117802101e203b436986db00721bc41dd84d70c2a0b3a01cc0f101da0eec4a88401080a1bcc30f8ab9067a0abc0cb8113031e456401c8309014210d459440398776049a010c6d9004205d494780148043159c188895102ea0bd411886d300720204a74802080730c441dd806c80430eecaa18c43152500360aa83bd00ed002e0cc8a2a8007002c0e88003001a106468c8de9000a00dc010800701a21b6487581610d9a1b5c8778107050211f41858091011e3efc73c8c6105e50086026804b20f604fc7c3400d8016074400a857b0db242c2001c003001600540e886d9216215dca0c812f004206fa001c00b03a2106400280031f0e03ec0a9804b08320014070800d011a00e2006cde920aa09e40064003801610640028de91a3203840e8808d01f6000c786810306ca057c8758161001a013c874850f2c8d057e1b2815e800703841a4815900060032046c281011903ee36b86d921de11f4875408d8dae43ba01cc41901c20d241b78f0d02b2316a006c03706920c2c39f8b13001a1e3c786824306de4152005cff52046074436b902105021b6480e8dbb01ba00dc9c08ca1000e0b3c1198f4d0096055c1858d1b011a002c048808f0ee23eac72386a3007203440ca8c61038203ec80f4039a7020d241b780391d9508ce09382cf03a21b3465086a105d6185435787dd0912134c119872485d707440b4800707350b8e31296528337066c00242c7804a00120d5c1ab000906660cc8a011451066600f8198855709642568a0684b3280412c89ef14262854506801f142e12fc1ee823e84b3284c12c82ab0f5a2fdc8ed42ab942a282c1558a17283a2832155c259142a1aa43558a0f093e278212cc259142e0aac5058a1513ee27bc16382e313c10b1e50a82eb141e1aa416342eb977e004450942e38d560b1e3ff8a0c855727dc15583d113dd0aae12c8a1713ee0aac16389e10022007c50942c7942a23f43e583310d5600944398871141a052c97487a923e205fc0c083a30c0e14e426489ef05870e2c17e82b28557285c50a85430556278447e87cb13de15e43f342ab8022476c5094259942a27dc03c8a0c84af00942a482ad00f2214cb70423f804a0ab42e740a381462d2211dc84d10b644e20a5c807109a1822045c02501164bd206cc02509bd030697f81430565022e8e696c4804b022c0128256814f1bbc8c7408b858e56141dd82c7047600940c5812f0116209c2b7914f25be063c392833d0de6067401180170586187c966931f05de1b4c73d869681170b1c1dd812f229e063c1554025858e009419e823b0de60eec05395932b4e2ae44de814b0c6e18e419092c70115029e1638025067a08ec98f402584760b1c1e183bb018257ac0c593dd0c6e47f489d83cf065a03641a8884f047e0b8c5558a2f15162a9c2a48aaf19d246cc05386f504b221543cd920900490b8e1e1896f095a2ada11fc3c3047608fa06cc0d9047f2ad42568abc81b308fc4458a8f14660364564423f92de13b45568a8b0c5e2392060c0c104760b1c1dd82a9065208fca7691550ae201b4190866f05bb579c98f423f818208ec1dd823f0db20b8c19082dc85c70b1c11d85d3263e0b1c060823f0db20eec154832904760a540e8832700f508fe163863711da0aa4060823b0de60eec17585d3263e063c0d181a7068648e411f82e285d71bcc31c956f064206e445f83072471022e045879d05b903061dd82c704760bec17582a9065218dc379807b0f760d149ee85d304d20c8432a80c085d70c9c4db82ea868b) (ReplayFast.packedGroup 6 0x68c0098031030a02a43e28120801f002c16d93232c0623b40a280012d664eec00d913b224a11dc389800f0b5e2802007c439001e579a005c01b062a00040058015004e0b6c38981c10055009e00080150e26006c0078048802b002c0e08015004e072c0e680d50a1a472c94c91c7252e063c08586bd075a0b6c35e942f00ea00d412d949d088e4faa013c0150016070416d8027250e039a013c0cd00fe011200ac00b03820b6c9a0800b0382024c0ce811e8017580c2dd40018002173400d400180360b6c0058315002a11dc8c7847700360004629913a8017006c00882db003606c40138b2d07f24c8c8e38ce10756001400586ef2d9a02de00d8785004a0e2c1f240af879601b2054c0250789029e19880ae81471b24071403b877a00ea041c3e7010500f60f3803c81430f340ad409d8d3223ca04dc0250325025e0128bf481230f2409440818382050a02ec08700b900ee1ee88ea8037025c984809d025e0204048801b03822e5c379833d07925a2cafb80050db209048fd86cd018e1b5c357809b099e02dc05e818f0efe00d412280a1007609d45f388490876206465540a1879e0204002801b265a1c4c2a5832b1e2243ec8808137026a043204ec01b013a0f6c8fd409d8102006c9968b97013a236c46e91fb0a960ab411387810f961fc4406841f084215f41c7839101ca11e43fc84c7024a07bc3f6409d972e006c04591fa812f4cb400d839d010207045cb91fb01760cdc6824075a85e5594142845d031a01d2048d1fb00360fcc9968563047e2e5a029c7a72412030201dcb9710162e6200dc0530b7602442b495ff265a2e5c00d88af14e222cc24885472c0600945238115055a052c19b83d10fc647c497491e502fe060441285f90c020a8422694050952132425a80b88037014c2dd809100360eec9968b972c0600ec5768b0503ea151c2f891f1029500ee02985bb0122006c1dd8b97007624a44928b49012e18cc14c4097972e4cb42a38491280a1bec26584c91092210434587fd05360a7c15c403b87760a748f291f1109a2e5c1ec892710160f34558401b8036025c0fd8569172e14b401d40978ad2248200dc4cd0ad2558c00d852d08b22092048c0530122197c26686c10c3e4cb45cb802500f217845a4409180a614b40488d430d821c9409e409180a60244392918e8123014c2dd852d0d821c9440e82970282185c8d4408f822e350a029c05314362e5c996802509be2812029c0532c06023a029c053173e12b401f4053811e4cb45cb802509be014c996808f028e2e5c012814b23e2137c5b98b97265a009426f834b10c617e48f28b970d521aac55881b7040d023e99682cb172e023c5e7823f07ba2c3a047d32d172e036499682cb172e2e6401280f4811b0f2c00240838f56482489a8855232a1804b5b4081804a2e5a034c33d0c25016e26686c1293a08f40dc8b86806f0ef43e1402b87960ba2005c6ff004a002a00dd2130036068c532401b805600dc3d6821f2bfe51bc244801b01d6049a015c037043e087435e8097005500deb4e803703921bfc005861b0ca6196c1da89d713f60f4c012855521d900ee012863c806f072450040318b0639cc1aa818480570b840df4027804e00ac35e930d0a8620ec3d6805b002a4c8c03493d5049200c40778037010207043e98cb100750206500828703d603f2034c6bd0f5a009c015930d0a86000401b405b804e00ac35e883b0f5a29ac01387ad00561af49868543096600de5e68025000a20ec53c8bc1029647c41e683cb158652b45a8403181d64f52013c0270d7a47e401580cf0002149401b803110761eb4028805b08a2442c13f8a1080b72c141ec92ee80a3590c97186de8043008436f4037a3f21eb4015802700022ecc2568b92804f00dc013403b8666393a013c6bd0dc200c4015871b0c36182c41d87ad23f21bc44d387dd0076014400a82df004d014636e86e1052e4eec8cb86ef23c24b6c12784dd04260b5a01bc03100561af441d87ad23f2527c233846527a600cc37295a127760b92018c037096600c201bc6bd107600dc0158031000247e4378813b0dc201443ee803ba50a442a01bc02b0d7a580cb1f40318d7a20ec3d691f9150a29c453e827f257a145a015c7ad0d7a20ec9868569006200ec015803700b6280201bc03713f500ae98685690d7a20ec3d686ff0056016c00589d70c220b9a015c02b00b700ec98685690d7a20ec01bc2872682067a015c02b261a15a435e883b0dfe002c43c887d0e5e2752015c6bd10764c342b48031005628040be806913b2089c7e39023006e066a015c03b00624c342b486bd107647e437f82a70056002c012827c805705f404083e91f8e00ac943826d00b647cc172408180d201c62598a7280d318b419a403ba61a15a4378835280634c3401885050ad21af438d861b090e071c297403187964cac0ce86bd0e36186c3bf87ad1076029c01d85310d7a1c6c1e5861b0c1600c43bf849880771af438d861b07960ec4352877f23f21b74370851f286e46140b7949c806f067401b9023082e435c1498069255600ea034d023082e435c39583bb285e408c20b90d7006e00940c980ff052600cc69a81770c3a26bc9ef84fd29ba041201dcf1d077601a40d5835521ae02041dd8037007601a40d590231e3a0d5486b828d04a2089c2f48189030e))) (q (q (ReplayFast.packedGroup 6 0x11407880e700a60b44058848d0aae4bdc5c481a3022e00fa0d3c04d15fa0f7435a961f10aa482491e8877031f094c0c741a383822154429920923624c5ca1496c31565063e06c8b9482fb05f43704187824204e20bec1870dc505c648880ea826701fc06086bd188501ae10d806b01860ffa015c133032202dc015415d8dc605741b8416d87c6004a0b1cac508a22b6a074cab7095a2aaa066c053011a000406680e902c612cc573416382c6043c547416387aa18b435592bb02fa12cc58040e980220232066c3e5011b038c00f856c810f2f649188bd280df0114b31403d807a063a003c1bf000e01ba023c0e300d606bc49080472222209c8878f9309de020478e4047802e01ac0d981af1242034498e80471f1e3f0c8868f191be64eac32c876522121d3c8ab847f19f6032c0d180732165011e49088008073014c023806b0072034404380bd015202e40748009019a05c4b17408781d208c40b6808722aa53b402993f52bce4324413837b034e058c04682c0834f03a48aa94ed27ea4c720b1d3f52192209c7c7805310de068c32c91088073014c01c8fc71f26076c8884039807207844468fc6811b08241dc403d811a00f471381d31e99011e0b1804682af055c0c6c3cb0319063e0d58786831b0aa40c681a7027d0636154819311da1bcc05e8031031a063c8e585db0c25063e13594b0831b00c4154819300f601148b181c9031e030402981cb0d9a07341a18247002a06320e6c0c10de6005c3ce41cb808a02f406082dc83930aa40c980c100ea41c48aa94ed008a02f416e41c581020aca0dcc151019906c61e582c6822f494c24b801b0866045a0c6c1c1104e15cc0c681ab91c21a720c6c1c10ae6209c3c3415780020342035c06b043a014a046c03d03aa07a470e407180ee24cc49b872f14b9014e500805302ae0aac5008053004a0304046405394020aac0dc81c507ba004c0298071065e0e2c0d5825301b206342a18827124204c4510864514d9063615586ab07ba2804012823b0f521f3c0c641ab804a5b643d5809f8e664bd2038c1b9038a0aac1ee8013013e278a029c3dd0d6a0aac04f8071004a277c0d581b10d56014c42341c583720aac01289f10bc209620dcc9f30556027c4f586ab00e227fc50080250372289c4338847109a1e9c3e7936d048205640c680452b3506e604f89eb07160cbc15586ab14020094021824114120d6cafd926c836306ac420912900e2153cb6089ec83570aac0388025101601da04fc2ab004a059403881ab013e0ff40ee41ab80e20aac4ff89f90a920b0411f4165879200141e4833d0de604bc0afc0110182005c15e413b87ae154c18c407182be0aac0388165004a5ac409d8a1d0ffe070a09dc16507a20aac03880252d6204ec4f5838b073a100425f85710d8234b486989210c1a4a520b2c13b073a0aac4ee815f058227cc0d8831882bf28041ce81dd02be0ff209dc1b7027601c40d582ab004a219c420839d080206e44f9957f13b600441e6816483732f8489482ab004a246cb5f81b18a9227c20d5c2ab004a07fcb588a2680e30aac3548071035606dc5138079143d06ae038813b873a00440ab407185561aac3548681004a278c4f2807113d603bc316940504b101c603c82aa80570174038813b00ce1684146802a80d31bcc03441a3885e532c37141a195fa0e2c559419f959e0e2c58d401bacd2006a0cdca3b0035000632e800083330c7400d419784de006a0b2c16500350656125801a83270ca400d418d856a006a0c4c5650035046608c801a803f007c00d418783be006a0c2c8d90035060e0e7801a82df068400d41618306006a0afc34f0035056e2c3801a80bb017400d415984e2006a056c0ad0035055e164801a82ab0bfc00d41538b6a006a0a8c90b0035006600c801a828f336400d41458a16006a0a0cb6b003504feb1b801a827708e400d41398fb6006a09bc717003504d6131801a82670d1c00d41298272006a093c25f0035049666b801a8243097400d411f8b52006a08bc6930035044e466801a821b1fd400d40438086006a085c9bd0035041e099801a820b5bd400d4103aa46006a07ed65f003503ee110801a81eb222400d40f39a2a006a078d56f003503be5df801a81db356400d40ebacd6006a073c6710035039631c801a81c7476c00d40e1a846006a06fd24d003503762cf801a81b71eb400d40d9909e006a06bc425003503562f2801a81a3197439240cb8bbe006a063c32500350306391801a817b19bc00d40bb8cda006a05cc669003502de333801a8153198c00d40938caa006a03fc653003501d631b801a80e318d400d40618bde006a024c5ed00350116190801a80630c9c00d402b8cea006a013c679003500562b8851a801f561c00740138a9208fa007c015001e28c42568a2e801f003c51d836900261aac012800f23fa0f3c11d823f0f521f3c15a8a42802b003c51d8a75095a29a2009ca67095a29ca007c3cb0036000439282c700e1002e1a182f68003002c00093bd0035002e1fb83cb00364b34065801b072a002c113801b07b64ee4027400ba68a006c0c58a008003006cb018a0100160b6c00092cd0dde580c007939b264623b40a296b30796018405b83df0389000600d801105b6002cb01800f2736000438996b3264623b40a283cb003628043778583073a) (ReplayFast.packedGroup 6 0x8bc07d81b3036a015c082813e80af001c005800d028d00e60058057033a014c03484bf03ae002c02b81b5035e06740d98069007212fc17c89511109015e00584bf00ad01a600680d700d2059c3424069808214b497340678d3204d202ec00b01ed015e3a1805280ab002c200405180ba019a027c09300dd0136360852d1a86037c4cd8191042a238a00dc6b5009a0acc05387a50c0218148948be10e8a1c2429b801a809b1ad402681430ab6131c09195f110a65ada026c38b0d6a1e6497f87ab010614dc0f14045801a1b64013402d84c203ec36f401f805a03f2005c00d003e002a01fc6330001002e00580da807b01441af873b01e9002e00680c1007a1af4071803f041e04cc03f800a807f00fc00383fc807f003407183fb0ad900f600680c10d7a038c2b6801d007a4f4c024803f030600340608535032d00fe006806101c6083c10b8215026607042a180c100fe1bc436d94372556053c44f805700aa03e408d81430eca1d3c01f804501620aec1838aa1092d01166149481198900fe006811e807b003436f88ab0dba05dc2b381a502dd0076006807501c1006600680cb01b2041c14486de80170f3409781bf016602b429a853302c1001e003800d01c6007c08c40078796003403a803d2d2a062c8fe931f0d4a006400e80070232085429688e300164dc40df84e701b9002e3528699055223b41e586f30162002c27c843301ba054c0be81992992550a003c00d007a5a5498f8019003a47f4ac3818b05520f2c0c9803f0e56001ca6c821b102a0c041478158807f1a9434c91fd05520f2c03a803f02b20b54a6c80452bce035405140458a5a06a201fc6992d2a0aa41e5819300ea1bcc05e80b70062189caf3826b035100761e591fd2b0e0aa40c9822d040601b407d8c71024214ccaf34019807a5a5498f91fd2b0e0f2c00c820300da31c400e4019801a00f48fe818b00ea5a5498f86992b0e04a49b894d9013a036435282a90de600fc10d81190a5a314c36e88e30e56532492b801902b100fe15483cb032623b44ce81490a5a04d201ec2a9001a0f2c0c98053007e1a642b8804d008a063414a927b18a626e40e3803c808b00fc19e800d0d32014c15483cb032601d437985d3008a039c0788159015e494c05885af022e1f32026c00d05520f2c0c988ed243a53b402681570daa06242e9404d80a60aa400683cb032606e40a88405007900fe006913b010a4c7a01dc3f515dd00b6068879480370f5c1d2400f87ae0f44584400d89760006000804d000200345cd800f003e00fa007c001009e00040068b9b1712006c02980cd04f601dc07180ef01b603045c782c5156606540488ce1001d006e000800d1736006c0cd8076803700040068b9b018200045ba800d173613ac3788afd0d7a54e45338739172a03d406c80cb013a163436e84cf29b9000600d8077005a0f3c00091fd00a50006000800d07b62bfa016c001001a2bfc000800d005a21043fe884724121e9c5c58025007600fc0348ab50d56022c159805316ee07c4343808125fd01a600d806900ed00ee000800d1716006c03b895712b621043fe853b104605ec249849500760ce419d832f2d1a2ad40e08ab8807700040068b8b003601dc01281ad0d56059455a401b80020094006801b15fe0cdc1e88b8b0a8a00b40a5884123e21ff44ca83a2803700b44208be1000200940068aff2496006c534402d8002003401292f510ce2ad40db8b90803700040068b8b004a00040068aff07a232f442687cf10821ff442387a723ca0a8cae7803f073a255c4ad817f16ee07c4259868109920b0c55a8011879a006a000c001004a1af407780c1002203340cd953900ee2bcc57b8a3f0bd607fa008c0010022066c03b86bd018254e400f803f01c6150c07783370d76009401684c7029624b48f8924b14c500b65c2957f14c100460468001805a014c00080770076034c1ea80cd044e4ee400880e88077000403b802d00a6043c5b6402d800201dc3168025096601c4aff803f16da1514b75814b108247c43fe83231045003e08581452521003603d803b07960aa40c986ff001e01d4379800d01ca011494d8099276a05440ab8ab9224a0324183818501ba460a006c6ff0076003c03d83cb001a174c0c682c6801f00ecac3800f10a61ccc006802d004a1be2016c00d0d021aac5458aab0abe2a9a007c03b01420f3cb4a800f023a4724016411d80765a54959800e81fb0f8c02940d187c2003a050d1fd007501ee006803b0dfe03440d8403b80ee003401d807915ed00ee03b834d001b00341e68afd001a0eec03d807712361f241ee83370d6a50349049375009a254c4a78ab3034200ec91e830d083a08ac0d3407b8796003602686ff001a01ec15495872b0a0474042c15702a101ee0268075001a01dc0928085031e299c04982a5008a064c1688029049a04bc050807b09d204dc21884fb01ca098434f837280370a9403a804505a20934963802903261b0413580fd04d203ac00d8401042e084428d40fd81fa0364065826102b9063e57e83dd0d6a1c14429913510aa482442b879b009a492c39a8291031d02162a48b88801b2bf4559832f034201341ee86b512a6253c0d18077001a4dd401d891b010a08ac11487c9083a069e1398db309622dd20d1c04d00ea2acc57e86ff0552064c0d38a672bd6)) (q (ReplayFast.packedGroup 6 0x6dc120805707162562007c03f0161001625680008007003406b800f000e000c012800500561b0429680df003a00dc3658015008d003e057801b000e00ac0068003004a001429686c101be035c1e6808d00321be442087fd001e01bc033803d008a07c4317838b098a20744d0808e801f00340018025000a0f340078543029647c42f8802102a201fa010c00d00060094002852d0d82037c00c800f0a86052c8f883d123ca181c29c84c5036a06ec02680fe80070034001802b0d82463c40e813d286e05a40a0401780625a540204015859a184a001c00d002a065400b802b054e1b0401081350dba012400683cd00220484059808500050086296802a802f003400a81950061005600a8017004205cc0ba86e4804300348f98026803701a40074017801a0054117822d00561b040108134802b0034007802b00d20a9c11780fa8013005c00480b10b8e006c36a80151085006e0068017001202c401280af0d921b5c065804900c2035436a80bd0152001c1e68751007a043c029820b0c7a0b6445381710109005e006800901aa032c00b8023005a02c4057802500321be442392090f4e001c01e810f00a607fc1e887ff0d72071497f4017801a02c436a80bd0b8e210c21d8017025603ec0068017016606ec0864017802e13a200ac43b014d0026006800900361b5c06580d50daa171c00a8025079a001c097837900020904056880b238a021a00ac3cd000e2f545ec8b5b0c8a1ac41eb91a110ae206409780a706f210ec00082410c62165a004c00d00361b2436b80cb0daa02f405c8037007600a400683cd0ea24fe401a8549025e029c893843100021a7c01880e50da2021416c822500124b7400a804a8077006c36b968a806f004c0b6825700a2007a00dc00d0b8e02a405e86d501aa032c05c804900b6152436b8061000e095c00d8adb16720ef415f83ed150e014c152820b006e460c0aa81bd05a100de006817100be0e2c593401b801a032c2e380a9017a1b5406a804900b6001c12b85490dae018404091e310ae47bc422825300362a8c01b80eb009e014c105817100760e2c02f404f801a03ac0e08054806f001c12b811511462bba00dc00d0b8e15248f1885723de2114429913510322154358864501aa0f5c027805d006e4c94a5683bd066206040bf8a812ace179c35685950992006c031405d9472228c54a404f801a0f5c2e3854923c6215c8f7884504a620dc42c87830196012436a80bd0152013c05a805d00ca014c11381ec80cb0034075804f02e2084455d904502c5017600685c70a92478c42b91ef108a094c075804f0d62191436b804900c21b5405e80a9006e0ef4029820b02e2030c108863d01f606ec0bc405b800e1b2c0038047134a26a45ea8bd9159e2d6c32286b1233a470c9a786ad077a0cc433080590d225034429885b2ace10b408087d90f4e44d43e78595074602541618062808f016c02391c3012e17e44298ac913262d5a02dcacb16721aac31f8b1680a35a5402940478d62191401292c1012e4d1a017c00d0a5a133403a84e90376016a015c06b001d006635486ab005900260048007045e08b400680fb036a06cc05181388013005c004931d0a660192004c00d045a08bc07d80070056005c02e81af033a06d40d984e100e6082c0288009001e0064044879d01e202440238149011600ba044c72b2bcd0066006822d045e03ec0d781b50366057caf3836300320b3a039c08900cb0034116822f01f606d40d9818680bb06bc006822f045a03ec296949d104a266c08196ab051e30da017c02f04a209940488f191f86434c82e88c9210900ae0fe81af001a08bc116801700d603ec40e852d293a00ac471404b812229ec032898917862d4c588898d0e6a012c12a84b7097a20ac3fc4041803e0282018d215013a017200cc19d00e60a4c0b991f3044a1b3436b8389001216349ef87dd001a002405d80b70622022c0188223079e042406c80010032108a018c71d0c4e036417880c5224639ec24540198f961f2489491b10e6202bc903927300c9003e01880190081002e005800e8163002c09640118016004200ac00b002902be00581c2815b002c15b40ab80160b02053c00b04e9028e00581468143002cad2409d801602aa04cc00b2421024e00584be8123002c38f408d801614fa045c00b1001005e0058016810b002cac440818016491a03fc00b149501ee0058ba280ef002c5844071801629d2037c00b169901b600583fe80d7002c2b54069801615c2033c00b15e101960058bd080bb002c5b4405780162af2022c00b154900f60058b628073002c5d8402d80162b5a011c00b17c900660058031001a035c29688010a6a005c29980390d7e03640658019005a00f40a680c7004500e6005800d0a66005c29a852d000e2004018803901ae033c02e8127008a03cc005800d012603ec36785fd0186592c0b583a7022201aa022c00b0a6a005c299800d024e011404984e109c6035c02b80fb0bfa0a2c061833f06820c2417182b100c9015e0068026808b1b6c0224031801606d40068039045a08bc07d8067033a015c0ad83b502de06cc078803100ba09ac40040678016067402b81b5001a00e4116822f01f6056c1da816f035e070455f80670dca0a4c947915b0e3e0d24056811301260c3c36085bd05d9015e0068039045a) (q (ReplayFast.packedGroup 4 0x294a1f81bb04ce079200bc017003a001404d40178036005400b8052803b0034005801b16b6152455180030012004c3608aef0d6a0e2c408828310aa14b41889209247a4bfc129813101da46a48c2802e8037006c012800b07ae01e400e8ab70aa62d9411d885323e232fa00ec00b0036191c09d80791601006e0058025001e2a745a1864b013e214ca078ae880330ef456740158006002400987b90382159c8aa8055001601a41c64013801a000c00481890016004c0008007013212b45d086d1174d004e0038013015a0004012880b108244a4009800b165e00545a740138016003e0b68013003e014cb4a800e802b0d34585400f804a01e400985e10e51002e00580030162009400480af0f720e240078053012601a4113814b12421f3c0b4841f00fa02aa007c00d000600240c48003001600243dc8389016202bc29686c1004a001c0368091002a151c248814b055a1ec43e787e3001e107c20e94050df608ac343868f10821ff429e801900ce02fc03f4019801a05ec11284eb070e0e14098852304e646a410c8773089a02d43d193130635005600680b100ee01c403789272afe015c09280388017001c0588025000a01bc00580150f4a1e9c5f08847197900560028077000e01bc03d80b1002a00e435487ff015d005600680b10086) (ReplayFast.packedGroup 3 0x3800300160024000896f000a1902004c0030016003c0564003801a00c40058003002600042568ba7169633a442b81b700222ebc2478a728007002c00b83d7002e006c00a801309d6002c4d88003159e006458d819f174e340c35a808325fe192c114805926fe0a8ca0840038016000c343867d0001000e00680030012004c3dc83890016006c4d8801724321c1442a9209003e007406c825310660014583401f801a000c005801b13621c1442a92090012004c3dc8389002e48640988387152a0afc0c48a48803b0034001800900261ee42b3872b0a5a133436091a9230a118406e949d0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31778 : (runProg 6 (evenMask 217) (s31778,get4 s31778 0) p31778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h48 h64 h78 h86 h91 h96 h103 h106 h110 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31778 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7433 u64 64),(R u1 Z4 1)⟩,⟨Z740,(R (R Z4991 u102 102) u103 103),Z740,Z740⟩,⟨(R (R Z1602 u91 91) u96 96),Z5970,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R Z6877 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z169 68),Z4104,Z7597,(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z5301 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6274,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2917 57),Z7006,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4356 u91 91),Z7766,(R u1 Z405 1)⟩,⟨Z1172,(R (R (R Z5456 u91 91) u103 103) u109 109),Z1172,Z1172⟩,⟨Z2220,(R Z6492 u64 64),Z2220,Z2220⟩,⟨(R Z3232 u64 64),Z7118,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z619,Z4604,Z619,Z619⟩,⟨Z1358,(R (R Z5678 u102 102) u126 126),Z1358,Z1358⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6733,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3462,Z7245,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3792,Z7459,(R u65 Z24 65)⟩,⟨Z756,(R Z5031 u109 109),Z756,Z756⟩,⟨(R (R u32 Z1630 32) u64 64),Z6054,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2749 117),Z6905,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4220,Z7641,(R u65 Z218 65)⟩,⟨(R u53 Z1041 53),Z5336,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u40 Z1982 40),Z6316,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 Z2942 121),Z7043,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4400,(R Z7852 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u86 Z1212 86),(R (R Z5497 u91 91) u126 126),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2240,Z6560,Z2240,Z2240⟩,⟨Z3263,(R Z7151 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z684 78),(R Z4634 u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1464,(R (R Z5723 u103 103) u126 126),Z1464,Z1464⟩,⟨(R Z2608 u122 122),Z6754,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3547,(R Z7286 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R Z7488 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z864,(R (R Z5211 u91 91) u103 103),Z864,Z864⟩,⟨(R Z1736 u42 42),Z6130,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z307,(R Z4256 u91 91),Z7680,Z307⟩,⟨(R u86 Z1114 86),Z5384,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6362,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7068,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z526,(R Z4480 u102 102),Z526,Z526⟩,⟨(R u121 Z1271 121),(R Z5533 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2321,(R Z6626 u64 64),Z2321,Z2321⟩,⟨Z3353,(R Z7187 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4702 u126 126),Z705,Z705⟩,⟨Z1507,(R Z5792 u109 109),Z1507,Z1507⟩,⟨Z2662,Z6790,Z2662,Z2662⟩,⟨Z3595,(R Z7361 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3958,(R Z7545 u64 64),(R u4 Z153 4)⟩,⟨Z950,(R (R Z5250 u102 102) u109 109),Z950,Z950⟩,⟨(R Z1814 u103 103),Z6184,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2881 u64 64),Z6971,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4306 u126 126),Z7724,(R u4 Z351 4)⟩,⟨Z1135,Z5414,Z1135,Z1135⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6430,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7093,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4520 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1315,(R Z5575 u126 126),Z1315,Z1315⟩,⟨Z2416,(R Z6708 u64 64),Z2416,Z2416⟩,⟨Z3413,Z7216,Z3413,Z3413⟩⟩,⟨⟨Z721,(R Z4941 u103 103),Z721,Z721⟩,⟨(R u32 Z1562 32),Z5853,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2698,Z6829,Z2698,Z2698⟩,⟨Z3651,Z7411,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,Z7437,(R u1 Z11 1)⟩,⟨Z744,(R Z5001 u102 102),Z744,Z744⟩,⟨(R u32 Z1607 32),Z5998,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2736 53),Z6885,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4114 u126 126),(R Z7604 u64 64),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),(R Z5312 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z6290 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2922 57),(R Z7015 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4366 u91 91),Z7779,(R u65 Z422 65)⟩,⟨Z1178,(R (R Z5463 u91 91) u103 103),Z1178,Z1178⟩,⟨Z2225,Z6506,Z2225,Z2225⟩,⟨Z3237,Z7126,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z627 78),(R Z4613 u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1394,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6738,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,Z7254,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7465,(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z5052 u126 126),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u1 Z1663 1),Z6070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2753,Z6909,Z2753,Z2753⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4232,Z7649,(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5354 u102 102),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2003,Z6324,Z2003,Z2003⟩,⟨(R u57 Z2951 57),Z7048,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4407,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u86 Z1224 86),(R Z5502 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u48 Z2249 48),Z6570,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3319,Z7170,Z3319,Z3319⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4643 u109 109) u126 126),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1473,(R (R Z5731 u103 103) u109 109),Z1473,Z1473⟩,⟨Z2623,Z6761,Z2623,Z2623⟩,⟨Z3570,Z7296,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,Z7496,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z895 86),(R (R Z5220 u91 91) u126 126),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u106 Z1752 106),Z6149,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2819 53),Z6941,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4270 u103 103),Z7688,(R Z329 u103 103)⟩,⟨(R u86 Z1118 86),(R Z5391 u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2100 57),Z6394,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3083 124),Z7072,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4498 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1288,(R Z5538 u103 103),Z1288,Z1288⟩,⟨(R u48 Z2404 48),Z6644,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩,⟨⟨Z709,(R Z4714 u126 126),Z709,Z709⟩,⟨(R u78 Z1532 78),Z5806,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2667,Z6801,Z2667,Z2667⟩,⟨Z3614,Z7389,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4064 u91 91),Z7573,(R u4 Z157 4)⟩,⟨(R Z967 u91 91),(R Z5257 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,Z6206,Z1818,Z1818⟩,⟨Z2896,Z6979,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z365 68),(R Z4316 u91 91),Z7734,(R u68 Z365 68)⟩,⟨Z1151,(R (R Z5423 u91 91) u109 109),Z1151,Z1151⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6446 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7097,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4532 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1322,(R Z5586 u126 126),Z1322,Z1322⟩,⟨Z2446,Z6716,Z2446,Z2446⟩,⟨Z3420,Z7225,Z3420,Z3420⟩⟩,⟨⟨Z725,(R Z4950 u126 126),Z725,Z725⟩,⟨Z1567,(R Z5862 u126 126),Z1567,Z1567⟩,⟨Z2705,Z6839,Z2705,Z2705⟩,⟨Z3689,Z7418,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7443 u64 64),(R u1 Z15 1)⟩,⟨Z748,(R Z5007 u103 103),Z748,Z748⟩,⟨(R u32 Z1612 32),Z6020,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2740 117),Z6892,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4194 u91 91),Z7625,(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),(R Z5321 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z6300,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2929 57),(R Z7030 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4376 u102 102),(R Z7795 u64 64),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5479 u91 91) u126 126),Z1182,Z1182⟩,⟨Z2232,Z6528,Z2232,Z2232⟩,⟨Z3246,Z7134,Z3246,Z3246⟩⟩,⟨⟨Z637,Z4617,Z637,Z637⟩,⟨(R u32 Z1400 32),(R Z5697 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2576,Z6743,Z2576,Z2576⟩,⟨Z3498,Z7263,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7471,(R u65 Z32 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5197 u103 103),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1692 65),(R Z6098 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2759 53),Z6915,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4238,Z7655,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 Z1065 117),(R Z5359 u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6340,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u57 Z3010 57),Z7053,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,Z4420,Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R Z5521 u102 102) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2278 124),Z6596,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3327,Z7174,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z692 78),Z4674,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1495,(R Z5742 u103 103),Z1495,Z1495⟩,⟨Z2645,Z6771,Z2645,Z2645⟩,⟨Z3579,(R Z7306 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R Z7511 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,Z5226,Z914,Z914⟩,⟨Z1782,Z6162,Z1782,Z1782⟩,⟨(R u117 Z2833 117),Z6948,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,Z4290,Z7700,Z334⟩,⟨(R u86 Z1124 86),(R Z5396 u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6406,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u124 Z3087 124),Z7079,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4506 u102 102) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1296,Z5555,Z1296,Z1296⟩,⟨(R u48 Z2408 48),Z6678,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,Z7197,Z3378,Z3378⟩⟩,⟨⟨Z713,(R Z4730 u126 126),Z713,Z713⟩,⟨(R u32 Z1554 32),(R Z5816 u126 126),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2679,Z6807,Z2679,Z2679⟩,⟨Z3620,(R Z7397 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4077 u103 103),Z7579,(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R Z5264 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6226,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2906 u104 104),Z6984,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4334 u91 91),(R Z7740 u64 64),(R u68 Z377 68)⟩,⟨Z1158,(R Z5430 u91 91),Z1158,Z1158⟩,⟨Z2198,Z6454,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7107,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4540 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1336 u122 122),(R (R Z5658 u102 102) u103 103),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),Z6721,(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3427,Z7229,Z3427,Z3427⟩⟩,⟨⟨Z732,(R (R Z4958 u91 91) u109 109),Z732,Z732⟩,⟨Z1571,(R Z5871 u126 126),Z1571,Z1571⟩,⟨Z2715,Z6848,Z2715,Z2715⟩,⟨Z3718,Z7423,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7451,(R u65 Z20 65)⟩,⟨Z752,(R Z5021 u109 109),Z752,Z752⟩,⟨(R u32 Z1620 32),Z6038,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2744 117),(R Z6900 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4206 u102 102),Z7634,(R u65 Z208 65)⟩,⟨Z1023,(R Z5328 u102 102),Z1023,Z1023⟩,⟨(R u40 Z1925 40),Z6308,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4388,(R Z7817 u64 64),(R Z461 u14 14)⟩,⟨(R u32 Z1202 32),(R (R Z5484 u91 91) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2236,Z6536,Z2236,Z2236⟩,⟨Z3258,Z7142,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z680 78),(R Z4626 u109 109),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u124 Z1436 124),(R Z5704 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2585,Z6749,Z2585,Z2585⟩,⟨Z3539,Z7275,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,Z7481,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),(R Z5206 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6114,Z1706,Z1706⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6923,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z302,(R Z4248 u126 126),Z7665,Z302⟩,⟨(R u86 Z1104 86),(R Z5369 u103 103),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u40 Z2042 40),(R Z6348 u64 64),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3014 57),Z7060,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z514,(R (R Z4472 u102 102) u103 103),Z514,Z514⟩,⟨(R u57 Z1250 57),(R Z5527 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2316 u46 46),Z6610,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3339,Z7179,Z3339,Z3339⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4690,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1499,(R Z5749 u103 103),Z1499,Z1499⟩,⟨Z2658,Z6782,Z2658,Z2658⟩,⟨Z3589,Z7338,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3885,Z7528,(R u4 Z145 4)⟩,⟨Z935,(R Z5233 u126 126),Z935,Z935⟩,⟨Z1793,Z6174,Z1793,Z1793⟩,⟨(R u117 Z2845 117),Z6959,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4296,Z7710,(R u40 (R u4 Z341 4) 40)⟩,⟨(R u86 Z1128 86),Z5408,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u106 Z2164 106),Z6416,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z3097 124),Z7084,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4510 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1305,(R Z5562 u109 109),Z1305,Z1305⟩,⟨Z2412,(R Z6688 u64 64),Z2412,Z2412⟩,⟨Z3385,Z7204,Z3385,Z3385⟩⟩,⟨⟨Z717,(R Z4935 u126 126),Z717,Z717⟩,⟨(R u32 Z1558 32),(R (R Z5830 u109 109) u126 126),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2693,Z6822,Z2693,Z2693⟩,⟨Z3641,Z7401,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4089 u109 109),(R Z7587 u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),Z5281,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z6242,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R Z2910 u104 104),Z6992,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4350 u91 91),(R Z7753 u64 64),(R u1 Z392 1)⟩,⟨Z1163,(R (R Z5448 u91 91) u102 102),Z1163,Z1163⟩,⟨Z2212,Z6484,Z2212,Z2212⟩,⟨(R (R Z3181 u46 46) u64 64),Z7113,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z595,(R Z4552 u103 103),Z595,Z595⟩,⟨(R Z1340 u122 122),(R (R Z5672 u102 102) u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6729,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3443,(R Z7237 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z736,(R Z4971 u109 109),Z736,Z736⟩,⟨Z1595,Z5958,Z1595,Z1595⟩,⟨(R u53 Z2725 53),Z6861,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3729,Z7427,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,Z7434,(R u1 Z8 1)⟩,⟨Z741,(R Z4993 u102 102),Z741,Z741⟩,⟨(R Z1603 u96 96),Z5972,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2731 53),(R Z6882 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4106,Z7598,(R u68 Z170 68)⟩,⟨(R u4 Z990 4),Z5302,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6282,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2918 57),Z7007,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4362 u91 91) u126 126),(R Z7767 u64 64),(R u65 Z415 65)⟩,⟨Z1174,(R (R Z5458 u91 91) u103 103),Z1174,Z1174⟩,⟨Z2221,Z6494,Z2221,Z2221⟩,⟨(R Z3233 u64 64),Z7120,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4605,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1362,(R Z5679 u102 102),Z1362,Z1362⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6734,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3465,Z7246,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7460 u64 64),(R u65 Z25 65)⟩,⟨Z757,(R Z5032 u109 109),Z757,Z757⟩,⟨(R (R u32 Z1631 32) u64 64),Z6058,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2750 117),Z6906,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4222 u109 109),(R Z7642 u64 64),(R u65 Z219 65)⟩,⟨(R u53 Z1043 53),(R Z5338 u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u40 Z1984 40),Z6318,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u121 Z2943 121),Z7044,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4402,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1215,(R Z5498 u91 91),Z1215,Z1215⟩,⟨Z2241,Z6562,Z2241,Z2241⟩,⟨(R u124 Z3295 124),(R Z7157 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4636 u109 109),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1469,(R Z5724 u103 103),Z1469,Z1469⟩,⟨(R Z2610 u122 122),Z6755,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3550,Z7290,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,Z7490,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z885 u22 22),(R (R Z5214 u91 91) u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1738 u42 42),Z6137,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2810 53),Z6935,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,Z4258,(R Z7681 u64 64),Z315⟩,⟨(R u86 Z1115 86),Z5386,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u40 Z2053 40),Z6370,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z3036 121),Z7069,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z532,(R (R Z4484 u102 102) u109 109),Z532,Z532⟩,⟨(R u121 Z1279 121),(R (R Z5534 u103 103) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z6628 u64 64),Z2401,Z2401⟩,⟨Z3355,Z7188,Z3355,Z3355⟩⟩,⟨⟨Z706,(R Z4704 u126 126),Z706,Z706⟩,⟨(R u32 Z1513 32),(R (R Z5794 u109 109) u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2663,Z6791,Z2663,Z2663⟩,⟨Z3596,Z7367,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3959,(R Z7566 u64 64),(R u4 Z154 4)⟩,⟨Z956,(R Z5252 u102 102),Z956,Z956⟩,⟨Z1815,Z6190,Z1815,Z1815⟩,⟨Z2890,Z6973,Z2890,Z2890⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4310,Z7730,(R u40 (R u4 Z352 4) 40)⟩,⟨Z1136,(R Z5417 u126 126),Z1136,Z1136⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6438,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7094 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4521 u103 103) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1316,Z5576,Z1316,Z1316⟩,⟨Z2417,(R Z6710 u64 64),Z2417,Z2417⟩,⟨Z3415,Z7219,Z3415,Z3415⟩⟩,⟨⟨Z722,(R Z4944 u109 109),Z722,Z722⟩,⟨(R u32 Z1563 32),(R Z5855 u126 126),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u124 Z2700 124),Z6830,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3682,Z7412,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7439,(R u1 Z12 1)⟩,⟨Z745,(R Z5003 u103 103),Z745,Z745⟩,⟨(R u32 Z1608 32),Z6002,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2737 117),Z6886,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4118,Z7605,(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R (R Z5315 u91 91) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1865 u104 104),(R Z6292 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2926 57),Z7017,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4367 u91 91),(R Z7781 u64 64),(R u65 Z424 65)⟩,⟨Z1179,(R (R Z5473 u91 91) u109 109),Z1179,Z1179⟩,⟨Z2226,Z6522,Z2226,Z2226⟩,⟨Z3243,(R Z7127 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z628 78),(R Z4614 u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1395 32),(R (R Z5686 u102 102) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6739,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z7255,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,Z7466,(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5056 u126 126),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u1 Z1666 1),Z6074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2754 53),Z6910,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4234,Z7650,(R Z250 u14 14)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5355 u102 102) u109 109),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u40 Z2031 40),Z6330,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u57 Z2953 57),Z7050,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4408,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1233 u96 96),(R (R Z5504 u91 91) u126 126),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6590,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3321,(R Z7171 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z689 78),(R Z4646 u109 109),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1476,(R Z5738 u103 103),Z1476,Z1476⟩,⟨Z2634,Z6762,Z2634,Z2634⟩,⟨Z3574,Z7298,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R Z7500 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z899,(R Z5221 u91 91),Z899,Z899⟩,⟨(R Z1761 u102 102),Z6150,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2820 53),Z6943,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4272 u103 103),Z7694,(R Z330 u103 103)⟩,⟨(R u86 Z1119 86),(R Z5392 u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2102 57),(R Z6398 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3084 124),Z7073,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4499 u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1290,(R (R Z5540 u103 103) u126 126),Z1290,Z1290⟩,⟨(R u48 Z2405 48),Z6646,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3373,Z7192,Z3373,Z3373⟩⟩,⟨⟨Z710,(R Z4716 u126 126),Z710,Z710⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5810,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2669,Z6804,Z2669,Z2669⟩,⟨Z3615,Z7390,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4066,Z7575,(R u4 Z158 4)⟩,⟨(R Z968 u91 91),(R Z5259 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),Z6214,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2898,Z6980,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4322 u91 91) u102 102),Z7736,(R u68 Z366 68)⟩,⟨Z1153,(R Z5425 u91 91),Z1153,Z1153⟩,⟨Z2189,(R Z6448 u64 64),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7098,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4536 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1325,(R (R Z5654 u102 102) u103 103),Z1325,Z1325⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),Z6718,(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨Z3422,(R Z7226 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z728,Z4951,Z728,Z728⟩,⟨Z1568,(R Z5864 u126 126),Z1568,Z1568⟩,⟨(R u124 Z2707 124),Z6840,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3690,Z7420,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7444,(R u1 Z16 1)⟩,⟨Z749,(R Z5008 u103 103),Z749,Z749⟩,⟨(R u32 Z1614 32),Z6022,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2741 117),Z6893,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4196 u91 91),(R Z7626 u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R Z5323 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z6302,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2935 121),(R Z7035 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4378 u103 103),(R Z7796 u64 64),(R u65 Z431 65)⟩,⟨(R u32 Z1187 32),(R Z5480 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2233,(R Z6530 u64 64),Z2233,Z2233⟩,⟨Z3247,Z7135,Z3247,Z3247⟩⟩,⟨⟨Z639,Z4618,Z639,Z639⟩,⟨(R u32 Z1406 32),(R Z5698 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2581,Z6745,Z2581,Z2581⟩,⟨Z3501,(R Z7264 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7472,(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5200 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z6100 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2761 53),(R Z6916 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4239,Z7657,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 Z1067 117),(R (R Z5361 u102 102) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6342,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u57 Z3011 57),Z7056,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z499,(R (R Z4469 u102 102) u103 103),Z499,Z499⟩,⟨(R u57 Z1244 57),(R Z5523 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6598 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3331,Z7176,Z3331,Z3331⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4678,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1496,(R Z5743 u103 103),Z1496,Z1496⟩,⟨Z2646,(R Z6778 u64 64),Z2646,Z2646⟩,⟨Z3581,Z7330,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,Z7520,(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,(R Z5227 u109 109),Z917,Z917⟩,⟨Z1787,Z6164,Z1787,Z1787⟩,⟨(R u117 Z2834 117),Z6954,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4291,Z7702,(R u4 Z335 4)⟩,⟨(R u86 Z1125 86),Z5404,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2123 121),Z6408,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3088 124),Z7080,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4507 u102 102) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1299,(R Z5557 u126 126),Z1299,Z1299⟩,⟨(R u48 Z2409 48),Z6680,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3380,Z7199,Z3380,Z3380⟩⟩,⟨⟨Z714,(R Z4732 u126 126),Z714,Z714⟩,⟨(R u32 Z1555 32),(R Z5823 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2690 u60 60),Z6816,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3633,Z7398,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4079 u103 103),Z7580,(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R (R Z5266 u103 103) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z6232 u64 64),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨Z2907,Z6989,Z2907,Z2907⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4338 u91 91) u109 109),Z7746,(R Z384 u104 104)⟩,⟨Z1160,(R (R (R Z5443 u91 91) u102 102) u103 103),Z1160,Z1160⟩,⟨Z2204,Z6458,Z2204,Z2204⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7108,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4546 u103 103) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1337 u122 122),(R (R Z5659 u102 102) u103 103),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6722,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3428,Z7230,Z3428,Z3428⟩⟩,⟨⟨Z733,(R Z4965 u91 91),Z733,Z733⟩,⟨Z1572,Z5895,Z1572,Z1572⟩,⟨(R u53 Z2721 53),Z6853,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,Z7424,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z7452 u64 64),(R u65 Z21 65)⟩,⟨Z753,Z5025,Z753,Z753⟩,⟨(R u32 Z1623 32),Z6042,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2745 117),Z6901,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4210 u103 103),Z7635,(R u65 Z212 65)⟩,⟨(R u53 Z1036 53),(R Z5329 u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u40 Z1928 40),Z6310,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2939 121),Z7039,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4390 u109 109),(R Z7831 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1205 u22 22),(R (R (R Z5486 u91 91) u109 109) u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2237,Z6538,Z2237,Z2237⟩,⟨Z3259,Z7143,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z681 78),(R Z4628 u109 109),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5707 u102 102) u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2598,Z6750,Z2598,Z2598⟩,⟨Z3540,(R Z7277 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R Z7482 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),Z5207,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2806,Z6929,Z2806,Z2806⟩⟩,⟨⟨Z303,Z4250,(R Z7666 u64 64),Z303⟩,⟨(R u86 Z1105 86),(R (R Z5371 u103 103) u126 126),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6350,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u57 Z3015 57),Z7065,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z515,(R Z4477 u102 102),Z515,Z515⟩,⟨(R u57 Z1251 57),(R Z5528 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2318 u46 46),Z6618,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3341,Z7180,Z3341,Z3341⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4692,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1500,(R (R Z5752 u103 103) u126 126),Z1500,Z1500⟩,⟨Z2659,Z6784,Z2659,Z2659⟩,⟨Z3591,(R Z7342 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3886,(R Z7530 u64 64),(R u4 Z146 4)⟩,⟨Z938,Z5234,Z938,Z938⟩,⟨Z1799,Z6176,Z1799,Z1799⟩,⟨(R u117 Z2847 117),Z6964,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4297,(R Z7711 u64 64),(R u4 Z345 4)⟩,⟨Z1129,(R Z5410 u126 126),Z1129,Z1129⟩,⟨(R u106 Z2166 106),Z6418,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3098 124),Z7085,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4511 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1310,(R (R Z5564 u109 109) u126 126),Z1310,Z1310⟩,⟨Z2413,Z6702,Z2413,Z2413⟩,⟨Z3386,Z7205,Z3386,Z3386⟩⟩,⟨⟨Z718,Z4936,Z718,Z718⟩,⟨(R u32 Z1559 32),(R Z5831 u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u124 Z2694 124),Z6824,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3642,Z7408,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4090 u109 109),Z7588,(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z5283 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z6254,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R Z2911 u104 104),Z6998,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4352 u91 91),Z7760,(R u1 Z395 1)⟩,⟨Z1164,(R (R Z5450 u91 91) u102 102),Z1164,Z1164⟩,⟨Z2215,Z6486,Z2215,Z2215⟩,⟨(R (R Z3182 u46 46) u64 64),Z7115,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4590 u109 109),Z599,Z599⟩,⟨Z1346,(R Z5674 u102 102),Z1346,Z1346⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6730 u64 64),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3445,Z7239,Z3445,Z3445⟩⟩,⟨⟨Z737,Z4975,Z737,Z737⟩,⟨Z1599,Z5960,Z1599,Z1599⟩,⟨(R u53 Z2726 53),Z6864,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,Z7429,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7435,(R u1 Z9 1)⟩,⟨Z742,(R Z4998 u102 102),Z742,Z742⟩,⟨(R (R Z1604 u91 91) u96 96),Z5974,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R Z6883 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4107,Z7602,(R u68 Z171 68)⟩,⟨(R u68 Z999 68),Z5303,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6284,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2920 57),(R Z7008 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4364 u91 91) u126 126),(R Z7768 u64 64),(R u65 Z418 65)⟩,⟨Z1176,(R (R Z5460 u91 91) u103 103),Z1176,Z1176⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R Z3234 u64 64),Z7123,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4606,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1363,(R (R Z5681 u102 102) u109 109),Z1363,Z1363⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6736,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3467,(R Z7247 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,Z7461,(R u65 Z26 65)⟩,⟨Z758,(R Z5035 u109 109),Z758,Z758⟩,⟨(R (R u32 Z1632 32) u64 64),Z6062,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2751 117),Z6907,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R Z4224 u109 109),Z7643,Z225⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5339,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u40 Z1986 40),Z6320,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u121 Z2944 121),Z7045,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4405,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1218,(R Z5499 u91 91),Z1218,Z1218⟩,⟨Z2242,(R Z6566 u64 64),Z2242,Z2242⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7165,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4641 u109 109) u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1470,(R (R Z5728 u103 103) u109 109),Z1470,Z1470⟩,⟨(R Z2611 u122 122),Z6756,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3563,(R Z7291 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,Z7492,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z887 u22 22),(R Z5216 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1740 106),Z6138,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2817 53),Z6936,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,(R Z4266 u102 102),(R Z7686 u64 64),Z321⟩,⟨(R u86 Z1116 86),(R Z5388 u126 126),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R u121 Z3037 121),Z7070,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4490 u102 102),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1280 121),(R Z5536 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2402 48),Z6634,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩,⟨⟨Z707,Z4706,Z707,Z707⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5795 u109 109),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2665,(R Z6792 u64 64),Z2665,Z2665⟩,⟨Z3601,Z7368,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4056,Z7567,(R u4 Z155 4)⟩,⟨(R Z964 u91 91),(R Z5254 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1816 u103 103),Z6194,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2892,Z6974,Z2892,Z2892⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4312,(R Z7731 u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1137,(R (R Z5419 u91 91) u102 102),Z1137,Z1137⟩,⟨(R u106 Z2177 106),Z6440,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7095,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4522 u103 103) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1317,Z5577,Z1317,Z1317⟩,⟨Z2418,Z6714,Z2418,Z2418⟩,⟨Z3417,Z7220,Z3417,Z3417⟩⟩,⟨⟨Z723,Z4946,Z723,Z723⟩,⟨Z1564,Z5856,Z1564,Z1564⟩,⟨(R u124 Z2703 124),Z6837,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3683,Z7415,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z7441,(R u1 Z13 1)⟩,⟨Z746,(R (R Z5004 u103 103) u109 109),Z746,Z746⟩,⟨(R u32 Z1609 32),Z6010,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2738 117),Z6889,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z4120,(R Z7611 u64 64),Z175⟩,⟨(R u68 Z1008 68),(R Z5318 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z6294,Z1871,Z1871⟩,⟨(R u57 Z2927 57),(R Z7021 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4368 u91 91),Z7788,(R u65 Z427 65)⟩,⟨Z1180,(R Z5476 u91 91),Z1180,Z1180⟩,⟨Z2228,Z6524,Z2228,Z2228⟩,⟨Z3244,Z7128,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z631 78),(R Z4615 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1396,(R Z5693 u102 102),Z1396,Z1396⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6740,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,(R Z7256 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7467 u64 64),(R u65 Z30 65)⟩,⟨(R u78 Z785 78),Z5194,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u1 Z1674 1),Z6090,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2755 53),Z6912,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4236,(R Z7651 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u117 Z1062 117),(R Z5357 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6332,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u57 Z2955 57),Z7051,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4414 u126 126),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1235,(R Z5505 u91 91),Z1235,Z1235⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6592,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3323,(R Z7172 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z690 78),(R Z4647 u109 109),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1479,(R Z5739 u103 103),Z1479,Z1479⟩,⟨Z2635,(R Z6763 u64 64),Z2635,Z2635⟩,⟨Z3575,Z7302,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,Z7501,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z901 86),(R Z5223 u102 102),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨(R u53 Z2821 53),Z6944,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u103 103),Z4278,Z7695,(R Z332 u103 103)⟩,⟨(R u86 Z1121 86),(R Z5393 u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6402,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u124 Z3085 124),Z7074,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4500 u102 102),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1293,(R Z5541 u103 103),Z1293,Z1293⟩,⟨(R u48 Z2406 48),(R Z6650 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩,⟨⟨Z711,Z4719,Z711,Z711⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5812 u126 126),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2672,(R Z6805 u64 64),Z2672,Z2672⟩,⟨Z3617,(R Z7391 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4068,Z7576,(R u68 Z159 68)⟩,⟨(R Z969 u91 91),(R (R Z5260 u103 103) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z6222,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2900,(R Z6981 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4326 u91 91) u103 103),Z7738,(R u68 Z371 68)⟩,⟨Z1156,(R Z5427 u91 91),Z1156,Z1156⟩,⟨Z2194,Z6450,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7105,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4538 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1326,(R (R (R Z5655 u102 102) u103 103) u109 109),Z1326,Z1326⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),Z6719,(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3424,Z7227,Z3424,Z3424⟩⟩,⟨⟨Z729,(R Z4952 u91 91),Z729,Z729⟩,⟨Z1569,Z5865,Z1569,Z1569⟩,⟨(R u124 Z2709 124),Z6846,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3691,Z7421,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z7448,(R u1 Z17 1)⟩,⟨Z750,(R (R Z5010 u103 103) u126 126),Z750,Z750⟩,⟨(R u32 Z1617 32),(R Z6026 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2742 117),Z6896,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4198,(R Z7631 u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1015 68),(R (R Z5325 u91 91) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),Z6304,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2936 121),(R Z7036 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,(R Z4380 u103 103),Z7801,Z436⟩,⟨(R u32 Z1191 32),(R (R Z5482 u91 91) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2234,(R Z6532 u64 64),Z2234,Z2234⟩,⟨Z3256,(R Z7136 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R Z651 u109 109),Z4619,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1418 u60 60),(R (R Z5700 u102 102) u126 126),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2582,Z6746,Z2582,Z2582⟩,⟨Z3505,Z7269,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R Z7473 u64 64),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z5202,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6110,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2780 117),Z6917,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,Z4240,(R Z7659 u64 64),Z281⟩,⟨(R u117 Z1069 117),(R Z5362 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6344,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u57 Z3012 57),Z7058,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z505,(R (R Z4470 u102 102) u103 103),Z505,Z505⟩,⟨(R u57 Z1245 57),(R (R Z5524 u102 102) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6600 u64 64),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3333,Z7177,Z3333,Z3333⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4686 u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1497,(R (R Z5745 u103 103) u126 126),Z1497,Z1497⟩,⟨Z2648,Z6780,Z2648,Z2648⟩,⟨Z3585,Z7334,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,Z7522,(R u68 (R u65 Z117 65) 68)⟩,⟨Z922,Z5229,Z922,Z922⟩,⟨Z1788,(R Z6166 u64 64),Z1788,Z1788⟩,⟨(R u117 Z2836 117),Z6957,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4292,Z7703,(R u4 Z339 4)⟩,⟨(R u86 Z1126 86),(R Z5406 u126 126),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2125 121),Z6410,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3095 124),(R Z7081 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4508 u102 102) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,Z5558,Z1300,Z1300⟩,⟨(R u48 Z2410 48),Z6682,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3382,Z7200,Z3382,Z3382⟩⟩,⟨⟨Z715,(R Z4929 u109 109),Z715,Z715⟩,⟨(R u32 Z1556 32),(R (R Z5826 u109 109) u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2691 u60 60),Z6818,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3635,Z7399,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4080 u103 103),Z7585,(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R Z5267 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6234,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2908 u104 104),Z6990,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z387,(R (R Z4340 u91 91) u109 109),(R Z7747 u64 64),Z387⟩,⟨Z1161,(R (R Z5445 u91 91) u102 102),Z1161,Z1161⟩,⟨Z2207,Z6462,Z2207,Z2207⟩,⟨(R (R Z3179 u46 46) u64 64),Z7109,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4548 u103 103) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1338 u122 122),(R (R (R Z5661 u102 102) u103 103) u126 126),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6724,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3430,Z7233,Z3430,Z3430⟩⟩,⟨⟨Z734,(R Z4967 u102 102),Z734,Z734⟩,⟨Z1593,Z5923,Z1593,Z1593⟩,⟨(R u53 Z2722 53),Z6854,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3721,Z7425,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7456,(R u65 Z22 65)⟩,⟨Z754,Z5028,Z754,Z754⟩,⟨(R (R u32 Z1628 32) u64 64),Z6044,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2747 117),Z6902,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4212 u103 103),Z7638,(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),(R Z5332 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u40 Z1937 40),Z6312,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2940 121),Z7041,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4392 u109 109),(R Z7832 u64 64),(R Z464 u42 42)⟩,⟨(R u86 Z1209 86),(R (R Z5487 u91 91) u109 109),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2238,Z6542,Z2238,Z2238⟩,⟨Z3260,(R Z7144 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4630 u109 109),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1447,(R (R Z5717 u103 103) u109 109),Z1447,Z1447⟩,⟨Z2602,Z6752,Z2602,Z2602⟩,⟨Z3543,Z7284,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,Z7486,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z854 65),(R Z5208 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),Z6122,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2807 53),(R Z6931 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,Z4252,(R Z7672 u64 64),Z304⟩,⟨(R u86 Z1108 86),(R Z5372 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6354,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7066,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z517,(R Z4478 u102 102),Z517,Z517⟩,⟨(R u121 Z1268 121),(R (R Z5530 u102 102) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2319 u46 46),Z6620,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4695,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1501 32),(R Z5790 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2660,Z6785,Z2660,Z2660⟩,⟨Z3593,Z7351,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3914 u91 91),Z7536,(R u4 Z150 4)⟩,⟨Z940,(R (R Z5247 u102 102) u103 103),Z940,Z940⟩,⟨Z1805,Z6178,Z1805,Z1805⟩,⟨Z2859,Z6968,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),Z4299,Z7713,(R u4 Z346 4)⟩,⟨Z1130,Z5411,Z1130,Z1130⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6422,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7087,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4512 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1311,(R Z5565 u109 109),Z1311,Z1311⟩,⟨Z2414,Z6704,Z2414,Z2414⟩,⟨Z3390,Z7207,Z3390,Z3390⟩⟩,⟨⟨Z719,(R Z4937 u91 91),Z719,Z719⟩,⟨(R u32 Z1560 32),(R Z5834 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2696,Z6827,Z2696,Z2696⟩,⟨Z3645,Z7409,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4091 u109 109),Z7595,(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R Z5288 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z6262,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2914 57),Z6999,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4354 u91 91),Z7761,(R u1 Z396 1)⟩,⟨Z1165,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1165,Z1165⟩,⟨Z2216,(R Z6489 u64 64),Z2216,Z2216⟩,⟨(R Z3183 u46 46),Z7116,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z615,Z4600,Z615,Z615⟩,⟨Z1347,(R Z5675 u102 102),Z1347,Z1347⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6731,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3446,Z7240,Z3446,Z3446⟩⟩,⟨⟨Z738,(R Z4977 u126 126),Z738,Z738⟩,⟨(R (R Z1600 u91 91) u96 96),Z5962,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2727 53),(R Z6868 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3733,Z7431,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3741,Z7436,(R u1 Z10 1)⟩,⟨Z743,(R (R Z5000 u102 102) u126 126),Z743,Z743⟩,⟨(R Z1605 u91 91),Z5986,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u53 Z2735 53),Z6884,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4108,Z7603,(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R Z5305 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z6286,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2921 57),Z7014,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4365 u91 91),(R Z7775 u64 64),(R u65 Z421 65)⟩,⟨Z1177,(R (R (R Z5462 u91 91) u103 103) u126 126),Z1177,Z1177⟩,⟨Z2224,Z6502,Z2224,Z2224⟩,⟨(R Z3235 u64 64),Z7125,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4608,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1364,(R (R Z5683 u102 102) u109 109),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6737,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z7463,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z5046,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1659,Z6066,Z1659,Z1659⟩,⟨(R u117 Z2752 117),Z6908,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z4230,Z7644,Z228⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5352 u102 102) u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1995,Z6322,Z1995,Z1995⟩,⟨(R (R u121 Z2945 121) u122 122),Z7046,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u106 Z476 106),Z4406,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u86 Z1221 86),(R (R Z5501 u91 91) u126 126),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u48 Z2247 48),(R Z6568 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3317,(R Z7166 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4642 u109 109) u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1471,(R (R (R Z5730 u103 103) u109 109) u126 126),Z1471,Z1471⟩,⟨Z2613,Z6759,Z2613,Z2613⟩,⟨Z3566,Z7295,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7494,Z88⟩,⟨Z888,(R Z5218 u91 91),Z888,Z888⟩,⟨(R u106 Z1746 106),Z6142,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2818 53),Z6937,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R Z4268 u102 102),(R Z7687 u64 64),Z328⟩,⟨(R u86 Z1117 86),Z5389,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2095 57),Z6392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3039 121),Z7071,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z541,(R Z4494 u102 102),Z541,Z541⟩,⟨(R Z1282 u91 91),(R Z5537 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u48 Z2403 48),Z6642,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩,⟨⟨Z708,Z4708,Z708,Z708⟩,⟨(R u86 Z1531 86),(R Z5805 u126 126),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2666,Z6795,Z2666,Z2666⟩,⟨Z3613,(R Z7369 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4058,Z7568,(R u4 Z156 4)⟩,⟨Z966,(R (R Z5256 u102 102) u126 126),Z966,Z966⟩,⟨(R Z1817 u103 103),Z6202,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2894,Z6977,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z361 68),(R Z4314 u91 91),(R Z7732 u64 64),(R u68 Z361 68)⟩,⟨Z1146,(R (R Z5420 u91 91) u103 103),Z1146,Z1146⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6442,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3105,Z7096,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4524 u103 103) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1319,Z5583,Z1319,Z1319⟩,⟨Z2419,Z6715,Z2419,Z2419⟩,⟨Z3418,Z7224,Z3418,Z3418⟩⟩,⟨⟨Z724,Z4948,Z724,Z724⟩,⟨Z1566,Z5859,Z1566,Z1566⟩,⟨Z2704,(R Z6838 u64 64),Z2704,Z2704⟩,⟨Z3684,Z7416,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z7442,(R u1 Z14 1)⟩,⟨Z747,(R Z5006 u103 103),Z747,Z747⟩,⟨(R u32 Z1611 32),Z6018,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2739 117),Z6891,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4190,(R Z7617 u64 64),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R (R Z5319 u91 91) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6298,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),Z7028,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4374 u102 102),(R Z7790 u64 64),(R u65 Z428 65)⟩,⟨Z1181,(R Z5477 u91 91),Z1181,Z1181⟩,⟨Z2230,Z6526,Z2230,Z2230⟩,⟨Z3245,Z7129,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z633 78),(R Z4616 u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1399 32),(R (R Z5696 u102 102) u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2560,Z6741,Z2560,Z2560⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7469,(R u65 Z31 65)⟩,⟨(R u78 Z786 78),(R Z5196 u102 102),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1689 65),Z6092,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2758 53),Z6914,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4237,Z7652,(R u78 Z256 78)⟩,⟨(R u117 Z1064 117),(R Z5358 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u40 Z2033 40),Z6338,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2999,(R Z7052 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4418,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u57 Z1239 57),(R (R Z5508 u91 91) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2276 124),Z6594,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3325,Z7173,Z3325,Z3325⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4648 u109 109),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1485,(R (R Z5741 u103 103) u126 126),Z1485,Z1485⟩,⟨Z2639,Z6767,Z2639,Z2639⟩,⟨Z3577,Z7304,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,Z7510,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z908 86),(R Z5224 u103 103),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1770,Z6160,Z1770,Z1770⟩,⟨(R u53 Z2822 53),(R Z6945 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4284 u109 109),(R Z7696 u64 64),(R Z333 u103 103)⟩,⟨(R u86 Z1123 86),(R (R Z5395 u109 109) u126 126),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6404,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u124 Z3086 124),Z7077,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z546,(R (R Z4505 u102 102) u126 126),Z546,Z546⟩,⟨Z1294,(R Z5551 u109 109),Z1294,Z1294⟩,⟨(R u48 Z2407 48),(R Z6652 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3376,Z7194,Z3376,Z3376⟩⟩,⟨⟨Z712,Z4720,Z712,Z712⟩,⟨Z1553,Z5813,Z1553,Z1553⟩,⟨Z2678,Z6806,Z2678,Z2678⟩,⟨Z3619,(R Z7396 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4074 u102 102),(R Z7577 u64 64),(R u68 Z160 68)⟩,⟨Z970,(R Z5263 u103 103),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6224,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2903,Z6983,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4328 u91 91) u103 103),Z7739,(R u68 Z372 68)⟩,⟨Z1157,(R (R Z5429 u91 91) u126 126),Z1157,Z1157⟩,⟨Z2196,Z6452,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7106 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4539 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1328,(R (R Z5657 u102 102) u103 103),Z1328,Z1328⟩,⟨(R (R Z2450 u109 109) u112 112),Z6720,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3425,Z7228,Z3425,Z3425⟩⟩,⟨⟨Z730,(R (R Z4955 u91 91) u103 103),Z730,Z730⟩,⟨Z1570,(R Z5868 u126 126),Z1570,Z1570⟩,⟨(R u124 Z2710 124),(R Z6847 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3692,(R Z7422 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,Z7450,(R u1 Z18 1)⟩,⟨Z751,(R Z5011 u103 103),Z751,Z751⟩,⟨(R u32 Z1618 32),(R Z6028 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2743 117),Z6898,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4200,Z7633,(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R Z5326 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),Z6306,(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨(R u121 Z2937 121),Z7037,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,Z4386,(R Z7816 u64 64),Z440⟩,⟨(R u32 Z1200 32),(R (R Z5483 u91 91) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2235,Z6534,Z2235,Z2235⟩,⟨Z3257,Z7138,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z679 78),Z4620,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u124 Z1435 124),(R (R Z5703 u102 102) u126 126),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2583,(R Z6747 u64 64),Z2583,Z2583⟩,⟨Z3538,Z7273,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3841,Z7480,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),Z5204,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6920,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z301,(R Z4246 u126 126),Z7662,Z301⟩,⟨(R u86 Z1103 86),(R (R Z5365 u103 103) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6346 u64 64),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u57 Z3013 57),Z7059,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z512,(R (R Z4471 u102 102) u103 103),Z512,Z512⟩,⟨(R u57 Z1248 57),(R Z5526 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z6602,Z2308,Z2308⟩,⟨Z3337,Z7178,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z695 78),(R Z4688 u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1498,(R (R Z5748 u103 103) u126 126),Z1498,Z1498⟩,⟨Z2649,Z6781,Z2649,Z2649⟩,⟨Z3586,Z7335,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,Z7523,(R u68 (R u65 Z118 65) 68)⟩,⟨Z928,Z5231,Z928,Z928⟩,⟨Z1790,(R Z6168 u64 64),Z1790,Z1790⟩,⟨(R u117 Z2843 117),(R Z6958 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4294,(R Z7704 u64 64),(R u4 Z340 4)⟩,⟨(R u86 Z1127 86),Z5407,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6414,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u124 Z3096 124),Z7083,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4509 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,(R Z5560 u109 109),Z1302,Z1302⟩,⟨(R u48 Z2411 48),(R Z6686 u64 64),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R Z7201 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z716,Z4933,Z716,Z716⟩,⟨(R u32 Z1557 32),(R Z5827 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2692 u60 60),Z6821,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3637,Z7400,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4086,Z7586,(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R Z5277 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6236,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2909 u104 104),(R Z6991 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u91 91),Z7749,(R u1 Z389 1)⟩,⟨Z1162,(R (R (R Z5446 u91 91) u102 102) u109 109),Z1162,Z1162⟩,⟨Z2210,Z6466,Z2210,Z2210⟩,⟨(R Z3180 u64 64),Z7110,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4549 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1339 u122 122),(R (R Z5662 u102 102) u103 103),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u48 Z2461 48),Z6726,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3441,Z7235,Z3441,Z3441⟩⟩,⟨⟨Z735,(R Z4968 u103 103),Z735,Z735⟩,⟨Z1594,Z5954,Z1594,Z1594⟩,⟨(R u53 Z2724 53),(R Z6855 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3726,Z7426,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7458,(R u65 Z23 65)⟩,⟨Z755,(R Z5030 u109 109),Z755,Z755⟩,⟨(R (R u32 Z1629 32) u64 64),Z6052,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2748 117),Z6904,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4218,Z7640,(R u65 Z214 65)⟩,⟨(R u53 Z1039 53),Z5334,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u40 Z1981 40),Z6314,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u121 Z2941 121),Z7042,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4398,(R Z7847 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u86 Z1211 86),(R Z5495 u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2239,Z6552,Z2239,Z2239⟩,⟨Z3261,Z7147,Z3261,Z3261⟩⟩,⟨⟨(R u78 Z683 78),(R Z4632 u109 109),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1450,(R Z5721 u103 103),Z1450,Z1450⟩,⟨(R Z2607 u122 122),Z6753,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3546,Z7285,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R Z7487 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z859,(R (R Z5210 u91 91) u102 102),Z859,Z859⟩,⟨Z1735,Z6126,Z1735,Z1735⟩,⟨(R u53 Z2808 53),Z6933,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z306,(R Z4254 u91 91),Z7679,Z306⟩,⟨(R u86 Z1113 86),(R Z5382 u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6358,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7067 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z518,(R Z4479 u102 102),Z518,Z518⟩,⟨(R u121 Z1270 121),(R Z5531 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2320 u46 46),Z6622,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3352,Z7186,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z699 78),Z4696,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1504 32),(R Z5791 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2661,Z6788,Z2661,Z2661⟩,⟨Z3594,Z7353,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3930 u103 103),(R Z7538 u64 64),(R u4 Z152 4)⟩,⟨Z941,(R Z5249 u102 102),Z941,Z941⟩,⟨(R Z1813 u103 103),Z6182,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u40 Z2878 40),(R Z6970 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4300,(R Z7717 u64 64),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1134,(R Z5413 u126 126),Z1134,Z1134⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6424,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7092,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4518 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1314,Z5573,Z1314,Z1314⟩,⟨Z2415,(R Z6706 u64 64),Z2415,Z2415⟩,⟨Z3412,Z7213,Z3412,Z3412⟩⟩,⟨⟨Z720,Z4938,Z720,Z720⟩,⟨(R u32 Z1561 32),(R (R Z5837 u109 109) u126 126),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u124 Z2697 124),(R Z6828 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3647,(R Z7410 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4098,(R Z7596 u64 64),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R Z5291 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z6266,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2916 57),(R Z7000 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4355 u91 91),(R Z7762 u64 64),(R u1 Z398 1)⟩,⟨Z1167,(R (R Z5453 u91 91) u102 102),Z1167,Z1167⟩,⟨Z2219,(R Z6490 u64 64),Z2219,Z2219⟩,⟨Z3211,(R Z7117 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨Z1349,(R Z5676 u102 102),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6732,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3460,Z7243,Z3460,Z3460⟩⟩,⟨⟨Z739,Z4978,Z739,Z739⟩,⟨(R (R Z1601 u91 91) u96 96),Z5966,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),Z6876,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,Z7432,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31778 ok31778)
