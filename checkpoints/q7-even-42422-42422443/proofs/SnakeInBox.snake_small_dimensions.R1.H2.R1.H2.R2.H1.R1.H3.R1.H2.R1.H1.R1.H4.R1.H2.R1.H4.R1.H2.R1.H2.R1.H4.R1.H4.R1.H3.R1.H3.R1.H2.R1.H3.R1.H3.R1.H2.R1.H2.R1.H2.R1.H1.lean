import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s38442 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227913) (lf 122055320633358) (lf 90119)) (node (lf 56628003282983) (lf 126452897726548) (lf 999903583229427768) (lf 56628003282983)) (node (lf 109964384813188) (lf 1144052855897833524) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384601) (lf 3178813) (lf 7010456384819777716246) (lf 1384601)) (node (lf 130304007577765) (lf 1035953267547095140) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249052440094292082700) (lf 138553766740046) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1007727) (lf 1022424879364341808) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 3309929) (lf 7969849208440028119066) (lf 10134659219)) (node (lf 1482931) (lf 138550008463404) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 8486511200076538052698) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 1044959922079203408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832328853) (lf 95666437783598) (lf 7674674287159932289060) (lf 14832328853)) (node (lf 2039993) (lf 1135024765519183918) (lf 2039993) (lf 2039993)) (node (lf 6241869909) (lf 1022418279878557708) (lf 6241869909) (lf 6241869909)) (node (lf 66527500640313) (lf 7969876222341210996748) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335435) (lf 3211543) (lf 999913476015652878) (lf 1335435)) (node (lf 3825541159) (lf 1026938371845161046) (lf 990899676335603772) (lf 3825541159)) (node (lf 1035937878814244998) (lf 1135024766324490298) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3440973) (lf 8560009908611962896406) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1080990363332509798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 1026940568519524436) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859787) (lf 1022435875017654328) (lf 1859787) (lf 1859787))) (node (node (lf 12147925139) (lf 3359091) (lf 999890387479085088) (lf 12147925139)) (node (lf 33538930286629) (lf 1135026964408254508) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 9372026973210245202010) (lf 1777753) (lf 1777753)) (node (lf 2023669) (lf 7674485122781442850828) (lf 2023669) (lf 2023669))) (node (node (lf 4228128791) (lf 1008905279020367879) (lf 999907979933827108) (lf 4228128791)) (node (lf 1126004372998013082) (lf 9150666020136072118318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139652943790294) (lf 1022405085873045518) (lf 139652943790294) (lf 139652943790294)) (node (lf 9187586568371679461560) (lf 7010438366023221690382) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 122887) (lf 3211559) (lf 999887088138846228) (lf 122887)) (node (lf 15637815465) (lf 1080983766262743130) (lf 999913479236878398) (lf 15637815465)) (node (lf 14027399367) (lf 8855473085556978401338) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 1022438072430329888) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 783705509597364358) (lf 3424599) (lf 999903580947726358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 1144046255204073477) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933395) (lf 1144039658134208596) (lf 5704933395) (lf 5704933395)) (node (lf 16980484325) (lf 14898978876) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 3383707) (lf 855771894291857440) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1135043457082916908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 1135043460572577888) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131109) (lf 8559964867118130970636) (lf 8121131109) (lf 8121131109))) (node (node (lf 1843361) (lf 1026922978548154426) (lf 999906880556400678) (lf 1843361)) (node (lf 2089151) (lf 1008905279020630068) (lf 2089151) (lf 2089151)) (node (lf 123710025179345) (lf 124809469083662) (lf 123710025179345) (lf 123710025179345)) (node (lf 17114783967) (lf 999883789201260558) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 335897) (lf 3277107) (lf 882786895388966932) (lf 335897)) (node (lf 12550758539) (lf 1035951066443415557) (lf 999920076709396548) (lf 12550758539)) (node (lf 14698504387) (lf 16912121934) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803301) (lf 1044959919126413348) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715087) (lf 3440993) (lf 7231844337501482516506) (lf 10805715087)) (node (lf 11879702673) (lf 1135002775152082988) (lf 11879702673) (lf 11879702673)) (node (lf 51132995510293) (lf 8855446079352376918102) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718439) (lf 1022438074846249028) (lf 17114718439) (lf 17114718439))) (node (node (lf 6107127827) (lf 1008900880973791239) (lf 999907979665391648) (lf 6107127827)) (node (lf 1107989974287270038) (lf 9150422825756193669166) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610379350219) (lf 1135043460975231078) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147479) (lf 999890386136907788) (lf 8121147479) (lf 8121147479))) (node (node (lf 88253503491431971867082756) (lf 131950455947342) (lf 7674728336952530599984) (lf 88253503491431971867082756)) (node (lf 104465954111648) (lf 1135030263480057908) (lf 104465954111648) (lf 104465954111648)) (node (lf 8302034753247350751392) (lf 1022435872601735188) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2040049) (lf 7305658328797149446158) (lf 2040049) (lf 2040049))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 999903580410855438) (lf 155659)) (node (lf 10847144907794660253702) (lf 131950455947348) (lf 7969930289725995352120) (lf 10847144907794660253702)) (node (lf 1630279) (lf 1116994970222968890) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1044959918186889238) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1138699) (lf 3350935) (lf 8117261029244364079126) (lf 1138699)) (node (lf 8707655931444491223180) (lf 1080989262411497479) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285802430476) (lf 138554572144718) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 811051) (lf 936845487771353136) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 3441003) (lf 999907979262738458) (lf 10403111059)) (node (lf 1532083) (lf 1008900880974118956) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 9371954915616207143002) (lf 119311441649815) (lf 119311441649815)) (node (lf 16174948529) (lf 124809469689944) (lf 16174948529) (lf 16174948529))) (node (node (lf 14832377997) (lf 1080959577006932014) (lf 882795691481989156) (lf 14832377997)) (node (lf 34638710399027) (lf 1135026964542472238) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353243) (lf 1022424876948422668) (lf 16980353243) (lf 16980353243)) (node (lf 13872496542763149099064) (lf 7969930265536739541004) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597603) (lf 3490079) (lf 999920073085517838) (lf 1597603)) (node (lf 7046766629) (lf 1117010364392734806) (lf 990906273405468732) (lf 7046766629)) (node (lf 1646665) (lf 1135026965347778618) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1022413883174158368) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3408207) (lf 7010555464011580047382) (lf 1155085)) (node (lf 105015240155307) (lf 1117019160485757030) (lf 105015240155307) (lf 105015240155307)) (node (lf 6510223377) (lf 138553095569492) (lf 6510223377) (lf 6510223377)) (node (lf 1663147) (lf 104460248924220) (lf 1663147) (lf 1663147))) (node (node (lf 5838659603) (lf 3539315) (lf 7674638256163890004000) (lf 5838659603)) (node (lf 93091568025198314593337380) (lf 9150593961442522431532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 8486529217773582450784) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007219) (lf 8559928838321111941132) (lf 2007219) (lf 2007219))) (node (node (lf 4228079631) (lf 1080962875541815348) (lf 8117540260117842952228) (lf 4228079631)) (node (lf 1423171021246464044) (lf 1144052855495180334) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555735073) (lf 1022413881966198798) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072827) (lf 7969669057857863204878) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1171591) (lf 3440941) (lf 7231862348601457147924) (lf 1171591)) (node (lf 3959791659) (lf 1117012563281772634) (lf 8560262132181328658494) (lf 3959791659)) (node (lf 14564270277) (lf 9150666026733141884986) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 1044959918857977888) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 3211609) (lf 7674737329858134196246) (lf 1187857)) (node (lf 62125695688749) (lf 138555109081093) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 1144040757645852756) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 127558583386172) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268893333) (lf 3506559) (lf 122056528592928) (lf 10268893333)) (node (lf 12819308711) (lf 8412526041208705155118) (lf 12819308711) (lf 12819308711)) (node (lf 1008925627905540248) (lf 9150621013826612281444) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564533) (lf 7231844329804901122060) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422871587) (lf 138550948438074) (lf 8560226090190170095654) (lf 3422871587)) (node (lf 140200551866543) (lf 138550545383476) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 1022405086275698708) (lf 123710025113761) (lf 123710025113761)) (node (lf 17114833137) (lf 720654009731645454) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1106053) (lf 3178809) (lf 1044916484390223892) (lf 1106053)) (node (lf 24741897609229) (lf 1080987064797626464) (lf 999920076843614278) (lf 24741897609229)) (node (lf 6241787979) (lf 1008926169741606990) (lf 6241787979) (lf 6241787979)) (node (lf 136904835899561) (lf 124805710315558) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456909) (lf 3375461) (lf 999887088541499418) (lf 11879456909)) (node (lf 16174686381) (lf 8486313016404165951532) (lf 16174686381) (lf 16174686381)) (node (lf 102762974708232082422267924) (lf 8486529212276024311894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722499121) (lf 1022435875957178438) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627475) (lf 1035922479140667399) (lf 8560226086891635212320) (lf 12550627475)) (node (lf 1515577) (lf 1116988373153202222) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 9372063014101892137072) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712130791) (lf 8117360102938608271372) (lf 16712130791) (lf 16712130791))) (node (node (lf 99517413499043) (lf 16912523342) (lf 8117504237917893689392) (lf 99517413499043)) (node (lf 14161584323) (lf 9150611980239078457396) (lf 14161584323) (lf 14161584323)) (node (lf 811075) (lf 1022401787874983958) (lf 811075) (lf 811075)) (node (lf 3162371) (lf 7010555459613533536270) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 999906878945787918) (lf 1138821)) (node (lf 11745419427) (lf 16912121861) (lf 999920075904090168) (lf 11745419427)) (node (lf 56630687948871) (lf 1026922976333430842) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 124804905009178) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812062219) (lf 3293509) (lf 6789122477532624715798) (lf 1812062219)) (node (lf 1433647) (lf 1117018059967332359) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 139654889193550) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941731) (lf 138003608895536) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 3285391) (lf 999917874867535898) (lf 14161240211)) (node (lf 12550824083) (lf 138550008512556) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 1135032465053483098) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 124809469722716) (lf 974947) (lf 974947))) (node (node (lf 120957017735316) (lf 138550142418951) (lf 8117423166527531106340) (lf 120957017735316)) (node (lf 94905178124558541550665770) (lf 9150593962542034059310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862875) (lf 1022438071088152588) (lf 140202833862875) (lf 140202833862875)) (node (lf 16712114409) (lf 999917873928011788) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 172037) (lf 3244321) (lf 7674539170375017906196) (lf 172037)) (node (lf 11342766245) (lf 138552827502678) (lf 122060555386940) (lf 11342766245)) (node (lf 7047028807) (lf 8855446063959214129210) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 124805307662368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11611021453) (lf 3539279) (lf 7010591492808599076886) (lf 11611021453)) (node (lf 105015240155279) (lf 138553901244518) (lf 105015240155279) (lf 105015240155279)) (node (lf 131955422724240) (lf 1080987063388209236) (lf 131955422724240) (lf 131955422724240)) (node (lf 925805) (lf 108858295500860) (lf 925805) (lf 925805))) (node (node (lf 963853893275631750) (lf 3424633) (lf 8560081971703559094304) (lf 963853893275631750)) (node (lf 101716973740181) (lf 1135032461966475308) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865689) (lf 9371972933313251541088) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603))) (node (node (lf 1288063580436086798) (lf 138550545784884) (lf 7969786164642314584102) (lf 1288063580436086798)) (node (lf 4228341807) (lf 8855274923874838855732) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401323098144) (lf 855762001170251790) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 16980484317) (lf 5903651735997144842254) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 57349) (lf 3440943) (lf 8560027921910960783380) (lf 57349)) (node (lf 11745468587) (lf 138553095569415) (lf 999907982081310788) (lf 11745468587)) (node (lf 15638143177) (lf 9372062984415078187066) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 90166597746724) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957263) (lf 3391835) (lf 8117504223624242528278) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 1144050653720461432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 138555109081172) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 972881979761164350) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 16912523271) (lf 8117423164328507850784) (lf 10805780629)) (node (lf 12819259543) (lf 9371756733043346669614) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454455960) (lf 1135039062794436708) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114357) (lf 8560009903114404757516) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476983971) (lf 8926167118) (lf 882802288551755824) (lf 11476983971)) (node (lf 1564857) (lf 8486484157588052852788) (lf 1564857) (lf 1564857)) (node (lf 123709890961569) (lf 1022418280415428628) (lf 123709890961569) (lf 123709890961569)) (node (lf 2089209) (lf 7969714093854136991758) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1646727) (lf 3309881) (lf 8117504222524730900500) (lf 1646727)) (node (lf 59927477755949) (lf 1117015861950873696) (lf 8560262142076933308496) (lf 59927477755949)) (node (lf 7315529797) (lf 1144034160575987790) (lf 7315529797) (lf 7315529797)) (node (lf 9150666052579048063144) (lf 1022431475763118118) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14027202705) (lf 3506533) (lf 7969786158045244817434) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 9371756731943835041836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587207) (lf 8855473100950141190230) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510795824) (lf 1044959921408114758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698373275) (lf 1116987274514333740) (lf 8560280130087163756576) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 981880382318870574) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675210) (lf 1022395190134030348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783959) (lf 7674674273965792755724) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905692598437) (lf 117656670355540) (lf 999920075367219248) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 9150620987438333214772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 1022413882503069718) (lf 1859779) (lf 1859779)) (node (lf 3293443) (lf 8117360104038119899150) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 999907978457432078) (lf 1204359)) (node (lf 8486285992611741450374) (lf 139646903238740) (lf 990896377800671292) (lf 8486285992611741450374)) (node (lf 118210990497987) (lf 138550948036666) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074083391570215076) (lf 1022435873004388378) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476770955) (lf 3293511) (lf 7674566193072293806102) (lf 11476770955)) (node (lf 26941189316623) (lf 138553766739975) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465225) (lf 1117010363385823316) (lf 5436465225) (lf 5436465225)) (node (lf 1958115) (lf 855785090914435128) (lf 1958115) (lf 1958115))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 8117306070738196004896) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 8265123224305089069100) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 1135033564565127258) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 5903597691702104670220) (lf 811091) (lf 811091))) (node (node (lf 2214813719) (lf 98964972666932) (lf 7969876235535350530084) (lf 2214813719)) (node (lf 94905178124557991190806554) (lf 1135032462100693038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123160269373654) (lf 1022398488803180558) (lf 123160269373654) (lf 123160269373654)) (node (lf 16712016089) (lf 5682272792713718054926) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1220741) (lf 3227941) (lf 7231844334202947633172) (lf 1220741)) (node (lf 11879653541) (lf 1026940570734198874) (lf 8117459209618201296958) (lf 11879653541)) (node (lf 5973352521) (lf 8855464078357723643962) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 1022425977802244128) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5301739535) (lf 3473749) (lf 122055857504278) (lf 5301739535)) (node (lf 131403384938639) (lf 138554572144645) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1035953265466703956) (lf 1728595) (lf 1728595)) (node (lf 892973) (lf 118753900298300) (lf 892973) (lf 892973))) (node (node (lf 3825410071) (lf 3187075) (lf 7969822190140798730272) (lf 3825410071)) (node (lf 134702591025301) (lf 1135033561478119468) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048106303450790821912) (lf 9371981940512506298464) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1859763) (lf 7231799293808627335180) (lf 1859763) (lf 1859763))) (node (node (lf 6509830161) (lf 102263641718842) (lf 8560118003799113007142) (lf 6509830161)) (node (lf 1564859) (lf 1080962874132250676) (lf 1564859) (lf 1564859)) (node (lf 123710025212121) (lf 936826794463068174) (lf 123710025212121) (lf 123710025212121)) (node (lf 14093884496544902529086) (lf 7231817309306648477710) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 204805) (lf 3244337) (lf 7674674278363839266836) (lf 204805)) (node (lf 11745452195) (lf 1026943867054456837) (lf 8560226106682844512324) (lf 11745452195)) (node (lf 745547) (lf 123151745450062) (lf 745547) (lf 745547)) (node (lf 136904835916005) (lf 1022431475628900388) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 3539291) (lf 1044957169407819798) (lf 3288604689)) (node (lf 11879702701) (lf 139654889267326) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 9150566962934502342742) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449731119) (lf 1044959920871243838) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563942553) (lf 810742499986800684) (lf 7969876233336327274528) (lf 14563942553)) (node (lf 16577454231) (lf 8043618181331607306286) (lf 16577454231) (lf 16577454231)) (node (lf 12765696388745191309338) (lf 1144052859119059044) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1135043461982748852) (lf 7969732107153134878732) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29140078338083) (lf 125353386082382) (lf 7674701315354766327856) (lf 29140078338083)) (node (lf 12416589985) (lf 9371927873127721943092) (lf 12416589985) (lf 12416589985)) (node (lf 15101272273) (lf 1022421578950361108) (lf 15101272273) (lf 15101272273)) (node (lf 2072825) (lf 7305649321597894688782) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1646725) (lf 3440955) (lf 999920073488171028) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 138553498591328) (lf 999920078051573848) (lf 90673421238059478307651596)) (node (lf 7315628101) (lf 138553498271822) (lf 7315628101) (lf 7315628101)) (node (lf 9150666052578913616040) (lf 1022418282294476848) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812111379) (lf 3424615) (lf 999900282681229338) (lf 1812111379)) (node (lf 3557187603) (lf 9371783753541599313964) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419557713788950) (lf 1135043459901489238) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507057856721) (lf 990906275485941840) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805797013) (lf 138550008184839) (lf 7010555471708161441828) (lf 10805797013)) (node (lf 12416622745) (lf 1116988373153251374) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 1022405085738827788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023639) (lf 122055186415628) (lf 2023639) (lf 2023639))) (node (node (lf 8412526037914533249156) (lf 123154362794068) (lf 122058139205688) (lf 8412526037914533249156)) (node (lf 6778593349) (lf 1135039059573211188) (lf 6778593349) (lf 6778593349)) (node (lf 64328477483077) (lf 1022424877619511318) (lf 64328477483077) (lf 64328477483077)) (node (lf 3547567) (lf 7305739393590442262542) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 7674701296663068655630) (lf 155655)) (node (lf 10846892702916925472774) (lf 131948912214021) (lf 7674728341350577111096) (lf 10846892702916925472774)) (node (lf 1026930679425286276) (lf 1008908577555464250) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 1022438071759241238) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646745) (lf 3244349) (lf 7231817313704694988822) (lf 1646745)) (node (lf 130304007577741) (lf 1035953265466703879) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688330010636) (lf 1080990361923141710) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 909387) (lf 1022425978875985968) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 3342697) (lf 8117423161029972967450) (lf 10403094675)) (node (lf 12550840499) (lf 1144008871808450604) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 8855446081551400173658) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145169) (lf 1022438076188426328) (lf 16175145169) (lf 16175145169))) (node (node (lf 14832328845) (lf 981880382318559239) (lf 8117396144929766834212) (lf 14832328845)) (node (lf 16711622825) (lf 8265123225404600696878) (lf 16711622825) (lf 16711622825)) (node (lf 6510321749) (lf 76972458213388) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 999906878811570188) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3277079) (lf 8560226076996030562318) (lf 1597579)) (node (lf 7046766631) (lf 1035945571099918422) (lf 122058944577596) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 8265123232001670463546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 1022407286104293408) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3457357) (lf 999889287296352278) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 1080990363466727526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 1035947767908483156) (lf 6510223433) (lf 6510223433)) (node (lf 1859755) (lf 1022438074040942648) (lf 1859755) (lf 1859755))) (node (node (lf 12147957909) (lf 3391859) (lf 6789194540624220913696) (lf 12147957909)) (node (lf 33538930286613) (lf 9371927868729675431980) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348821) (lf 1135043460169924698) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 7969633027961332547596) (lf 2056437) (lf 2056437))) (node (node (lf 4228128783) (lf 1026919680013271092) (lf 7969930278730879074340) (lf 4228128783)) (node (lf 1126002723126591642) (lf 1135039059170557998) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 1022407284896333838) (lf 1843297) (lf 1843297)) (node (lf 1040507) (lf 7231799294908138962958) (lf 1040507) (lf 1040507)))) (node (node (node (lf 188423) (lf 3227943) (lf 8560009907512451268628) (lf 188423)) (node (lf 15637881001) (lf 1080983764853276679) (lf 8560226103384309628990) (lf 15637881001)) (node (lf 14564270279) (lf 9150620990736868098106) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 1130524463487221792) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 79174434898054) (lf 3473751) (lf 8560145016600784257046) (lf 79174434898054)) (node (lf 8781505959783715618958) (lf 1144046255673950320) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 1080990361923141716) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 15235530812) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825475609) (lf 3408255) (lf 936836688792485920) (lf 3825475609)) (node (lf 1098977826827436180) (lf 9372062976718496792620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043081) (lf 9372063005305799114848) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131093) (lf 7969687071156861091852) (lf 8121131093) (lf 8121131093))) (node (node (lf 2617548835) (lf 1080966174076698682) (lf 999907980068044838) (lf 2617548835)) (node (lf 17114325167) (lf 1026919677798547508) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 138003608616974) (lf 15101321433) (lf 15101321433)) (node (lf 17114718431) (lf 8559982882616152113166) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598041) (lf 3424565) (lf 936830091722719252) (lf 598041)) (node (lf 6862972516324592599178) (lf 1035951068523839584) (lf 8117504250012521594950) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 139646433132622) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388489) (lf 1022413883576811558) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456911) (lf 3473761) (lf 7674566195271317061658) (lf 11879456911)) (node (lf 16174686383) (lf 9371729710346070769708) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632900) (lf 9150593984532266614870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 124809469526084) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959644171) (lf 1026915281966759980) (lf 7969930276531855818784) (lf 3959644171)) (node (lf 1107986675349635222) (lf 1135009372356165678) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610379350171) (lf 9372063008604333998182) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800679) (lf 7010555458514021908492) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 136347495546885) (lf 8117450194722365145136) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 9371954894725486215220) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1022438071625023508) (lf 1859683) (lf 1859683)) (node (lf 2040033) (lf 7674593210272011567118) (lf 2040033) (lf 2040033))))) (node (node (node (node (lf 286731) (lf 3244301) (lf 8560145012202737745934) (lf 286731)) (node (lf 10847144907794593103878) (lf 136348368306260) (lf 8117504242315940200504) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 138550947987514) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 1022405086678351898) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1006739467) (lf 3547567) (lf 999883789738131478) (lf 1006739467)) (node (lf 1062946280693907596) (lf 1080989263955099748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523106831) (lf 1144046255204073550) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 1022435874480783408) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 3457387) (lf 7969930273233320935450) (lf 12013723795)) (node (lf 1466531) (lf 1026915279752036396) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 8486529214475047567450) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 138003609223256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832279693) (lf 1116988374025961518) (lf 936838887815741476) (lf 14832279693)) (node (lf 34638710399003) (lf 9371927869829187059758) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980386013) (lf 1022425976460066828) (lf 16980386013) (lf 16980386013)) (node (lf 16712130793) (lf 8117504218126684389388) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 8560280120191559106574) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 138552827101189) (lf 122059749982268) (lf 3825606697)) (node (lf 4899528773) (lf 9371927876426256826426) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 1130500274231050272) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3020038157) (lf 3440975) (lf 7674638250666331865110) (lf 3020038157)) (node (lf 105015240155303) (lf 138553900974085) (lf 105015240155303) (lf 105015240155303)) (node (lf 7583965201) (lf 1144034160575987796) (lf 7583965201) (lf 7583965201)) (node (lf 9224444023323630321834) (lf 124807320944700) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 7969786161343779700768) (lf 10256777027746147745798)) (node (lf 93091568007182266614972436) (lf 1135030262943186988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769429) (lf 8855464099248444571744) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 4228046863) (lf 1116991672560844852) (lf 999917875538624548) (lf 4228046863)) (node (lf 173726931304492) (lf 837768492375031860) (lf 173726931304492) (lf 173726931304492)) (node (lf 53332287299617) (lf 1022418280012775438) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089211) (lf 8117243010447808053262) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1237127) (lf 3457325) (lf 7674584206371291693076) (lf 1237127)) (node (lf 3959808043) (lf 1117012562409111559) (lf 999920076306743358) (lf 3959808043)) (node (lf 15638012101) (lf 1135039059975864378) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 1022408385884373028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973581) (lf 3227993) (lf 8117459187627968741398) (lf 1140973581)) (node (lf 62125695688745) (lf 138555109187704) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 1117024657037197396) (lf 14698602707) (lf 14698602707)) (node (lf 8523751535) (lf 1022424880303865918) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780631) (lf 3539327) (lf 1044923081459990560) (lf 10805780631)) (node (lf 12819308695) (lf 8855247898978539700270) (lf 12819308695) (lf 12819308695)) (node (lf 1117015867454570648) (lf 1135033565236215908) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852433461) (lf 7674566187574735667212) (lf 7852433461) (lf 7852433461))) (node (node (lf 11208532131) (lf 138550947823623) (lf 999917875672842278) (lf 11208532131)) (node (lf 17114325167) (lf 1144013269855010868) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 1022407285298987028) (lf 15101321377) (lf 15101321377)) (node (lf 17114833121) (lf 7010483402019495477262) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1187975) (lf 3211577) (lf 999903580813508628) (lf 1187975)) (node (lf 33538393350181) (lf 1080987063388209159) (lf 1044957172629045318) (lf 33538393350181)) (node (lf 5436432397) (lf 1080983764853276750) (lf 5436432397) (lf 5436432397)) (node (lf 136905372803273) (lf 855775195309785126) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026940557) (lf 3391845) (lf 999890387076431898) (lf 14026940557)) (node (lf 132503030833297) (lf 8855247897879028072492) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726246480931749908) (lf 8855464093750886432854) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 1022438074980466758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111123) (lf 1035922481355735084) (lf 8117540257918819696672) (lf 14698111123)) (node (lf 66524279119913) (lf 138550142681134) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 1144052859924365424) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130775) (lf 999895883695128588) (lf 16712130775) (lf 16712130775))) (node (node (lf 125905692565667) (lf 16912072711) (lf 999913478297354288) (lf 125905692565667)) (node (lf 13624729795) (lf 1135032462503346228) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 1022405086409916438) (lf 811043) (lf 811043)) (node (lf 3195139) (lf 7305703364793423233038) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 7674737325460087685134) (lf 1204357)) (node (lf 127005338427555) (lf 16912523348) (lf 1044957171689521208) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 1035930175722389562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1022421579353014298) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5033385995) (lf 3342661) (lf 720658407778156566) (lf 5033385995)) (node (lf 34637904994347) (lf 1117018060974129252) (lf 34637904994347) (lf 34637904994347)) (node (lf 12322920481182758518798) (lf 1008923970718318676) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056429) (lf 1044959919931719728) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 8560262112390119358490) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1144008871808499756) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9371972930014716657754) (lf 135804116066455) (lf 135804116066455)) (node (lf 974931) (lf 138003609256028) (lf 974931) (lf 974931))) (node (node (lf 120957017735308) (lf 138550143148078) (lf 999903581887250468) (lf 120957017735308)) (node (lf 94905178124558541550665754) (lf 1135030263077404718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 124809469067276) (lf 140202833862871) (lf 140202833862871)) (node (lf 16712114393) (lf 999920072951300108) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 303109) (lf 3277089) (lf 999883789603913748) (lf 303109)) (node (lf 11879653543) (lf 1008926169741606917) (lf 127558247841852) (lf 11879653543)) (node (lf 5436416069) (lf 9150593969139103825978) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 855771896774901792) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3375445) (lf 7674674279463350894614) (lf 774698310208405636)) (node (lf 96218744414351) (lf 1144040757645852677) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430928) (lf 1117015860944044116) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584194605) (lf 124807857881148) (lf 7584194605) (lf 7584194605))) (node (node (lf 1253401) (lf 3449251) (lf 828750296393383968) (lf 1253401)) (node (lf 99517816152213) (lf 9371972904725949218860) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 8855473106447699329120) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056419) (lf 7969660049559096819724) (lf 2056419) (lf 2056419))) (node (node (lf 1288063580033433614) (lf 138550545121287) (lf 8117360117232259432486) (lf 1288063580033433614)) (node (lf 69823216705583) (lf 9150422829054728552500) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401323032608) (lf 1022421578547707918) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 1139548161054703836) (lf 6493947546356924235790) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 139271) (lf 3457327) (lf 792714902304587796) (lf 139271)) (node (lf 11611234467) (lf 138553095938138) (lf 7969930296323065118788) (lf 11611234467)) (node (lf 8560262142083443769540) (lf 1144052856300486714) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487591464) (lf 124805576097828) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2214731789) (lf 3440987) (lf 999913476552523798) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 139654889193477) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 1144050653250650196) (lf 14698569875) (lf 14698569875)) (node (lf 7449927759) (lf 1022435875420307518) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 783720902088310828) (lf 999903581618815008) (lf 12416393365)) (node (lf 12013854871) (lf 837765193437495342) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 9372026978707803340900) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 7010501415318493364236) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013887651) (lf 9060384846) (lf 936845484885508144) (lf 12013887651)) (node (lf 12819243169) (lf 8855419039062914973748) (lf 12819243169) (lf 12819243169)) (node (lf 15101305041) (lf 81370504724500) (lf 15101305041) (lf 15101305041)) (node (lf 17114734817) (lf 8117288046444081840142) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1187973) (lf 3326265) (lf 999913476418306068) (lf 1187973)) (node (lf 33538124849165) (lf 138553498271749) (lf 999920077514702928) (lf 33538124849165)) (node (lf 5436383245) (lf 1026943867054456910) (lf 5436383245) (lf 5436383245)) (node (lf 8855486620552901755048) (lf 1022435873809694758) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850316) (lf 3539301) (lf 999895884634652698) (lf 7674638256168252850316)) (node (lf 1466419) (lf 8855274919476792344620) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 9150621006130030886998) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 1022435876628267088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120409073868947) (lf 1116987273641295879) (lf 1044957170078908448) (lf 120409073868947)) (node (lf 1405189058262794264) (lf 1008901980485746734) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956933029675162) (lf 1022398488668962828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 8117396131735627300876) (lf 2089207) (lf 2089207))) (node (node (lf 125906229502117) (lf 117656804573268) (lf 855785088431390776) (lf 125906229502117)) (node (lf 1613893) (lf 1135033562014990388) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 1022418280549646358) (lf 1859747) (lf 1859747)) (node (lf 3326211) (lf 999895883829346318) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 8560181040999756775438) (lf 1335431)) (node (lf 1384489) (lf 139646433132551) (lf 122058541875260) (lf 1384489)) (node (lf 127008023060679) (lf 1144016568389894202) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1022438072027676698) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3342663) (lf 7969714098252183502870) (lf 13624254603)) (node (lf 34637904994319) (lf 138553767026788) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510223439) (lf 138552827101268) (lf 6510223439) (lf 6510223439)) (node (lf 2056431) (lf 1022424879901212728) (lf 2056431) (lf 2056431))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 747685503100567584) (lf 10182981044251920580612)) (node (lf 33538661834789) (lf 8486484153190006341676) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076770979996205891734) (lf 9371981937213971415130) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811059) (lf 6493893502061884063756) (lf 811059) (lf 811059))) (node (node (lf 2214813711) (lf 98961684070407) (lf 8117450188125295378468) (lf 2214813711)) (node (lf 105015911276699) (lf 9371972905825460846638) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479638) (lf 1022399588314824718) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16712016057) (lf 5903633721598635327502) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1351813) (lf 3260709) (lf 7674566191972782178324) (lf 1351813)) (node (lf 12416524453) (lf 1035947767908483077) (lf 999907981678657598) (lf 12416524453)) (node (lf 7047094345) (lf 9150611983537613340730) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 1022431475360464928) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301723147) (lf 3490133) (lf 7674701301061115166742) (lf 5301723147)) (node (lf 7010555477762724118670) (lf 138554572316784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1080989262411497556) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 124809065988156) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893719) (lf 3219847) (lf 8117396142730743578656) (lf 5972893719)) (node (lf 828761849185206420) (lf 9150666019036560490540) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103972048137830297584074776) (lf 9150666047623862812768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1728691) (lf 7674521151578461880332) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 102263507550266) (lf 122056931246118) (lf 1297089471455625232)) (node (lf 12819325103) (lf 1116991671688085556) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212113) (lf 1022431474152505358) (lf 123710025212113) (lf 123710025212113)) (node (lf 1720444884832141374) (lf 7674539167076483022862) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 204817) (lf 3260721) (lf 8117396136133673811988) (lf 204817)) (node (lf 12550791339) (lf 1026943869269082208) (lf 8117540277710028996676) (lf 12550791339)) (node (lf 6107553867) (lf 125351037141070) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 1022435873675477028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436088337) (lf 3318163) (lf 6493974574551758274586) (lf 5436088337)) (node (lf 97318524526737) (lf 8264925065921484406828) (lf 97318524526737) (lf 97318524526737)) (node (lf 51133264076869) (lf 1135026967226826838) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194343) (lf 1022425980218163268) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139161) (lf 837764097616855084) (lf 8117450185926272122912) (lf 14564139161)) (node (lf 16577257623) (lf 8264979110216524578862) (lf 16577257623) (lf 16577257623)) (node (lf 104576584816600607743361050) (lf 9150666050922397696102) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023543) (lf 8117306059743079727116) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 126450682937349) (lf 7969849220534656024624) (lf 29140078370853)) (node (lf 1515697) (lf 8412724202890844700724) (lf 1515697) (lf 1515697)) (node (lf 123709622460577) (lf 1022424877485293588) (lf 123709622460577) (lf 123709622460577)) (node (lf 2072817) (lf 7674584203072756809742) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1253521) (lf 3473723) (lf 5903651740395191353366) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1144037459580928096) (lf 1044957173837004888) (lf 90673421238057828838834188)) (node (lf 6241689613) (lf 1144037459110920270) (lf 6241689613) (lf 6241689613)) (node (lf 893003) (lf 96763667513392) (lf 893003) (lf 893003))) (node (node (lf 3422724115) (lf 3457383) (lf 972862187813437466) (lf 3422724115)) (node (lf 3959840803) (lf 94563637772332) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713690646) (lf 9372062999808240975958) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 132507057856689) (lf 1130524466708447312) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805797005) (lf 1144008872278605868) (lf 999895885305741348) (lf 10805797005)) (node (lf 16711622837) (lf 138550142730286) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1022407284762116108) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 7674701295563557027852) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 125353251864660) (lf 1044936275599523896) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 9372026952319524274228) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 1022425977131155478) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 7674674275065304383502) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3293449) (lf 7969849201842958352398) (lf 286727)) (node (lf 88859811084653856798556166) (lf 131950321729620) (lf 8117450199120411656248) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 1026922976333381690) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307766132901) (lf 124809469149206) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646761) (lf 3277117) (lf 7674539171474529533974) (lf 1646761)) (node (lf 792728653582860428) (lf 1035953267681312868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124504285802479628) (lf 138553900974158) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 909355) (lf 936845486160740400) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 3359083) (lf 999903581216161818) (lf 12013707411)) (node (lf 12148170915) (lf 963864884029325356) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 9150593986731289870426) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175145137) (lf 1130524467245318232) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805747853) (lf 1008901983103090734) (lf 8560118002699601379364) (lf 10805747853)) (node (lf 16711622837) (lf 8412697177994545545262) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 124803965485068) (lf 139103322218715) (lf 139103322218715)) (node (lf 13872496543863466164280) (lf 8560172032700990390284) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 3326231) (lf 8117540248023215046670) (lf 1335443)) (node (lf 3288670245) (lf 1080981567373705302) (lf 1044942872669356092) (lf 3288670245)) (node (lf 1035945575462789254) (lf 8855419042361449857082) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131407277777063) (lf 1022408385615937568) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3490125) (lf 7674593214670058078230) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 1117019159478976517) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965257) (lf 1080983764853276756) (lf 7583965257) (lf 7583965257)) (node (lf 2056395) (lf 138003608961080) (lf 2056395) (lf 2056395))) (node (node (lf 810731505810817156) (lf 3424627) (lf 792721499374354464) (lf 810731505810817156)) (node (lf 31339638464533) (lf 8412724198492798189612) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 9372063002007264231514) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 8117206980551277395980) (lf 2007267) (lf 2007267))) (node (node (lf 1812127759) (lf 1035926877187244037) (lf 8117504231320823922724) (lf 1812127759)) (node (lf 9224227823600260169882) (lf 1135043457217134638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 1022408384407977998) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007707) (lf 7305586271203111387150) (lf 1007707) (lf 1007707)))) (node (node (node (lf 319495) (lf 3309863) (lf 6493992585651732906004) (lf 319495)) (node (lf 1400875) (lf 1080983766396960858) (lf 8117540274411494113342) (lf 1400875)) (node (lf 15638012103) (lf 1135033562417643578) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 124809469231136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95667176464518) (lf 3490135) (lf 7674728322658879438870) (lf 95667176464518)) (node (lf 8781505959233624260750) (lf 1144046255204073479) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151171) (lf 1117019159478976596) (lf 5839151171) (lf 5839151171)) (node (lf 16980484269) (lf 16846143548) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972959257) (lf 3441023) (lf 972865486348320800) (lf 5972959257)) (node (lf 1098979476296204436) (lf 1144052855360962604) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136903762043033) (lf 1144052858850623584) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131061) (lf 6493974566855176880140) (lf 8121131061) (lf 8121131061))) (node (node (lf 3422855203) (lf 1116994971095728186) (lf 7969930279830390702118) (lf 3422855203)) (node (lf 12819325103) (lf 1080962874132299828) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 1044959917650018318) (lf 123710025179297) (lf 123710025179297)) (node (lf 17114587327) (lf 6493974567954688507918) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 598057) (lf 3473717) (lf 990873288056471572) (lf 598057)) (node (lf 1417261) (lf 1035951066443415559) (lf 999913479773749318) (lf 1417261)) (node (lf 119860392116362) (lf 1117010363385823310) (lf 119860392116362) (lf 119860392116362)) (node (lf 132506789388457) (lf 1022418281623388198) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940559) (lf 3490145) (lf 7969714100451206758426) (lf 14026940559)) (node (lf 11879686313) (lf 810742496564248620) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 1135030265761759318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718383) (lf 1044959921273897028) (lf 17114718383) (lf 17114718383))) (node (node (lf 6107127819) (lf 1026915279751708679) (lf 8117504229121800667168) (lf 6107127819)) (node (lf 1107989974287171734) (lf 9371783754641110941742) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 121510733439131) (lf 1144052859253276774) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800663) (lf 7231916387398939181068) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414891845003001860) (lf 136348502523982) (lf 999907980739133488) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 8486529193584326639668) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 124809469132820) (lf 827491) (lf 827491)) (node (lf 1974497) (lf 8117315068041846112270) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 7305793436785970806798) (lf 286739)) (node (lf 11745435815) (lf 136347495596039) (lf 999913478834225208) (lf 11745435815)) (node (lf 47834057990211) (lf 1144016568389845050) (lf 47834057990211) (lf 47834057990211)) (node (lf 130307497435301) (lf 1022408385213284378) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812045835) (lf 3178821) (lf 8559982887014198624278) (lf 1812045835)) (node (lf 1062944631225090188) (lf 1117018059967332357) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920481182758551622) (lf 138555109081166) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 109412288176133264657432618) (lf 1022438073504071728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 3506539) (lf 8117504225823265783834) (lf 14161207443)) (node (lf 1466515) (lf 1080958476085788716) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 8855464095949909688410) (lf 122609976631447) (lf 122609976631447)) (node (lf 958563) (lf 1044959922616074328) (lf 958563) (lf 958563))) (node (node (lf 87971266199692) (lf 138550142418949) (lf 990882084149493796) (lf 87971266199692)) (node (lf 33539064487979) (lf 8412724199592309817390) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295962) (lf 1022431474018287628) (lf 138553499295962) (lf 138553499295962)) (node (lf 16712130777) (lf 999913475881435148) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1089541) (lf 3178785) (lf 1044957168870948878) (lf 1089541)) (node (lf 7046832169) (lf 138552827486294) (lf 990910671452045372) (lf 7046832169)) (node (lf 5436416071) (lf 8412724206189379584058) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 1022418281220735008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 999895884366217238) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 138553901228134) (lf 97318524477583) (lf 97318524477583)) (node (lf 131956429430984) (lf 1026943867054456916) (lf 131956429430984) (lf 131956429430984)) (node (lf 1941613) (lf 107758783856700) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3375481) (lf 8117360113933724549152) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 9371954890327439704108) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332377) (lf 9150612004428334268512) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 1288063580436119574) (lf 1116991672695062580) (lf 999920074561912868) (lf 1288063580436119574)) (node (lf 173726931255340) (lf 8264979113515059462196) (lf 173726931255340) (lf 173726931255340)) (node (lf 1585320401323098192) (lf 78071969841166) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056411) (lf 999881590177972238) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1368199) (lf 3522861) (lf 8117306064141126238228) (lf 1368199)) (node (lf 3959775267) (lf 138553095569413) (lf 8560280146579838173246) (lf 3959775267)) (node (lf 14564335817) (lf 9372026955618059157562) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 1022413883442593828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731791) (lf 3277145) (lf 999907978994302998) (lf 2214731791)) (node (lf 62125695688721) (lf 138555109081095) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134467) (lf 138554572144724) (lf 14430134467) (lf 14430134467)) (node (lf 7584211023) (lf 936853182742134846) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393367) (lf 126452897726469) (lf 7674701306558673305632) (lf 12416393367)) (node (lf 12416508055) (lf 9150395804158429397038) (lf 12416508055) (lf 12416508055)) (node (lf 1117012018962432152) (lf 9371981942711529554020) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980582645) (lf 8117288045344570212364) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476967587) (lf 1144016568860000314) (lf 8560118009296671146032) (lf 11476967587)) (node (lf 12819308721) (lf 1135024765921837108) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961617) (lf 1022408384810631188) (lf 123709890961617) (lf 123709890961617)) (node (lf 2089213) (lf 7231844330904412749838) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1253511) (lf 3227961) (lf 999906879348441108) (lf 1253511)) (node (lf 26941055082509) (lf 1080987064931844192) (lf 8117540284307098763344) (lf 26941055082509)) (node (lf 6241738821) (lf 1117012562409111630) (lf 6241738821) (lf 6241738821)) (node (lf 136905372803241) (lf 1022424878693253158) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879587985) (lf 3424613) (lf 7010555466210603302938) (lf 11879587985)) (node (lf 16174686377) (lf 9150395803058917769260) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400518164) (lf 9150611998930776129622) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510992464) (lf 124809469542470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627467) (lf 1080958477495304236) (lf 999917875270189088) (lf 12550627467)) (node (lf 66524279119897) (lf 1144009971320078382) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245001371) (lf 1144052860461236344) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 8560081960708442816524) (lf 2040055) (lf 2040055))) (node (node (lf 125906229436579) (lf 16912539726) (lf 8117540266714912718896) (lf 125906229436579)) (node (lf 14161600707) (lf 9371972909123995729972) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 1022407285433204758) (lf 1876195) (lf 1876195)) (node (lf 3227907) (lf 7674638246268285353998) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 7969885230639977381902) (lf 1597573)) (node (lf 15503515811) (lf 16912121863) (lf 882809985133166652) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 1080966172667183162) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 1022424877887946778) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9597722763) (lf 3162439) (lf 7010483406417541988374) (lf 9597722763)) (node (lf 26941189349391) (lf 138553766739973) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 1026938369496236116) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941707) (lf 101161714024504) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 3408241) (lf 999920073890824218) (lf 1220629)) (node (lf 33538930286643) (lf 9150548925446248644652) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571270) (lf 8855473103149164445786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974899) (lf 1044959922884509788) (lf 974899) (lf 974899))) (node (node (lf 120956615032972) (lf 1144009971790233646) (lf 8560145024297365651492) (lf 120956615032972)) (node (lf 94905178124558541550600218) (lf 9371954891426951331886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699612375) (lf 138003608600588) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641238745) (lf 7674512145478718750734) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 565253) (lf 3178789) (lf 6493974571253223391252) (lf 565253)) (node (lf 12416524455) (lf 1008926169741606919) (lf 7674728344649111994430) (lf 12416524455)) (node (lf 5973286981) (lf 1135030263882711098) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 1022421579755667488) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1171471) (lf 3391829) (lf 7969822184643240591382) (lf 1171471)) (node (lf 105015105904783) (lf 1117024657909678192) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080987069898621072) (lf 138553498271828) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 893029) (lf 114355853721660) (lf 893029) (lf 893029))) (node (node (lf 1677910037) (lf 3473785) (lf 7010591498306157215776) (lf 1677910037)) (node (lf 101716973625493) (lf 8855473077860397006892) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 9150621011627589025888) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056371) (lf 999880490532110348) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 138550545801268) (lf 999895885439959078) (lf 1318945)) (node (lf 8523341883) (lf 1135009372758818868) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 1022424877082640398) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089087) (lf 6789095451536813932558) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204807) (lf 3522863) (lf 7010555462912068419604) (lf 204807)) (node (lf 12550774955) (lf 1144034161046044762) (lf 8117504248913009967172) (lf 12550774955)) (node (lf 1663051) (lf 117653516222542) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1022424878559035428) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288473613) (lf 3473755) (lf 999917874599100438) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 139654889250942) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 981902380672499858) (lf 139654889193556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735119) (lf 124809469476926) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 810742499852582956) (lf 8560145022098342395936) (lf 14563877013)) (node (lf 12819161239) (lf 837765193840148526) (lf 12819161239) (lf 12819161239)) (node (lf 12765696388745191374922) (lf 1135043460841013348) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980549813) (lf 7231862344203410636812) (lf 16980549813) (lf 16980549813))) (node (node (lf 8338730055520019054755) (lf 119855827861582) (lf 122057602334768) (lf 8338730055520019054755)) (node (lf 1564849) (lf 9150566944242804670516) (lf 1564849) (lf 1564849)) (node (lf 123709890896033) (lf 124804502355988) (lf 123709890896033) (lf 123709890896033)) (node (lf 2089201) (lf 999887087736193038) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1253509) (lf 3359035) (lf 999917874464882708) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 138553498574944) (lf 8560280156475442823248) (lf 90673421238059478307651620)) (node (lf 7315628113) (lf 1080987063388209230) (lf 7315628113) (lf 7315628113)) (node (lf 9150634525732254580904) (lf 1022438072832983078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3359079) (lf 7674674281662374150170) (lf 1204243)) (node (lf 3959857203) (lf 9150422824656682041388) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 1135033564296691798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16175194321) (lf 990906273875329104) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073868939) (lf 138550008184837) (lf 6789194542823244169252) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 1026916379263664174) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 1022399588180606988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 855760899175579660) (lf 16577781975) (lf 16577781975))) (node (node (lf 6641602578041397330052) (lf 123154228576340) (lf 936849882932019256) (lf 6641602578041397330052)) (node (lf 55531042021443) (lf 9371981916323250487348) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 82470016352278) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 8560081961807954444302) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 7969930266636251168782) (lf 1597575)) (node (lf 2751782949) (lf 139647037456468) (lf 1044939574134423612) (lf 2751782949)) (node (lf 127008023044291) (lf 8855401027962940342330) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 124809469181978) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3375437) (lf 8117288050842128351254) (lf 10403045515)) (node (lf 34637770711055) (lf 1144039658604183652) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965263) (lf 1144031961552699476) (lf 7583965263) (lf 7583965263)) (node (lf 1958091) (lf 1022425979412856888) (lf 1958091) (lf 1958091))) (node (node (lf 83418980840614172431630340) (lf 3506545) (lf 7674593220167616217120) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 8855419034664868462636) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061472918) (lf 9150666044325327929434) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 679987) (lf 6789041407241773760524) (lf 679987) (lf 679987))) (node (node (lf 4228128795) (lf 981883683739484212) (lf 999906880422182948) (lf 4228128795)) (node (lf 1126004372998078634) (lf 8855473078959908634670) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139653010940122) (lf 1022401787338113038) (lf 139653010940122) (lf 139653010940122)) (node (lf 16711884985) (lf 6493929531958414721038) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1613957) (lf 3309861) (lf 7969714097152671875092) (lf 1613957)) (node (lf 15637749925) (lf 1035947767908483079) (lf 7969930293024530235454) (lf 15637749925)) (node (lf 7047159881) (lf 1135032462905999418) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243913) (lf 972865487086747680) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5301985295) (lf 3359063) (lf 7969849206241004863510) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 138554572144647) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1117018059967332436) (lf 6107603027) (lf 6107603027)) (node (lf 16980517101) (lf 120952923586620) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797333) (lf 3416479) (lf 999900283083882528) (lf 2214797333)) (node (lf 1098979476296319140) (lf 1135039059036340268) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103972048137830297449857048) (lf 1135039062526001248) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9224480056518695862450) (lf 8117243009348296425484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1319065) (lf 981886982274367546) (lf 8117423167627042734118) (lf 1319065)) (node (lf 17114325179) (lf 138550545334324) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 1022435872199081998) (lf 15101321437) (lf 15101321437)) (node (lf 1720444884832075838) (lf 7969687072256372719630) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 335889) (lf 3309873) (lf 8560117993903508357140) (lf 335889)) (node (lf 11745452171) (lf 1026943867054456839) (lf 999917877686108228) (lf 11745452171)) (node (lf 6107521091) (lf 131948912214094) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404873) (lf 1022438072698765348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219409) (lf 3375457) (lf 6789122479731647971354) (lf 5436219409)) (node (lf 132503030849709) (lf 8855220876281263800364) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076821) (lf 9371927891819419615318) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114734831) (lf 1022431477776384068) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269787) (lf 94566926155820) (lf 999906880153747488) (lf 1269787)) (node (lf 855785096216887446) (lf 8412553062806469427246) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388194831515674) (lf 1135039062928654438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523817079) (lf 999889286625263628) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894308389) (lf 126452897726542) (lf 8117423173124600873008) (lf 55528894308389)) (node (lf 1515681) (lf 8855446060660679245876) (lf 1515681) (lf 1515681)) (node (lf 15101272225) (lf 1022425976996937748) (lf 15101272225) (lf 15101272225)) (node (lf 2072801) (lf 8117306060842591354894) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1384593) (lf 3506491) (lf 6493947550754970746902) (lf 1384593)) (node (lf 97318390292645) (lf 1144037459715145824) (lf 1044957174105440348) (lf 97318390292645)) (node (lf 7315431437) (lf 1080989262411497550) (lf 7315431437) (lf 7315431437)) (node (lf 892971) (lf 124806381404208) (lf 892971) (lf 892971))) (node (node (lf 1812127763) (lf 3506535) (lf 122056125939738) (lf 1812127763)) (node (lf 3959840787) (lf 1026915279751987244) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 1144052858179534934) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16175177937) (lf 122059750137936) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832378011) (lf 810743599364210734) (lf 8560081973902582349860) (lf 14832378011)) (node (lf 1515689) (lf 1144009971320127534) (lf 1515689) (lf 1515689)) (node (lf 53332555817045) (lf 1022408384273760268) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440295481) (lf 999903580276637708) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412526040113757855876) (lf 125353386082388) (lf 7674701319752812838968) (lf 8412526040113757855876)) (node (lf 6778691653) (lf 1135043457619787828) (lf 6778691653) (lf 6778691653)) (node (lf 107598678076773038304280644) (lf 936831192509579286) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 999900281875922958) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548871) (lf 3326217) (lf 8117423154432903200782) (lf 548871)) (node (lf 10847144904496058220550) (lf 131948912214023) (lf 999907981276004408) (lf 10847144904496058220550)) (node (lf 125357748953220) (lf 1080966172667134010) (lf 125357748953220) (lf 125357748953220)) (node (lf 134705812644037) (lf 138003608682518) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7379454317793767374980) (lf 3309885) (lf 7969687076654419230742) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 1080989263820882020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285399777292) (lf 1117024657037197390) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 811083) (lf 1022431476434206768) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 3391851) (lf 8560145018799807512602) (lf 14161191059)) (node (lf 12148170899) (lf 981879282807242796) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1135030266030194778) (lf 122610110881943) (lf 122610110881943)) (node (lf 132506789224625) (lf 122060287008856) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832378005) (lf 1026916381478387758) (lf 855774093315112996) (lf 14832378005)) (node (lf 1531963) (lf 9150566940944269787182) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1022421578413490188) (lf 15101305051) (lf 15101305051)) (node (lf 13872496543863466033208) (lf 999907978323214348) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3408159) (lf 999917874062229518) (lf 1597587)) (node (lf 3825541157) (lf 1117010364258517078) (lf 972891874627551292) (lf 3825541157)) (node (lf 1035945575395639430) (lf 9150566947541339553850) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608413863) (lf 792721501991600160) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 999890386807996438) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 1117019160351539302) (lf 97318524510375) (lf 97318524510375)) (node (lf 7584096337) (lf 1117012562409111636) (lf 7584096337) (lf 7584096337)) (node (lf 2056363) (lf 1044959920468590648) (lf 2056363) (lf 2056363))) (node (node (lf 1237015) (lf 3506547) (lf 7010555469509138186272) (lf 1237015)) (node (lf 33538661720085) (lf 8855446056262632734764) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1144052858447970394) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 999877191997177868) (lf 2007251) (lf 2007251))) (node (node (lf 4228079639) (lf 1035926879268028468) (lf 999913477492047908) (lf 4228079639)) (node (lf 33539064504365) (lf 9372062977818008420398) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 792711606386950158) (lf 53332555800609) (lf 53332555800609)) (node (lf 1007675) (lf 7674521152677973508110) (lf 1007675) (lf 1007675)))) (node (node (node (lf 581639) (lf 3326247) (lf 7010501419716539875348) (lf 581639)) (node (lf 3154485291) (lf 1117012562409111557) (lf 999917877283455038) (lf 3154485291)) (node (lf 14027399365) (lf 9371981919621785370682) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 138003608764448) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95667109314694) (lf 3178841) (lf 999906879482658838) (lf 95667109314694)) (node (lf 1450033) (lf 1144046255808168048) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 138553900974164) (lf 6107586627) (lf 6107586627)) (node (lf 1957999) (lf 127550328954940) (lf 1957999) (lf 1957999))) (node (node (lf 5973155865) (lf 3473791) (lf 990879885126238240) (lf 5973155865)) (node (lf 12416606359) (lf 8264952088618760306734) (lf 12416606359) (lf 12416606359)) (node (lf 1117015867454570696) (lf 8855473108646722584676) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564565) (lf 720652910220017676) (lf 7852564565) (lf 7852564565))) (node (node (lf 2886000675) (lf 138550947823621) (lf 999913477626265638) (lf 2886000675)) (node (lf 17114325179) (lf 1116991671688134708) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 1022399588717477908) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 6789122473134578204686) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3522869) (lf 122055723286548) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 1035951068658057312) (lf 999917877820325958) (lf 26941055131661)) (node (lf 5436432453) (lf 138552827101262) (lf 5436432453) (lf 5436432453)) (node (lf 136904835899593) (lf 91266109374502) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 3514795) (lf 8117288053041151606810) (lf 10805715085)) (node (lf 11879686289) (lf 8043591158634331406380) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 9371954913417183887446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 1022431477910601798) (lf 1974385) (lf 1974385))) (node (node (lf 6107389979) (lf 1035922479140667397) (lf 999913477223612448) (lf 6107389979)) (node (lf 1107989973884518550) (lf 1080959575597367342) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 121510733373595) (lf 1135043461646319728) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798679) (lf 7674638245168773726220) (lf 7986798679) (lf 7986798679))) (node (node (lf 95119098552483) (lf 16912072709) (lf 7969930285327948841008) (lf 95119098552483)) (node (lf 13624713411) (lf 8855464075059188760628) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1044959918052671508) (lf 843875) (lf 843875)) (node (lf 1144052860462170336) (lf 999890386271125518) (lf 1144052860462170336) (lf 1144052860462170336))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 7674728318260832927758) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 136348502523988) (lf 999917876880801848) (lf 15503532199)) (node (lf 56630151012419) (lf 1008908577555513402) (lf 56630151012419) (lf 56630151012419)) (node (lf 134705543946405) (lf 84669039607834) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2885787659) (lf 3195205) (lf 6493974572352735019030) (lf 2885787659)) (node (lf 1062946280693858444) (lf 1117018060839911524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322785372643846045710) (lf 1144050653250650190) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1958125) (lf 124809469362224) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 3539307) (lf 999913476820959258) (lf 12013756563)) (node (lf 12550824099) (lf 1116987273641623596) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 9150612001129799385178) (lf 118211661586583) (lf 118211661586583)) (node (lf 958547) (lf 122060555444316) (lf 958547) (lf 958547))) (node (node (lf 990879889287708812) (lf 138550143131694) (lf 122056797028388) (lf 990879889287708812)) (node (lf 34638576115739) (lf 8855446057362144362542) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195735) (lf 1022435872064864268) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905775456473) (lf 8117540246923703418892) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 106501) (lf 3211553) (lf 999881590580625428) (lf 106501)) (node (lf 7046897705) (lf 138552827101191) (lf 122060286918716) (lf 7046897705)) (node (lf 5973286983) (lf 8486511182484352008250) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 87967574491168) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11610988683) (lf 3490127) (lf 8560081966206000955414) (lf 11610988683)) (node (lf 131403519221927) (lf 138553900974087) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159329702032) (lf 1035951066443415636) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584194661) (lf 124807723647036) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429642899) (lf 3408249) (lf 999895885037305888) (lf 14429642899)) (node (lf 101716973740197) (lf 9150611975841031946284) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865737) (lf 1135032465456136288) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 666609714691473420) (lf 2023635) (lf 2023635))) (node (node (lf 1288063580436119566) (lf 138550545121285) (lf 6789194543922755797030) (lf 1288063580436119566)) (node (lf 1564735) (lf 8412553066105004310580) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 124804099702798) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 2056379) (lf 8559964868217642598414) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1630343) (lf 3359023) (lf 999889287162134548) (lf 1630343)) (node (lf 3959775243) (lf 138553095921754) (lf 1044957172092174398) (lf 3959775243)) (node (lf 15638077641) (lf 1135043458022441018) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 1022418281489170468) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473615) (lf 3359067) (lf 7969930271034297679894) (lf 3288473615)) (node (lf 62125695672337) (lf 138555109204088) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1144046255204073556) (lf 14430134419) (lf 14430134419)) (node (lf 7584210991) (lf 1022431477373730878) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 16912539653) (lf 7969849211738563002400) (lf 14563877015)) (node (lf 16577405079) (lf 1135006073821233198) (lf 16577405079) (lf 16577405079)) (node (lf 9150593986187843141784) (lf 9150666049822886068324) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114405) (lf 999887087601975308) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013838499) (lf 1144016568389681159) (lf 855780690384879664) (lf 12013838499)) (node (lf 12819308705) (lf 8265123228703135580212) (lf 12819308705) (lf 12819308705)) (node (lf 15101305049) (lf 1022413882368851988) (lf 15101305049) (lf 15101305049)) (node (lf 17114800369) (lf 7674566188674247294990) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1384583) (lf 3277113) (lf 999907978860085268) (lf 1384583)) (node (lf 33538393350157) (lf 1117015861816655968) (lf 999917878491414608) (lf 33538393350157)) (node (lf 6241787973) (lf 138553095569486) (lf 6241787973) (lf 6241787973)) (node (lf 9150666052579048063176) (lf 1022425978204897318) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14027071633) (lf 3457381) (lf 7674638252865355120666) (lf 14027071633)) (node (lf 16174686353) (lf 1135006073687015468) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1135032464785047638) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 138003609075782) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698111115) (lf 1080958476085460999) (lf 999920074293477408) (lf 14698111115)) (node (lf 1405154423310975000) (lf 963865983540953134) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 120410684874907) (lf 16845135932) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783975) (lf 7231952416195958210572) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 139647037456462) (lf 999917876343930928) (lf 99517413531813)) (node (lf 14161633475) (lf 8855473082258443518004) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 1022408384944848918) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 7969786151448175050766) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 8117459183229922230286) (lf 1138823)) (node (lf 15503581351) (lf 16912539732) (lf 936853181466918972) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 1116994970223018042) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 1022431474957811738) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403029131) (lf 3211591) (lf 7231844335302459260950) (lf 10403029131)) (node (lf 34637904994343) (lf 138553767010404) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1035945568885194836) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 124806918275128) (lf 1941675) (lf 1941675))) (node (node (lf 46732801122323) (lf 3441009) (lf 1044957169676255258) (lf 46732801122323)) (node (lf 31339638579237) (lf 1135024765384966188) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 9150621008329054142554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007667) (lf 127558584352872) (lf 1007667) (lf 1007667))) (node (node (lf 120957017686156) (lf 837768495663366196) (lf 7674728330355460833316) (lf 120957017686156)) (node (lf 94905178115550791936065562) (lf 9150611976940543574062) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144037465621479638) (lf 1044959917515800588) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905641107641) (lf 999880490666328078) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1155205) (lf 3195173) (lf 7010483405318030360596) (lf 1155205)) (node (lf 15637749927) (lf 1008926172358901850) (lf 999906882167013438) (lf 15637749927)) (node (lf 7047028805) (lf 9371954898024021098554) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 1022424878290599968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3154255887) (lf 3424597) (lf 999900282412793878) (lf 3154255887)) (node (lf 105015105872015) (lf 1117024658043895920) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080987069898621072) (lf 1144037459110920276) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315693613) (lf 124808529051708) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797335) (lf 3506553) (lf 7674674284960909033504) (lf 2214797335)) (node (lf 134702591025317) (lf 9150620983040286703660) (lf 134702591025317) (lf 134702591025317)) (node (lf 103971162662587912732344344) (lf 1135033564967780448) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795))) (node (node (lf 6509830169) (lf 1144013270325116980) (lf 8560081975002093977638) (lf 6509830169)) (node (lf 8523341871) (lf 1008905279020580916) (lf 8523341871) (lf 8523341871)) (node (lf 12986944727638820388896) (lf 1022425976594284558) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1720444884832141422) (lf 7010456380421731205134) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 335879) (lf 3211569) (lf 7010591491709087449108) (lf 335879)) (node (lf 11611234443) (lf 1144034161180262490) (lf 999913479639531588) (lf 11611234443)) (node (lf 647243) (lf 119852807913550) (lf 647243) (lf 647243)) (node (lf 132506789404901) (lf 1022425978070679588) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3490139) (lf 999920073622388758) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 139654889193479) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369477) (lf 8265123247394833252438) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735087) (lf 138003609010238) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 810742494416699399) (lf 7674728328156437577760) (lf 12416458905)) (node (lf 16577454247) (lf 7896044228741662457902) (lf 16577454247) (lf 16577454247)) (node (lf 12765696388745191374874) (lf 9372063007504822370404) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16443547829) (lf 7674584201973245181964) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 123154362794062) (lf 1044931877553012784) (lf 1351717)) (node (lf 1564833) (lf 1135026964945125428) (lf 1564833) (lf 1564833)) (node (lf 15101304993) (lf 855765299705135124) (lf 15101304993) (lf 15101304993)) (node (lf 2089185) (lf 8560009904213916385294) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1384581) (lf 3391803) (lf 8560262109091584475156) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 138553498271751) (lf 1044957173300133968) (lf 90673421184014633310388236)) (node (lf 6241787917) (lf 1117015860944044110) (lf 6241787917) (lf 6241787917)) (node (lf 9150666052579047833768) (lf 1044959919260631078) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1543675923) (lf 3408231) (lf 7969822186842263846938) (lf 1543675923)) (node (lf 3557187619) (lf 1135009372221947948) (lf 3557187619) (lf 3557187619)) (node (lf 12617969311018801217558) (lf 1135039061854912598) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16175194289) (lf 1022438075651555408) (lf 16175194289) (lf 16175194289))) (node (node (lf 981886983751221386) (lf 138550008913964) (lf 792723698397610020) (lf 981886983751221386)) (node (lf 1515701) (lf 1080959575597416494) (lf 1515701) (lf 1515701)) (node (lf 9224362949183415074970) (lf 1022401787203895308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023655) (lf 972854491232043020) (lf 2023655) (lf 2023655))) (node (node (lf 8412490009117514285188) (lf 123151745449991) (lf 990893079265771576) (lf 8412490009117514285188)) (node (lf 5704851525) (lf 9150666023434607001652) (lf 5704851525) (lf 5704851525)) (node (lf 59930430971941) (lf 124804636573718) (lf 59930430971941) (lf 59930430971941)) (node (lf 3514795) (lf 7010591488410552565774) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 8117504219226196017166) (lf 1204363)) (node (lf 3288670247) (lf 1008923973335646294) (lf 972885277557686332) (lf 3288670247)) (node (lf 963880284776317062) (lf 9150548933142830039098) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798918) (lf 138003608715290) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3391821) (lf 999887088273063958) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1080990361923141637) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465169) (lf 1008926169741606996) (lf 5436465169) (lf 5436465169)) (node (lf 1958059) (lf 1022431476971077688) (lf 1958059) (lf 1958059))) (node (node (lf 10182981059645284720644) (lf 3539313) (lf 7969741125347505913888) (lf 10182981059645284720644)) (node (lf 29140480991253) (lf 9150566939844758159404) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1135039062123348058) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 7231763265011608305676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214780943) (lf 981883680853491719) (lf 8560172045895129923620) (lf 2214780943)) (node (lf 1126004372998078618) (lf 1135033561612337198) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139653010940118) (lf 720654012348891150) (lf 139653010940118) (lf 139653010940118)) (node (lf 136904835801273) (lf 6789077437138304417806) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1105927) (lf 3162407) (lf 8117288049742616723476) (lf 1105927)) (node (lf 12416589993) (lf 1080983764853276677) (lf 8117504245614475083838) (lf 12416589993)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243881) (lf 1022435873407041568) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81605370723237347941498886) (lf 3408215) (lf 8117423158830949711894) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 138554572333168) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933443) (lf 138553766740052) (lf 5704933443) (lf 5704933443)) (node (lf 16175177901) (lf 124809334456380) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410069) (lf 3359103) (lf 8560118000500578123808) (lf 3825410069)) (node (lf 1098979476296319124) (lf 9372026947921477763116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622509769) (lf 9372026976508780085344) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 999881590043754508) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 1008908577555300359) (lf 999903582021468198) (lf 1319057)) (node (lf 1564847) (lf 1144013269854961716) (lf 1564847) (lf 1564847)) (node (lf 123710025212065) (lf 1022438071222370318) (lf 123710025212065) (lf 123710025212065)) (node (lf 14093884496544902529086) (lf 8117261024846317568014) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598033) (lf 3326257) (lf 855765297222090772) (lf 598033)) (node (lf 12550758563) (lf 1026943869403299936) (lf 8560262135479863541828) (lf 12550758563)) (node (lf 6107521035) (lf 136347495596110) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404841) (lf 124809469263908) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956877) (lf 3408225) (lf 7010483408616565243930) (lf 9731956877)) (node (lf 11879702697) (lf 9150368781461153497132) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 8412724221582542372950) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 1022435875822960708) (lf 16175194287) (lf 16175194287))) (node (node (lf 3959644179) (lf 981879285692973100) (lf 8117459193125526880288) (lf 3959644179)) (node (lf 1107989974287270054) (lf 8855274920576303972398) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610379350227) (lf 9372026979807314968678) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147495) (lf 7674593209172499939340) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894341157) (lf 131950321729614) (lf 999903582692556848) (lf 55528894341157)) (node (lf 1450145) (lf 9150593965840568942644) (lf 1450145) (lf 1450145)) (node (lf 15101206689) (lf 1022431474555158548) (lf 15101206689) (lf 15101206689)) (node (lf 16712081633) (lf 6494001589552452780046) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1646737) (lf 3522875) (lf 6789095455934860443670) (lf 1646737)) (node (lf 97318390243469) (lf 1035953265466703877) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802479684) (lf 1117018059967332430) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 909411) (lf 855780692867924016) (lf 909411) (lf 909411))) (node (node (lf 3422773267) (lf 3260777) (lf 7674701303260138422298) (lf 3422773267)) (node (lf 11289668610479358230546) (lf 1116987273641574444) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 122610110882003) (lf 8412724223781565628506) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175177905) (lf 124809469624400) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094669) (lf 95666571952174) (lf 7010591500505180471332) (lf 10403094669)) (node (lf 1515673) (lf 9150548926545760272430) (lf 1515673) (lf 1515673)) (node (lf 6510321755) (lf 1022413881831981068) (lf 6510321755) (lf 6510321755)) (node (lf 66528305946681) (lf 7674728317161321299980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1368103) (lf 126450682986501) (lf 8117423177522647384120) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9372062981116543303732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 1022431474689376278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 855761998687207438) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p38442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ec40a480990124b4416b453d886a14f29d8c067015a4ebe9d187fe9197232c49593ad906206ea9d5d3ab0afe160465a53ab9a0e160c65453a990da21629d3c04b009a0d9a492c933124a1c7a9d2c92b11954e8e49d8808a74303b4043539f81de021a9cec3f309c54e6e03381e3273320dc3ff48039006046c4888818a5f3019c97c88cc85d70bac0434839925620e29cbc0e5010d4e560ff8362a727160465f539182b6021a9c7c2ef05da021a9c6c2dd27171b7c16053898272051c27c5387872a4e042ae538586ce0d7c084814d02614e0e9a485770d56134c268825704a600aa9c0c87f11162362994c4590afe4dbc2d992bba576233a460c9331181241634686ed265224129bfc6cd093a1a34483848ca6fb239c457537b81e2021a9bcc88b10fd4d9616c82c091f7246c47d47b1a6ee2ffc2a58bb317fa1b1457682490d7a2fdc36586c117d217943d893650f461ab45e383fd0e8e4de43ee8bdf094e4dec4a089050d1a115c5dd537b8bca23a444e860104e612229bccbe9178e0ff44d59221080e111c914849d17751ee63d187b90e2a0e429b2cbc717fa160c9b253778f9a2ff29bac1a3247d4dce37782c705794dc62618554a6df1e9c0b38558a6db05c41d0536b82e24a72453c941114d4c5e2f39316a6d31d8c36887b6a6cf085c15f53498d421cdc2bb53398822187a2a5c54b169a4a9e3d7825b254d4a6e07180c28feb14441b347bd8f5e4a6a2a5c54b2692152c0ae87a326ce1ef43fa88d12672155a3dec3b70dae1e8c4a187bca6cf2ff45e3857d26cb1f745ef454b8a9615ec5fe83b9255d4a2622580868a970edc36b87a30f7a250c3fa88d125122f542a59339897a2f1a944cbfd135626b42c483a38f5e4a1c1d19289061e0c4499c5363a5f2019a943c7af0d52097c1309286a6c320c4436c92b10d9241e483893d115121c646d8870a6bf1b2c3db490b92161a3299bc7af0e760c3c18893370af14d7624e86f087431ebc12d83bb07414d6e4a088cea6b31e8c3de53578daa1ef2957c7af255d4d561dc9350a6a74aec45353518f5e0c241cf48e5817a40223fbc7f711c94bee03392fb06e94d3e3d783a0a69b148c27c534b86d2215616383e08a9721542aa45478a8e020c2a5534982e22f523fdc8cf0ff6244c378451d8ef20d9a28bc51d0e5e145a9a3c7a30ec61b443dc46238bce188a9a2c2370462184a9a1c5ef0be608629a0d2930f6d4cfe3fd89050d19235e3fb88d6a67b1ebc1d1533b927a234299cc463266f11840155335893a1212999c7b7096712cc4685331a6422512997c5f10be600aa996c7650f6d228e48d88a2a54f0eec953532ba51a244a427c6b3263a1bbc42793299282244a993c4bd0b021552992c6cb26471e8c3dc485588b62eea3fcc7f910a90e76184839ca64324cc47c531f84960a7a98ec24705920a7a98dc9450f6d4c6634f868f050d4a46948868ca62f104431153078f7e4c1c14f53158d1a235448d890a873b1a7c34d83b907394c4e1748286a62319f434586f1052a1242987c4bb09e94c3634c868f26191ede3d187b6a61b1d4c309530b919e250444e48539236214a984c7a304960ecc15287bf260f214c48d8946a60b031c062801f00f604c2981c10102494c061c087a0a5ff0dcc97ec06725f721bc97cc91110054bde186873d021a0d8297ac3e508410abe0268625055e08621a2c03b0462072c0fc433b86761ca41a252f3899615ca082c107020a1cf2978c30307394bbe3bc8130a5db0c041b052838eee4a0a975c44109614ba69749123045e44c2974c22b045a44fa973c03902a6021a972c5ef0c521aaa971c1cb03ee07d4970c757067d4b7e0e581f6a5bb4b6435587ad02ed4b6e1198231050d4b663d782550d554b5e0268235010d4b56115836ea5a715b435552d19276215a967c703096d4b360278445010d4b2e0c28342912b113c3cd87030ced1c5e38d87170e2a1a343108907127a23da41bc93b106d21de49c8894904f0e640d98877127a209a964c3b1017a06ba963c44f010d4b16492893310f14b0e03d8548a583229434687f712194afe25d852309e921d64a08874a57b4aa42d652bb92822372259c7f5128512b6256807f09654ae624d845709094a169428578a53b1ebc94e52b78d8a0a2a641c5e50e921adc64152b58bca160c35a83fd09da0c9430052b38a4616b2958c5ed0c214abe1cf83a10e521a5c3d952ad8ef21cf2955c16707314aa694688dc927f24fc6ad87d91ab94a9e184839c9a2b250c5cec93d10ed24fe49f8c411aba1ea42d183b906120e7c5ce81711a29320e0ef8600927f357c3ae87a3076a1eec49f87fb11ba330c2958c830b064a9624d85aca5470c24950c7af07394a7e2258676a53b09541d0529b86120e8a5cecd3306120ee45ce52998f461eec4a187f511a2116435c92950e3215525cec7af173a0e7294bc75d0f46092417a83a7076a0e4443b87f512861eea94ac7a30dae091c3dc92938d1a250c948c93d120d4a3e3d2816707294a364a0893e973b2e742be8cc2973b35743d7839f02ba1e945ce84590ab12e7612d8b9d11a21fd44a1928d0f9a357a946c6d70f6e1d743ec8d5aa5171fdc4a452898aee1cec1d152878aee4a1626884d300554a0e2f786e3042e18c2940c7730f8d49fe22b8411091919c6125824915bd19be33780850ce1) (ReplayFast.packedGroup 6 0x217416a54338c6e4e8635a93a0a8071604a0188f4a86307cc19e542f92864cec47a542d84b64a82a15c22f044222baa14c751067d509e095881f0fe550963a992b0a847027494d5421813a030a170c2e105be021a487c57f08b2243aa07c57f281d507e17a8398a83b17f4a0dc4e3283322ec47854178b0616b2493c49b124d505607280c4a82722b446a54118a5615f42d6540f88b21552a06c22b25fd502e1208672a81312f4a03c45b0aa9501617382e5010d500e27193fb916e234a9f0c7430a561e0a9e6c4590ab14f063ff885d05ad4ede2c784cb0ae14e861fe85fca70f149c3c1538584960e629c1c2410ced4dfe07180c4a6e3091c485533987ca108a993c8d70aa94c7631b8782a623050c97f53098fd21fca983c5250f0523d622c88f4a60b1eb49c152e38f4e4e1a95ac45726fd4aae36c9310a50b1e8c98348278f4e209a93fc7492569250602493fa927b17b49f0493ba74e4e12427c2c9109d24e63d69284926700ec97149318ece4ce2495c6d7261124a63d392aa924f1b4c93f48af8bce22ba490c5e7276d246e35f93cc855701341554919847e4e82488c3092781243e3d29370921b1b3c98e48ff80964c1247ac7a5264d0e563d383948bfb17942fe41198062046230fc5e70c3d078e01981e283cb00cc0f241e1806607821ffc03507fd02b601780ac8257010c095411d8062047205fc041017d08160228204840f01141034203808a080a105c0450415047e018811e84130114104411b8062046a20ac0470829105e02384168827011c20947bb8f461eea310c5e70c41227e49e889e916b24f445a48eb927a23aa430c94110c1239e4a088f4917b250445e47ef92221fba41dc91110752036488880c9117244447f485b9222216a3f6c92b0fd9210e4958842902f24ac40b48679116219a426c88b109920ae445882a918b239c46248bb91ce22ea452c8e7114920a647388289217246c485490392362462476c9331261218e4998862916f24cc45b4893926623b2444c8891125240644489029137222444d48db91b62402443c8db110d217646d885c908b236c422483d91b620f23f5c93b0fd5223e49d888e8fd324e43f4483f927220fa38fc9290e3d2426493871e90c3248438f468d921e1a32403c90d0d192016484868c85ff218417f4067900e019a3ffc80500cd1ff63ff80668fe71ff4033400f8fe6003a3f7c7ef001d1fc63f8800e8fdb1fb400747eb8fd6003aa00c3fd0d6a1d1c24380a9051a075c300487f90fe222c4a59322a7ff0ed40b383930e3a1e8c1ca868b0e2a1a1499188d1928624f4468855ca6af1e8c9ab43918f4e0e421ccc7a707310e4e3d38392872f1e9c1cb45598f4a15622aec7a50ab915563d285548aaf1e942ab455b8f4a156a2ffc5e50bfd18062f28600a7db013c9f653eb80924faa9ecc5f127b14a6e024929aa77b17bc9de538d84a24e32977c04b25dd0abe11982aea68b17b49a2530380724c0a97ac04f25e94ff636a932ca5e71eb497952f18f5e4bc296fc23125bd225612188948433013410c4423809e108a213c04f084d10860278420883f013c20f4425809e10923e3c7ab0f8d4a063d5928083ef00ec0fb45758f5a15d22b9c7ad0ae50e963d783a48af31eb42bc45718f5a15c22bbc7ad0aed07562f981d487e317c41f840c78092031a318c5ef0c6104c60258130818b012406240c180920302061c049018502ce01b80b2824b00e409246138bda184a30bc5ed0c2d18be2f7862e8c5b17bc316462b8bde18aa0fac03b03e907f601d81fc83f300ec0fc41fb807607ea200c03d0801101601e8404880700f42014407807a101a1cfc7af073d18562f686148c3317b430c47b38f521eca9f7c04927dd4f5e01d93d68c231aec30853cb8d7e4f2a9a4c7ad26914d0e0269342920f241c34647e98fd2003a9fdc0c1013e4fe605086aaa7ef019c08c88150ffd4fd621185f107da1cf29f9c6a304c2097c39e84cf899a133c01553f18d464fc2968c141006a4b429f8c6a1014e4cba232c3ef08ca007c26a528b832e064404b80b2915f1b4431047bf8f461b5424887bf251622ba9f7c0e527d54fb61f58420a7d7028406142a985520a9c1af521d8bde085c90e53e98f4a1e9c61453e78d6e077c13a53e58f4a1e8c69353e3809e145a9f0c5f30d4607e414453df8bca179c6a553dd88ae126c24853db8ec61d9467a53d9888611241f853d780de006c0fc50e1a0e63e5c245906ea12f4024920848b24753f367e69097034a4382873d0e7213a06947e953d5a51a23a29e9c13f25fd212e48d884aa7a31044776521d8cb61da49de5215a42a4872456c91b115948562fd9214a79f00e401b80130022065c0c6856302ed4b4626f92d0a79b0ba414753bf806e00ec9df53c7807200ec9e348ef86522196477891b10c94f2e01b803b05ba094414453c991da24cc42453c7870a0cea962d2c50e3d4f160ef8e52a787087473b53afa75e019a9e0c38107720d7a9dfc25505194ef636d862ca567160c95948cf919e250446e85ac91f34c2c23f46118bda1842455c8f9126622aa9ddc30906bd18463a786610c214ee648d88eea76f1b4430f480192562004033539980ce4e640f053b5829a021a155c2ab0431207e49c881ea743055c9d04923927a248c38f53b389be200e4018066a5a314f408d88c9102b)) (q (ReplayFast.packedGroup 6 0x1e543c7873cab5b0a7410155ab821a042c39e55a984b2084cad3c6e3057955d60a79574ab4b0464ad1c36f2b4321c440d559f9136211aacec83f0406566e14880c0ab3300bc06b87f291970194030805d119614daacbc335024956263cf84510cea18643cf95890d7619d2acac7570c31209644d8824ab27011c02190cc90bb1b843e346438ffe2174169463d808a00cc0e1863d040a20fc41a87f30c86078aac8c0f1096d563e03d854eab1b03ac25a4b15962a14ac2938b04962b2c3c2918b14a73705642a7463d806618f431a939aab17021403e84b4ab131e7c33b558788622002ac2c3012aa5560e3bb86e3042e18b2ac0c6950d520a1aabfc6c506cb1d543d9435d86ca1cc41ae555181be5542abec60b080555ee087873caaf303dc08d41cf839e07e2abbc5cd0a9120f630481f8901f018c02f806503c220f440d880f2adb046400480ac8017018c02f800b001a55b2abac509026155ce1a783470e7955c641c956f901602b2ab6c0ad2a2e046aab5c0f9023555a640a811aaacf0794ab2c207107e20d2ab1c1c3040d558604580beaabf025406f80c2aabb1ce439683628f731e9caad890b10f6251c3dc555b8e221c6caacd3231a2a0e42aabc23903f1555611d81f6aaa71db41af5289807a4a22aa8c0950165553e10f8206aa9b132c28c554b91da1e12462c8c5126d55263a387490e822f1aaa3c7610a4e13d2aa2c7a50f463492aa1c78710c224b2aa0c0cf019a44a2a9fc0db01a23f12a9ec21f041139ce7748e730c3a3c32a9dc4dd023554e689691ed0b5647a2a9bd53517fe1d2c66955358e861d145e55533899e1462a98c763268e4cc4490552f84960a8299cc43f267154b64768944aa57070c0f0552984fe07daa93cde7064e3982a92d359255216ca247c48f0ac64d52956c7af06124ab2a91c4bb09cd47f607080c4891f123c8fe55218dae4c8aa4ec1a51f95123e3e6848f0ac65272a8fc30906c1123e2478d1eaa3b02f436c88ad27b9546e3b29322a93b0c24a4e55198d6a537aa8bc80d1031545622c8486aa1f4d8ca87551397ba34ac0ef8b26aa231d743dd550f919a14e2a86c5270a46332aa85d3f32541542610b8366aa0f042409855058e261a0c2aa5503848e52da964c37b2591540624d8c06a9ff0c2439e54fd91b2235c9bc894927994a1636b9284a9f70c241dc92a0a9f3075c2ff54f783be1d242ff54a78d160e62a14c3b70f754f361da935926e31eec342871507314ca61db9328a5c30ddc18092e0a6531b5c9ac52c9860250a2947c7910c55123e2a9848f23fb16f42ce448f8f8a1f0c9e687730af61f343e88c4b1ace4a3c5d18c4b02ce16f469e85530af61664644845b26de235446c935b115a23ec9bc88dd095a126c99485ad23fa357410b928308121444246848f06ce1a140d182f3125147f624d86d30ebe4f7405a819f034642ec87f812f02ee028c16082c507b607fca5391fca51f2ae455e8c8908b64dbc46c937929e21c6c1d8824b251e20ac46a88ad10a61e9422d92c9296e09c49b854f58ebe2492a79c30b043153c61d8824b125153be180837b067953b6128828aa9d7094416052c987624b22a74c7570e79539e16394e5836a0f82964c24b02ce116c36c80bd29524b2424a94b703660a9406d842d043e0b5c09b9438a9b3059c1cb544b83d208629e6d44b078e0c242bd93cca8971f342de8d3d078e23544568309285a53645d153cda8964f32a71c1df0651538625e8556a9bf0ff430054dd83e60d0aa6dc49b17715366a568c88a9af12cc2ac468d8ff21a32a6ac85910da0dd2a18c7572861534e3ba873ca9a31d5c95854cf8d0e1552a66c0950055525e3729496a9770eeca5d54cb8dae2d9aa64c52509f1531e181933ca98b07cc30954c386060e7a9b8c6d926e15306130934ea97f18cc31654bd82ce0e64345936ea977096c97854b991da1e1aa5bc0bd0db20a82a5ac25105b20a2aa59c199033a42f2a58c883102e0462a57c08501021542a56c0bd0db24f7227dc40909f54d3625d934ca9571aa414554a988b602f436c8490a94f1e0431054a58cfe1edaa51c25f254152861b793a9a7520b5aa4fc303067d52761de839ea9331764a4c949ba1aa067c81354998bbe17648b6549787861f1aa28c4bb28a1525640a87fca92707cca48c6c30c31523e03d8550a91b092417a8396a9171b143d954898eca148c3dd92a90b61521e12a92a0a90b22dc476892509ce0c643c3548391ae25243dd5481813e031aa3fc25525e151f60f48286a8f71cf4a3cc3e9080151de1dd942ca8eb34543dd5473833a16c2a38d28d0aaa1a0c3db546f87fa1ad43a384bb09c622e445993b9117a17f427a946d8c661024315546b91ae155aa34c25528cf05c499e5465839e07d2a31c171074551861f2841ea8bf066427c545d8d6a148c3a384bb0b060ff4271847f114622e2a2dc8c512115166370876f0c6218ac11b8678a8af1c6c494545582124bbaa29d33b0aa9514629284f4a89f24c4a26c78311cf239c496544b82ba0e7aa24c7a3076a0bd499194479246250aa22c3690679510e46b8908a84b1b04a12544187fa500aa1fc09d018150f61218672a8771d0431b878491fb095499e48f7848619da27ec45b098623dc47e933b26fa23142ae8495034a13f2a1cc85d0ffd50de04e80c6a86b1a3c95842d58ffe) (q (ReplayFast.packedGroup 6 0x1fee117836e88fb37342f685ef2cfa35246878d4f09b21b2422c855b08e611f43fd5693920623526e6c5ef1b9a0ff4b3e4dcd8c8218dc1fe8cc285cb0b946e6568f8bda17bc5f28be90c762f9a172c7390bde1cb42f983db05b20b94a95c3d52c154f0eb498ee508663c02725ce4b27863982a58c3272a554ece382866e9b9b17b436287250f6617c4202858b0d465aac2f7826505160a1c0c180af03165a746e68e698fb619ba6f2c145027a37826e6d6971cd25a1c6f28dcd1d4e379c11d94b09bcb051409b813d1bc2371c2a385071bc93736b4793b31ba2376c6e68dcf2cea10dc02280d90626200444183aca7675a3ca58808500de020411d932f0aa239e474d8e6501ea4ecc75054b18bda17cc0fc83132d3e52c407c80f71bd15a7e025932f01ea52c2b4ec6a32d561cdc39c85ed0e4a01341a2932f067e0d340894e69ad1e3b2473e8e971c223754757822d01b259d409e80f9086e0c4c08c881926c601140218e69069a37dab4bd68f0e7217b42f9872506d2050c19f81f927ae0d14042808104364cbc2a880f52d2e3b2473e8dd51d5e39a475d93b381b210dc02293b2ad2f050c1b4968f2d5a5abc19196972d3a373c022843d01b24f04373958d2d3d5abe1d6888310da205c1ba81190f023782b56c1432d1e3a4c7728de71cee3c3406c83230232011421a9494ad13037cb4456ab807600dc14654b1a9620eb2b50c6a30e7217b42f9872505160a1cb2296a0ad53034cb53c08d0159555e2f685f32aad5a960aa8550ad4703740678dbaad430cfc0fc569fad1e17bc2f6866f028e5a5c022969f1bbe379c6e7843b01ba1bac9e0569f8bde17b433783231d923abc3c084df2cf95a767508ebb06463782b3cc0cf26c52fc6b3c8bf0ad370c9c5e15699ad3237541908dcaad330c8c1928e52ad2f39a41918dccab1b174cac656959d6e16ac75d4e4b8452088c7255693887610dc76e539983864e62b48c0d301b63632ab6c8010ffa202c678c8152ad933ae6788ced0c7633aab47c031006a376a9fbc03127ed5a3619a9674ad1701140208da4ad130254060565d8dd65972b43d6871d26087c73b5687845a088c7314a65808a299473b565f8886597a784ce451dfe16ac78456859bc216ac6ef4ddd9bba13cc6e352d181f24b42b41c90b10f60e5ab40c2991b8933ce77b86eb1d1933c62f685ef19d233cc3208cf0ab631abcad8567f9bb2137c765567d8bda17bc665967b997a18d466256798c6a2fdab3bcbe70c6e2fbab3ac5ed0be6592ab39cea30f023c0ab38d6711a52190469956718c6e18ec695566f9d3e3a6c2398d80acdb17ec71b4dfb808e010c6fd566b81b24f0264bc5ed0bde325c31b8c94acd31cb439b85ef0be2108428d566789c22f0ab2cd6671c82596471f5667acce16ac2d48f02accf3bdc2d38ef2accb17b42f9823d03f1507635a83fd2839598e71b84df1c7d24f6039807d01d603c449e566191b61ffab2fc5ef0be2140c211565d8532190ab2dd3a3015959662d28e3aac8b00e4b225657888e5632b2ac5ed0bde01c4037867294c717b42f7807900ee00dc3398a6294d7393c2fd8e9a94c717b42f7803d14c6296c53486351e2a365c23d8ee494cb17b42f78a5d14ca18d45355653a8720b42b28c3450579593e07584aeac9b20fc3f953d18e5a1cdc2f7804b009e299c28f8a1f27a2275ab25c23b03f159267168e23064a3722776ceed1e1213cc702564784660862b22c103012e4cbab21c7530f6559060b7816b005558fe365875d264553163ab94c4a5f34be429b563d8ffe21c496a563b8d1e1a5c16048738ca224044398372ac730d14b1596378d864ac2b1ac0ef095d58ce3c085fb152158c61f284028a27143c289873cac5f0fb4213562d82924c0ab15c1cb03e9551e2619546a9470c3ca5156298c3208f495855cb8e82572a947c769251e1cf2b13cf79231e09b48ea55b58a561d74ada85b0ac4b0384a1f53378e764cdab11c6a904be098449c54b9a9722512adbd5b71259588649687869263179c498561f829604c2943c73b0abe15ac94383a4a80f233ca03561da576504231ec2290c79586e2ca87c6ac3357fc376544f8d9a179c31d944ea66f15e42319336ac2f132c28a5615842a0d8a9d6c8012759584e22b848cac2319043c154ff8f5e53fab07c94511da1e0ab06c58f25e5582e10c835eac13035416880ad2746215ab03d5c90f0558163c188e70c3d580e9918685072158063c295ff91da245aafec7750c5557ee3c084e2abf354b499155f7a7722352afac8a511e157ce18c8860abe308f40fe55ef8896101aaf6d19b09ba4662af5c6590f4157a620893fd128e579e456848cabcb23842d655e38f561dccaf0c3010e79577e36586b12bbb129c37655db84920e42aecc6332baf0b1c37755d58eee1cf2ad8c6cb0eba1904ad89322a88b251c4a293b911da17fc3c281d728891cc6398833cab7f56fc4a355d383e61b0c14355d18bfe23ae4758914aa97552c4a255cf889e12d2ae6c6410bfe57243c255cb8c8217f2ae4c8eb125d53e69dc94f8ab8f213448f55c5860e048419f55c3851e0a2c0f482570055570631a85fcab7f240c37755bd8e5e1e82addc12725d956e63b6837b25d956de94687b6ab6b4aa43db55b3a6561edaa62c6c3298956c699586ecab5f24fc699479596562c442be8b208f1f) (ReplayFast.packedGroup 6 0xcecbccd581050a05fc2bb5795af1a58fc16582cd128e5e54429804500820a92bcbc5750ae21c9c268833d03d25902bcad63f128e4ee4ae5894511da5e34320875d2f261e0c0a396c110de4b52346c45b0d1a52dabc9c6412f23552cb1f578f8e823342b41c7a72d055e3636586af2c7e1904adf53738dc6560c10b863326e55e2e36f825105ba1afc15e8345050d5e2612a92a2af0f094435f86aaa5c7059c9ac87bb0d0a1a0c38992e2af0b4a0c20f9582af07161ca315601ac021bbaaedc2f5074e576abc0c2d905d22dda65cc6411971542e3d7950a814b1a940524539828214e2198c15306614a3e2f7928ead431a44b50569d8d225a72ad2c13f2b4952662e39498a7e71ebc9f953f5809e4fd295ac6b125695c2e111970a91934d0c46455e98daa57a2ac4c2432b11556e33f955aa80712f4a0154418e8e5102427c6cf109d24ce1188932aed31dc4bb4539f80964e7ab9ec3772e795b5e09f96d6adc710dcb7154e98bda53a2312c2370c4952c610e94b0ad87038cb61543b8ebe50eabbfc4490a995d5611e9754907b08f441e577d8292596ab72c5c12dc95dee2248400addb176cb76493d8d2224f2ae5c6af2b955a5e3489696ab2f054cacb558586f65612498c6d3126155860659560aa5308e4a94554181a25502a9fc0dd2a7d50ae3b1942a915f1d8c45749218ec62482155c233055524463b68910ae8f10fcb18485d8ede2172a49c75729254bd621f92f4a5bf00ec96f40a5aaf602940bb4ffd833e3ff2183c3072e8d5de616e94ecaeef1624b215775adf618aabb8d77119695dce9c08396aee31f6c3588cb0aedf0c041bb9430aedb1ddc3184495817a1b641db9323128e214c45682a50d161252bb5c4510aa15da6370885d0a2218c23fad283042e1fd29c8c23f27215d9e11c81f4aecb10e406e87f2aec71dd43175761808604ec40054d183ea53440fb575f8386078abaec74f0c254fe612e82b927f15d6e026821500555d660729420aeaf150428b57558c1607e2a9dc0f9028254ea407c0e3287d002e005880eaea71b9c258575190b620caba7c76b0a3d5d3607280c0ae9703ac05952c784824b1a051c0a501461aaaba4c0ef096d5d1e182802aae8b0394257539f82964e7aba1c16d02d24cbaba0c0e312815cfe22b847eae7b0c0419e558f88821082161c07f2b1d0aee161869f0575590e3609642ae774bc43aa86970f655ce612882d92c760a2ab9bc94b26b15cd62ba85770996167ab99d02709e64062b98c3090772521ab92c30907725c92ae0c6af2b815cbe0709420ae5b132c2ca8570ae571cbc1b0572986ee4bb2b93c72906c1513e3b38525289d5c961c08360ae47409c937848b24cd5c8636d862aaaf304d4abc571fa5de5b1c39e571d8a2204c2b8dc0db27595c662fd8c94ae2f5984328557b822255eab85c29d2e155c560e18202ae27110c04357119136019ab87c6e709595c363e2859cae17187410457098f261e34ad557078886056428185c50a915c1600f80c2ae07039406155d588961002147c5d102b21542142c2850d2e0a3a412c12b104a105aab4c7770ce923260128219061a5752312c62504321b7c33b45398a7255a446457018c4e111421056ff83160a2ab1bc1f52c6e07e2b7ec15b0f3e11442a6441f888a107aa74c30129d15bee1f2843f08015be62248548adef090c04356f581c2030ab79d5ab02615bc61a883590e795bbe41781baacb704040985587847a4b32678c0472b0d0cde0088017010d0cbe19b832f0e7921ae9d18cf080130dccad2886b0012596aad0d5a1023d5bb62269634add70f9c20156e9889e174c9674339848619d2198c12506620ce439e409b827a55aa04cc09901361aaab73c5072dc15b96226814f0a0e1522abec44b2af958ae118962a900700c440156e387c6187420a56e1829e541ab6fc03701ce021ab6ec44d0bb212dab6dc3e908095b662c08d26adaf03e41928118adab01ec04184aeada7111431393ecada318241a256cf829e141c09856cd8ffe21c41b756cb908a081ab64c02903f15b1e286810d02614b0e03f92c2ad8b090c11d8612a8c310fca3052c781e24b1ab61c2ad0432008406056c1806a10d49b156bf89e63822b5ed2db05560d82b5dcd8d0b56363ab5cced30b563b3ab5bc09d265d5ad670c85ab1c2d5a5e3519696ad670decb3a56b180960134aae5407897a501ab57ce9f0b563a82b4cd6991c9e3a5c1938dd0ad5b03346dd558d885256349e1569fa51a1eeab4bc28d2aae0a2a9fbc6eb1c7511f66e481411c7d0b963ec86c50e4a1ecc35185ed0be2162c20282e52d2e38dc23e818b051635e42398e3b110b1c24256447d85ca5a5c71886c50e4a1ecc2c585891b9211f44428313064e0c8c71196751c5911f62f685f1080a38dc2bd86a30bde05740c1828b1af20b1c9d98e4908e638ec38495911b9a11f42269663197632e631d8cb8910b0b94b4b8dc90bda1b142f884051c6e1a8c2f78e0b031a03e405788851c9219bc38193b31c760a1c71484332d3a08f406e8e250cea011410f84511c7e05049fb4885ad2e063405782e51b92382c07c85ed0d8a1c942f884051c6e38c439c82650fb60eb46e68883110a5a3c40b885b06860cfc08c827f2d3a0f44030805b1c52389471a829705a15a5e36287250f661a8c0c483df051559f6191813f0231)))) (q (q (ReplayFast.packedGroup 6 0x58fa9dec777277953fe1188218a55f17b43a994fea3ff1904ae584db0f052b6e56d8b8d03be1adc300431bac861ea495794a323fe05a40fd8331208e375c82f831b124947fe8ff8e9909ba249482b82f32c5a0d8238fd55b0e3e24949bc89452c05556e344955ab1a7059ca7e9866af0f1b7cbc358d188921542c67c17129854e560939394b19b195c38558cb817a409aaddc8ed11821494bf083692b7613e2c64c40908224a0c69b43c986060f22c63d007217e067c8a858c5888e101ac61c167304163060ff8620a3cf16a48f357fd89421b34bfe561d89425874c5e58bf8c6618ecac18d2887930f24a1658bd8afa50221bcc30102460de419f58bb8dc218aac5cd33b29c162de2248406a5834b04b9f58b18b0662c2c5ac4b930b962ce2c1852b0e866134320941b27721c4c49a8782b163126c46788f4b15b1ac4c5688f4afd700f401d86188c275fac309541b8e860ff4a0d984ca5774aec47a56ddadba1134a47539d8e8622dc47687890f0e18cc389939d256162be142818b0675510625e9440b15b5a4c9ae5833897660cac55c781229562a625d94c8b14f0944a7597cb2abe072c14458a582e2096ca6358a3914611faafdd3a107fa57eac50c77706bd627e32b9582a9eb179ca7a589db10e138a9f9c77927e54b9ea62870525cd626e350873cb1330c1c39e58978cce1002c4ac1232cb5624e25d983ab123075ca6f588f8dd6493ac46c49d248155362a0876b2a99622ec4585bd0b96451ac45d1490bae48c2aecc02103ab0c2c0ea8211039a1a74be54213842657620c7c0370072063aadec7272b7962261fe973eb10f18cc1f992b0acff59fc76958858ed218aa151c04500820a8a713ce271215620e36c890a89af1e0c26b95cab10301340278630b00f1b24c03587f8c764c1ac3ec085043161ee0ae8556b0f3066c2aa868b054161de0e58362b0eb072c10c46218d9218ec3af8620b0e71b0c30a58718b0e05c4b06586f8956034c3788683090961b607c8118b0d700c401a84eab0d318ec3af8784af8b0f1cbe2586782ce6022c1dc5e73075619642287f0b0c71274b9f5861ad261bbac2fc46308c20c1c01581e9067953be3a894eeb0bb0454273585b89be45aac2cd5f52861615e27188bb12116156499833ab0a7132c39e56c58b1e585aa8ac6d3267d50c62c09514a5cf1d5ca4994c503e65374a1896c508960a1405892e6b0a30c3401553078e864c1a317c7770c5d5f863a197e0af471d0cbd1584f8d9a610ac26c3fd2b95612e10b835eaf77560cbdd9282b09349b42398f8ea60f1d849834f6f9ee211bc7b758478106020433c58458d5e19043765419a83213aac21c49d0dd9610636686410d5e0ff424e95cb11d723ac376583f815204540ca5773aee66082c1ec52519ed60ee3b38924a97f214c481829f0dde07fca5f57a38bce1d7cbdf4305860a5e8ac1cc4bd0d9e092c3d386b13042605c388871b305d60de370876f0c5960d60ff97c386d25f0ac19c52509cd60c60818124b05f1e9c46988d9124a4de43448398b0431604a7044fd882213f449858178b021164c0b57a384a65e8abfac2510bda1b0ca4997f5304160b6aaf8192814b0294abd86ab04ba05dabe0d7c102ed60ae01d8037050960a60bb8103032d609e37283cb2501575622a890aab2b11ac3784613ab2a5754309582587d25752a64c7612991608e23384eab043524caea94c4b03f009c0bb54dd8eae5372c0ed4d10c293dce90584731ee55fde2c097f6b0371dd49de581981d202cac0bd31529c160560bf828cb027149467e58118d72242ac07c1e9051960360bf83350509602e85c819f20013ff689e8ffd216d602625e845b0ab94d76366935cb00f18ec377580584b64d3ab11d623266e4cf2c01cd673003354431b8d5cafff19046b057fd92061bc2bfbc74707fa5fdca7057fb8ed61462a00d3b911465002ae6c6af2b995fe635786412ff2572abf8c5812fe15fe647586eeafef57dc30057f587ce1aaabf9c3e708095fc63a386af0c8212f41fe84590bfa57dc2ad57ef8d9e1bbabf6c19701d24a2abf5c1ed00555fa6b1497c708015f9e1f38400afcb161cb0657e3a3ba415426e91daafc31d842928786ae2f10ecb8b57df82aa0492beec04f083a00aabedc23504315f6698a855aafaf18d46b257d591d653dabe9d42105755f460a78130af9f085cad355098eee542226ac63b1a990fbe1f784d4af9b23143c157cb857a4a6c16257c98046030a986c6770c251896b15862526195f1eb14808508965f1a9a2d34504315f1e0fa8612af8b4a8c34f9280af871d7c364863b0c42239c3c257c180461352bdfc7a5097a248aa27c743289d5ef6b119337074958a630c962903e950d6a1a862a99331d743b28c98a8a74cb42619453128553e632087410d5e5e34b1f82c7128e53e414357bb8486111433c47318e421cc2a3ec25328f95ee69dc89030bfe09ac37757b7842e5e141b3835f004e5ed60a68130af67085c3bb958306be18cc1b48784abb31b8c15e95d90c595ec631986eeaf5f50dc063809f2679075612c821103a95eb62c397abaf4a59042b9857509a65ea6231802aaf4f08540ea57a589a211842b857a383d20752bd0c5ef14024cba47ec30311f95e7e35786412772240cae5846f0dd95e7623084632c8200ac0908190af2f5e5c39d8570af37) (q (ReplayFast.packedGroup 6 0x132c3bc94e91a5e179463c86b508ae4a423fdc0a51a8a1d7436b9323129220a44a18b9d26762514476837706020c4c53b8a731a0e12f40b394f10aba0bf417d845d08be1fc43f487eb10e220b441097f531fe3394bf087fb260d63fe27787792b7602dcc8457f58e8614c43c38143027206b2addc12b037606b2ab0c313014a35143ae8743076a5584add8b930dae092c9918947128a214c45b88c111da5fd467284bb0a4a5f8498394c9320608bc094857b2b4a139abfac37706021de41af81ff054a02f463c55bb86ee0c040528d450eba1d0c3bd97f53222251c4a288fb11da5ecc69b98ff19ca12ecadd99030e42061c19f58ff8f5a0c04265877929d20d7cc7f8d2eb2231eec6a25561814a35141da83130eba29dc539877b1a0e12f40b387bb29fa251c4a1894930ce15744258853173a20a4345867b0d06117422f93ff12520bf417d87ed1022220c1d695611726643ea7387790a8e33942cd8525248d539e1bb83012e520d7c09381ff035a539c14f556186ee0a44bfa81b5035a06bc09380bf2ac25ca4067873103ae09dac86c22f02525692c85c69f05156426495939503650a2635f8288b20f08441af59058e7661442308578b20712ecadd837706021c84398833f31c662541ae804d0396640abfad7f507c1640e2cf97aab2031d0c298836d0f0d5ea6bd297a90ae163fe0ff98f0b1fb05bc2318578b1f70844be558f78daa1edac78c637115d632635f828ab15b0b64145955f29d561a617486bf271a0944c7855158bce5452bfac2e30fcd335e3bd85471a12335c29292a71706166c1db92468c471b44311485582f22152be6c2d907c15b0e1d99520814b02949628d07014a5cc459587d51a7a4a9c5c982c9315a31e29f4d2a729460862962c17126a93b46115963c814b0f0405287430ef64fa4b6185470faa4b149d38b93186a2f8469e8ce518f20ec405e87a705ea12ec29287611da24014430937f282a24b48ed923d0dd64c1ab2dc7610a4a12ec46088ed09ea51b498353a784a21b9416c82c1057a557c106821105160a1436181f8a58b02949f487432d861f543bd8547165630d45f08ce52cb631e43d382f5097614943b093a717260ec476892c52bb54e9e3b085250976560cc648633274e13d2b61d8f32c361f5434e98e7286e12b461a8d3d172631e405e83b1093a400a9a5c63b30d24d2c37753e9814a1dcc9f497290faa049cc4a92e119ca12ecb61572da82a512e1d880bd20094fa618087730b2a63ccb0d885d06ee1a3c34f869d06be5cb4c73818130aa0cec96d944a814b0f040524123a6b65382052c123014a4fa46838c3517c231e417a986711b24de4a788b932d07094416c97cea7d3048c9f487431a0e30d45f08c791a6e12f417a986729ea234a091c0a50ee6048c3ea976f2e52049cb4184bd2d871d0c69e8ce51a5e14943b094c90c825f32b41cd0319ae33fc25d85250ec2190427c93a7918a4c1a091c301014a4fa43b987d5024621743fa976f1a0e30d469e8c79172634bc125845b30ce1b642f293a6824702943ea93e90ef6048c6838c351a7a31e45c98d372ede092c22d98670db2179c69793a791aa114e357890a82471dcc18093a70f56094437298272fea19bc16c83772e5260aca7582bd07c204b42888507095a0384061820d010e008c2028452814b048c1e080a52d061dec2a393e90e86341c61a8be11726339425e82f5076253c429287611da24b12b41c3c1014a1664c13565b9a7a31e4672944f1a6d4f3e0c88197012e05da986c1f52f8e4c32052c0a502461f549f48d07165630d45f08d3d18f22e4c12483a70d660ec436c82c91d521a32427c2332d85029609187730f561b94c13884f2cb60f741ed93cf057a0aec34b86a304ba0964024955f099e5a0c1b38729061a0294198818cad0758b409781770319596e091884f0dca1dcc3d5835f06ba1ca439c962d2cb60f7cb4186972f960b1404e955f03195a0e052858d0321596e15e82bb07c20974b7a484f8faa085c6838b2b186a2f8469e8c791a6e09241d382f50d661b340b3845b0bce5a0a091c84f06ee0c043b983c106be6154091965b2e514f7e39285ed25be0cf2427c37706021dcc1e0835f30aa048409197290f564f7c42785ed0eae63dcb8f868f2501213e18083770ee60f041af81ff0faa2cac61a8d3d1a5e2e4c1d88641109d63e612483b1059252dac7bc7ab0eae0cf4b8f81ed10ba4d129efc7d527be1ac469e53df8f561dcc1e09729292e1434a74830106ee0d7c10b87d527d2341c5958c351a7a31e49ef82490d9a116c98a9866b1eb31e424e8d3cb1e71654c13585186166142c78d55f051557beaf78407088e1c2ac77c6a908c2118cb55802ab1db1624abf58eb97ba12745db4613afd6184a531c7ad274e1cf42f885f32692298cb2058e98a3e110c9f658e7899616542bc58e58d5215dac70c7ad09961de4c7058e3807600e41a147b98daa115c3dc58e18eaa5782c6fc6e52c371dc4b0d58dd86d20ff43a18893116e537c9d081d70f020cec08a84ecb1b7115c6345775a24e42a40cf8fe8a6671b6cbba4b27a66623d235ec6bd0d8a2c9c59293d5ac7e4f54c2657758cae5dd495858d985fa0bec3f4883503c1635e0b394fd0aad506635a941929bd635646b88f4a99f249499d94ce8e3f1e8c38f5603971e19045c6555ba51a) (ReplayFast.packedGroup 6 0x1b5c9dc8ada863717943d18a7b0e521d545d694fb26aa51dc35a824502ba2d1c36b9816862b02941c4875d059620ac52e85f50bca12f43d187430fb61c7c6188bdd29f60ee4b98830928ee1a5c351825f2a262e3c3d981fb0dae0edc39087272646461c4a286bd062a0c74476831b0f0d297652e857b14da30b41849477171a2ede36b8b2694db1d4c36097eb0fb629b461894fb061251dc22c93f3171e338436b945294f71f6c6188bdd26aa0c241bb8181067d2976b2187db1a550c5e18b85fe90570b2c052882b258a29663ed8c30905702943ed8d028d7b1e8c492931a85970e2435e82cb097a1604c6b471f8fb6590c69584bd06021d541bb8bb7067e23c41fe8581022a22ec27546bd87121d743a1882b075e29ecb1f8947128a4ee44768c370d7a1904bc9978d2b62135cae587830456037417a8035086a051c1b789a125f91af653d838910560ebcb1f80a50b1230dcb2183bf12862e744a288ed128e1b2c3ae87a30e86297452c8bdb171a0bd4c8095db04960e6435886bd02ba058c0af87b30e3e1c9c38c8bce986f02942c49643128a23b41c4875d0e8655fc180875506ca0ddc1bc86b10d22571419e98e125be04c41b18777186e1904a224c3799be61fc6944bcfabaa15da5dbc7db2c8634ac180875506ca0ddc3569891067920ae0528589071229ec4158bb7076a0bd405296430d961b9c3d1963f128e250c26b89030d622f3c6398457093a4a44376824b317e580a5e7c6e718e612b424e8ecc976f1624b218bdb30822eda53dc0a50b121f6cb218d2b07121d7435a85e50f461d0c63a84570daa63dc4a393b912164e8412586330c6e2e3cac18d3290571f6c4158d38946715ecc6b4687924a234c2aa446b89ce4fec2aa42cb87121a1c68182cb075e58fc4a393b908d6613467f446b87121a1c68182cb075e58fc4a18b9d128a23b41df8b8304961b2c51a8a33014a1d743d187430ea6590c1e883d507ae15ec358846b179e0bd4c80839902c6057c38f871931b64a4238fd63f128e214c4a286cb0eba1e8c49294f50bd217ac3f487eb10821c7c326864b040e1ff405b82a48e3f58fc4a288ed128e240c365875d2f221bbc376878306d65d92235c6b112862e744a3890310a6212c12583012ede4b8419e8b19022a075c164952f0de229ec13b839908d6066c71342cb87121a1c6818c37179e0bd41658cff172a135e32085e50eba1e8c3a18947128a4ee447684d712490b2e1c483b50d0e340c05296430d621b0461b8bcf07121b2c3ae87a30e8658fc4a389451286240c4768b9d3202576c58c82cb0e321c7c5c1824b31b6242a38fd68304a20b64680828b03124d2a165d63f12862e74aed8b19128e214c4a282f50d9628d4519875d0f46248ca7a871f0d1234041cc9683170631a473f82cb059a375c74c979107ba192c9d68e329baf0da419183e1030e375a634c2c707be54bc0cd8e32986f0e243438d03014a1d743a183010eaa1ac461b8cff0c8251145ca4c378d620c043aa8377067e590c0c383e1058e2e544a3890326ba31a25cac3b52c7d29ee38d871d0d62251c4a28903121622dcc1186f08d0f1f6c05243898d0e0e241dc8c37014a0efc5ca83af14f634242c487db1a7e590c69886af0bca092c3d38c7b309a0bdc4744ce787fa0b24bfc4a7b8e86059c3ed98391a7d0e263438a7b14fa02943bd8389186e0c24b9892c528ee4d54a7d8b2d1a122e540ae82450f4a53243ed93f31a7e151c673859b0d661b3c2928f07302d53263aa875317c634c435b87db1a7e0b2436786412faa1bba69cc5892c860c041bb875531da0cfc19e989514e74b7c1ae43898d0e02943ed83891a7e162463d9643308234c2531c397105b21d4474482b89961de42c483010eaa298a1c4c6870f4e1d0c3bd8d09097a059c415854719ce166c2928761245e3c1c92383891212235cc10482b8d0e02943ed8d3f0ef234240b384bd0e8631ec366986711aa2364429882b26f220b45ca824b076253c4a7382f517c520b646c937911aa23ec46987a7105a21a45f182f529ea34e4b418b2d04920e9ca6c486986020ddc1af482d83fe085c3108d388d0f1f34052449982ce0ec4c1c446d92862e74aed42f9822a4b8217bc6d908ae4cfa094c45b310502960528d450eba04a45f082f7075e0ee41df8c35172664444a389451286214c4768b9d3202576c1258d4514ee29cc24c42f785ee02946a283b5076e30d49538b9285ef02946a2875d02522f84c88894511da64044a4882912864cec2368c3506121e8c53b8a730e861dec9628d07254e0e7c25e8b9302ba1574343845d08be249417b82f90fda1fac4188821105a13bc29285470b36491a416c12b2b7602dc0d9446d82522f840528d450eba29dc539877b3222251c4a2894310a623b45ce99012bb62cac2368b930496126663c80bd296e115c49587bf043e127424c849f27811fee361834488db61a43f34129814a35143ae877b025230d41dc92c529764bc4a618b93048a0574a1486d7076e251c4a488531052643a094c313014a35143ae8a7714e61d0cab083af077e2e4c36b9323128a22dc46088ed0ff6339425d85252fc24c1ca6484f5271208bc218812906de5694434886f09ce13a443b9363016e11b4237892b0f7e5b8a3fdd561075e0efc5c987fb0f5a02946a2875d0dae4c8c4a1824b0f46))) (q (ReplayFast.packedGroup 6 0x161c54d8a9730e2163c97993b7187a5e947878c8102d61a5435486d515b62cc41ea9558a63f1d5c3aa931f2ff234442c398cf327230f42c783b524955fe63aa8757197e1d446aa931f0fca354425e98d714ba30f44a194c3267661ea98fc7570eaa32fc3aa875719ce1f946a84ce78eae1d54390993b19ce5fe4365981710d20ddc0ff8c47058e0ed4b1f894710a623ec3108d4b042e4c7c5cc581787462e52bfcc7d70eaa64ec673857b0eae3114357864106ee311cbfc8d27058e3244366986130cd5fe639097290eaa1c9cc9c858f276e04bcbd298fd0d2a605a1d1c947128a4ee447683a299cf64ec3aa857b0eae1cfc39487272ff21b2cc99947728fe308c2c08b891642339c68859338d6264d461e57f98fae1d54c9d87570e521c9c6228ad915aa314c357864128ee51fc97894c302d2528c0b68ba9168a1aa401586cf059264ccbfc875f0ec20fcc6b28cfd2fba0fc2c9dc7d70ea21d543ab87291ada64ec691993f327a313ac9fc7510eaa059ca7e9809191964f66aa86af0bca1b2c3d1947728fe4bc45d28b41048a0edc164868d191964ee3a887550fae35b42bd87570ea21d5439398cf189e0ed4c9d8d550ae25fcc1fe9236b277163cc9cc1c10e521c8443483772e52311cbbe8197067609fcc2a59358c8264d4aa582c706d2311aaa5c75d2a9629725b6c6cd0d9e2db2c9ac75d0d9664ce37797f9122e136c4769432acf70ddc6234cc39976332c31b8cc2997332e4b3d5661999a33443208cbe988f07041f04c458fae3562621c63b0c6a3552620c1df2bed30be24d845728b9194eb3086529827304c61787dd18890e8e3ae83a2982764cc6238c451826160cc9a8c430a5664dc3ed8c40b26f297425392bcb26b1f6462259338f9a3112afbc8f52bee5462c98c76b0f4164be46f88dd26764a34a0787130f7564b600f8130b25702740bb59298faa1672b7bc44f2ded649e36a9452a567126c95959258eca4d7ac91c75d0f6d648631994f6a73308749cc47978f2e140439e411d828203e408e591f8c661852a21c7a5121e130ca21591da75e5aa2c8dc45912154b8e1da92e2a7bf1ce49ef54df8e8e537ac8cd8f32f09574e35d95d2b22f1d948ff5683877e5a0aa8cc7472a31188e3b18622aa9b163caa653a18e8e4e82bc7c7472f1d5e9e18597a6a9ef1adca7b54458e825112a42c74529094f2616c93c8b22b11642bf8484a7f71214afa93fa91df1adca7b81df11dd644e35a989cb2231cbc2b8590f818e4082c84d37d10f9640e22684aeb1771dbcc5d58ff874e2d12c6ec58119b5636e0cd952eb0df0364c3758cd8c7618dc5f358bf8d9a3242c57c6c12fd562761fe973eab9318dc53695c927c119763f4865ca91f01fca4752c188ae4b02b9fc49b2e7d625635798918c8250ccaff9882b10f07acac0581795b232443099816b0671b2431d9832b1071b3425086ecb0ff1b24376585788ae241ac22c6c10ea614ac3a188b711da6082a12c3f30c665092c19d61927c1608e1169608b04362749f0535d8d624d72c0bd8411ab1604636684a13089529e5ce933b294d5fd62938c9aafab1284378579b894e1ac437856e38d961bb2b09c447080158462c18b1094f71b5453d55dd8d965772b01d4ad1901533e2c194ceabfb126cb0955d58b3a492aae9c6db3199533e47694ceab7758fc4a288ed2b621694a19556188b63182aacc287051607a401598ef012e15daa53d4a70ab9544e2f286b529a5317636a8c5caa0753c45ba54e988b215fc9b754e788da2f0aa69c7a70dae092c48554cf8a5663743c354c98f4e0924359890aa8671d04b0853fb8e821ad42ff53c984a20a1a9b2c5270b594d2e21e8800a5c74ffc68a92e2a6374de44a5887d11ae130c99192fd8d06157208ed495023924c631d89308ab71c642ad52e1894216b28ffc6d52645389e36b8e269d331dd4371862c84fb09f414086aa9c4f1b545b5465d8dde1bb4bb28782883719743ba86db083618aa6ebc5e507fa615a69cc2c92a0534ce35382c09a571b249a549218c762482694c6bb0c271d5c3094d03848e0b2413b4c038bde300a680c6e32bf933fe36d87750cae18aa5d6c0bd17590e8e3a191fe831f05c40c783a319fe064c00b806b11fa02ca67fc171031e06441d18c2d803230b258cc74307fa2c62670d8af2f35337e32097b899af1b6cb2d4c75afba18c2639c58928c531a63a19832986f1b949b24c2d80da0492188c07b05e105ce1888173073d308e0b898e5269d11b6236963e9807132ca694bdd89ae58fa5e7c49d18052eb622b849d0f7d2e3e22b86ed28da1232109c25904252e3606793c085ef092c17b4b8384a2574a58cc6412c0e572a56dc7a7049229ee22b981094db1d0ca194a5d8eba4d7a52cc7a50f6e2514a67894290cb4b7c1b1482ba7924f9a38fc8ed116e1d0c27698870f051af6098835c8713077ca7b886506590c761da95da86371b6c3bb965a862b0bd43ae82cb87661b5c1259558814b02941c4875d062a1b2c59340a587120b2c18a80a506360c749629731061251dc58c8b83076e0b24bc6431db082300a052c0a507120b2c3da96430ea61b04bf58589184628dca7d83b906124fcc66b431b99fe4b146164315814a0e24165882b0eba297418a831b0bea17943d1874307fa1ad452c94fb26aa5cc41849477048a0574c10981711aa) (q (ReplayFast.packedGroup 6 0x55644a288ed0eba4f8431b852b28661d54c6c8c850db63222c6cc2dd09ea55644a288ed0eba4f8431b8755190a1c843aa82dd2ab2251427a875d11da14aca1993e10c6618dcc1786490c8e1cfc3c389490fee0c4c31681ff125601044f3983f8b064c7ac17c75d1826312c36d862d0c56560c0ff840916c61254605555985ba1d749b487bb26520ed4609875530f62d8a566c6d71599548eafa989ca8cf148ca914acd87664d62564c15d08aa15da46fc15d307d04a61258128916b60bc2ae4653916a237a206c3fd0d6a160caac42dd8ea21d5416e8d6d0faa103216ec7510eaa103439f84f50dce2b245668cd105ba519c3298d22a8cf13d43a887550d6a33441fe98d9189e519c5d286d705ba1e8c2f299350b065564646593595962b3cbc18d40b267160cc5658d98eaa1d4427a9467174a636464658ad897662b2c6cc4572a26634e4a39328b19f12f41fe858109d5485690a9186b14b4de44a59356a8cf1d443aa82dd19a213d4a3398a5191962b629184e2b14b1ad43d185e50daa115c99f890b11d2251c9d093230c661d8cac18d60aab3126c96054678eaa1d44a3383b5189d519e3aa875105ba103427a873f28ce6294691546799a22b3456486e70ca711642c084bd0d6a0ff43d185e52bee23d4a2088d511a64ee4451890b116e4e84243847f0da213ac114843b01ae050432942dd8eaa1d4416e8b410492091c62792a717490b7620687550ea255645d282dd0d7e3344a338d230cfa091427a82870516075c054985987fa6164a8c55598ea21d541258c4f11fa057466894671a4612f4345855d11ae252499454678eaa1d44aac8c4f0e520914a3355598eaa1d44206824504962e941248b410d7e1b7c1df98aca8bb20ec437440d8ea210343aa8cd0a5570ed41db98cf16f1339e16684ab0de110363a8840d0eaa3504a2e993309ea160c9558c8c8ce3148c67c440db1a61d443aa8d2328ba64ccc9a86cb09ea1e8c2f287510eaa1cfc3388cf90eca4ff425d8947128a249445688a327722b345648acb159e1abc2f2831307fa127422b93a12a32120c246890b0c8a09a4047840d2f06636462746718ea21d5427a945d326664d4c9e8d61327615ec5658acf0f4617943ab87270e42163cb0693b72f4a1a5435497f307fa127492b8ce70bb25e0c0b583d50a2a313caac840930f619c495a593d8c6a4da44a393b9274164eea2e9933326a13d43a88755255564e61e88362a5571b2c35787a30bca0ff424e845730c64b0444e88a5251a229c48e9369091a4aac6b0840925062e92c9ac7510eaa3232c99c7510eaa359a47cc6af0afa0ff422c88f5094e23e2c69c7510eaa3344a2e84f50bca1d443aa87291ace323435798d3189e52ec5d2845b0d9a1e8c1db99333012057447e933d16820914164868cb2671e8c46a890b048a53eac93c943321b1b2c9ac58df8e521c94391872106ee21a41f0833b04fa6152c67d4bb182d630643d94f089fb1d9c27e545db19e13d43a8875519a2359c357990d174a3234366849d08ae17943eb83c31a826304a2e8d2331be33e2c86c7550ea2359cc6786cf0eaa1d4466884f507fa1abc646849d321a22a444f98630b061f5c6a0590d817a115c248563bac7623d2c67c7510eaa35b2c60c7a508b662f446a88ad1216124412280b525e2313c1258249174a30dc5a04c5ba95a316ac3dc377077e5fe2c30c445047a19e2c0bd35b11e95fe6394872130951bee37d86aaacf307fc4955603808e011431154e5806200d4276544d8fae029298fc5b10b5a050c06d96cc8f8f0ef4978869f0f8d3c3ec6787c50e521c9c0b8933d0d5215e254cc6df05c61c2a428c5070a8d13d63ab87510eaa1cfc3908cbf1aaa13d4052852b153235641e087d51aa221445cc886903fe085c6a5875f0c76513431048518eae1d5498f8d4b153235643908cbf0ea235541e087d51aa21b3c78784f5014a14ac394967919de596c42888e12ff2580c98397e10c660da431681ff2e525df4c0b8c3d04960ec414f82c70dd653942da5817ae626152bfcc1272e5159e6b0d8c811a221284c5e963ba82652a2b01c935125a22b445e98a919de586c6408d11094252a298fc7570ea21d546aa8cbf09ea029454c8d590e420f043ea8d510a561cfc3af863b0f0624d443488fb31813c3e3ab8755153235643a88d5507821f546a8869f0f861b8437292f11a9619bc5cc8c3d0c760ec49274a998eae1d443aa8d55197e13d4052875d15322e64a148947115a580a622c86f06dd2a663ab87510eaa35543ae8cbf09ea0294295873f0e424a9c61e83b50f7625144a488ed0fee20a49f087870c660da4ac18d4b0c76354436f82e3077e5ca409394e50b6a06c424b80b52c761c2a54ac45b324d13d63ab8755188a4c7c1df87570eaa4c7c27a83b9187913d63aa87570ea235543ae84f51a222e64a148943267632fcc338c8089eb1d5c3aa87511aaa32fc54b8a9b2f0630f42c3931f075e1d7454a8a9906261ca439087bb128e251442988ad118223b478783bf06ee2e6436b824b2ff233bc25d8525315213d4bf09307024e04e4218822f06c60dbc0ff886f053e59e449557f99732163c97993b7190250dc22a97f3017a124423790109e1f1d5c3a887551aaa1d7498f83af0e4e1eec4a288ed118222dc4a38cbf06263c3c67798a918d25f84c8693069e1f) (ReplayFast.packedGroup 6 0x4a443d88d51e1e53c21dec3bd0c8f1f5c04943bd8eaa31843238755077a306404984f50e424bc4a4b8b7aa5e332d43d392f08c8f1d5465a809305ba13d43238ca90b2a318464d87610a4e62543ea8ccca5e3092c05e86d90bca1ad4c2b93dc9e1f1c742ae46478eaa32d41de8c19012613d43ab87510faa3334b3086af18c2620c48a933b08b6154c9d5936e87931d8420886d30c8d0ef61de8f0f01250ef604983c909ea17943ab87510eaa51c4a6187a5199a59845bd86af0d9e0ef4978947f048a2c4416486ef122a558494854c38eaa32a2a38c7d501254e1e3668c6290ab1d849c3409381261d5442a8cd489af1b3426b54518d6a4e842c19522a8771afcbbc42f78f4e0bdaa16c15d26a9247635798830942245c48e889311da1fdc2fe85ff0f1216d41fd822717bb06dc0dc96cc90ab13d43aa8855012635ac16e984119210bfe3f782fe90ab0b7439f84f510aa4e545ee541da742605c4745395a7424ee449a852b0b064f84389941ca63f073413152858ec2514242ac2dd01261d5466a8855014a160c16e80930eaa335442a80ff014a3244049875519aa13d435a989d0936228c8a0c8e30b59335e2c393b690ab1d5416e84f50c82024c3f28d6a8cbb0854c0d46478c6e581226bc641308512ce1d9978c892b09ec06a827487eb17642ee916687474d6ca38438db17a080625998f6838b0ecc42a40ff8a56029205bd79f28a5024e98f8647016e12f4100838d05ba1d7427a87550e7e0e8c4e589c71896297435786cb0c8254c426b954b128e25144a185312772240c476933b2b9617fca70855507ea089c0e2809301fe19721d1c2dd0eba1d5424a8647285e02de98f80b70e7e1d5427a82dd0c8e0e34100931f07461d7424aca5d0f760edca5d8ba28747312c52e864109ae552c4a389450e3a4ee445b95fa816f251c1c682dd016e191c05284f50eaa4ee4c269140840313d416e864707461d54100838d18964a9c24a8ba284030b743ae928504021edc3aa8395a54e389a100d2850af6191c16e875d09ea1d543938721128e25149dc8395254e29b42c093a1171234643198cd731ba08046375285871a1d5427a82dd0c8e0e8c3ae8721181663dc4a393b914da4e84319982ea283312c55d8abf2f06347a1d1c3a314b9080636d981b0c5607fc10050938f6e1b5436b8b52872b05c4c7294c6871b424c27a82dd0c8202dc32380a5071a1d541ca87e51745424e16e8647076a1d7427a93a12d3e23a21cac2dd09ea19043ab875530f61f94c00438da63e0ecc125838d05ba1d7436b932312862e741ca894511da251c42980b709ea1d54189873f2126066c495952f043e036488d979328764a146ae511b828606ec9b0836ea1270e3416e875d07661b5c9918943173a02dc32380a50382092c1ca894910521ca43908377212624ac9ca81b0a12745040d2909306aa446c14c83d522494c7e16e80b70c8e2f763f280a4871b0b7405b8647014a1f9427a82dd0c8e0e34298953105ba191c1c68531076a4c7a1c6c4f505ba191c1da83130e7e2f74a16838d263f4c7c942931f128a23b416e875d0eae1d5439f98010f0550b63aa84f505ba0ed4390978d263e251c42988fb285a3574c7881ff10d20efc5d1824b296e3222a16c4f505ba0ed4bc69285263d2f763aa84f505ba191c1da875717ba5e3498f8947250a4ee4c0093a0a63f0b743ae8755264650a43688ba330f635725eec2dd0c8e1d5439f831309ea0ed41c6875d0f76251447692851aba2f74a1d5285928e13d43aa987b1746322466fc4572a252f764a393b90f024e821c6c75d14ba1abc3658bdd2f2656c44a3838d04564b5406e8cdf2f2a21bc42d82d090ab092c94246478eaa191c60c83b505ba284450a875d09ea0c4c39f8855199a54c4bc697932b62051c21c822b01ba58f242ac755016e1f9465a46478eaa52ec5bd8495876e12520c7c6cb0dae2dda05bc0b72976063c3aa8b7b2652251ca8e8c60892b0b743ae87290e425cc41dc935506ee21a4a7d81ff30aa091442a9284831f160c05b818f29760b743ae852b09ea1d54189873f285a1eec4a28949116e23b43fb94e527c21e1c3238649263e011c0228991092a27aaa16c3af25e2530c34f86a9030205f4c6f418f816e160c16e852b0eba13d43aa873f0e521ad4a2094cf11c225142d887bb265206d41d7818f285a2e22a98c75d14ba54b4a194493a496068c81442018812125205bd83f2ab22524414894511da251c48188ad09ea1d5c3a88755183263641008cc7016e1b6c666966118c21abcc4140b785ba1d743aa8721016e18cc316862b03fe102424a8c60816f092c36b83b50eaa284450a82dd0eba0c4c39f87850f060da40a38533092607fc942892b045602dcb1e44938eaa1ca4390863106c610240938c61017a124c2d581b0840355644a3894511da2524414983f0eaa3064c6c83b51422285447d82dd0eba13d4189873f0e521c8431b98f1287654c43c181ff04020da40a3842f06c6049c1b7886f26c606e405b81b0b1b31d5447d82dd09ea1ca43908b7b31b2331cc78943b03fe0da41df835eb1b31d54c3d8b7ab07f55644a487f7128a636416e84f511da1d749f086490c6e191c39f852b0f0e22dc3aa8313307e160ca72931f30f62642c1fc2dd0a561d541898aaf155660fac6cd559128e22b4a5684f505ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4da49988622a9770294318542f80520854210531d814a27d298dc75d0afa1d0c07f83a32c4119b607f87868cd719ac3368086a62f1c843938c76a52749cc814848b24d1457e26587790a3d3dc63b884cb18ed3d7e03680710f9e15426ebc06d00e215426b4c75f2639359e36a99229ab701b4038854c9a9f1b843b798809a6b067c8af848b22c9196e32d98849a3b00ecac34ccb9ebe3dec1a48f7099671d7cae44c87824e55340fe4c778096013c28f49df93c2277c0154c49aefa4b22601c77906161cf25fbc04f09961eb439e8c030be24cbc03c8420956f0ed4a148d1527092ad622e855c891f013cb8941fd97ee31240fe8d1d156e2ad463b848f28c531de5fb8c4903fa347455b8ab502e2588a5fbcd67263635a40fe8d1d1a6a1624b218d4f076a321c63b89471146332c5d0c58332252cee3a385831bad28ce2d1849b095a49ba43fc14d2a0d07f698d8d69199623d446b894918ee4c5c98d8d6903fa332c25e8a3283fb332ca17931b1ace590c6a781fd167635a463b93691966356c62483b32d062e820fecd67263634d49498c49297621fc5fb81df074e17d413285a3199615f48c681fb03fa00a401280850102100c09285512442419426f922ca9831ddc1de487f9ad24da46ad8777060221faa5dc5e525263124124931b1ad21e944a38a7b190d0ca64a28863128e212c9dc86b704920bd41d3874903be53dc13a8329092a0cb43008437045a4f4a949d31b1ad2359c65996431a9e1adca5d8ba10dae091c6b396431a9e179498d8d690f4a11649498c76a97752ec6b396431a9e09945fb81df0776359cb21931b1ad232cc69a94a303f615fc8c8531b8f9a359a98bccb31891350e3ee86309a6b34d43184d41af4e18243164d3b812607a4b9e4d358fba359a696c7d70c6134162b1858c99f70304a1f94c099c7066c8044cb3a54e0edc5d04c77a6ae321a619c4c32636529c1cc89430d0a4c8a5efd347266222ba5c8c44108452ca63b393168c6318c46a049098ee2525a3e9c0930f5a1a8423198988eab1eb4c4d85788c6318c4682875519c62f7a3aac6311a0a162448487550d6a533a3aaccfb186618c4682858929be2ca4b218cb31a5a1f343aa8d430fa61d8c69a968318ee2e4469d84572a26251aa6fc6311a0a33ec61995db10f64ee4a6f97771a59537e0ef94df196555669a487ad0ae615dc23084630b3e61443b9873caa5f0854bb644f589a2134c34a84f48c6332ccc6a8630a99f590c696547185924d72229c5e508a5122607596e88903122433d8480a87717bc2f68674a6c34d840dd4d3b99f630cc1da947099c716243e68cfb1866350c1da83650d2263846598ce30eca12ec3e9480785d250ec1df818507c118c66a087cd1a8618c469d894912124c94388880692131f34a978d42900f24243188d3b0f9a350c3658cfb18661e9c358880692131f346a194cf11e233ec61987a7048a1a24125824917222ca416c86c5050e32cc0eb95191a5a5ddc0f98d0517be12f43a589090ec65a0c69a54cf9a82533c3e68d42a99f533ca97ccfb076a30caa67d52f299d201e403845718ed54be38a86311a76252499246318fb6350220fc3b5268d0fae318862d07d6107a67dccfb26a9548e11e81f6861f0c3c12f83a499f733ec0b88d0499f733eca67cd430f9a3502a41c0932bc533ee6a083b90f6a154c67d8c770b3a1f6c256988d1a7551c69ab8c76a5fb4a349ad84c325fa4cb298bc6d3262d5166c5d94590c0e0fc267dccfb1a814e6622d855899f71f346a192a7076e2e4258cc097005529c6a41855894df1eb4c29487fac861f6c04983652afe0ddc34783bd06791f4eb218d2d0e8e1f6c69d86cb0f4617949918947128a4ee449282f305ea2f7c049837710fe0cf23aac7cd1a8632cc3ed8a7114de12f4682875518e630ca3aac7131a761b2c3e989470ea91f4e69d87d30e321ed43d193b929922ca43f386c52c8634b435794d312162e4412282d9050e21fe0eb95188fa712f4682871d09721a2c22a85770fa605741da83988fa71c4c9bc894b0f6d1f1e38e8713076621fc9c24755876a4c8a323c0ff1a86148c67d4613812600ec01c834089eb118c30943bda5be18c4c30862c85bb116494840938f8e024c16e83bd0c8e14943b084f50eaa1cfc64286372c0e29b2049c2dd077a191c2928761012613d43aa87210dc22c6464487d3014a160ca374a2b87825ca23e3d4710f8d24767e881ab21351f1e16e83bd0126513439f84f505ba0ef432385250ec2024c3aa8721312a1f1c370965b11c24aca473c8170fda015408c47c79aba0f24644440d8bca10323abc00503c11d46022939882531e9c094464785ba0ef43a8864701491d4604987d5299e548c3a883bd05ba13d43aa83130e7e28bc5158cf7123a319a3a8c2dd077a14ac04984f50eaa55643a898f30faa54ba3a8d55901260b741de852b09ea1d5c3a8875506261cfc39094710cde54bc2ca88690f8e07fcab08c8519121d7c31088e7286555862959561155e2aac48e8d5caac31d7c31b9895249e2e8c1d88c4aaa5f31bc68c952f1a3d556604982dd077a13d43aa83130e7e1b84b0d8a51149a31bc48e87d51a3d54be3af9894923b14ac320891caa470f0404954cf85ba0ef427a94c78a565102a61c63710a94bc626181670ab93c3e2f282f71226135a094c16708b6) (ReplayFast.packedGroup 6 0x5822bbccc5331fe3002309c7390c261c94bbc587bb0f63b9ac30d8611c7161ee780861d1ce16186712861d1c91615e21b843d1dbd61562f785f10841614e76d85fb1cad613613782731c99610e6c48d8f09be35cab31d6631b9159b657c8e489b9f373c7454e979aa63a5c5fd44d58d461ce4b3641ef89aa1f6c0f7482da9ee20b4aed584188a260fa9cac747272960fe120943aa7ef17b42f993f6afaf39646bd84731ca95e7e6c484771db939de714826b1c6107be0f78377180259d426a86a30bda4c4ca7d8e76a6271a8c3489312ad6f361475784731d6d5a8670481991c4158f66bc8e2904da388ab03c28b03ed57ee14c8e249bd337a46ce819f1c1555767118e2d064238c2a95c45128754b6e11993429cef58f46294c459cf2393c1368d80971b089c1158e4c83df1ce439684d52aba1a8ca7d872503de1ce419e8691050e2d1460085ed18a66104a9541efad62311426a86e70e5a1ce42f685f30be200ec0f7955703f207ec1a29665043609941af83631d4e3a4c1eb96971d92392474e814310b221b41b78323015e581c6f341ef89aa17b42f996b70e721c9419f96a100765ac462284d50dce1a6435186911cee3a9c3858e931d921f9496d822b029204049978ad315ae35146b695fb04ca0a2c0f7979f012a10a47868dc50a6a2e32afdcc450e5a1ce42f692df168a0d7c13783bf1b2e2ea404a95faaf731cb439287030f415e7e22687390e4a0cfc0aa81ee9d3b08ac06c82d69ccb399430e8e9c83df00ec3518691051607bc075808685d717b42f9803b04720bac0fb57438bde17c42848422ad6f08e417481f6aabb0bb417193432f3d4b6e2f6955d25b60d12b50c7e109a959b6ba1933c988b13542f68d590bde359431b87e11ad92fd639687390bde17cc1b082ab2ab92be6b368e2290b75a5471844d58bda17bc42d8af909aa1f64beb8d5895f32be42f685f317ea0c4c6228ea72d420b940fd96b6ad432be46228ea717ea0c4c39687390bda5a841af83452d6f39841908ec8ad430ee46298ad515f231147538bf506265ac439687390bda17cc2f88ec906460c841d38de71cc22d141a2969706c602bcb034c45988a2fd2b1ed841168a54ae1d38e52988b0c4cb328af92c7a58b4b4c4bf595f21cb439c8bf5188a54ac12083d506be5adc9ef552b95f239deb5887390c261a8c2f686910be61c9419e95c52a464cbc057828a988b17bc2f6866f0fb230025facaf90e5a1ce42f785f30e4a2fd4600833f067a31140f7952b0d4653ec6298ad51d922be4b58872d0e721a442f785f31d260a2cb508e2107163b641df821917520d8cafd8101012a4cba622c72515f21ce419e885b0e5a17b42f98b4527be07dc1af8239077e3a4c1648ba897eb3b2457c8ea710b61cb439c85ed0be617c439282e50fb21f745fa833f067a4f7c0fb835f1cee021410d823907ae011420196a51d2639247728f0d01b2050cb608c4497eb0b942f685ef17da2fd45788bff17c61abc36487410ebe5ee449a93e117952be642d85ed0bde0e041bb96750cde13547308af918020b945788ec904d60f6c7494af98bde17b41c0866f10b613541bb96751cc21a8c348872529f63b24a93983f30821ecc1e883db03023b647498e2104d60e2c57c58419ab2077c5a2583f9d921a8c34882e5050e0a3456c8c53079a591476c838b1c4160be17a95db049206741cb5817864a5692c00c7390e4a0cfaa95c2d92a555e7e1ea835eaf2b00cc11393ac9ac717cc2f88d62af07036488d52db86ee1cb435187390d2217bc2f983612aba0efc9ef92db043158f6396873906c255741df963cae273b9c76d84731b15373e6e784df1d015a7e348872503121ecab1ec2372685588603f807d0ce5581e080802a89ab17bc26a4d63ac824d2226ac4d50c8218d46b144d58bda17bc26a8d56ac0b1cb439c82b1055a0d7a9fbc23903ed33ce6798f14a78b39249fb8e289d2f077c59f4d5f9cba17ec7704ac58bda17c42024ac19c6e362470a80d3027a647242dc5ed1aa617bc6af86a30d2217ccb0394fb189a58849e2885b06fa0ddcb8981f92c09216e2f68d5315822b142f78d5f10b63a5c7188e7d1d9208bc0a180d90c6e18e497f485b90b62fec1d3969f167d216e2f68d530bde357c42d86372c795de6ae280af265d216e39c8725067e0c4c3488e491d4e3a4c0a1822b01b24b54437885b05ae09bc6b58d9703161eca9e2d3c507aa5de29e2c6a329f631342f68d530bde357c39c85f30e4a0b7c16c81f7167e5c4c19e8bfb074e4f12bbcc6a329f631342f68d530bde357c39687390be65a7c59f97132c8f591c1af571386d20e041bb81fd17f61d0431b83a705ea23bab5bc2d9268558862f785ed0cde0e0435194fb189a5884b4fc2e51ad55a0672b8ef10bf63b6ab2dc1092d6d588631985ed1aa617cc59f95230d6e53bc5fd87492d320bd41d381150711581e0da96072c4258f60fe87d91ad5588635194fb189a17b46a985ef1abe1cb439c877b0c6e19bc7648d6b05ca2cfc1eb83a706be4f7c5fd56078bda354c2f78d5f0d461a441c083770cde07f4b3a8bfb0c6e398472481df07b258161438b3eabf75a0473b518d86460c948c655e3889a12d2ab0d5610c615726227943aab632ffc5f6863717e9561e6678cd30c823302ab0c0a5196d537e28d8409299d4e5e2269396a99f)) (q (ReplayFast.packedGroup 6 0x2c645608d88963317cc2f88037163139b611f8edd15ce2b941048cf11b6a045439c8725067e082408a98e11d02010474d813f006217b42f983452cca07ec7368ee504ca5972678c8211032012c1048e9b027e4b5c72a803b2cb6385407c8cf102314b5e410881925ae3a0411f8edd15ce2b9402582091d3604fc01883252dae046470a8003001a596c3fe8037106e362413681e0a5af082474d811531c23954b6b8e152c0a203a573c0dd01b63a041ef8e36904308fc76e883b15ce037406888211d0236d47368ecb84660ab49a14ae7847e3b7457282091d3604fc018872d0d321a443929363008e01140208edb1cda36d45738085088611149a18edf1dca1e8415687811d021c2c37581fc95cf00c411f8edd15ca082474d813f26c6011cc2a8eda95cb10a421c842d2e863b7a11fc209047e385407c8e9b0f3624f4ad24959811a0354056479b841233c474d423f84123a6c678823f1c6e082408a87390be617c4392879b1b123b2c72a83411d5e5a5c139895912aa05f4b208ee115ce16045724ecb8f36082408a86a30bda1a442f998e125ae0a2c0fd479b847e05ec71b423f847e03343cd423f84123a6c49e823f19e30c8c757493d8bda17bc10d822f04563b947408707089e19ca11fccf11d9608fc4418859127a0f5472a8e811d5e09ac1d6493d841204542f685f331c23a0496b81fb068a099449e8e6d05a20a4414c943f1b694b5e1048115300108fe1048e9b10da04fc1b74235827e089c192836e841308d411f82091c6e0f447658cf183461e6a435c22d19e1102e04580ac8413102c740823f046a08249d1817b1d5e362413780d5015a022c3cdd7591b69102e11f8209102a17b42f9840b1b1200dc04b95291caa3abc193817b1c6e04f408c80f501ee4cbc0258df8881708249d1840b0f3636d404580ad04ca4fdc5608e548f37102c3cd820928fe39541ec8e37027a21ac560c2731d5d102e069840a8f370c4cb3a879a879f0ac4a1f423f879e38dc10493a31c2a08fc6c48ac107b23a02560c0d5287a5a9a1e7ce15027a4b5a11fce15079e08fc7408ac125af3abc07c8209102a046418983272cea3952560c157046a03ac01b8209106e050409a8edf1bf2113496b939f1cda08ec72a8eaf04d652c211fc235006e03e41048815047e2b0408c8141026a3b7c6fc844d273d2b062f985ed2a521e6e72a83271d5d0f3e71b8e15079b557c0cd8db4846b082441b8031046a39b402288210f363a0410f953b1c6e04f41e68291053236d4b4495552a7608d4736879b1d02087c02283cf00623624a1e8ac0aaab1e6c74082351cda00c40228209106e208410f953b1c6e04f41e682991b6a0a44a1b43cd9dba0f341e782d4aa771e6c7408209106e08d47368821102a4e8caaa8d8902f63854b4f81891dc24d24a9d98df27555556054943d2d4e3854bcf817d1dc150f62f685f304ca09b4aaa8e548f37082441b82351cda20849d1879b1b6a566c6c4808b015a09949fb943d1ca9566e2f985ed2a52395411a8e6d041220dc40a8eaf064e52c41329819012e385407c8119027a102a3cdc209106e08d4736882128fe1e6aa9ec327023151fe024823f04124e8c2f685f3007659d40fb9529062609946c4886b2d4e04d470a965b1bf11e6e1048837046a39b472a879b1b1250f6757827329611e6eaa8879b1d5d208676e85ed0be6037406880d71d0236d46c495292aa23abc72a879b84ca52c21e7c429079d08d61a48ecb069a37e411a93430d321a8cc8e879a84131a643518209046a0d341a4991d268637e4765879b858206840d38e372e5e3852205c3d91c6d0f3e2f685ef1dba10e49e18edf0f3e0ce21e6c5ed0bde1b9c3758ee50f3619ba104ce6d079a082477142eb86ee59d2104c34b1d9621042f685ef05d6018409e81411c6e3b7cb8396cf1db6007c1048ee50f3e114419c4209ae1618746da820901c2566a175c34b1d96210401885ed0be60bac1e788211dca615cc89943d0386395401d9675047607dca3f8eaf2a7a36d406780cb081554f602585ef0be2596c70a838b1826187476d8511084d50f6ad682031b6a0a44062482185d60d2c765814d009601144208243104239540e195ad040636d4148829701823a040088095066e362421498f10ff9208612185ed0be600ecb5980872b9210a476e87fd01ae0374205cd892a523a021e7c21f04463a04c7f8ee485d7053402585ed0bde01fc1e7821d043e088c72a8e811dca0baca1e43cf819201fc1a58ecb008a21042f685ef0ffa615c77283392d661e7c72a8edf038610e4ad68edd01ca36d21e6ce6d008a210441080310e5a1ce439985ef0e4a37e41b3813501ee04ac27783cd1d02087c1e7807f019263949fa87fd1b6a3b6c14c840b2a790f3ec9a83cf1b6a067c71b58e58e5a1ce439985ef0e4a01fc06480e527ea63943fe5935879e38dc0cc94211c29647611f834926860d341568ecb1bf206ac6da5913808a088c3fe58ff8bda17bc3cd93b2b1e3035c0658edd1b6a012496358e59dba10b476d58578852615c2189743ae863b6ac70c7390e4a0cfcaab58df8bba3b7ac6ec429307e4f0a120c2410e0a19cac6cc0cd01b236a2c4dc6370c6a07f2c4ad8950332066c6cd58998bda17bc3f187e50cdd5ae6b5c8e34b12b37ac0d28da0b11b00e42f985f1013a040c0155881811a) (q (ReplayFast.packedGroup 6 0xac40678d9907a636f21ecc0370be617c473643d38412137c64d42b184120fcc6e78c9a801b0aac10483f30d461a4415880d507a617245f7879b001a3a0c7148df11d1613cc1ec81871b9e0a2c0558b0487b3082423d8e8c801b2fd415880cb0556003476583d91b4100365fa85c90e0e0f4c5f7879b0556016c02f805d04122fdc1ec8e3f1c4a618471c83e309e6105c4128899001a5b2a5fbcbf505560f646f54bef8e5a1cdc5fb851a8b93172415843d385620f4c2e4c0d7055638ec06a83df1d0d0f4eb76844d07a60ac406a82ab019238a438484b487a70ac415583d30b92176c41ac5c11c89172606b82ab0bba38ea1e9c2b101ae0aac396873707a6146c28c94cd0b9638ea1e9c2b1055608245f783d3106a17246f585d508f6380a41ac2091c7e175423d8f028b93168c06a80cb0556016c02f82090bda17bc2ef8da11c5238e43838ecb07c613ccc30841719d221dc1fe88c70a6d0f4e15880d7055638ec1e985bf1dfd0f4e104847b1ded0ac66ba83d31b1620d46c982ab1af203242e48d8d01a235c4a1082b11aed325e3cd8bf7888259a25f7c5ef0be2109a41ac3d31b1617bc2f8842707a6362c6ba82ab1af21cb439c86910e4a0ac46bb817d1b221ecc9d5816b02de2fda158c0c9034e06946c38d71299a363406280dd056235fa1e9c8351aea0f4c6c680dd1afe35cc07b82ab1af201741ec98e11b025a64ad243d39b260aac6bc83d31ae220d402f85c91aea35cc07b840904120fcc39687372e8a5bb422798431b1e146c6cb84f3192e14e21e9c8351ae608241f18d75055635e402f80d1019e36346bf87071b2e0f4c6c88bef0bf635ec1ec98e097df082427083ff11122074abc43d3855635e40678d7f02fa0f4a41ac8351b1a03746bf82ab07be35e241ac2ab1af220d46b880cf1afe05e41e9c3d31aed20d61558d79081203246c9804900721cb439b85c9030e12bc6b1844d1dc50aae06980cd05565a446b888351aea5d6470a483581a60aac73796910e0e365c0668d711d9635f4a668d8b0c3a2fbc024965b10692fbe10485ed0bde00ec54085fb1af520d606982ab1aee0aac0698e6f019a35c4b488835033a361a41ac2b128290aae73780db01920aac5f78049012a3b2c75b8e71106a369470b943d033a3b3a6d2c5f30bda54a472c96451bbe52c413280b2906b036c15585f31cde17b4a948e5917de3b2c73881c3012a0174064959d10690aae2f98e6f019a17bcaaf8da5055636cc6d583cd033a36726d5cdb30342366a6d2c0cd2abe54eca668db7041239bc3838dc50be617b4a948da30bf6369430e83db1b7a371439685ed0bde1c943d08dab0f023522a9dc0cd2abe53346db82091cde1c1c6e285f30bda54a46d185fb006e03242f7844d2b2254f46d2861d150a54eaac8c0cd2abe5b946e0555583860174b65553d809a54ee9c88bf4a99b17bc2f8958ea87b0ac40604707889e1c1a209c3e3082539be737955f31b14b5e10d822d04524b5a410c5ed0bde2082a05c11f102a5bba9a1c5ed0be65a1ca948e4aa5af1a8c2f686910be6581c72643cf81c60f3a772c3772c593b8e28d85989dc3376c1a68dfa9db717b42f78edb28753b7e116822504563984b468ea69dbb090c9444edbaf7219ca757c5ed0bde190431d8a8495cb012c5724ea18e920e2274dc1bb2ea20b42737c0d901a635fa71bc145026e380270ac1991aed376e02380451cdd202e4058eea9b13050c7504bf184364d0c7254bef81b65ab25c8ccaf0c6e32b258cc631014a2f02562cf0d2d7e3bc249ec22b2b49225604a809d0329204e2f7968f112a626c3208bee848317b42f7824081bf388c7658e25038603d404a80df1b92567471888132a7922562f78bf12d1d0f4e0d483d31b0d1c1e2f685ef0e0e502a405cf0309e6380a104cac50411108e0a59506879b012c0848b188413082421185c71dc508264058ee10412376c1e68e1502fe5e7a1e6c8951c6e0f340ae88951016064a44ac1c10845202e21185bd1dc5108e1048ddb0bde3b8ca1e84ef17223b7c77285111db6011c21792d70302061c0c58e151d5e38dc6c48145005e034c21196a910164e94400823f0b563b7449e8e9b2d1a0d3444a8e4aa5af08246ed8ee502020524a1e8b911d0200e47708d6329993b96a1e8b911dca3a0639687371bf3012c027851a972350f477185071bf22e44a1e8ee30a0e37e47408ee10412376c350873702f215dc96b4ee59bf23b947408ee125af1a4439292d6a99b1a440928365275551fe34887250f652b9e5738630a87b08246ed977d1bf23a04a1e934902f22e42a1ec5991dc54b5e3d993aa9d0308247408dda9dcb08246ed80391ac63a060c38b91972238da736c0492999395638495909b6b1134b524cf182aa11342a74b918412376c0cc819f1c2a207c6da4ae78bda17bcb384ae582024cba560c1012d9d2086381866e903f0124c46479b8bde17c45c8442384ca09cc1378e5527ee3a0211fc53701fe14ea104c23f04123a6c08a822b044e3a04c708e54847f08fc76e82091d3604fc4108df901ee1e6c08c842301ba2fd4740442381ee010c76e82091d3604fc01885ef0be2204c40c881f26c610a42168edb084613bc0954821847e3b741048e9b027e00c40258ae5104220645738cf11b6a01043fe88371cda395419296d70232385407a800d03c2) (ReplayFast.packedGroup 6 0xe3c3e8892e92cb456cc2d903e925f2b543ec838e909f1d3ca4847898b7215421c7d2a7071e273450c82b3136e1e24427860312f62b542108589153a310452a484f807200dc0cb8a1900ea00f403c884f12ca488491884df125e48b24b2c075007a01e426e84e12446487c497c5c50aa1213e01c8037007a4184797847b20c91e261598603136e0e9c4bd438fa54e0e3c3c4982713a2282c03a8073006e00f403c884f0b2216542b1855113ea27c42578527093649b47c4847b24a5213e009801102ed1e26953838f0f12004c008817700ea01cc03c982731e616442b1854d263a03fc2578835806e00f42c1984924b50e3e1c787898f9a2b2a380c411261d0e3e3ea92a70e0201d403c878913860f2c3eb8551263a03fc1c7842115750e3e3d38743007200f403b80790cf22a1cac185e515421d7c31b93e120ee497c8899249125e13641c789228f131c04a268701002a01dc03c878911a620d433b86790842646447a8a4e906b1c043c488e100ea01e42d185510a5600e401e88350c8241dc92f911309c2213a473c27312a9213e1e59473249120d601d803d2b0620d435686b30c2a258c1418a96906b1f34556882b8ebe129cc1947898e0223b43cd8788904b270421089c88f371d7c31d93e08f1314ac3a187890c661904ac18a8108422ab23c4c3cb304e21543c483690f361f34556479b80ee01e4ac19283042e19e41ae84210a2228b2380c7cd14251be60e081968ce753dc1d3882a8c531de4049830114dd18361fe8c828c070b64c1544218ea662ba159c0930602638a141c2510d8a5aaa140c04d00961cec397836683c3013402486a90d3a0b12003c0072b26078435d8281050619cc8694283808a429c3cd800703c21aec96f90a305063cfcac984410e021be4b1890ad21b2431c13685fb12c907860208fad2b26078486980e525d5078615990d903c21832159c42105063cfc003860305651836210879b05063cfc003896f08e6431c30690a304e642e2210c79b05063cfc02290a72b264b7c31490a321b2078454485fb084258c4863479b85063cfcac98421000e1b0c35f80411f5a564cb1890c70ce6434c07284b08ce70a0c2398f3e85070a0c02096891f5918a611b84450c4e19ca210c441087e434c159c473218d0a0e85c8045214e01047d682ad215a0a0c0208fad04ca09bcaa88f3e850701047d68045214e0ab485682910002015cb04955f1e7d0a06ba390c6800f01047d68045214e564c7038e05000e01fc14082b305721aacb69958327d90a060208fad000e01f403f8045214e564c7038281008252047d64281a85e086497280518142031a003c0411f5a011485395931c0e0a04141400580a2001c00280030002014c19388e72add07860f086eb21590a0e06080230042027c05092e530fa1082140c0411f5a01148538e071c0a4fe406141e1808a429c0208fad1c0a381cac986290dce011485380411f5a0ab411980e305e207841ed90b683c30a0c79f80411f5a0994000805300ae55c402290a72b2600147038e050c52099414090b921460c840f04629855a213c31497408b930a6416843d98dd610ec16a43d384565e0a158c32520d1017692b848b24a1003615582090e6e1ce42f685f30e4a003402e8deb031206140bd8e031b8e044c6fb84e107b2366c06782b11be23824a948ded259617ecb4d42b180ba03440678dff0e0e37c206fce8d019e36fa02ec00d0556082402e81850316390406f846f1c75037e155800d00ba061406f817f104a17cc2f6952904120fcc0c287072cda1a44392818b0f6617bc76594cd30c2352a06fc00d00ba05fc15581850e721cdc350818b0aee1a4439287b31c82082439685ed1c52033c06e8da11c760f6409082b109b638fc06f86910e4a1ecc72086a3050e388c73b88350f290ac6351869105620a1c7118e7716210ac639687390bda037eb46834506c5017600682ab04120ac40bd81831b923904270805d1c52033caaf8da080bb0aac7188dc9001a08241f987390bda17cc392952900ba388c1a180df1b410ac600682ab0e6e1ce408983d9104a1cdc39c81130562003435081892d3e15dc1e980d10f36176c9d581a51c350f4e39b86a1031215dcb4f83d90bda17cc6cc8dbf07a654a46d496a30bb64eaa1e9c20907b206246df84e11b5e5a7c39c872525962fbc6d142b1801a082439c85ed0be61c94158952900ba1724582969f25960f4c6de8d991b5e368c26f8bef864e2f221e9c739001a0ac402e85c9160a062439285f30bda54a4965969f041203443cd870707a63c346f08e5b1d763c0c2fd83272ccd1e6e0d28e1687a717cc00685ed2a5208245f7879b0e0e0f4c6f18dcb1bba379c26d971887a708241f985ed09be0f4c7788eb31cae614cb4d43d389e60f4a582c2ab104b625470545c98be617b4a94820907e61c94155873902f638fc6e48e231b4238c41a184df01bf0c9c0688bc31c761c1cb36405d8be600342f695290556016c02e87370e720f64089817b01bd0ac639b8725001a0aac39c8691056238a471f8dc9019e03746d08e3b299a0f645f78e39022613cc0c187b307a50ac600687370e7205ecb4f811307b20ac42e48dbd09e620922e4c4ef01a2033c7438e8b0f3613cc74142b18b92209406880cf1d0e2fbc15848259b5236dc64b96a28b931cdc39684090a36)))) (q (q (ReplayFast.packedGroup 6 0x1dec33c875d05660ca401c803b053e076416382c9305602ac4ad89550e8219041d9852f2f220c841919050853f1d7400a842100ea0ca401c8037150e270c4d485e50e820ecc17a952112862e749c28a0502ba5efc0ca85891481076603b807500f20054210877b0cf20acc19486d703b21b14b5582450d3e0cec41283b32c7e251c4a2885311da1f7414f89fb14b607fc3cd8a810eee18b219dc07700ea01e400a84210ef619e43ae83290dae00e43a086af0c825e3437796010766245c4cb8893056217fa0ecc0750652004c039807705e2076405584b312b5076603b807500f20054210877b0cf20ca40ec882513460ecc23641d980761904bc6917d0766077c4cb4015856626c419d807515760054565860314aa244a00ac07300ea004c03b81d905e20cec00a41d98676076401c803b208a45dc191838122e90cee03a8abb06520b1c2dd41d980ea2aec194801300e600e401d803d00ee076416382f107b60cec4d8801515961d743a28531152e1b0c30a96ab0c6609544e483b30a5e0c84bc84531af1a0eccb9889c8802b01d455d83290dae1f8c00a8a75152e170435789130a61076603a8abb065207642ddc2c90c2d076619485bb15961d7430181d91225180e03a86031575185ec1589768c074d744f445bb80ea2aec19486d70fc6170448985bb152e1d3c01d803d2fd6185c35697b08b830ca494693288b771abc53a8531894e1bc21c7c47723c101d63f087db0b7614c41c78075006e01e456585c104da1f94509855101fe3dda2e0c7db065216ec15989b115961d7429789c900760ee41db91868b771f6c298838f065209ac13789cd006e00ec1d389c907720edc7a945318fb60ca41c783b7048e1b5c9ac894710a652dc4f4452f85ea0b2a20fc3b722f10c7e3d189a3151e27ec192831f0eba137c26c9542871f00dc01d87db123625da194c2b30026263c19487db13110ca60098981002625f4009898f0842261c35786cb0dce1d2401c8037007601dc03c838f12a60a1416387d9131619e4194875d0c825804158c32105610e3e009898f0842261c0ef87d90653004c4c78421130e1abc37387490bca1e8c01c803b007a01dc03c898b0cf21d7432095cd0bfe41448cf88e909b257ca141c75d0f0d09a636d865a83b34a34a14402da08241cc2d5907480274a9c00981d91391004e0ec8013278e26c44a8877b071e00b401d803d0c0625dc3f187e114ea2aec35982690506251c1948903152e185c31995dc8507004c3f08abb071e0ed4c8642698c0625dc00993c713620e041df89510ef60e3c016874f2ff22a5c5568329083d076e4a389032dc507663ec8012815725dc210896280d31b2c3774015807600f442740138026005415989990506257495389bb074e10844fd81df071e00ec1df83b5230d0056210838f002a0acc0348283254e076447a88d926f202ac4d1896313820e9c9ff40ab91ea234c45b88d5277212f43a1838f0eba1e8c2f283fd0d6a57dc53685fd319e2494319831f01550766210803b007a267451c895f137a0ff40ef83a7231102aeac189a680d3108454789ab149257dc0ef828312e10056210807500e601e414182b30b120054a5d85510b0601a407f88350fb612da034c03b007a2a3c4b889ab07fa077c8cd40158b1200e401b86f8802700e401e8a1315962fdc0098525145a27d400a8a4f0b0e01a426d84dd20d901a601c803d20f2137c93040159596284c00985310a5e17042dd8743071e12f422c88f511a6235c4a48a5d15764f2c4bb86b9015609a44e693cb12ee25441c787a3052200b401d803d03be076c0ec8a970fe61aecc4f883f0c2a2ab410186330da21c5ca7a40138b76284c5658743071e1e8c03480130022005464b8a4f097a23d42c0944111a6235c54b88b71292139c52e8abb1a52627c4d88aad063e53d264bcbf70b8200f464b847b08ee33a492e85c724a533a62ec85c324ad325e5fb85c100ea01e42dd8a1315961d0c674897704e6161c64b854d13ea48c2674c38f0eba00ec01e93cb15762974a988945152e23b4361991f0f05325e01b803d24f2496c2e3984897ef0e3c5658bf7142517065658a13071e17045fbd4bb01fe160c58289e88b832b2c5098039006e00f42e08525145a27d479a84df1f0527d61c78acb0eba284c2c789e9149e1e2636a8b268b8301d403c8a1315961d0c01b803d0b823e047c194030a9a163c52745c180ea01e45098039006e1e242e0858109c2293c7998f350b1e15322e0c07500e600dc00880791f263e3c2a685c50b82140c28389e901863cf469a8f248f1300dc2e785bd1f2116ee5658a13071e01d4039803b007a01e43c485bb2976154407f858317ee4664c9b83fd08e62aec54b91a30d765ba430a45bb807600f42dd89f517ef00e401d8bf708f6413426f91a897ef00e401d803d2bda41222ddc03b007a16ec2de919c8b772fdc01c803b08e6325c2dd91a309be412a64bc039007646ac26f904e97ef00ec01e85b90b9a467423991a68f1301d401c8037007600f403c8f2b1eaa3d7426f84e11eb21e247ad4bef8086509a582d2a52552359a550c71326bd29569468a5c9433417419391fa93eb27d48cd91ad08e617048d249f5807600f423d8477233a17048cb49f184de45ea4e8c5270ec21e1a4e6c2b3136125be0d2909e925f437ca4e9094871f) (q (ReplayFast.packedGroup 6 0x16d429084f3142e25dc4bd847b22ae0f5c91a497780d6005c4bb80b292f73dec1eb8f4a92ef013c025948b13e625b639087270a350e26024804b0711006e4a8896d12921fdc4f6801b0b06274a00dc019002e006c00e8977094e1f6c4ef49778092012c868901f033e16ca4b8cf4d22ca11cc8ad496d809e4ca49b489dd250625fa4b1c3d724810e26868901f009e34d402780490096258c24583892195258e0278049009643441c4c1ab07ae0e2238bc95112c625b42f6871713da0134025862906020ddc4bb83630eda2b3a4b1c95112c625c438b9643159e1f8455f84a112f625f49af89490fee4b844c0c583142d25f6027804d0eca1d8c5188ab10cb25d8a4bdc04f009614844af859f1462434c279926492bf013c02584cb12bd25c64f687d913c9258e4b1964313d9258e4a88d67128a23b44a388ad0eba1c5c027804b12e226d44bb84cb12c61d14026804b0a421e1c1b494ad06ba0efc4c949778ef601b4027804900e2167c518854f0a4e5c8a4b8d7770e2d25464a889f892db1b041b249638ef2146a4afc76b0a3525760a281430f0d127e22b849f017212424adc75d2c1e63da4acc4771e3d254e79c847721892546a5d87d914f122ae27997228f37013c02584cb2e9d1c5e2ce879b0e2e28dc4eb93d108b622ac41a895126ae250c99d8953009e012c0cf8955a19a122c8694953946e006400b804900963eb40cc8fc10aba05dc25c84c3143e4c5c95649518092012c477c1a303423eb2455c04f009a01241ef83d7212e0aec1db89848e2f22ac026804b0e2e27b2455c7db0fb222ac477964313ca1d744f0806f00e2276433c95bb0c8249f248dc04d0092012c1df835d07b60aea477c3b7076a25fc95389b89157013402587178e2e22ac41a88e787ae0f741ae48ab8092012c2d4884fa042067c8694835809e01248b38fd509164582412c5a522cd1e6e2ce8a7d14ae27bc2bf8717809e0124949470f921e504c49346f986a21cf21a0c093068119ce049962c8cb709bc4ac461780225bda301c04530ca08122e0c5fb09be2f0a2ddc225052e5c52298c3e308560ffa197c23b0e7a0cbc41e86090cf20ce436d952e87070e0caa9452f8eda1e82276c4112a8d139603f807d0ced12ce3b086cd082218ec210c61f1156123220fc35d29e60d821fcc75d0ec6345a1c4d239200e122c91f433d889a3952194c6af0ec2149cc4842b38d9a240c456849d171d0ac622b86cd091909d614d8299237902ae7f88fe5052e401a03cc4a7121e4d6c46e936480ef1acc12382c904e901ce66081df0e921adc189826514360bd412483a700e653dc339838911de23a4479813f045621d44268397092a03e4401842907f2101c8c495f1244901ce66a87d90fb6561a01dc093067900e62538bce806f13b438784e4802b1b14142828b039a07e2009c01100964ed2008c2b3015627a400880130156263a008c03b002a0ac4008849d09361f5c534401180e60ac40098077083e0bc403c84b10022030419480370966108413680391e4112ce35c824700e60ac40098077083e0bc436c845700f212c40558e891d0a4a4448a86f1157500ee20f80ab12ed00e601c803700763cc47ab8f67064a0a6c14c8cca883f0ac4055841f15751086158807300f212c40088013018200ec210441f80e601e415884b10022004c060803b093a107c210c0bd1fb5107e1948039006e00ec20f828520c60f6c1909058883f0ca4193832523ea00dc01d83db05090cee0d181ab211d0ca605589b0863f1dcc1e393ba802b02ac00a8ad4856302ac00a87d515a902ae3e680aa853f1abc78741d98e92538a055c421002a2a743ec8ad10e821f6c56186410d5e004c4ca86cf00ee01e433c8039056626dc055897b30560b1c1ed86ef122e224c2ff82b1143102ae0098073007601dc13282c903be0bc48be407597424c2cc5e405d80ba404201ec45b262a62f200ac015084201d419486d7007a02ac36287d930565aac0fe8a8f058e095435789c50766076455386352b7e4d1a0ecc01501561f6401e82b313561b14b558255138a282c17a83290766108454787490bca01d40fe86af0d3e0914c1582c70dae1e8c0ec9325128e2514a5f89250eea12ec51341d9802a02ac3ec803d0d8a5aac12a89c506520ecc2108a8f00ea07f4357869f048a60ac16386d70eb652fc4a3990c815700f400a81d9065201d40558015007a0b243ec81fc81570054159803d01561f644d540ab807a005405581d98fb225c2055c32900ea005401e80ab00e6004c03b82f1007200ec0ef904522ee0c8c8ba83d1083d02ae21087d9151d00f600a81d9007a1b149df403d8156076403b80750652004c039803b05e20ee420f81d9002a0ca436b82b30eba01dc03a807908421dec33c80ab00e6004c178829f0676268c3a28963007200f425990531cf60c7c8e844b3807200dc13983271e590cee01b803b0e821abc320917d2c023db48eb832111cd0a7e0398075002601dc178801505661084194803b150e26a44b683b903be107a055c01503b201dc03a807908421dec33c82b3065200dc01d803d058e60ac0558a87135225b41dc81df076e48541378f5281570054163982b03b201dc03a807908421dec33c82b306520b24055895507720edc32087410eba00ec01e9793242a0c848ca41d980ee01d403c80150842) (ReplayFast.packedGroup 6 0x25dc35c84590ab22354451973f08fe129c6454da5aac2528c18981ef1a4a348465586b1094e26ac68d973106121ddcb1497c728f5156e3ec855a9a6302a416392b68ab75cc43e6855b16664d543e68d311685368e3d297d89a6305743e687db167e4b1459197f11625156e6d187dd0f9a4d540ae92c51a2611643ed8d531a6215fc253855b254e2e6a2adc6b30f4a091c36782c90de2245499d855b2521368e3e681df26aa05746d18da513d2334a6d2cda326aa05740ef87db0f9a36944f48cce9b53140c2a34da58d6e1f3432094f711d2224c9ad8917254e1f74ab08a6116fa15f4a704da38d6e1f6c96287cd1a42349432094f71126245c96287cd0fb634849538a611715366ec4d88eb2b810f162c19936858b1b8c12d83c5042e0e84be5809d0589366635884a730fd362e13696a88807112c1f484029b0f15dc08381249b0303e4c0b4d77805e03549b14d75827610bc279823e9ae71ac4481959512151a1e2f3841125691a0e2c4948a816f1164365932d016e251a33fc6830cfe1a1a6b8c04d03962b1a6b1d46b0729301ec6a8394972b0e543dd935911ae5412559c6c32eb924a6180803a90fb00c409e80d90fe50f6611683d88e2b0554b7c439592921eec4a493590afe2e5436a86850e2a2524c868ab30b461ed41ca887d0aa61674494924b078a301a5cac949321a2acc36a94ca88831104ba24ab392924d5c55987db12924d1c642921d17292ace3ed89492a224d5c64643958aa6168c4a4935726b21634559990d072a059c5b34ccb98762ecca7b8af4972b389c9ac4ab395662524c86935726b20e546058b678fb6301a1cac6d7072a4a9c3ed8b669567252443e937112924d62555c1472d992a9608a8369067d2a7e295982094ff0d8c01d865f846261d204cc09901650c0e107865f277907ce47e82550606537436181f33029298616497ee94771e94c8d49ff8f1a217a4fac6b31995276e22380eb0961269e0178035134b115c358849d0905259e07482f090bf0414bef46558caa240442f494d8ed65b12243c035006203fc01b4481890e28ec555802f006a1f643ed9777154a2a7c53f95cb11e222944a68ab30f9629844ff8583094e12024a6caab090e28ec3ed8a9f006a5ddc53f87d9154a572c474928d129a2fdc5ca8c12890f121c2c089fe890f259c4d2802f006a11644d38487114222dc4ed89f50e9627fa4fad86b13fd276e25e89fe934f2aac35887db153d259e555894d005e00d422c89f514fe590c2c58a6113b6120424384a70d722a7c4b38301134d276e55589f514fe27fcb21858b14c222749ad98bd13b527d6017803313e934d6afa8c8293eb27d44ff4d03913a229c2484ce9aa3a251a665c02f0066340a2ddc033008a59342dd4ae586465692008c01115c9325e008939689ab004426a4c758022358a335c0110cd51f4e00887d2891f00442474c7380225ef261bc0112ab130ce0088c7498070044b114bf7802231ca5e7c01130a12e3e00897a896db0044c824b2980224fca571c0112f592b56008985e95a30044bee4acb80225fb2563c0112f552b0e00897a095770044bce4ab580225e5a556c011273d2a9e008975a860f00441834a9d80224e4254bc01128c52a3e0089640950f00449634a818022570a53ec011266d29ee008953294eb0044a8544cf8022133a170c01105c129b6008928a94d300449f84a5b8022501248cc0111231295e008930494ab00449c74a4f80224cba49cc0111271292600892cc8057004401540878022021a1c7ca49071e47a423991e2871f11ec1c74a499ed23d9c2378f6489fb294c51889ed09fa2ac2520cb292662645a51cc6e50dc20862516c27f06ee58aa515c011089a4dea513c5a326351e5e3b58796943b1ac4c374a1b8eca30ca3a8c0330ea1286635a988889af1abc26b43c98e820f22509c6b71d410ac624e82b080f315fc03c4a0b889e3b6a1f5c69d07d528162f98c028f8f1b5c3e349fb8e8e633a27ec6d309f927d635a985893d31ad4bfb498b8e82262a4efc0f92cf9104e2158412800b09cc00244c7898e2ad24eec773145527363658b6c92fb0f0c4be437981260de24e4c093293d2716049973c9387024cae2434381260d0a19fc093067d1d660498758800f010c00349c18b2a3dc241ec093107926f60ce98788d1b1e9434649bb812651124dbc3c3274d26c601098a693571d7cc1949a98eca517a4d3c6bb25cd268e3bb97b6933b024c96549998f4629ea472c3b711c9265e34a98ee932b1aec999498f8eba5e424c5c75d2f251fd63bb87f49313373410449878d62618a4bec251186d189e31393f492f7024cb68497796062b8c58a98ca92a30d9c1af810d2f691c5e0088171250e5ef22e4c74d0f6511e60cd8faa8713059ca7e936e8037006c56c801b13de29f43ed8ac709420e242c18a1c8543160c1fe9254838f068c0d59098817359ac150401b92a2006c36a87170f46013c026801d009201c424d845708060e2405c93dd2042404c7f18db9201e22a4456859f08f20f8c2159291128e13bc0e3932926d2105cacf820a8173126c1c4806b009e013401f8017009602e44bb90a52192431401a847b08563cec059826511ce42640db81a3217617241ea90aa8b93087ca1c85c891cf013402588e692ef126c1c485830daa067c0d59357128e252445687f72bfa))) (q (ReplayFast.packedGroup 6 0x1a44351828aa24b44943759142a2fb1a54a55517b8d1e642a8bbc443084945c60e681faa2b70f1ca8f51238dce63343208be4a0b339846f38e211b023a9a825d04b20b2418c192918aa22f296c1f0504ba0b20c8c190904a9887310cbff8d4a969b2d341648afd0c822bb25a6cb490c822d3282cd18120b20c9c8fa4fe1808e01140208fe0a22758dc0e79122a18b434479d847b218943be0d0819f20053e960238fa4a1b31b9c25398eaa0a7414c8164b378c822cda7bfcf8522253d967bf8f64a1a71b9c2f7866f278942f6011981ea143445c0cc90d8a0f71bac83d4e4dacda58f457e4d7f84120a146bf8e7d1d26377c7264a4f9fae293c8504f1b82fe24ba527c1ab22a924be78d892e8227044c52750838ee642f283dd10f0332434a81dd12d0dd645c27dccfb9033e420a0e3cfa7038e42ea7f6c0db08764eb27d8c03501b643ba7aac0d91fd924be4978f551f6206ac83d5035a06a40ea83bd0771fd9455e0cc81a122093a6e06c8e9a9f5f3e9c3758faea1934324856507781ba41da7c2c22d044a08ac88e91849eff3e143758f7ea2274474889513f814600aa891c5f30e79447610d96391ecd444e113822f22f943be21993aca08709ac57e5035a06a1bac82150dfa2461bac89f5081844e0c9484050db87960d72866c83703c942ae0268233010d42a602093ae9fef3fdc0d08f9e8c4b18943185087a25243bc0cc90aaa0fb421c87681ab20f9421e0d481a521513e6684381a122013d16010802502ed371e6e38f449eaf10cc1ff4d498c9a191431f8d489e373d547ab81a303423e6219bc3370165032e78d8fc501963d1278cd0cd1e32436a865d0cb1f9d3c6606b80d11e31436e7a580cb1f9d433606980db019a3c82865c1c7229943260cf8ff2a17b525cb444fedaa8254fc7f650b3a166479c8f650b38b56169c8f44fe3888e3f8a78dc0d3019a3c6a853c2490d0d4296228854e9fc703ac7f150a392261bb2818cad107e13e5681d903103363e5284ac22b210304fcad08374a0ef033c7e750698cee353c0435067833e4212830c38b007141460269050a0bf2bf43208635166d3e960208fa49bbb09b46ee505d819e035478c5053833e4362828c3070056072c1a1504f833e40ba824c19f1e7d41160d08faea027067c0d190c29fc70cdcba54fdb833242ca7dbc13d28153e86b8481309f374e8c00080ac823f04fcad1811e9f1f1b0c7c4c74f25613e060cc8e1e9ef7110c284814f0a9d3dc62d18f7b0f5a1ea47b84f7b8f5a1ea42c64f7786fa021a7b8d3ab1e253db63d587ad0b351be6b1680930df13da604983330e793d9e7b38f69045a087c8dc4f699ece46bc11191cc9ecf0884117822b236d3d76191832722fd206e0a19794875361b41c5881b110e0ea2594c3091651289e25e8a2685bf5cc416f4da5a29e40140cf90bc85bf0ee416f4d63a97632c235ec4bd1ac5189625381fc85bf1b043a994a32fd2009cb1497c728f20b7a1f3c7750a350b7ea5182df0ea61f6c36087d90bda4abc9568777261a4d14040837d0d790b7e1dd94a3300a096cb2187db0f5e060c16f82d91b490b7e3a986c10fb217b4b1497c72fd20f9c35586e30c4a0b7c9864f5ba656577a16fc07d05be5f4a7acd4d732453d5e84090df033e3eda7aacf55035206740d38f9a9eab24bc0cd81991f411be628086f892df3d344b781991f593d36874896f1fa93cf61f883069e7319fc52c4f358afe3cce22c83889e631ac448188a308fe50943764f2f812617bc3bb95e09e5b055c07786169e5709442f686c30d553c96c748a7a9e3f1f643184c978092325a787c0312ad93b8e0758447095d3b6e22792ce9d9f072c157844b0c164b7cb75827c9d6f56acb0f4eb382b21522750c4bd153f1d0c54f496f833625ba188c08106213a267d990db033e41f2491c523257a649245fc411124622fc9874e85824e439c0cc819f1f7d3a0e8ab847b1e9539be7e7911d053244a2736c04b009a0d7272bc8dd0b61395631995de9c73013411b80869c4b14041b14bbf80ea2efa70ad2bd321934d65d083fd1a69381612483989bef589c4f8c9f104d609cc7b549f193e23d726f8c0bd0f7d37b6117814326c20dd26efc2731bbb17ec57e4c3180fe0214178403980725404618407397962c4c0398c1a9b9b0c9c2e04b518b9a640a599d08b033e3f02598c08501021522597c3fd11e222ec01b42b5856a4fbc3554b2588b215fc2ac4b0ba30e47cc192905e95fb2cc43ec87dd165e2c2c5a88b33164a03fc2c18b0515f92d463e68b3095e31274b1d47d384564eb230fc4610fa513c63b0932111da53d430f84f10f052726b0c8854877b1a3c1de41238246156e1dc935506ee2724b9d41238ab64b143e68bd929f65cc434b825f17962bc45f687532c521f641f98bff2a6e048a578c55b0f9a5cc457886b7254e2d449aa815d258a2f643ee87db0fb22f8c5fd8bff0afa190453098b91229371e79b819f1e3527260c089c88cdb1d0c3364db98e82224c47685ff0f0a075c1b4803a8ab70ee42ad4daba57650426d2c255256d25de8338325231d048e9aa815d0fba590c2bd84bd01fe138c09188b28ab7156c3ec87dd0f9a528c3a987db0d824b143d48da50ab6590c3ec87dd0f9a55842bd87530fb61b0418992c503de5cc49aa92a72c525f1c0ae83f328f24ab42a3859b286e) (q (ReplayFast.packedGroup 6 0x1694895478b8f221e2c39e41db83b6643263dcc7b243945ae3b483ea820f041c95a512d876a2bda844c63b18253ea610b835c839b073495885a50b4e45327bbc0932bc1366e3648d9a9a9706840d18fa8820f041c2564d2985922df25b7c1972b2e0a1255dd025034645aa52bc58319a91cc607591968dfb04e484d456f8ade14ac2918b7e8adf2de42938b6e820f2a5c08341d3a63e098c0e9803a87930bd455b4107820e4ad215fc03b0e621cec30f8576839b4ac491e85a9229d041e0e681930f5a4924b6a86bf05d21bd452b810728fa2aea083c191024a041c92a41cd8fc2073495a41cf998e54646a541cd839e05bc0b587ad039a167cb6a97a5246a1c2437e86f50e0649240cb9597024a37dc6948b152bde3e4492e91ab1bbe49ea0e6c1cf02de05ac3ed87ad0b3e5b54bd28ac70e121bd49248197024a34a4183803b03ae35c40e6908908aa15bc9f782bf1e5e0f24952978f2259079e1bf8f76839f4ad417486f5092e1afc0b7816b0fb61eb42cf8ac728fa094c96e828708aa15bc9f7988703ae35c40f381cf0eb20afc39e877707924a2caa4912ca5771c7caf252b58b3e2092958d245247e16ac8a852af876a0edc5b152ad8d2e0afa954c75d2b6e1e121e4cd6d19fa35646b28c910a4e0f22896d3db1c4e1edc4a3894511da44b2952cc8109364a2a896d12d1842304ca618c4ea517320467795e91a9544b69dc86b52a2617fc5d28637173d2096412912ca473129c2c18922a28f48e48a34b058b0614ac5825235a46a48c2624d6212b9d0dee624837a90cb5df4adc437b86020deca77876d10c9194e32985ac9e8b5df47a281908c8f191c64e85270a46334a92bcc7b1a7d451e91691470b5648a2896d25722dd4466896826b2231492637a9248a47348e42d385a9244d4a1e129802aa4af49cc2d59278a4ab167c2b9452faae614ba412d255104a45b292ac5a70b5249ba924c6fd01d602628ffc45b11a247fa91cd1450b4a450a91ad1490b4e48ba85dc5a92006067c85d52259faa06ac84f50898dea4222910c5a924953876c5295da9b833874722819b1b81487e8f591c7052e490290ec49b191539c61da8e70a27f160c2bf8ca69e7315f479c50ddabb63454a884f39897a3ce2844c6fd0d5541fe0d481ab21113d167a290bd021244fa7dad07f1f6a067c86e521582ce341a909c451089a1c2a901d2030342067c8035203a17e068c7d54f6b81b2034c7b551fb845a08ac90951f382aa63428f6c44d2e893bc6104843708563bc28f3c20d06b9478ea5d8cb4a3c31d143a18bc8a3af27e41fe8a5ea3ab162463a51d18ac61e6a8e6d3792e6d11ae25e846aa3731e8c3b1944726d146de2be94069dcf0e8c46e4e71876e2d7a725c6d5081936362be8d1e8c07392c10480351c2e3b9c7388d8d1cb261ec04683e30386180a83ed6a11c9131ee2538c7a9f3b41f47ce51b387c610ac20b51af82ce1af27a6c877082d2cce4b78b331e99387e7238e1f0336370a5b6d8fd16d9467e8cf8e46a35b1b9cb6e51a9979e0d828d3d07b1e91469663a93aa92a31cec4a851a3b016452235ec57d0d7925be0ae896e94c31acc530515b843a558a7f4c77322b5253610e975e8cd315044a6433d8bb20cf20f8c66903e128e61188a389f671b3ca5f411d80620472346c6d90d191086369842087b303741ec4ad581262b52619c775186531ee24e8c7a9dab3b5470e819d1c893e767f48f9d034e3eca8cfced7033a387a822cc130c6a30f219dd77506763e740d08fc48927124c8b74a4f949e404c822511d8dce44728ccd19916f54676a3c96fb0a3d466e3cc976aa23b0394af14f7fa23a3dfa8cccb930afa2e228c7c0cd01b23fc2475c8eb0bfd3e0e7c192731f2645ce2399260a1cf4c949958068a16f050c09b90b6a1c74904c4791de92e33a0c4b84f6f9ede11dc23d92029f07438c7c1846f1f19438e23b847b24ad437e347869705794326b15946506bd3d268b9912f0dd6459a741cf491d0542be86f9136a0cb475491986eb2455416e814916f033e435a826d06520b60c8482650a1827a416a84ec7930fcd07c60f88ab2a13300c49e9508fab661bc2842c6af0d662bf283bd09d22dd414e072943e8c3307ac30c4941a0a645ca15ac2b512813eee864912e81973eec0654f859f0a44ba833d131215e067c7fa4f4988ee11bc7a44f219e76067c7904fb184124eb47d8842b1dcd15ae2b597c0a0bb5df44974de9b12a37a27e6d5fb1b413eee06c905c9eab3d5483b4fa784fe61ca742ce851f4e066c8334fa79f7606647d34fb984ea42147dd81ab21fd09d67dc82751f4d3ee60d481a52175153e038806d0a9d3e8e7e68fb9033606647d14e899d12423c0cd81991f39423e7e281a5211d3a1684c8fcf034a438a23cd0a11d0a11e48734275834e400a055c2750156463c8ee509da22a066486b4fd3a13a06ac7e95197812e02ca79ecc750ada3cf28a5d3eb0af14496892914aa31f0a748d941138e721cdc089518b860e0cfa8c4c7d10fae151a8c2c07100da152279ec16f0ad63cf439e4fa580863e928bac4492fcd42b604290aca1e701fc03d854c9ecb00d40178f64a15b02042a650a19d0a422283dd0a120f63e1251cc1cb14713e16856819921e53dfe7bf8f8522ea08a48e6503ba076459213ac275015546060a192fa851b1a44351828ca2ff) (ReplayFast.packedGroup 6 0x87c2dd427b83be1adc13d50e5a1ca5022503d2b326a6249a380c7670e01280e5038a030c85395e1d18e56a2df09243d3951498bf148c62f516ba45616ac8a45157845e5b3254cc5ad0f06125c3198a98a23f0934984510f8c763662881c7a30dae440612393409a53333c6948b128f4352144a244f18c7613c448b8d988ccf1d3c3338f8f08921e82475c6af11d543ee99593fca1e31d7459350e591ae25246b350bf8eee585213cc6b30592091c13c507f8bce46e283ccc43300541de3ae8765183d41ce1639806a0e3115c35893349117222c32844c58bd21314492504fafb60d9a671c64129ed0786231846103c200aa159c6b105651086208842094370bd450d47698ed21d3caf54c658f3a0f824bbc97723f10a6e14d829d236915d6671857522a5315662a852b18c9401673691a893bf00c4a4a89de9f3300bc115826f1f3136366c68ccc8ce3401429586708ad704442b5504984760d72802d7f519a1317e62f852718a93efe11d81f49f573eac80390bf034a440a7d5d07f1f7e069c7d54fd1a0e2482c19192289f7b382c7c6c1a91b410c5e18b90e5229e069c84d4d759aea32640d38fac9a9747ac887922b1f1a41cc6a5920c9e573cac12896509f33037425393c09f2f08acb044f438e4a1cb43d04f1381aa08ac40446658cca198c04342cb85963c4c8a74f27888e51e2789c2cb21ca06a47e84e9d97d22f54a0e8bc69ac7358c8884e6fa2da06749234d7583523262404c26f1012196a6b1d1ef1f2241d49178d4b241d24f607c893c9a97277ca8b865a84231a5434e870a812b0254b4482110055338e2ba8e6e9933402488281a521812dbe92390d5034e444255dc76d1eed2ad62258e38854f0c0419f41d183a20a9c1314ab39576491248ecd4b123924f6191893c8cab19540ce8ce28cab44140d18fc08aeb15d432a46ad85c6203a32ad1572115186634b869f0e1515d60ce819921810e6e7a190fb04de43c218bd4b31f310b2e165910103364012165c19d03463ef20b5d04f1f2d041e155881f2c8a36fc2058d90816f041c05b87250d221ecc2cd93ab1e21041e63a80b7816e4d54083816b0fb218c405b81230eba1e8c54b80a50fb6590c0ae8c9f1ac6324cbb88cad098629742f28741238a190497e89450736552c4dd88e9124a0c5c5e040b78596041c0b587d90c6202943ed9643193e55846b18c93016e32b2165c59f158e0084bd2810702d60b2c3ec8631014a1f6cb21911f06ca0c1c3568c0f2ac232646b18cad076a0eee3659249264505ae0b5935502d62a5c2cf81070aea49e48b7814502da18640bf977d1f26435c06981bb10624e946ba926907763d143f343bbaefa435c7c9916f1e26068492583bb101e5d345b7917324e5186695381972d12416c32a84928aeb05ac54b93aa857f3d3c8248f2683d74024860819f22a505ae2cf81eb229205ac87e8619032107ae2cf816b032607ac0838f0523c60e143f082bf032230d46a2977d242a2ccc1da9689077e441215fc5750ae60afc23184f52b7a02cc96f916b2c411866bbe8199217107ae2cf816b03d606449d5977d20ed07ae0c98191158e34ecb168e9c82d705ac2cf8107275649e465a8ce503d64f3c83c810909be435c93084f32df649a20f5c10332563c4a0b5c16b020e167c8f1838524ba5e940b78ac7060e462c01d817f03da5e9420284ad1f0505ae083925d02d6167c78284ad31ea48aa0b5c59f020e478c0f5838502d62b5455a41eba4ba041c2cf91e32f4a2b1c93d874f03d61864c4b8ab2a4f7351465a927b0976339293dccb517c233946978d3d186a1d2c3b285e50d96512292ec1070fc2478a924c641137547163a086410d962974aa5894706d2240caeb83e0a23f18c40528c0f2ac20ed431880a5181e55846b18b0908da2f02165c7d90c6202943ed9643291655fc39f8c0f2ac2358c6499771195a32645e087a70d96297432082f5128e251427892a9277232bc2ff968306420b2c5b94fd3a4063f4cc6346198d861862859c1e9125129ce1bb8a73125142561f083810fcd0f263b283c89e8b1db4b924f0597c22cac1d38c3484ff09fc1f04efb880e101404296c88deb44448b6819921a9041e37a8825020e1f6c2564e438276051c8484791828604dc85a41078f22041cbbe81908e6b390c39a8efa9d3b557c5994791820e064caaf87909cdf43a40d3909e8f23041c37a8b328e6b16ac782472b8e561cd41b045a98f2239bc2d485a51fa20a6488f465582120ee49e741078caa1bd44128731032e3a74083816d2e063c4a083c6f50caa209439881970206041cc9586f50caa20943988e9d032e3c4ebbe905a9d3b041c9d54b6fae8e574c99c4655820e471432a84ac8e471c8c39587a0902f0c8c26f90948cab041c8e282e9020e195437a8b6f27563b8c40b4b6f832e040c5b748178e060ba4373826502fe49f48f8916f24f2498483c822d028a036421e803509be0b5c9e088590006205c08d46f5820e165a32ad731020e166c38193ab05d21b9c13286f50bea42cc908927d23e245bc93c8e9d045610f432a46f5820e166c37a870327560ba435f86e704ca63149088f1324fa47c48b7927924c2050c1158f4501b210f401a8007278148d61d99384a38b165c41250b3a42249f43c092788f2342cca9c8791225139be73790b30b4e471414c901c8f23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec0fc93d7046209948bf820907e61c9439c833f1efe4f0c9248035032231d41e693ab1be637bc7468cf327810f6634881130b921f8c35185f30be20a1c53687d1032201ac54793ab0b3a3c42089c7e324ba1f64120879904120fcc9e192490f3a1f8c3bd80350e5a1cdc35187390bda1a442f98725022606040c5858d05161d54b2f860303f64b7ca68831302425a1c6ed806f00fa2b045348df320fa03149b1829110de0dd474f83d91cf1180e39c87250e6e1cb43aa965f041200d42f6803b1afe58b4bef8df31bf641f400f80f507c237a40638291056e0f643014757826237a2089c73904821e7419f87e30e5a1cdc2f685f30be21c942c6875703f607e49eb917f015e2cc454781130a0e1d523abc2410fc6163434886a3050e1f444b089a10b1a1d5c8e8818c93431cb439b87390e4a55440c187550a0e37a24b0c58d0e5a1cdc39c85f30be21c948c28a8f0b3e1d5240dc26b04de35ea3abc5f30be21634547818c8a771ce41a09268891304f40a18dd0848308242f686910be617c43f183811e8609042448757141614ec2e4965923ae05fc54793ab1dee20362398d908eaf1ce4040823d007660c229dc48903020902244c3811e861f8c244853b07021f8c904848904821f8c78487d91a0914ee8fc965889130e047a187e304121ce42f6833f2cca5a645ed83fd1781090612087e307024822120c48926920e047a187e30bda1a442f98de52cb214ec1208445107617240c993ab2a5239047518e5d0556206a29dc7e3041217b4244965923ae4d241c08d890ef61a4492485c927563c0c7208ef70fa206ec05b883109de4e9429d448987023d0c3f185ed0bde1224bdc8c4889131d5c244880d1b7608246c596b5033a0f54b5c483b9b6e3b2c6ed44898eae1a8c39c933d07023d0c3f185ed0be61224a91803b0fb20f547828e311c2206747554489870212243ab818b1e861c14b2a9697024229a4765873907aa554a3abcde50d461ce424483811b123d0c2f686910be61d5c42d880d051636eca91803b103238ec716955d1c4639dc71489571f312066b5a81992c5a14f2406c18b09111d5e1c092491bca12246c48f430fc608241f986a30e7217b434885f303160a2ca91803b171a393c4b089a1188a5f5c19096b68a7b37fc2d58e0089130e047a1853d0912063229ec3811e861ce419f96650eae14f43ec880c8eaf0e047a18739067e5994b4c86a3267a1f8c3bd87570fb20f546ea96b910b64984705924507162eaa3abc3811e861ce419f96652d3236243f1877b04ca0b945f081191b92491471690811c4504666f28209006a0aacb4296b51bba03e408c8819102a20ec3ab82272d5d1d5e3ab87fc8a7b37941c08f430e720cfcb3296990fc61a8c3489249050e2e3408e9271134214f208ece3f1b92382c922811ca4e35ad4aa8819b1b4137563518739267a3c146ea411d93360472934ce3b2c924362930c19d2d6920361c08209171a49846dd880d1b1711cc71d480d84120fccb4296b51bba59bc23996d71d0e20644068d8aa4c349246f287e314ee14f292fce232cda39dc57e525d8fc212b28d4c04b235149667208e1b0332380a90acddf1bb9396e14682090bda48526eece5b0b5639626c2c2090bda36147298ddd1d91495e038806b095d385e1558e2901aa35e26f0c4db09c237826dec2092d4e11cc70b4dbbad7635e26d0cda11b7616ac6de525384120fcc34885f304765342924c2ab1c76037471451eb841217b44f983fd144146a60248de88f231e441044ebb84120fccb5b4e4f841200d49d68e3b08e635e271bce31028a3aea6eac2091d7637549688e108a7b11f43bd8209006a4d8c9d688cd1c7e491429e4b8da3522e341128e4e9bd738dc6f54d89a3d6362471f4db7808e01046db4de5841210cc21a8ef288fb379423e524584120fccb3152159c4638c46bc8ddf1c9148267a191f9af72562c50551eb828e051471651a9971a39e26f5ce3f027637aa6f7c045008637ba25bc07100d612da5c8c631014a2e428b5c547016d45a6976892906ba1ddca7f513b8c3a288a89cd37f125d297e3188a5f0c6e299a87bc07100de50ea6f9cdf31c5a04e46f54df3826e050c6f9509b8ef23ddc28692ec8df7169c90446f38de61bea62fc1432135315662f8c54a16b1eb4969405180a21aaa84dc139028e426a7dad0f7033242d27cfcfb51f3e3f1c0d290909f3f066c0cc8f9ea09f413c1b04fa388f23e8c2378e84a027402c80991548b5316a40554ee98c6202948f58c59181e32c414f8cac8217052c0854e438f8a0f823c8c42b086a3ba237ece430f221bf489c46dd8dba1672898c77906c5042e09880250216582a892cf2b2c5542863ae95f90f0d41b63bc91a8a07f2c7c1648b869f9b3f347145035a06a050c8505035a27604fc81f501b8ef2107a80ad16b245d29ee28b804f14f5403689290af064640d27fcd13120da49c421b92529fb3011c0208ff9202a3f648069633203544c621c91f8a257458c3c091689faf44ac3c091309c8705147214fc59f8a1bac7eb51f9886610ec92f51b1844608b48d8506d886a10f492c5057806200d483650478a8a150c0434f898cb23e227aecf5d208e0c8482b4c7b98f6495a8f5c631014a2dca7fcc04700823fe28dcc43925f114ee21c853aa1b363ac2d190d929b545ceb3b81fc8b77) (ReplayFast.packedGroup 6 0x17b42f9880d03f502ce04d801101661a4434c83a90e16484cb27811d031902ce008810302320bac00880b30a6b34140c640b383061a8c34882870136040c008811902b614d428382c32aa202cc00f87568a6b060caa88de88753026c008834182061144a57943a8137004408186a30e7217b434885f3013605f40c4828b068216241ee833f03f65a6458c80a71afe36141eb87db10263c346f38e611c423a7476c853504d60ea21a0c3dd0be61a8c348828b0bda1ce419f81fb2d321d4204dc09b0b1200440fcc7cd0b39029e08185ed0bde39a204dc0110206026c08c80a7023b158cc9440a78d221a6405381030022026c08c870b299a1e4410483f30e4a1ce419f8f7f08fa17b42f9818d07c20474aa881fb1fb25a640fc8e3f1b9239242e08e2283f30aac6f48209006a0fcc2f685ef06aa4164b668a6b1cca2f9208ec0110206026c08c818d0d221a64053870b0e720cfc2f685f3262607e4042964e8233390c3f3409b80223414053847d002206341e88119299a1e4477084ad023a494cb3a8265015e0c4cb4e955f2d0e026c7188dc9102e382a08ec6a30d220a1caa8938b17e2026c7058f8d1c69026e23e8209006a0fcc15587fd068220546ec8e132cfe026a08cc37700221a4434c80a70e1613540c683d10d4659d414381030d321a8c2f695510582174477440a788fa0044081820907e61ce44108de524923414399833f2cca5a645c6811d16320464b4a8ddd014e5ad413580f91b9e266c401473386ee0634081801109aa0f4441086a30d22599414395510d461a4414387331e0a1746b5c83419f7a06740d18d9c814f5a146e440118ba6173c0e080a7068206042e883db00222fd22e8c3410302029c2c585a3020617b4c4c85d1133a35e47188e0b21a638a47898e2c933b36243518691051649246f281bb105e4e8c75d899d27be3d9c72780451afa398c32d8e0c933b1a4434c870b020617b42f7962d20f241f22e8c69131321a8c14585a304120fcc2f6968d1afe393476f85bd0ba22714b1645d18d221a64385924920f6379408185ed1bd641f4727898915110d0605387390ba2207c1ed833f31c25a5c1a0481f820617b42f793b28ba31a8c39c85ed0d2217cc14598990ba20cfc0fd83408ba31a44c4c86a30516494c1a0cebb0b7a0f3208ec7390682592408e44b5820617b42f78cb90ba1029e2d1810304121ce42f685ef0be6062c05393b32a520d0c3f283db2d32204c7868e491bce0aac26f8fb6814f162c0c581830b7a13542d181030e7217b42f998990fae1f940f780a72aa212d419f81fb0be35a644098f16896b1a6435183d105824abc2f840a7a492062c23e81831bca082401a86a30d22099405782872d3a4d0c25a96890522029c9d68e9b008a398a40bc3a91c6912d6924847d1bca082401a84b52d164eb2406d253067d1cce7188e11033636ba2efc209006a0aac9d645d1820617b42f78cc2896b3f34053c47d1bca040c2f690d3248a280c71440118d421a8c00880a701c658140624103896a040c3ce96b0896b207c39287e302061a443d983839d02013c02582090bda47ac8eb89811015090677691ea82070e0c081824101de11342ed87e109690e0e081824101de177c1c185d08bbf09042ef81028ba33b6c7a1438387ba040a120c10307be09042e88c7504120fcc348880d02061a8c39c85ed0be6205c3cc83d7133a1ccc0c2828b29a24b7c1c1473384120fcc39687370e721ccc2f68725067e444c1a28382933b1a442e493ab07b125861e68ec2902f1e7440645d189aa040c40683df020606240c385d10af6148435187390bda1a442f9828b0f3a0cfc0fd96991d761f6408181b50bde3c143e881ef0b622374946936917e520360818381103e31d41ef82090d221724081877b0fc64eac7818ebf1dee3a8c74688171bc60614406481f8e720e040818187067e3d0cb3296990fb21d4610485ed0c072f241fe8bea8a77082439c85ed0be654a40c2899d1cba37346f143cd841217b478b8d931bbe397a120c1c10205041e6f0820882070e04b5882410f320e040818209006a0fcc39c85ed0d2217cc3f183cd02aa180c2e4853b007654a411c93f7145609949e18c7503264eac40f8e411e2a3a8c6df81071e32050c11790a88c0709041e6838102061ce40c0818b0a7600ec4e1823914d2038c823977d17e914ee1e6962d02060e045fa43cd8482040c19e838102066384b4c87390fc609043cc820907e61cb435186910bde17cc9e1853b0b9231d40c88acb032e4eac1e682652d7a397481a8e75001a1d422f8ce351b66066c709453b8fb209043cc820907e64f0c1c0810331c25a643f1877b0e5a1cdc39c85f30be21c942c68a8f0eaa597c41d87e10e720d04104803521b214ec74f8e590556089c8c043d98d461a44143820907e617b475f8e8d1e2a39746af90428227082401a896082071f8c92e869102261724120879d0fc61e643bd8209006a0fcc39c85f324924f0c1ec8103062600ec30193df29a25a1c03789a118ea064c9d5881f1c823a8cb4591809343082401a955118ea5a2c9d589619c8246047514603a49209948bf817f26924eac7208e8d1d4633cc76f82d702865352081c3d904821a4408985c90fc658b4bef8c2d18ea040c9d5925887b31a441208799022617243ce87e30e7217b42f9833f07b2)) (q (ReplayFast.packedGroup 6 0x12d4008c20908de3c02005c1030bde17b4337800504123c0c78a8de309be12d2002c103000a01c408c828f000a00443ed800a802300147408119020643dc027804d00de1a8c39c85ed0d2217bc2f9809b030e06240be933d07be0a2c0fb83431afe361440d8f0512d62c54739400b8096013c08190f71d0247ac56285ed0022002a08cc00500da01c4081809b0aa2001408190f700de17cc2f681f905ca07dc04d8119009e012c036806b00e20824740858923ae47ac19b8ac51cb6089425b87c90b35089610485ed10b648546dd41f98206001404d8dd7000a026c0fc82250faa12da112c09b000a046474082250ac6165a112d1a9000907e634886990206001487b81f90e160f6cb5841f9800a026c08c81030092012c35187390fce002c3e292a103f20f6c29a81811bd107e60258deb020643dc027800d009a00fc0248209006a17b4b4390d31f6214f40cf8da08233040c87b804f00961cb439b85ed0bde31dc2a78eed1452288451186371e2d026e002804f0096040c39687370b7a31dc6ad824080233abc4c48a9280173a0408190f7009e012c2f685ef144a2a2c551989b1589001608185ed0bde026c00280110316002c17293f727662582008c005030e002c1728005013600440fc818b030208943ed820907e61a442f981192b165342112ce17020608241f986990bda1a442f9870b2786174432d94d125be086ca578f091b12299472741198bda35fc76181191e2d07e6053800b8e721c9439b809b0e5a00140c08338800b00141ef809b0d4617b4348800b051607e408e8d7f079a36120fcc00b0136040c410822480170624002c00b0022026c00281f905ae6384146896085af0f6c002422584123bfc2398d9283f3040c10483f30e5a1cdc2f798410e0e60fc78484450c62029465785152e26324c2088c588017001404d800b0fb60e2a005c5ed0be654a440f87390686040c1ed85f0800b082401a86a30bda1a4417383a90516385c08e81f91afe361440d8afd000a10dc96b82eb0bf61b9c6bd8dcb05ae04f442b8f9b2cd5001640d82091cc2379c6cb9527044a001409e8f0f07f6002a1d4c2e70136004439687370e721c941d4811d05ca060c3aa858c87530b9c39283a90e72026c008872d0e6e060c3aa847d0fb6163223ed6990d461a441438739067e040c10483f32b1a204c7498ec91cc21a8413589568753026c0c183d11da90b9e04d8011020617b42f7866f104213541d487db0e7217cc2f686a30d220a2ca918343020617bc33786e7041200d41738ebb2d322e347228e8f1dfe27c44d98489086659aa1d4c09b00221cb439b87390bda17cc39281830eaa0ea4a9182e50b190ea63518691050e026c0c195511b810e2e39c87250e6e026c396818306731d54008858c85cf1a8c34882872492040c104803507e617b42f787252b120ce423e8f0907521114a5d89f71f62391204dc09b0022221404d83df0136004408187390bda17bc26a82e705ca4fdc9d9873300761f6c1c5962d17e90e2e39c803b02060824b4c838b10261702173c4d5013600443998535031606043a8955727ee270c17382d9018a29a23a8c0110136135439985350302062c40f81030e7200ec3a885472d4a0554283807f024a007c0618de88ea30a3472d873900763aec40c8f048a6b207c29a838bb1c26004b4c83d5020608241f998dd0e5a1ce40c1838b2cbe20ec350881305c64b6c1af46a19d9239247538e611bce38841558489044e277a1c5d8e12d3208241f985ed0ea21a8442d96b907164984b368bae8ea3040c39c98e1067e5a6458c473387b6026a350d6b51c1502ce078844d1539026e00880b30135196e34886990e161ce42f68d7f1d7600ec40d962d05d641f22e8c6910d321c2c10485ed2d1a35fc75d881b05d6170678084731b2d046640d82ea8137026c0c3811885d7040c2f685ef15fa626c59b8b348233026c00881030d321a8434881810232151cb5292130b1a639c3f341198136062c70b86a30d220a2c0c084d50022040c2f685f30b820baca6687910ba2362408c86e70cb607ec0fb8121010a5d14534465b8d461a441458209006a0fcc2f68d7f171a361440d8afd2782011cb4045d18022026c0c584d50302170417594cd0f22385c35186910516082401a85ed2d1a3b840fc8d7f1dbe361440d85d10dce0b5c9e08857028a4e8c70c865b1b1d174600884ac85d7040c34c86910e16046434886990e161a8c14581030bda5a340fc8d7f1d763b7c40d87e70f8a25e417581451c323bcc8308ed28b83040c2f685ef0cde1c0c351869103160a2c2f985ed2a46040c2f7866f0c66060439c85c11b1200ec5c682eb008a0f843ea83af03de2f7c4d98c1312d220b454145c18d32040c2f785ed0cde1a44351818b051617cca9181810672111477083d10faa07bc1d482eb1bd638dc1a682bd06ee4abc78281b71c690ea62f985ed2a460ddc1d48e29044a388a1d4c3a9044a39f47458e870b563c121d4ce531bba3c12175cde51c2e082401a87fd1c9e4e8c42d8dbb309a36f20fcc6a30d220a1c10483f30bda497a04dc011013602ce2c481f88137026c00881030d321a4405984d505d6484c14742eb8d461a440c4828b036a14842bd81030e7217b42f7866f023a0d0c6bf8d851e0a206c2d883dd11c65a64481881315d63664574411d8e72) (q (ReplayFast.packedGroup 6 0x35ac66a8c530d62059cc6187e305ce23544698743118223b437c81130ef21c1c6b28c9115e20acc3718ba88e0f240c695411399aa33f408998a922da068492346ab8b1635ac66a92a70d551bce37988f4871311641c48c188df30ebc1df983917511bce46b894932191aae5d48af119211a8e35886b519751a8612594f10e3628ea34cd55b122510863b384208d230edc6f8468184564ea41b94005800a42d233fc0052135196e00286f280a300140284655800a5bc2323c0051ed118de0028aba8c5300143c54613800a3dda2fcc0052de50ad600282b48be7001437c45f1800a3e822f7c0051d6d17b60028ece8133001404c45e3800a217a2efc00513fd09f6002827c865f001419745d1800a55ca2e0c0050c51165e0028a6e8a9f00143cb40a3800a028a29ec0052f0d14ee00297408a6b0014abd4331800a0cc2297c0052e3d144e002851289ab0014ad544b7800a520a25ac0050f1d041600281048913001497b447d800a4b62209c0050d550fee002873c87c7092ca0f4201840250221ecc95d27590b2e16588ff062d0f3622b8987093a340a1e2c0db23710ea66b0841119f10e2e011802908c224e21c1c10928aa585c0984343800a5154b794341a8ba08d219cc1a321610cde002862917790c161da83b716c10baea2a835c85cf35b422c855911ae53f44a48c4f26d24ca4162cd61058a2e92172c0b529d50b5e828830482d705ac82042aba93645b2147d58318250a365d383b118a1090634e8463154e18b2112c12f29462b42104c22d2ca507ee002852e83f3107455341efb07a07f20adc8f727060f8208ec75d0f09046e08d865521d206a47ea411b8caa454a08cc377054d044e6b6981319a9041e736906c812b012404a410382ba35d207dc5a30c8d037e29583c481831cec5b640a78e5e254204dc5cd1b6900663d68f3c802f15f4750401198ee3c92006ca590d0219fa005c2271b010016081800b00e201b40088551000a1a4439287b300160014008838280170014a3f800b000a31d400893aa801700440058017001a056408186990d2215441ef9212802f0d0408180051e2a2b9c00681590bda15442268ef71312129c24d8c7c8017001400686910e4a006478a800b02f206143d98e1b020e1b9c1ef80051b223afc74692d7014d002e00881030bde00142f68c7500323c545c882091e0610d401a85e31bc6002c26f8141002e36442398ef70e123a3496b80d5013659cc5068cc5197a329ca8788030bf21d9c07d944281370f740064017800a3c0c6f181410412137c0058f15086a003401a85ed02f6039c00b8e1b07b203e408e811b015e2054b4e8e753226037c1ee80c10c260f5cbc54019800a0034104801902f2061470d8d910136001475f81030bde17b433786e70e0e5724746821b014f03544044019800a040c10480191b22208404dc4731ded00660028de3020617bc2f6800d02f6386c75f93b31d1a0f7449e8ea2802f0034002853b1d7d00460e0800d820608241f985ed0bde17cc00c806f009a013c87b800d30c239245428af903ee0b94558400d8032026c00681030bde00442f68a5f0b06005a006c0190022040c08c800d09de153a04dc103003243dc02580491c12067c6e2400d820643dc0278ef100960034026803f000a082401a8e031cea3bac78a813704460f8c30e8f4d0fe50066008815b0032001408185ed0bde2e4404d85830afe044c63a81f88033056c00c80110206523ca5780a703de640c78041ef88de08220adc0051c820aac00c8011020617b42f78547291e52bc27780a71e2a2e440ad8087091e11347758ef71e2221447018137008e08240028f15086e00d424d84730826364443b87f3045e08b411493431d463a345168e5c82b7082400280a71e2a10dc01a813302aa056c0a78de31d46380c07b822f17dd029e081952a8033004408185ef0bda029c5c880190136160c2bf811303de07e66508637194507be008801923aa026a089c10323aa44fa04dc005234900660028011020617bc2f680a71722596400c82090e5a1cdc3488f03299a07bc17281130a46137c07f83fd1bc633b404d851a822708240028011020617bc2f68b912cb2390478194cd1dd60f8c0238145055610dc01a83f30be612d43848e8d045a019c44483ff1abe07ec92983132ce6044a0f7c0050022040c2f68f03041207bc07f83fd1aa907be10480050022040c2f785ed014e2e44b2c8e411e06533477583e3008e05141558437006a12d43848e8d045a019c44d888907fe07bc277950f0c6e105a0f7c0a7000a004408185ef0bda2e443388f02814f006400280111e2a31d49d5800528fd00660818821000a596405380110206478a00bc019002e040c2f68ac3141e18dc4fe41199d02040c87b804f009a012c00285ef1e2a39d4775880b2275026e1b2962c80231f74c4c80111e2e1f9408340118b861f9400885c7020617bc2f6866f020e3c5a008c09b020617bc2f6866f0022041e08185ed0bde41e204dc005020617bc2f6866f1e2a1f5c0f78e411e06051410484350136168c4c481191c06041c02184090bbe352411194cf1a8d0466002962d06260aac2d18ee51d4659cc6f64107800a040c2f785ed0cde3c5439687370a36202c675409b820617bc2f6866f0016041c25a809b0b8e3c5a04dc1030bde17b4337800b020e) (ReplayFast.packedGroup 6 0x145cb9185dd094249948db919b1402122c50745dd9ebe2afa28bc01700ba1774027804b0a42145c51845dd94f20124027804b11ee13bc2ee84a1231222ac93245dd94f2353c2ee870f154517766a7804f00921f3c7af97230a4e1c3c554405d802e01744f6804f0092012c56c88f7142e12f433c87070092013c02588f708b6202cbab85dd159e20d46b3819911a119e650b8ad914f2215c4f998bd14621dac46b8c770cf20e5242bcad9152a15ec00d47079462116c027804900964ff42618943267615744b781a50bba5cca02ec01714a62b644f68a1700ba29e4383801a80bb285c027804d0b0e274c51893fd128a230442b805d0a421e64380862f1561215e5188a1700da013c0248071159e153429297228f370ed49ab47078b4601b400e807108021c1c405879b0aa11c1e038806d0b46152402780490096215c0c3870693a7013c025915e80bb013c0249293003a01c4b9184db0802017233cc3af0501005e3ee87d90fb61f3450e89ef13ae27844f2875d14ba251433c88b711da5ddc3a986c113aa005c4e9467993ca27844eb806f00e2276433c8641094e49da50ec7d910361f644f9448b809a012430e8fe70916471a507c04f009249ac816848b24ed283651289c1148927ce027804b00da01c42a8851700925c8c5068a0f0a4e27ca506c0ff0a4628a2505c6af2389280e36697d493ff1d74b07963e8e4b1acc4d5430781260c1c1fd41058126095c3928105231527f63a5989293f31b5ca8d49f7a95a0ec44548b9d270927c63668457093a1242403c6d5017a201a44ac7ad2abe255c16d929b28464fac44a819302a2361a472c0c711c926b682e81908f6325ec1fd454b8f622ecc2a5937717fd1ec63d88bd517fa26b42bf8d42935b2ff46a187b117aa11645fe87cd0fb62ffc0fe84a70d96277c79889ad17d1277e46a8947154215524d6c5e517fa1f345ff87db03fa1b2c25386b10f622f5422c87a51146240c22994c9322a1bc41228d3115d91ec65fe89ad17ee2ecc2c487b10f9a1f745ff86310f662eec1da9357251a22745fe875317d22e845e345f3a2ba40440cf90c686b30d642f9977c9343050c4cec0d90fa5071e86590ef038d1bbe115822f0ddd266e86181a52015262e26a85012fa126260c4917c8c8f18cc290993084271de49b9821725061b8c109825d083a30cc5e7812f2a111476289851c8807182c201864692d710e40a387fe8ce719cc0c6496982aa5df4080962d25de14043094961828a4d2a4abc28522f645f47954955862658b24a8c44f1c712466abe80292ea924169c98d1091ef25547d648f58b56483a442d20b0f0249d242fc24705923eca42dccd5268e331a42bc05d21c2137cb91485189ba14da41dc6e325e9208630983011c49207ea868d3c9037029431848198c7618d461d40a5814a0c8240bcc2916420e9c5eb4813889a17642a8480d81262ca4a7d480b80964f8a3cbc321014a3c7a190c321196e1f3465a43218f2e2dcc1db86d70642303c4fc8cb517ee1f6464f86310eba4c8c4a3880b1612203465696430af64a62406c79716e6091c1908c0f13f22fdc64f97710bca28ea405ccb50fb218c41908c0f0f2e2dcc1db82550d8a07cc65694f90fb632c20f9c1f305bd2026bd78ffe900f124445698d28f2f0c849538c0e8bff55fc36296fe864317fc65883211782201c3cb8b092ede32b432086310fb232d23cbc8070c661e5c65b83b50bfe32c465a87d90c621d7431d8641195e32b4ac196432eee2dcc2bd9299193d201e65a87d90c620c845e0811906ee1e5c65b85ff19620ed4b1f8947120625143ae83012ee2439c6dc82c7195a5dbcb218b0914c22dcc0c383bf07c1200e27f91888f2f1e5c1908bc10f560f041bb89dd0cfe1f26bbe81188f2f1dcc1908bc107824a044348a39138917fe3ed8cb486431e5c17a9771196a1f343ec87db196e18c465883b50e8a11b4b1f8b09128e250c36293b9173a5ddc656898b0c8253e42ff824506420e423cbccb5193e059c17a97710f9a1f643ed8cb70c6232c41da95110e8a1d742368947128a2adc584890311da2dcc362825105b20efcb4194ed29f232bc6568d2b0312590a3c8c76b0b2d1e3e358984e82af1b8c10b862d2eda3ea412184451232055c52480e105751e2e0b384bd294d0eee3ae83ba8f0b044c2f04757897a395a028d48100a11d561bb880702311d469b495ae8e7b1d74a888739aa5a4f8239bc5e50c822412399c6412bbd1cb61bb91688e4b095c943470783022cca37cce071f02391a355d7052fa111f6c0c818c87131ca41af42f98d7e11f2112c53d27de4e32089c7d70b0e162c2bd81130b7a174c6938d1f14a2293465485a30fc6348c3a182f90712251c4a288a3120623b41128c29076a1aac5c483bf0eba1ac43659153248228744ae84a5275a1934873822b25511aae1da875d175a31ba112cca91a461d0c68f86b10ef253ec1dc825f04c234ac2678a7b1a32089428a42f99a4e1d749f28cdb14ba12ec292894528363c1ca4288b71a222f5c17c8c688713349c3ae98f718dd0b1636194b48227162c2bd8113058a0e2425e98d711ea312c46b894914ba1f8c62742e7876a5442162c57b0b16044c173858b0fc623d446b894926524da41628a5d254e2e8a173c459199a1f8c6688a5d12864ceca168558822716f42c5857b0d56)))) (q (q (ReplayFast.packedGroup 6 0x1b9c17a83b526b2076c4a389430c6618d49dc8903173a1bc416388f70c5a15dc0ae941f048a0a1c14581d7068a05eca8c87cf16f23a64662462d8d3a12b4bf9958105420d143168cc491ef4e145649512919f1b2c1328c3b151a2a4465e83b526b2251c4a488ad12061fdc2c184a72bbe5e6c2d685b3087a08b429681b92ca652b463f48ab83e61dec45586830ea6233c4cb899314ba251c45689032bbe32e4b418c5b16e922ae45588cf9326233c0f948ab83e61b2c4c99923128e22ac4cb8857128e23dc4da8c1091ef07cc36596430af623dc4c949b592862e740f9877b178632e417a96832a05265e4c980df03e707cc4c9c7d9130b1f7440d498184d21a8a4bfd2412442454a4afc2312091253e18080932efa17e41a7833e80db01b489e4675aeda19d249fc2f513ed07ce3ed81f292631ea41b28613054e15ecc5a46a38ef2184a342c5a301fe301c2918cd88983126c36a801a897f1e8c725439399160e4607f98b0842b0914342868b26b250044a341f392621b143ec81fd03e6215c38786830b1263b43e69777182a1c9c5e28ccf19761a8c1da82f50eba17943dd894712862e7410a824504962ddcbc083bf112a0a1c1a282ba842b1e9c1cc815d0aee115462e890a83e71f343ec81fd0b4603fc49886c5042a1d4cbbb81f3148628fc2c18d21184a1d74bb783b517a61eec17a8945128625244769845273a1c7c5ce87f7320212fc260836b064616c42d68393072206e42518163223d08563ec81fd042a354c5828c7c842b1f640fe8931042a24e66908b0518d508561fe85830fb207f42d180ff0d061624c7687210e4e4e546598633127e5a0c49c869d0ae215dc2cf9437129e5d8c1a282152632122c1ef83d507e262dc559494fadf6140c92d49398c5618b4b7d821524b636a427e49318f9a24c42d187d903fa03fcb98857d097a24e4626875d144e301c72b8369075e39c40da97cc92733cd4c61935b11ba4874a08493192625cc460a49319e6a1f3466742b581ca0ad2490c37710d20d743bc977c899f06f4267471db1ae1c741da94bc923715fc47bc459094e3cc2468c71b2521215e65487cd1956215c3ee832090af215c3ed8ca50fb2329cb218ca1119f19047ad8a5c9157240caef4857919e22ac46787d911a232ac6538835064229744a3885712061ccc6504857919e20d44688cab0642129c365857b128e215c79848f58d5e239e320875d060226ec52e48d18f9a233e2c688358fca0c1a406cca9101a0b7c65087d9194e048c9538b71106a233c65283b72f19233e3ed8ca8906b32a441a88ab8fb6329242bc45718ad20d69538b71059220d2406c55b19511cb6953834381261ebca7d9355077220341bc825f06861cb241ad731160d17c63e489dc8baf1dcc43445d39ed644bc06a8f4e8b7b053c2f843078b7a174c2eb85cf0f09005e00b8306820b005c0824213802e084a0abc01702ad203600b880c8f0b005c3c24113802e044a1c5c017071502ce00b80b29017005c79647cf802e45aa332c0170cc902de00b80b683cf005c0f340c1802e030200cc01700311f2e00b91168f8b005c76e4717802e1c5a30bc0170c2d19ae00b866a8c3f005c30f44f5802e13d23a8c01718e51ce600b8c368e1f005c5fb4707802e300a33cc017179d18be00b89968c23005c5c745dd802e2ca22c9c01715c5145e00b8ad489fb005c56344cf802e5b7a258c017152d122e00b8a8e881f005c5434401802e2a0217fc01714f90b8600b92888503005c53a4269802e133a0b2c01705c1058600b8a5a810f005c52a4071802e24e2015c017005501be00b808680db23d4906406ba48e16ac920405d921e129c467404d8d66217a025c1ab21150126365908e807f1ed4c928750803b3b9c2d6401ba57a1eda00bc01700d601c425887e524ae005e01f8017003600740b08a790ef601b4035804d009201bc0388abf0fce353c3e290691562012c31d90232392490c14e805c82c31f5453c8ad9142e2c144f6404f94ba1d7439c401b8036007600b803f0f9a058200dc01d159e1f4400d404b894227b200dc03f14f22afc00b804900962b6450b8981094e248c518804f12be148400d8e150ac60ebc7dc404f807e163400d401d807e1f6c56787cf142e2b6453c804f04d22ac49b489471146007403884010c222a6c5d089ec82c3006c2c4859c807f00fc3ee87e5157d00fe00b828109fa1f8c2e1848b007e1f7431d9369128e23ec026804b13da26d449887451462552c1b491310ef21cec6fc403fa6d2251c47d86211242250c99d803f06261f744a78a1713da513c2078a310b1e294cc3398092f4605940b081c905fd13f63f1801705021f9428b861b0f9616442c98acf157e18ec27e428185021f744f6428185021f745584281802e0a043ee87e3159d0a066a785c30502145e3ee8ad885031f94026804f0c5e18cc3bb804b0a2e0f9c39d99390501145e6b3894511da145c51293071411145e6b3894712061e3a245c7dd159d017648d8992802f01743eb805d002e239c24597c51371122e025804909160f040f5448b8762609c4bf401780ba005c2458d4f009e012428b9019204212843ea8a0d08222a8a28bc049009e012c47b819f035620d41eb90968917353c0278049146e299c4e08a1f0822406405e98271309005e02e8d4f002e01b4027804914f2) (q (ReplayFast.packedGroup 6 0x1bac429933b290a51dca7089bd16910136091818f0d9601343db894326760fe42be942d29c10fe6091818f0d961f6402687b7128e4ee42ad854b05be343c3ec81f30c1a2c7a026c7d90ab6048c0c7875b0d7a0fe495385ff2e620e745c38947163e0edc02646bd85be4a9c2be81230e221c4c36587d92e624d54a7d908502ba091435e8da308b60edc5b4474d8fb244fa0c7c7db1326063c09187a30fb207f43ae87430a561d3425e8f39144e15f41d182f306d222cca3b84e7022a0c6419f8bb716951d360c789930fb207f43e68938831f264c091880d03e61f643ed81fd161a1d7495386b908b2063c5bb87b72206250c38c86c5a676503a341c26102da4d3a2fec5fd128e29722fed731073a156c16f86830c821d0484294fb048a1b2c3d193b91206114c2fe84672dc51a0e842875d170a2bf41db94290592251c87393b90c761a0c3bb885e8d072c6c5e88ce31a1517fe52e9329254e1f645c345c9863a0ed48e644018b9210043e6868318421f5436285270bfd1b168c48a3318151a0e484840188021f343ea8c4a88031f3420085ff8fa2313a200c4010b92129c3e68c191b5630a2200c7cd0b2a1f042e486e51842302c60c840111c64aca2e4c7d70f9a30d223cd82d08f1162e2bf85810641161624d892726a616b2200c6b112060acc844984e86cb162c1b2840116ae12fc5ad858516b22d8c3ed807916bd16162b9858516bd15ce25f8b5b08022d5c1b285272a6215cc5ae40bb8176608a200c4010b172d943e68b62880310042c2c7db16c5100620084bf8fba2d8a200c36516be1004609863b16a62d6c6b3894712063662200cb5316be1b2c1b2840116b6359c4a3890330222d7425f8b590ae75ddc5b144bf96c60d945ad89033022246c5ae440196a610045ac84bf16a910063ba8401128e2d4c5af8b630b0a4edc34e82b2897f0d943ae878888030d946b38b5286cb2d843ec8b6285431ac4415429f8976179c3b388be850f137481b42538e425c9a0f9c1f3053e1b141b287cd2ede1a0c0c088fd0af663b412987d91326271415084a703ae1724c59857284a707cc36587a30d621b1414f83650d06062c129858b0af663b43d4828710ae0c8422c84a728a6277c48186f1058e17fc200824508a6260464a42878fb212fc14f86c506ca1a0c0c088fd0316162cc7681f3103652d414384a71b561d3460383b3172d12fe0f986b1053e1b141b28683030223f408a858b0af663b43d488951156206c47389c503ae57dc6138b8718da092c25f48ab87fa1d1ca77863703ae12e4a0c48958d8a0a7c1b28683031652d2129c253301d1a0e08c829e8b93215c60d8cd30f4a11644554573abee3492200c023003e02bc20042a18d8a0a7c1b2858b0f9a63b46898cc11246355a14fd73100290a1e06f8d0e842b448c2a5401583e608543e685c9053e00543a996430d06162c3588d090fb2129c69289ab01fe346c0f987530d065a0c5c586cf2c86162c68484a70af631c422b8f312281005644a82150f9a172414f81f31326265c0f982150f9a172414f8895132626e4a4587290e4e1f743bd86e718f612b44e0801507a20f5c1ea87cf050e0d14898962d0b063f42143d799209500560f982150f9a172414f88950d8a264c15087dd1372522c39087290dce2704148877b095a31ec3938573137600544e983db050a0a1cac080b12d12094c2bb81e7091610649ec896d069a16a24e9c7290e420d84b16904a938362cc5f64015842a1f342e4829f054222543ee899303e626e4a4587210e4e1ca437389bb095a31ec1a2801507b60d7a00ac34529161ca4390899305220f8411d964b002a0094b4485a9243e5b3c1b349bb87ba0f7c4dd834506bd26ee142958102f615da2b9c7cf0b3e0f74bd298fd0ae6108c802489583e60a8436787cd042a172414f89930fb231446ab87a70496103464742a1842a1f342e4829f03e61b9c36288951326168c3ec8d251aae2e9c2c493c918f612b477d82a0912b264c0f987cd042a172414f89b90d8a62cc6898b9b05b24f241df8345112a0aea4dcc589132f62cc689429f83e61b9c362885718361a0c3ec87dd2eee1cfc6698cc10c820a7c5be93c903ae31ec63186cd11d50a7e14f8c628b931f3410a85c91796306c3ec8cd303e61b144c982f50f4a1164253857f115633044cb8b7d0d9e246cc6049978afe129c22c86b105b253b40548485113a4d6ca7448ab8d6219044cb8b7d05b24f24a7681d701524fea2e4c5c90af626e43e6821503e61b143ec899311562e9c3678c8f11f362f403a88d51236355a455c8ab191d17264dc87cd042a07cc36285c92c86355c47c899293731f74491c1f30ef6248a4dad8290325265e367824b0e6d248e40d88f7894e36aa455c4a708b21b34c5e88ab11a9233ec5e9693140522ae48188a30d62121437880a9058e53b2316d327072908563ec8215115618b46138993182e07cc3a6c57d0d96116447c89df123630ea316c8ab042a1f743168f35103518b640d81f304ca215c1da990d128e240c4568a4b148e1b2c25385832bbe5e6c70a95250a5a14a40dc8209295a31b210ac6c503e622ac2c486830e421c9c39f874d0ea61f744c988cf094e1abc36587a30dce18b460b83fd0b06366c4918c13183e3024256840d28a20a8410a86332df63404182462d894e1abc2a586cb0f6a) (ReplayFast.packedGroup 6 0x1fcc1ff84db1d7a061c0c58e2f01a6360a07cc187030a036e75e847b1b0503362f385e50f0208bc21e865081230d3474a80611d7201642f385e501223b1c3c0822f087a21ca04ac5e90bca137c1ff4091869a3a541ad83531ade17ac2f28091026a0d6c1a98d6f0e4e033406d80951cf6024411b834d1d2a018475c8059008e10bc0868eb501ba03e475683e92afa24a4728962d0066374c1928ed0821b113c5568e2f01b203e4c128eac819b025473d8091046e0d3474a80611d7201642f485e709de143c7588047085e105c44c887710e24b54189962d1ba600c443e97651c5e3ad42278aac812b0334097812d081e3ad408b850f099a3ac408680d101ae36b404a8d82822f0334048834d1d2a0d6c1a98d6f0bd61794351811707f50336048834d1d2a0d6c1a98d6f0bd61794066813587f6184c08bc97b2c5a39446e9832506820792066c35b06a635bc39380cd021a036e75884450c4d03361ad8d6f019a3ad406d85ef1c5d033611b844f155a38bc06980cd1b0636b41569688821b018475c842f008e02441a68e9500b235bc2f585e501f23ab42f689291ca258b40198dd30ffa0c9486640f980c23ae4217804700b217a42f385e5006a5b04033886f1136222420b83ff0a4a137c1b889551ba5024611b834d1d2a0d6c1aa83531ade14c4113822b021a394473d81cb0bda0abc756811701f224cc86481f702921814048807f0cc60bc4154841309ea119208bc50d1d8103e613e862f07dd0246207806f01223ad2030cd6f029e018407c81171cce0d3474a82a70a6208bc113822b0e4e14047638e511cf6114471c83452c56072c2f6854d05b618147c49344822f03e46b78221043a088c08b8e951ca23b1c3bc85010a120d1c2a78451065d045e11082231d2a5bf476340f98bfa03e42f585e7022e399c103883f008a0184b708e2f1ba600c40a780592fa2009c0c8977b1d5a04d475a80db08661fca09ac44d2aed03e62fe85eb0bce045c73382071082205402280611ba600c42f484231c1e03e43f5808d1b060624be88ebd066a009c270977b1d59045e1a6835306b63a5435e8e2f022e35bc09a87270bdd04d609a81418b8a3b0209ac0591ade179c2f285471d661dec25a842906e63b1c445886e822f1af4717834d1d2a0d6c1a980611ba600c402c8d6f0bd617a42f384ef0a0214241fd8eb1008e0504756842b082e225c44c888f10e204d42708ebd02fa06241b78e0f1b06045c04687ea828311240a08ec70c0e62da0a0c031029e05043868899019221c4037823504623942386c5091d62011c02c814108625c4235ec14f06aa3aa42fe819d2a0e383a2fec5071d8114c66b78221045e089c7338ec71ca20d4c1ad87b0869f0f6c73d433580b255aa198d56b1c1d05062f485e709de14247588431082d04d60a785e90bca0ffc7ab8531085210dc75a8eb11d8e176c07797490a1219ac9cd409181d2018e2398d8280c335bc4b440598bd6179c03080591c5e04f40a181371ba63a546fa834d2c5a399cab285eb0bca024202cc0591d72050409d81471ba637d474a8101069e018a048c313066a0242031cd6f030e061475e8d8308f611dc7568eb51e4e0cc202cc05900aa01842f585e90bce018c6fa81351ba61af47338207108205e42fe46bd80c637d409c8e95026a374c1a48ea902f2069c70745fd9c1e03f43f5808d0bef06146c140f582f2383a048c1e51ca1018e02c805500c217ac2f485e70bee36b403180f5021204047078dd3012204fc3f58e9510820d34099c2071ccd018e0318061026635bc2f585e90bce587caba92ef09de14047588613082e226442282070bf917de0318061026635bc2f485e701c25c14b0f957525de13bc2808eb10c26105c44c88450bee17f6733834d1d2a58b409f8dd28bef17ac2f382068ab741ac81981a7205d154e3e8859e8a8302842bc44e38daa124223fc6cb317d117e03b95c714c11176766929087f3149c91e42df8a821e1212ac6c92c0104a632081df11d504161d8845b02ce04a438c870d0e221c6c45a40ad8d4e041201ec7a5007901d63ab807508b216040f980ad04aa0b7ca0483fd11aa228ca0089870d7e35aa16fc07503e63242056c07503e602b462941dd88ba117c3f440ad8ece22cc44e85fd07f217ec16f81dd0bee00cc17a807504ca1d242fa84590d7a12f42c0943113f6156c271847f01ae0c9c21e85530ffa4e8cb5380ad011e5dca2a9c1f315ad0fe63b385f50aa623a4a8c83f88ecf4d6c2fa855331860fe203ac5f50ece01cc16f8c41168a1d9c16f85f500e61f746208b2d00ea2c0a3b3c2df02462d146208cd48eaf17d435ec55307f30fe466a45ff832258b423c45fda83a3354a0e85f50aa60fe600e81f300e50b7e1fc82de8ab712f42c083fd13f6050427143f98fba300216fcbcb177e2f8a0c7c35d009f51541af404d8b461b2c22c858b1236277a00ec7dd03e61f64091818f1036013435785e5003a203436587a30b16129c22c89df1216228c48184852f36577c1338641161d013600e880d031e1f740f987d90246206c365858b094e11644ef8f31120632f457e979b1eb20b240ae83a116e900763ec801d0fba52ea00ec18f0246156c16f804d003a4a9c0c785fd024500762d180ff0e861d7436587a3097a15f4c918f39003a1d5c0279531128e25144a1871b05e6))) (q (ReplayFast.packedGroup 6 0xed41db836481a327045fd40cd9eba2c2a059c7210711026e182828c812b560c59c4091a17243f40d3921a81130f049404067938a0ddc13f4065855a4dfa031c1552efd017e02f805b0a6d0186bbe86a32c5900ce0e18033043e011406780610c7a216432188391086253431c820480c308a406782990c7a0b4a02ccd190b02331a009c01300c63ab42238059011258d471740598026171c7604013802637d402c8e2f1d8201940338ebd0ac6018475c85b903425c34754406780ce02446c14067aabe0164717801301da37d2032c0591c5e004c0338df480b3018c75680611d72112475a80131bea010c02c85eb0bd205640328e0f01fa02546c1802f01ae02343f5809b1b5a0384037821b0ffa10b4068409b802606946fa409580c63ab40308eb903123af4224806522ea62dca3c96430aee05049d5409188ee3ad2032c0631d5a018475c81791ba600c40ac84491d6a004c6fa804300b2179c2f28ec10b8a05ec2a88d830ef6035c3ce919b01663a52030c0131bea0194717806101ee03f407a8dd280c3019471780d91d6a10e40098df5008617ac2f480610122374c04a8e0f01c636b476080db0136231c3f4808b0199036e2d280da81c7019471780952e5e383a06dc17d1d7902560098df5034e0f5c75440918122036421c80590b4a3b0404a88c70b9608fa06cc031005e17dc6e940cd82f6360a04dc059047e21442df8ebc80cb3ad421c809b1ba600c406680631d5a004c6fa889b00ca0346b7d8eb081373ad40098df50332383c0c08ebd02fe11dc6c1406180c63ab400980611be901962f485e709e6105a030c4ef09e60182031c06300ca3ae40e58dd3021a019475c85e50bd2018c21a83ff09b63af40e58dd3030e0224717406580c617a42f280651ba6026c75a80d11c5e03bc06c83ff09c22d4475e40d981363ad422680d11c5e0564077806f043601946e984370856038c7638eb11082202c68e88371d2a04d472840d18136022475a40b39d8e08bcb8b409b8bd2179403184731b0601946e98f5709c23af404d81891c5d026e2f485e500c611cc6c180651ba63d5c2708ebd002637d40c180678332383a032c03502aa0194763843701f238bc04d8e95021a004c6fa804300b2179c2f280b31cf608b406c8067120219443bd8812813703e471785e90bca018c0328ec7086e0ffc01a80db1cf6039c19e8eb480cb055403180350bd21794228806507fe039c75a840f1cf6026c74a80db1c5e03bc2ed80d12e91036e0098df50086016406c87d30b06066475e81811c1d026e0738eb502aa1e7c30b809b01d6036a086ceb501cf11cc2378d8303163af2068c66b0aa101960aa85eb0bca0194219842b1d6a3ac42078e7b011238bc07180ef1082347441b8e5103c609b42fb4089802637d40cc819f1c1e5d646d64063806a004c6fa8891111a21140318e2f01a210a40328435086610dc75c8eb51d8e02246e980e701ca03b60cf8dac8113004c6fa80430bd617a407b87e9033e0224b818dac81cf17ac2f381551c7204ca068c0631c5e222401a80cd802637d402180590332067c0d08e0f1b5a3aa41e78e7b01b2019c115821f1d2a0d247334063911a00d406680631d72137c04a8dd280c7034475a80ed01ce018a076c0d11d6a0564448884501c6223443b80350bce03b475891b31d8213bc2e2859f02031f442a340ed911222440098df5008601642f38443091e086c03380dd1cf642ac11c8e672aaa3942068c15911222114071888d10ee236c2f385e501de11342ed806f0aa23acc10d877b09de19448d98ec71d6238e406840e38bce10d4219843708563ae475a8ec71d620564077895101a33474733915b1ca10336444881d002637d406695791ba503364468035012b004c6fa80430bd617a40c281791b06383c04680fd0fd102460c38ebc80c3518475840138122399c066814d06963aa404a8ead0026086c111821f1d8e39ec17080ed01c6045c71740138202374c01880951d5a03340488e67008a018475c80590bd6179c103883f108a043411d81e51cf6004c75a84392b321ffc6c180d12abe36b2009c44701e2004a0f2c0cd021a08ec2f585e70122399c103883f0202374c01880951d5a0d2c754804500c23ae402c97651d6a111c55680131c5e039408bc1a31b5904362f585e70122399c1038841106e025475680cd029a018475c85e51ca22534132810d087210f475a8ec7081e090c73d8fe304da360a086c5eb0bce02447338207108220dc2f28e51129a03340808847120221146e98031012a3ab40a6804500b21ffc06487c51d8e193c167834e820303340488e670bd6179c2f281012c5a565c1898e51043a559a04ac0cd0122399c04a8dd30202043410e95971ca102560308eb9086a03341a58ea90122399c02c85eb0bce137c04a88911112211440e82070416087c148829d1cf636b4071943f066103360488e6700c23ae42f585e71d2a08841038841111e045c6e980cd1d5a072e21a8094819b3a540488e67044217ac2f38207108220dc08b8dd3026a394415380611d72211c48080cd12323b1a09ac5eb0bca0c940f2411780c23ae474a85eb0bce02447338221040e211c48080cd1d8e35bc0868ead2c5a112c4948403047a182c3b69568821b17ac2f380911cce081c420888f107e01140308eb900b217a42f28035086a) (q (ReplayFast.packedGroup 6 0x22ec94688bd126e1edc01f92bf27c21b1c3bb946c81a3280c4359882811f1d0c3ae80fd097a289c17983a306d20cfc459985c801b1d143ae87a3097a648c3d087190e360032024c2490c820bd41d38ce30092284c479815d022a21340ca80a904f501ce0f9827f011e1f34091801d0fb2076c03980d1040230fa068c1f30f9a048c04781db00e609fc00e87d901a22614c5988f71a25034611081f30f9a048c04781db00e609fc373801d0fb216244c985a301a2129c2c1852b074e48a4b6e922c844307cc3e68123011e076c039801d04fe1f6457e8201b16626120edc1f304fe1f3400e97771326129c0ed8b131b562c8a0edc1230f9a5ddcb21857b011e076c60d8bcb10ae092417a83a70441076e13f8993094e00743e69777011e076c6d58bd883b7007409187cd2eee264c3ee80ff03b630acc588c0c83b71b043ee801d01fe048c3e6899304fe129cbbb81f303b60804b21857b0ea61ac4373808f0f521e9c12483a7002623dc3bb84ad18e2489c22b86cd0bc6242c99f88052582418c45c893512264e7426c8a9f0efa1e3a13fc08f0f9a048c00e95350fb63134667827f2eee1f744c983931a4109fe5fd81f3167e0e9c12482f5199e09fc6a98e970b12183447488f310ea2134433839704f6237c196407595fa01d4591408f8f9a00743ed82930fba0a746a98d3f199e04641bb89290b0603fc047429d8fb61f3414987dd003a590cbbb857b199e348408c874301fe116408a846a852704643ee87cd024600743ec81f310360a4c14e88f7094e11643d286b118362c4c6608249270e1cda14ec2930fb21f7440d84a7003a07cc35887db01261f34091829d18362c4c66088570f4e09242c487b30d1e0b4c66486c90e6e115c63142d386ee5304494429d85261f643ee881b094e07cc35887db01261f3400e98b3135626e46a687b306ee24a43bb83bc85271f643ee881b094e007408a80930f9a1b04bbb96430af60a4c14e885719ba1d84169429d894e01e46d58c9c8527007409187cd0fb21f7440d84a72eee07cc0ed82012c8615ec36082930eea1f6440d801d10ae1d0c07f83770ca624c2149c01d0f9a1f643ee881b0f5223dc35184b9281e23549c3891a840333246d58d1a83b7129c35885e70c761b244d58d9918362c4c42b89150f4e092416e408f822a075c0f1404985ea338c12483a714c500763ec87cd00920074bbb8d57024631440f98b4304921e9c3ed81fd0fba18c464786cd081a334a024c01d0fb21f6c0fe87dd0c6201240f980db2eee2bd48428afd076a64344a38903011e2bfcc41905f0eea337c15986e315bd023e3ec81f30092036c57a83b5003a1624047409b9a2a507a047c7d90fba1f343ed859f0f9e18942568962809300743ec87db03fa1f7431887cd011e036c02485c10a961acc365809b0b9264342b98c09128e0b24bfe404981b6023c3ec87db03fa1f7431886b300920b245bf923916f1012625386cb2f360124489876520ee4a345668b7e811f4a9c1df82650fb21f6c0fe86cb003a1f7431887a92eee023c2e4854b06f229cc069c5c1129d023e35982651876129c01a95df03b6245c4498ccb27424aaa01ac63310320a3a00ec03501a6023c1da801c807b15f410087110079023e3ec87db03fa034c36580350f9a55143ee86310d62129c22c857f009a277c4518903322a577cbcd822d053a023c14982672c110a762bf845913be1ac43658453147632f43888b2681a71f643ed87dd0f9a18c469280d303f900d63e687d90fb607f43ee8631006a3494069ccd3191e1b3447c40358fb21f6c0fe86cb0fba18c435884a7060a0e5414e8459325e301c2bf81db11ae229401a843728a6277c24285550b5a549448180a90e32034c0a2979b14760b1c116824504ce543c95b8972860b1f643ed81fd0fba18c425386cb003a07cc58f990d128e252448187f72f3640fc3a688570b5a1a141828d170bce2b6c63643058eea1b8c1598c6c85e3441c87f86eb21d900763ec801d184d088622c822085db1a6c69942e183c215e216fc76f0f560f2c94182172b065eec86d80b3308e1224b8e42db928e22b4afe42d58d724a5214dc17904510a5e14d8fe7052e3fca169c0ff25750abe130802a8553055405b429d88b215fc25398a313bd0a362d284dd06410a2e185990684ff348403a8d5284fb2ea405e8c90847f1b8c9b3423d8d1e4ab211dd55f057508e6128828b0d26255a11ad18d23060c9c8fb4229830202da10ac21522e5089e3bf878111d5054e0a99830810f62ac8a24017844e1f940aa808705da0b8c3f083db07aa1f542a3841b1036005c3528228802f106c00b8f71045325a480d401782aa141427f859d27b21eb4b9a816f002e60c2113c7db0fca06041ef858d0f5a25a41ea892e80d701ac8a94223827e0b52110d36f2702536210fcb9512862e741ca88d70e3908766b3932b3021044e2e685d50225082e1da8c10840f0694b3c42058b0662720fbd1bf23be0a6480441e588ae1e9c12594ad0db2241a07bc0f715c9078e597951883970ed43c541c38ef220820abc6cd079905063ef82de826b1d046b441338eee055a08bc717184504361e085d68033024c00c401184d2004207ec7a51e7103e63c985de81eb05b401540ed831a34140cb40e78b3e2cca071cd5900ea349a06dc70f0039036669d916881af) (ReplayFast.packedGroup 6 0x5461045cb802a2ed22e2c015139516fe00a89c68b73005469145a5802a30a22cbc01519b5163600a8d188b1700545fc4589802a33522b9c01516f5154600a8be08a9f005469b454d802a35122a0c015186914de00a8ce48a6300546b0451d802a2e92286c0151ad9141e00a8c788a0b00545c94501802a321227fc01516d513d600a8ba889db005467a44e1802a33f226dc01518a5136600a8d6489ab005467b44bf802a354225ac0151911125600a8ba2891f00546484465802a35aa229c0151689113e00a8978888f00544ba4445802a312a21bc01518dd10d600a8d26885b005468f442b802a3572211c0151579103e00a8c00881b00545e64403802a2f5a1ffc01515dd0fbe00a8bf287db005457043cf802a2c821e6c015162d0f2e00a8b00877b005459543a3802a2bda1cbc01516710e4e00a8b3c871300546884373802a2e621b8c01519010dbe00a8bea869f00546774349802a30f21a3c01519a10d0600a8cbe85c3005466642b5802a331a156c01519350aa600a8bc884d700545884257802a30620f4c01518c1056e00a8a10823700543ac40d581aa4ec200ec26b0039032e8a38563202901f6065885d023615d4c139083018a031c0c6807d00f6008410c892102b5054609784cb0af25764170414d91fe031c26585408197046caaf8575019605441f0814d06ee056e981818c82a30b8c9bf40cb8196054408d955f0aea4a6c156801f031a052449081248197005408d955f0195054600a811b2abe4dfc065d095060e064a056c44f02b501c608c80710dbe1f5434f859f015a0ba4bbe917b2d1205fc59940ad830a0f7cc64407183d21f241bb875522d20f5c17481190faa1f8415498c922fa02b430c807102a2429405b4071802a095c0f481810b1a167c03840ad85d20aa4c6486a706ee07a43e4875522d204643ea87e10d7e099438182b519e2032c05b818106820d5c32f80ad0c260fb4315434199e21bf418986e71ece3a24a508f9e85531d5408c87c90faa05fcb4480e6854f0d2cbbe82a682a30544154430b861661da19ec5070b7908d611a904c81471bdc37f80a28673115c4034335866a0ce47b1826b1ea50ce6139826f22f10cd68c391cf04da3dd2198cf3b1e821bac79b432f830e05e42bb432d802a1632187c4d52fa101762be852300b90786354869d08c61184c7d867903c2134c1fd42d3829e0b4a157c30f055e0e9217fc4b128d205c42b082fe83b307644164279848e212c6b9827883b3077c35b874904920e9c17a887b10f24ee4425886319064f9c24a81d9065a10dc11590988633130c3b085e728b613b2182c7a3251a5294430403f807e42447e381ab22690b9e89b86fb24150b7e16f982684ab1d7c12a42dd87e607ca12cc25931f500563ee801485a71db42fc429d8d961a6437642999ede3dcc90242558c760952043c087226503f6b06858f03ee03f2147c6330c760a3c25f429786023cbc94182170a3a029a149d44f182507ce0f9896522b2137481c427f9f0a50dc7dd427b8b1e132c66b859331fa0752110c74b289108761da821582ce286a100c37706021ddc1df984a83ef1cec185810f0c2107ce4b284db09c240f20edc02b04d240c2070c0e12e5e452a09ac58725e503be22780ef00dd03f63bc859681bf44ac89b40db88020d92047c6cf19cd01e6c1689ac80e70a5c0fb404b820632640258fc0809b114422787848093477c7f981a3225d00fe7fb819f067100d628086a280671f943c2401d853200ca00ac0db0fb6012401f804d002a2ec45d5879700e6007452e894511da00fc3ae80ff0afa12f4a199845175d005602680150af600743a287db0f2e01cc024875d08b2076c60a80ff01fa289c18c846a802b0074026803f002a1f6c3cb80492c8600d461c94c7182901363cb80731e6a01263ed804d10ae00fc00a804d003a01cc03c808f00924a5c58640498b125ddc01f80150f2e01cc00e80df043a012457d40df84022bf2047d777007e00543cb8c15006b0074039875d0fb21b2c9af89471206023c57e979b2bbe0b2401a8364811f01cc399801c80f35ddc01f80150f2e0074039875d00f22ec45d7935f0c823d6a03cc03f003a01cc3cb87d9076a54444a3890300f21b2cbcd95df169a18ccac1821480f301cc00e83b52a22251c01f8be715d6179412489991771013601f801d00e61e5c3ae80ff009a005403c83b52a222514476866d0fb6023cbbb80df160a2ee206fc073003a0ed4a888945116e251c9dc929724fe2bf2047cbd3252e2c7203cc7db00e6007401f80ff009a01e406b9511128e4ee400a8bb115e63094bbb860d187101e604780791825023e00e807326d2251447681350fb63094bbb8c3880f301cc00e87432b0618cc4ad8b66809b1e5c03980df003900fe3cb8073003a1ea4047803f009a1a8c25c807901be215a03cca5d0d8a250a026c073003a23d404780df10ae01e40268c94807f023c1bb82a7022a1f6c00e80730f2e00fc79a89c503ae0ddc15381150fb6024c00e80730eba215c07f858303c63434360871f128a0b9a047c1f3138a0ddc15380730f6a1f642e097770b124b7c3e783d7124100fe60a80ff0b0600fc0478c1d0b823092105d7cf18250806608820b29cd076e03986cb003a1d7422c8b270b1601344ef8c1112061cca091c57d011d00fe3ae8c691166))))) (q (q (q (ReplayFast.packedGroup 6 0x5204875814d238e14248e580330b561ef451a8167137d027e373821880ab011c02291c32abe3d841df80552dea008c04f83df057a569c41d958f238211cc8e34055808a44841df91bf00aa0114aaf8f610522000402b9423236a582413791ba80ab0674875400ba212481c837800b2341014e029805523be48049238f7d2326493c871826d0f021a02081c045008e304ca6789ce82031944229854d081e123c69a858881bb6434a8881fc8073056401c81c10a9100e608081c1089a112401c817b02fa04f201cc15907be07040df844d0a8e110c2248451085204041eb83e707ba1e4c01c810b05220654aaf8fa50b3e415c0d48fb91f3a156c08180dd23f6088c87c419585a613a4176410b807206240e0854707ba0f5c3c9878d0886114404281012d120654169810b0d3662120cac0851f56107cc42869d2e6a1bea01cc1c10202167c1ee83d70382151c1ef83e70202114422684490fc206543a88d4b074e154c63d83b500710e9e7bc847324450656196819482030704080439798260fbc1d383968c8f0624b9a464581ae1c722eec5dd254518ae4a9847b08de3cea304c671103514fe0de81bf00dd0fd62e183f484bb56a4bd997cf042e0c3412e8c3287074bd48ba83828a3f1aa401280292f4e182412045198d3a1aa43bc851f0a3214fc9f6942f1a8116ee32b865c850f453c14391508717584c1c5832c8b5344dc7ed90f48b4f1b54afe452f8c9219140fe40d38f5a0de406944f792ba3fb2274d92d0185117e1ef9138878f12ec3b2822086c70c043b683812b0a0a9e153836280e301c44e2437f8522512c47f943723fa0c5a18fd2e10c8e620a13dc5252fc212ec55284e884f31c643899340846701dc2fb4219906a1a92018c8cb006105261d385de80ef01dc28e850d076e4ca44a388531a7217ba03bc51d0ee60f043d586e700ee08641bb97290c2621a449481190cbe0524b63885c8433152c1d3827880ef0f043eb823300ee152c373821904f101de42e86310f560ddc33f85ed0ee65ca4093885d0f560ddc33f8f2f00ee075c4e2407789720b24359845f00ee18cc424884d3176230448f84091406315427b423384661b9c13cc01d0bbd08ce36782c90f4e08cc2a585310bce0ec4aed827910f508ce3b983c110d2197c4e242198762576c43d885331f217ba0a5c7d5003b4a9c1e38309290e1eac3e894fb26aa0e7404494a30d5209840b4802b029600741ed831118623fa418f852f2d8e5c7411994590431052e1e3830904f500763eb92c5065a1f44a7d826126aa05a41e387d7294600ac354839d01120c24962872d290e1dcc00e8fe9063e0f84b73962b029605e40df96c72e3a0fc455a862b27d2562c37d823521b2152c442926c803b00743e894fb04c24d540b483c70fae528c01586a9073a022418492c50e5a521c1be837f07ba3efc2d396e710fe0d34b63971d2ed20fc494f881b3062065cb2b86fb0b52451c81d911915b9169e3e883dd078e1f5c9628fd30676169c32d881a8b4f0c241e387d7258a521c36c401d8fa253ec130935502d20f1c3eb94a300561aa41ce808906121cb4a4381b507c20df41bf8fbf003a1a3419d96e702620d34b63971d2ed20fc494f85bb1fde3fac7ef8ff50b4e18742a745bb878e068c2dd91da8d1b0c243e892c5078e1f5ca43881b0db2196e39b82c90ead16ee3e887d70b4e206a00ec1b52406196c8c796e702620d34b63971d15665da41f88145253e0074803902b1fba405c7f284310b7500760d192192322493400e91bc8cb747740d18ff0848f091c6d3868c874b05c4196427b84b650dc1d241d58d2e1a5434995830cb65f3a097c16f099613f40ea8570804f0efc13d401f804e007c09790048aa7438c2a943c58df657520c3c187030a0f148f98f82878b0f9c0c3817925e6061437d879907ba0f121f3c1bf03820f9a2a9d1df220a48047898f7c87cf151c3f08185030e1c54af183e6883b1d4c2a643e78aa63e0a1e2d21124fa49cc91891151f2647c43758f12827b167c7c14031827a00c41e2425b84b65202178c41d07cd08a638a822883533ee47ce86eb05e206a47e181a71f5d06a60d581a921190bc67ce8fb90dd6266c17842d78042009416b45698ad2187a00ac0152db109f600a827c88ff005423f40e3802a038a02cc01500b1025600a809481db0054076477f802a4272301c0150c051df600a885a8eeb005440f4767802a24123afc015102d07be00a81ee875300541d44337802a0cda3acc01520f119c600a86708eaf00546c641cf802a073a3aac01522591d4e00a8a568e9b0054c7a4749802a42523a0c01523c11cee00a90448e6f00548cc4733802a341238fc01518851c7600a97788e2f0054b304711802a5842387c0151c4d1c3600a978e8df700549d546d9802a1e52362c01527b51b0600a93e48d7b00544f546b7802a26ba353c01513651a9600a87e68d3f00546974699802a2aba347c01513cd1a1600a8ad68cf300544c6466b802a2942331c0151499194e00a8ab88ca300546ac464f802a2b4a321c015132118f600a8a148c7300545c44627802a2e7a312c015169d185e00a8b808c230054517460d802a302a305c01518cd181600a8bbc8bfb00546aa45f7802a2d022f7c015191917b600a8cf88bbf005462745db802a34f22ebc0151a0d175600a8a768b9b) (q (ReplayFast.packedGroup 6 0xb6411c8183025d028600587d70bb61dc42ca9497092a132c25a80bd31fa12b424d990e8017042c24a80a108ca13543b2800b03fe02cc1dc80a2816713540508465021612543b2800b03fe02cc9aa80a381461112059c10b092a028423284d50eca0edc05985db001607fc0ae80fb088a4b1421684c323fe12d207dc6d72646250c5ce81c507c60b1cb3d858a81670284232810b092a13543b280b3085a4b14222800b03fe028e051892a8167042c24a80a108ca1b5c26a932d12864cec48740a1821612541e084b50fae13543e88775003a11142a3837e8017028423283c10fae13543e8877503fa04342c58773021602cc216800b06be24ec1ee85470595002e18484450e520f043eb85db09aa12d43e887750f56042c24a837f017a0ec401c82c32bc6002c062892f03d63f2c2b190bb240502ce3a284d50fae176c3b987a501f60bcc05984b481f7130c3b0836706be049c1b484f9118a2742059c7d70bb613543a2831908561b84c1b80fb2ed9028605084d50eca042c24a81170686111417083632d8607bc4a288c10165045e05084d5021612542c581170292111208bc1590142186c1dc973112224d54a7d81170d2e097c390930d01020df417541598b16028430d810b092a135425f8149088a0ee4b98891129f60e4c3ac866f22e20edc0ef919482931d943d196c305ea25144fe82e0814310ac3bb80a106020ddc15388688143162c050810b092a0edc26a842b0eee045c2228215085a1d9417a8ab702c6057c0ae9429128a230445b8947115a1b5c3d1865308460b8425d874b044213142f5800f11360f5c0a485db0b0e1f8c0ac819103de134cbef89a91c7905661f5857682934afca56993307ee1052050c42b0eee045c22284d50eca042c24a82f5156e058c0af83b72852251436b87a30ca6108c17084bb0e96088426285eb1cd61fc4422954f014239fc1ef8e32822f0ee4184893b26a9042e26a83bf0216162c08b84650eca052422283b502b206342159683072651d418e418d876a162c9a38943173a0c741c982d9047608e20acc11708ca052422283b509aa07fc10b842b148212d20a6c17b0e9105269b684d5022e1194085858b085a08749538444822f042c2c583bf0fae1f4400e844505ea1e9c0fe87450dca26dc08b842b2506085cbc282df1346008ea30802300521ca4b1486972f95045e25a84d50eea0a7c170410b821617c4232410b896a080426a842b0e5a11141da837706020efc52081ff12420cfa07dc4090c66551c462885481671c0425a40a3817a12d204cd1492002068c90d406b8306209200bc10902221cac1ae8253119100161ea806b0e121f843f2881b000a1ed417482e305de0f7c67d80991596045c00b859d1049026603587e5258a0cb2035c7090fc21f9440d800505d20b8c17783d507be02648cb880f00d61ccc076801701ae0732035c2e3000a035c04c87090fc21f9440d8f7101461bfc37b83db05d20b8c1ea83df12fe01ac19685470aca159c209826303a202cc502409987aa0f7c03e87090fc21f9440d82e905de0f7c04c832d0df61b74565810b0326005c37f814881331f9417482e305de0f541ef87ad0dee1bfc29d809901da064c2af8061125d001617187e107aa0f7c07d87d50fca206c3a98005065a64a4001849282931cd404c40058dfe0ba437b82ef0f5a026426583d505c60f7c00281490319001637f82ef05c61eb406286f707aa1f543f0881b0ea60f7c0a68413000a159c249414d82de05c437f82e90dee0bbc3d680990e0a1c241ed87e110361f5417183df03a6098c0e8931f0e3a00a4c0d80cb2ef6005c076861512ee56c4919414980c2117a085c2e907be554408540fb8faa1f843f2854710360b8c1ea83df0f9e03ec19687ad0e121bdc37f853b0b3e01ac81381a322d904f63ae87650bd9047e3a5834682171ab40c94103a46a0e6412483ec814350a44a388530dae0bd4c6d8ab680ab01542fb4065a3463ff4191816a80af1b9c4b340558292152a029c32309ba047a01ac6e70d49002e3b9830e800f050c0a3916c800750dc03e4001800e0154032810b000247f41aa83e080030154000810b056e5bd403283e08003042c02a82b7000e0d6c000801f006a609c10b8353004602741578103076a1a12000c055042e0834003835b056e0a4408580652abe000c0008057008e5df40298023013a109c8f2906f1f0e481c7cb95a50016099418990c880a7001c01a8055042e011c06196f500fe01ec2129507221206748b0403580aa085c15b8047247600d4212842700fe5f2201ac055042e011c15b923b25ea3b5c00382b9021600d429080652abe143c351813d00460284b80958f224a014a09ed2372abe3df4b8184732481042e02a834d000d00d602a8007006a0d541a9834d06b6042cb16813d0a1245dc4d188fe827b001c0238eef20de481c09e898b07f504f6023955f1f0e001c0a780550006015cad28325234208c41a28c970c1e499423992508217001c01a962d00aa001c1a6920f2abe3e4403291ef06aa00d4001800100ae41d4ad28325235658ac1329609052250dc8fe8e6f222100d60498055000e011c1aa8353069a0d6c01a810b11fe085cb1791771e16184a01ac0931dde499c24480352fa1042e2848f0b0a25015602a91fd008a448402a80472386001ca1b941511fe) (ReplayFast.packedGroup 6 0x175c25080ff2e1e48f2062c4370bae128431c83b1017a0314b96923c818b523c8d680c5200504ee8b7891281df16e409d80ef0a6104ee09d85ee830f1b242f381670d6211642538b2511aa228c4818a3b29926454bcd86ed0496093c31f960882771b242f3801d0bbe16e40b386b108b2041428e86e50fae18c489f8b25033a235416388ad15b60f0c0a882e50bed03be00e85df0ede1b842f782b311aa53a469640918b0216e2046c3070a3900062ba81c107be012c0008b6f012247b48ef857507ba48048828187127a156a000c28d218204ec2ba83df23be44140de81c10096110491d842f01de0004aaf832c8003012c000802f011a0354137809081df086c11680ef249d0a362ba924b24820a340c284771ef90a362ba81c124960a342ad432d9e7e069c7be431b923a369218cc2d9101d0bbe3c682bd07f507ae17781ea8623135c247430f8a0a02f42834307a95a17ba181c573160a13fa17cc5b90b020d1a178c1c706761bac0ba4007800e42dc89e42c398ca0b0a176c59f05da0bbe477922485db167c0f542e3ab720efc17142eb8b06095a0a1d55f1e3504fe3a285ca82735f7c0cb4007828604e4003813f1c8e427c1ac9040847b53b414287fb04790a5e92590290356435a0fac26502f607d46fb40ab800a0efc05542898a32046a112cf21218a067c807847b203d07c6501860c83c307c4361866705b20f8426794ec815709443d681fd03a20a5c0b982250156557c4d881e1107a0a22174c26d0f965d9a0fdc76d03fe22bca6f8633069a1c8c0fd42e3860229fa11dd0df047653b2123c43508a6123c27a827d0d660b24123429d853a19ec35983cb100e0fb200ec6e70039011e373804681f71b9c07d40dd8dce0372005c5bb00150016002800a85c31b9c297407180e2002a0eac1d500150b7ec34800a815b1b9c05642d58dce276a026c6e700990b4e37382de82271b9c08942898512002a165c6e7060d0b0617c800a857b1b9c3bf42b98636002a112c22500150ade54c800a855f5c8400542a78cca002a108c21100150a7e30c800a852f4e2c00542718dce1d32136c6e70e91099e37395e284c71b9c188425f8dce30c212cc303001509069de800a846b1b9c27242318836002a114c6e71465088e37387168443574c005421f99fe002a10cc7d5001508564ca800a841b627c00541fd8a7a002a0fcc6e70ced07de32b800a83df198400541df8fc2002a0e9c7030015074636f800a839b1b6c00541738d7e002a0a9c6bb001502ce3f2800a81571c2c005407784d60f3c1f684530d9e43c2024c7e50016054c1b481d102e6065cb448acb29f61aa403f816902e21a0ca51814b21e6170c2ee87790e7e074c02480ab039a01dc0598afe83a75f6c1a6919d03b502ae29080490eba52e40e94049809234a427a80150155074e52e800a83a329b40b9c835074905661c092c502b21f8c39b935502fa05e4312823506125e24499891082b31f8434183e103a205c49b5817302b20c4409241d187c21f8c3f094a30612521c1cf9767062205a439b81250c4a0e9411a400d8a5600320e6c07715bd067622d8a032d2615620cac0c72536557c11c418da03e4dd48b24175949e404a0acc3df253a11f20a8c4a1092105360bc8228824714ac0914149876a087a047c6b1011d04d60498296803f1de400f412f899a0bc208bc1f7018104361db89f881931eb437d4047895a49cc91f819d0346115c24888a90016229c48986b1034243448868109203e508403d971d24c6011caaf8f8b005e5b9c936842f028a0324a1b8291284647a477c8ef52522099c10486ec8217116436b935912864cec2aa87190e260b5207ad2ef048102ce14888e4814707e409840198ac60062050d4a307ca4d440b480f480475a0cbc29283042e268c371802280231f4440d400b802207f425a800b085a02842ed839105c100463e884650022111405085db00163cd42164011803a02842ed800b085a1194008839511ae028c05983a08147028c23240b382ba2c92051c0a10bb6002c2168011092a0e549be94ad0969028625a87d708ca1f8c0fe875d001610b4c7b894326760284222986705c102863eb84650fc607f43ae800b085a1e9405080dd128e214c18483b92e6253ec9538393048a125436b84b52f5e116c05e94b71b624404138880881431f5c2328011876e4a9c24a400b80160044059858f014212540b880a28143002c2e0858b016602842328011096a1b542c78171088a03ec2e4839281f70efc16c814d047102ce0058011096a163c2ed80a10166126c23283a106721252059c0a108ca002c00884b50daa163c2ed8445016612541da85c10b1638741c980fb128e22b49ee80b504a20efc16c973905821d2434e864681f71e6c23240b3801600442c780a2802312d405084650022125405984450e0e05d41dc88e4816712d40088495017a002c2e0858b0142119417a80b301f6057409a40fb84960edc55b88270eba321a059c00b0b82162c17a84b50022125405e84cb0bb602cc2bc815d13ed02ce3d686950d3a12b4028849b2041028e2ed8445096a02842328ce90f35004600585c10b16028423284b501460e8422283b51c3a0e4c265857908c61a743bc83bf2d06054412c80108147002c2e0858b0142119425a86d501460e4c0b885c90889028e00585c1077e))) (q (ReplayFast.packedGroup 6 0x60c5368017006653ec130810907725cc418494770142014ca4094a30056177427786970e5a01bc1ce80b3009e03a41f0834d186608d41b4818302fe1cfc2d1872d07725cc4001814b023608cc024861507ca3f8402a912723b25f8c82a803123b5015612381172a95013e01983b906125cc43d79477294602cca7d80a102260984134804f00c2065a027d7310e6100ceb9880330e620ee4a5194fb04c25cc495380a104d201f2019c033254e1cb41dc9731000653ec0c18181294601bc04294810132464c7be906b04e60c9c1ff4033802e052c962859d0772000c4bf881a802f5cc439689112c560e041dc830900061ebca3b94a329f60e74130962d019a005c1ef817b066a0ffa001c7af075e4a9c02797310612528c9aa94fb073a09840018f451222005e3b683810212028407e812d04d2028c9474003875e013c001814b00ee00cc00b81ea806753ec13086a926aa0ebca5183092e62013c953810901421de402a81db00660f6c07e4055875e528ca7d826126aa042401583e500a900ce1d792a7009e5cc49aa80a129460424a7d826107c200cc03b8003029609b413485dd00561cb403786a90d2e0fc47bd841903ce01ac0e9805680d703cc035881a8143039443f80ac80ab53ec1d794a304c24d54084802b073a013c001814b07d2028402a8035000a0a7c1f082430c0e112c1a6867480ab4d54b98804f254e0ebc3d780550ba20394056c00507c102861d794a329f609849aa810900560fa402780031dc601f63d7807c810b052c00b407d80c20e940cb4077a6aa4a9ca1b40759f8a3f3a037cfbf2ece0f82027c00300664d540be81bd258a1cb4b9892a72c4a0c241d794a307ba0f7c027806f0db20a5a037c3af07ba0c249aa81bd031e052c0018075006a53ec0df83df2a0e01dc037823127d101de0428237095e0a7a027c17902f607d46fb8933009e257a03ac033037a4b14396973126aa05ec18483df254e0ebc0a58f4512221db40ac95072c560a041db874f1bee01d2019d2c50006031a00bd2c50b39000e0e080b3002e01dc95383af00fa000c01990530fc607acb9894a302da02b407283090e5a53ec02a877904d203f47df86970a2a028402bc6150235000e02b83af00ee07ac953800280af1f8cb9883af00ee01f400b92a72dc20c24285872d2946012407e4017875e528c00b8077254e0f7403e816d00ae07ac43f8109069a0e746194057875e000a00bc1c1075e005c18498a0802f0ebc0599731254e0f8412f8263059601dc10790ab26aa015c00b80f10e5a04e42f04077a54e0ebc3d781c101660b2c2e1973106124d54341816929460e7401580eb04d203d4030819700ee30ccc0c834d07c101de0758779075e528c18481c1254e01dc07ed64707c101de953935501d6015439f814b01662734a1b82cb09621f8cb9885c703820da4358823300ee03f412a812f076e1362097d2a70c4d03f625883af059203f495481178dd618ec02c818c81fb4a9c0a584f481eb1de4097904e81d702cc16584b102961682072c87f2a0e098c1f040c78296167203dc38107c101561dc85dc80a7163c010404d8c6600842c78591009a014c3f1850d0042163c2c884e1091e4c1caff878e80a718cc6318c9d0f1e127422b84211226332445389f1056202f4204928316f90136319804d0042163c01d404d8d960084319858f00a61d943db8947128a240c47693070fc60132029c6330c161e3c48b891311264a349d098f714ba0d3c36286590bd901363c785ee80770ab40f490fb0f1d009ebf996db0aed00860e080210b0e1704029962d009a02cc01d8acb2fca335c2c9877901fa046c28f9871004e50dc39f87d714da065c11a80eb0bc2148403d834b0132191402a407b87c20ebc83280558e3a01544ff863b072d014e2c380fd19ae164c265954d0511013605980210b0e03f466b97e50b261de42e0812d2c5a00ec08d8197310e147c0b08383009a3e9a01dc021025a164c0128587022e5e9466b84cb0f5a0504314866901ea563a010c0b300f603942c98021018e5d340f583af166605c42c3905b092e085c15587d7139a0f543f183d1022e09fc8d18ffd0456014c0b5817f057e09bc01d821b050a45f4c88830a843708cc38e8781053900ee01d90b303ae07b4119822715f9085e2ec80c78b0e17840728593004a008403d85a3018e07ac1ea87e301660f4408b827f042e250402690ad217e07e210bcffd0dd6459c1e983132fbe0192072c587042e164c01080c301ca17843f190f2842f01ec1df81ea80f7164c01281312fa201ec2c380830bc25d4c05941a38c66531438f419d8bde02f428e40c1822e05f4060415183d2148c3054133a9526424a7840898fae04cc04440ef89421b344568903091a51b4c4140898fae10dc0778857018a165ca27858d0dc2166404440c58fae0314099c0ef0266206c077961d0df61284366845b02ce4e6446a88d926b622b49bc88dd295205442d98573016a068c4be826b29921c6c70241339036059c0f484bd0afa155c9ad88dd094e5042062c8570ee203bc00e87d701fe175c1e080c5292e067410d813305421632099c2170fea5da41868133062e64ac48e421b8ee2525c21b84a11006140c25b9283136e163439283ce833b00741e084370bae128442b80ef033a46b44019217096e26dc3af419d886e) (q (ReplayFast.packedGroup 6 0x642056d19f1c3e0efc47f40a3813200e48c487ad014602b405f85bd01cd02fe05680992586028c01c91890d561e642cf911d0aea0f548d340ad81324b0c0b780c32dc2026496180a3007246243cc859f05da099c4a083d51f763d24375884e8147151c04cc5c300410226147854080fb219496440778e9e64c2037c40305526024302406d817e06ba023c4bd0afa18b2018c40908224a0c15a402d891e00b401884e10b4610742c48523185e161432883810ed21362018c5a309c2123c24d80250a1a149c20e85890b0a16b426c82b911c100b62d18547091e138429080250f1a1e4c2d1841d0b12161461784d9042a1942012c01100460094016848f0b46167c11484e10a461622016c0230b46004401a8011005a10d422c802309b61ac43b5848f29d2061c08288d509b213d437180ee805b008c2d1970f0022008c01285a3006a1dac26d802d0b82123c2d181b5006a0e0425386b1083a162403b85b30062238a016c011004600942d180350ed600b4023806d0ad2158420e85fe80db011c0088023004a00b42d180350ed60e0426585c1002216242bb857b091e11fc3bd87ad004a008c25385a30c9e1a1426d86b100ee01f450182c700da01ba03ec48f08ae2454489889f114e12149ee80a9016a09f416c823c80ef123c22b847f0d62114c080874f0ed24c0426c863322de428a037d143244e47d48e981b7037214a4a06406d8022103c2c4848f0046129c2d1864f0d0a1ac438e803111c616b42d9852d0a5206e402e806101da557c7ca84df0646055c0cd90f480bb421ca0685a8808f00440118025005a11fc24785630046129c01280110b4600d41c082e70ef6193c342841d0b12459493681b70372011c29483d5281a47a2016c5a3006a1dac1c084cb0f5a129cbfd806d00c200b402e857901960c8c2e0840e80bb187c20783232455009601185a3002200d401280230022136c0da8521094e168c358848f08fe10742c484570b6e238c451890300de5cfc242878f14060fcc3198f8f08a62b6c1378012804b008c2d1801109b6009402e80770f5a17043cc82bd01f21e7403b84cb0f5a28142e0840f05ea150c2a285a3094e1ac4b87904b05d20f541df8655201a13d424781e513ee06646fe40778b1214842538435236e123a02ec0230b46004401a40258046168c2a380110046168c15e87990f3a138425386b10b124b0c02e8267086a168c5988589083a1db427080250a920de40aa814f081e412c185874b2c6e0fccc5688b911465cfc24740258f5a168c598876d089201dc20785e3209658dc01297d1061501de22184490b12168c20e876d09c2148408c89c5022a075c0f18651286a13642c2848e80df228c3288ba1091d00c645688a3295a081495c84f50ca202a41624023802211fc008854d09b61ac40118053086a059c2c480153186235446c88a3115a4de435084f5091e12744c38a1905620fcc3288409250613642f38adb08a6524c1df806e8047004427084db0f4e193c34286b100460ebc1df84f5049600c4247827d08ae27c445488b1173a4a443fc85e90bd61c6ca5b82a5270a553c0b1815f30c900c612587a70d0e123a011c01109c2136c01880770f5a123c22b849d00fa0ac445389130fc61434259831109b2194409a802280fb1024208928309b101de00884e109b610d422c816725e2234c45b80110d6201bc3f181190b12143408a801518d101be46c937909b6103c03784530e3a5232037c1c111a623b446a89032d061f8c28684d90e8a34aa027d457147500c63d384f504960ec4358848f04fa115c24e89f111524a4476694151b61004635880110fae00c403b804f0a8214dc3d383c10fa218c4b87850708ae12cc2a78099061e14144f8824b07621174454404f802201dc037804e80ef1b3c36686c90a0213fc3e88098809f1f5c01880112312173406d840107821f442ef970f0c1a149c05e923d009e407447f90ce80df1f5c018801107825c3c03791890d621f442f889b700fa115c04c80a1011213b403b83cc81431e9c2f685f7214e14c204cc5f100460b4a044c329096602241f7802306dd02262938745139218ccac18397244d01f63d3860b0bde18141e582f50e8a04a4278837100461402037c77323121f442f8806f0c1613fc2f783b107f101be3e891890d62115c03786170c4a14743a285270ec212cc4e48229247a189c31987c3009e0accc5d88c309f5013e0d081a70356458c885972f203900463eb807d0022036c28283c10fa21474044859510ba15cc150862680235c3c024807d0f561ac436780110a821834a5688a9114e0f043e8933b1226177ca3886ed09ae443c1d186330692304cc5d86c30dc2217428880512c3609d459285a480230044b8780490d620f043e8806f009e17bc2ca885d03d20a84280408588ae116421b407d880224242ca87d1018901de09d910e80df0ec476681e480470efc011406b845e2f7202bc7ad07020d4419e80c107c101562c082a8809f0224306402980520b5a024c4a704e100ce09e98f6806300442538218802f4d5400b83b90062528c0e081690d0600aca7d830928ee4b140a580330b8603d42d04033a90207aa018c0310296005c1dc94fb258a167412d81ea802f005c018c1c1258a05f41dc800302960f1200bc72d006602cc00b962d0596065a00bd73102fe) (ReplayFast.packedGroup 6 0x1fe00e86fb0fc601643a0834680cf00b400e85830b0200ac03384030e9601660e082d90fc60efcb4182f9016608ec1f0983500b1019e01685810b0600ac033815d0f5a014c01080550ada07f404c807f0c16022c43d89472799022e2c1802b03820b6400e857b114622b44f880b5033e08f4054817f05ba269203fc109076a057400e951b128e250c4568b9d00fe18141e38689283d01fe2c1802b03820b6400e857b093a27c415880b5033e13cc11e916302fe0b540f940678b4a1eb402980210c1a17342b681fd0fc65a0c14985de805b057401385830b0200ac01780cd0b4a18341b2805308ae17343b2802d0d2100be2c1802b003a00bc02980550e1e00fc06b86250c2e0f1ca8d8689013500fe38787a7003a092c01f840d0c0a1d9408684570d222adc4a1847511a101562c1802b004602ca01fc3b107c64de44a582f5156e04343ae87e30bd900be2c1802b0b02007400a863908060bd455b87e30eba0be2013c01d004e215c02a857304ae07a417a810508ea04ca016c49d0165009e00e802700a600a607485730552095c1e482ac804f00ac1758573055224fc0f4401d804e1f8cb98801d138a5dbc0eb87670e1a02cc01286cb0052125c47586410122088a014c02703821f8cb98801d0af60ddc05980250d965dbc3b386b50e1a27140eb811902420c042d183130052019c1d783bf07760d1c2dc85df09321472014c6b50e1a064cc9590bd1e3210144b8829922360b84ae886ee804f1bec00ec029016600a4026802d004e00a42bd81c1032e064c00e802f00fe0f6c01f407fb01a42ba017c01d0af600a4a6280530f9207040cb80c3080e10fc0c9807f28423e94214809904ca0da462f803f00ea4ba406c802f011611dc06a912881b33d446e386eb1e9500fe01480530f920f5416c80d8803b00a42bd81c10326531402987c9032e030c203807f28423c6404c85a30626043c1ea83db003a05d4094803e821f15ec01494c500a61f240e081970186101c21f819300fe50847d28f19085202642d1831304ca603437e81bb105e4e8c097810f1e3a11dc7fd412f833e102c198410f837620c44368833021e419c7f781298f0237b2087c22b1aee0dd479187811e51030e014857b0382064c04c85a31ff23a0c3158043026e030ca11980d1eca0e3c4ce8298818718ac0cf857b044a11bc4ac40278af600a40168053009a53143e481c12abe04640bf80271f4500b62e38020805317042bd802d0052030a016c02d0af617042a380f9021e06141ef917d01e100b62bd92c903be0e1485984fd015a04841c2851700561eb40498791099601840788333065e5c3c67084a707aa0c640e34009801200b208bc00905dd044e004841c81f7002407d409f8012027a01ac00900690446004925482030024080410f80120a6a00ac00900290426004847e81c7002407140fd80121df207cc0090f9d02de00480b681eb002438e40f380122732078c0092e6903be00486c081db002432840eb8012166a074c0090b11039e004850c81cb002427a40db80121382066c00909b5032e00484d8818f002424740c58012114a05fc00908690296004840e81471eb4393872f099617e2041c26f20e1020613283132b06083431994f71996359c6024065877e0b7a015c0a300120c84a5d81df005615342eb83b500ca154417a81cb324d019601585d702ce020c4e281d713d100ae032881b0056020c2fa808106f60292015c0810f5a020c05f80650d5e206c19083850e8e0ff44e190b30c6e1db44948119097213440eb8115091600ac30080af11e222ec275857b03265df41eb9728818702b427e40bf80ca029619080090102028c04185e50a9a14dc2a886cb078d020600480a3014a1704040854d076a154405180bf2bb60ef205fc0a3010617540ec83bc8103002440d838103be17043b584cb017e02041df80fb003e0a2c31785768103028c1c38080817f206c19085c1017e141c04183fd0af6077c3578381014617944c3849d2e1e228444e889305ee54640eb82850312062c03d904b077e2d1a05fc81b03be028c1c382d9010102b6004859e8147005c2a0409d8eda0e041df81e0812f0c7484940838d3e0024041854d002e206c1908541012e17042eb816729fa602428340978eda077c08c812106f20ddc00381310ed20b8a041c00901060efc2a880170a82153403286cb10360e043b681e10b920ef2041c01700ca020600485410a9a141c187879b128e22b44f8406583be206a031c2ff0581002600482188097020c04081f880730f5c025401d8636508c18b40118492092c1f64009803a0042003d1890146001c2e1859a800f00e405680bf07a20f5400380091d4a3b147488e471c0e1be4115819f1b86557ca1b8d9505223dc41378e9a801300e405f83d101464624056800707aa148404e8009006a027ca4c8065032e018c7c140658b463ff47dd91a3166605fc032816b07a608ac07b909e801300e4599877b0fc61e343c985350012030c04b801702ed030e82d8b33057e065c0a6847b0be500267fe8fbb0456468c59981830302174c15f806502d609bc004409daabe02740c9809f05961e6488e91a6813b557c04e801702ee26d4088810f013e0b2c17740bf815a028c01c80170aea07aca109423013a557c16185cf136902b601c91892dc25df405685bd013e)))) (q (q (ReplayFast.packedGroup 6 0x3c1ff86b7075a0fbc44096830c4a53c43e382fb05fa07742ae400f876a58fc4a4882902ce010c4a1933b098e2e742d1874505ea0874a0f83e30396529c33e824f049a13240ad800e8087010c02081b2801f58fc4a48829128a23b44a38903115a1d7436587ef001e1fb446688231136204420b82b100b2016c255805f02561bc4141899d035901661ec806c809b00b431d864b0c9a004c1da963f12862e744a288ed128e240c00f875d013e00d40e085a3079e100c331866b0b1a1d14b41863907c605740c981912d12023c1ec962d0077057431981c1125e25bc2e183d507a2171c74486eb01bd00b600983b52c7e251c4818035007600b43c78436805b01343a0803500260ed4033803b2c7e250c5ce933b0eba059c0378167076a00d4a0f83e30d1600b402c8a708077014cb1f894511da251c481878f0c164c1c01d406780260ed4b1f89471206007c3c783ca809b004c1da963f12864cec4a288ed003e00d4026826b260e0f340298051b1860f3a026c013076a58fc4a288ed006a012c029803b009a4f5498394c5069d012e00e8013076a3ccc42b976f27aa0e22009c01f002e1b2c01a83a314ba2514476801304ae012c98385cd00a6019a025c6330c8253141a44013806a005c00f813f03820e8c0258a5d128a23b44a3890310a617142df875d0d96168c02883d5077e0d9400986330c9a01d403483d10cfa1bc424b84f71e9242bc2e18fd680eb192c3268633074601441df8365027e172c52e89491052251447685c50b7e1d740e085a3059a1bac1ec83f500ea0eac441880100fe0db4141407f8b7e5d840d880bd0c1901d61e8808680270e8c0e0804b00a20efc1b2813f0b9629744a389030b8a16fc3ae86cb0f46168c4c789ff06d60db403f82cd00ea5b8c21c971b12d6221c1d58013311611dc2348f4712165a2414a8fc880eb19ec37488070c19014609f85c50b7e1d7402882c705b20d9403a807f8d62439a03ac2c714ba251447689471206214c2e285bf0eba1b2c0e085a30c9a01a433e86f109ee454c2e183db229e1e0489a4069a96e1832028ca5d128a23b43ae86cb0382168c1f083692142047421e864d051e014489391df09ee171c8ec40518c9a07042d182cd0dd60f648a685c722a5012e1d780d714160b6411d968306922e0c1f081ff182604fcbe1401f802e00d42d186b3003e0ebc1da83b7011229744a38945120601a4b7182c711da59ec16780350b46007c1db8017076a022409f875d0f06172c08e836b0b8a16fc06b83af12d6211412b8a5d128e240c47d89430b9604fc2d18089023a0dac35986cb260e1734029821300fe304cbd186210392080a00fc6b30eba005c04f86cb006a58fc4a389451286240c4768b9d00a21d0c03a808521ce5b8c08e89ff14c24c1c11582cf0872148402583692bb6007a025c6a70d6e2aaa00fc1c10b4616fc2e283650b9a26841df9155050e084c00f804b0249021603a8017006a18ec3198085051e11b4312958307dd0216b1f894710a634e4306846d0c0901d602887432c7e251447689471206214c42586b30eba1b2c01a81c10b4601d44fa82c914c2243437882a30c6619340ff849709ee0ddc08c892107aa42bc7158fd70386001a03ac051002e027c01a83130e8658fc4a288ed116e251c45686b30d9607041bb89c506020eec03a86430cf20dcc0f686f30c7213f42e080d30b86185c37e84ff04f65f84983849f07ee455a03ac6b3138a075c1bb963f128a23b44a3890310961d7436587a30382168c1df8201188e34ac2408699058e304c37890e70492193427b82771c6635ca028d63f128e240c3598265002e00d40e0807500a215cc1bb8201077e0f8483982b480ff100c2e485a480eb58fc4a388531a7207a2033c5df0b4a43c412b40658b72100c94b83ce80ab052431c83e3080501461a380e904ae0aa4236826a805f0704029800701e60d94072851d0c4a15cc06b84ff0c2e29743ae8457093a0f1c29289430f7e1a2471e8b9d0336507a016c5730c721474072858121ca13fa013d6830a0218ec31a85ef013a0dc200ac49d0672115c35888a3115a240c24284910de202ecb714001805a00041df80150056160c2b981130df615ec07881e908aa126c403401580020efc1ea8127005a010c2bd81c10fc6064cb448b331d12005402980b3000e0f442e386fd1f3e3a147aa822b093a129401389e325fd009e093802d00020f540e083bf0af6064cb448e89002a014c0598b330b8e3a14375849d075e009c02a875d0e1e4c8c4a288ed260e182a013c015024e07040168001077e15ec0c9968916660f540138199034a02cc2e3804d00e9005600083bf03821f8c17c801510ae095c0b38026802b02140168001077e15ec0c99689075e160400a86390b4a10dc3ae870f005e02f499186910332251c23a8d9f29a50006093802d0af600040e0819302860642000c127005a00742bd802b0df60324089858305d60ed4000857300a204441568029014e1d94103405181e21a5434e846308c2014408383dd125d00062bd80010056044c2c186fb003a0b64b41823b04720ad407e81ff016202bc4a388fb115e188c3198409015a132c3bc851b032a0b7cc8181a8805b0074016806701f60192033c02d00ce01fc0b787ad024e0074010856d03fa00840e082d9077e171c0ca804d05e1) (q (ReplayFast.packedGroup 6 0x640068c132d06001c1b2839526fa0072006c0170df600240158149001a004200ed4ad0c19006637d80090056052400b83a30032001c085836480331bec004802b0292005c1d180192772004400e8c13001b1b440068256803b00041df81d100221d14004875d002e077c002825d125a4a340404019800200443a286fb001200ac0a4875d002e077c002887b126a251c00593693246025c1d78c130d8e097200ac00103be01942d240118002077c0158017001200542ef83b50021005600081df0b71004e260802a802300242ef91af068d003e00482a90c0a2c142a5400b801254449ab85ee801303a40008011018e002c06d8013001e00ac50380cb039a018c00440138026003c01540138002002c06d80c700221eb461780ed02a6281c0658777042a07dc3938241055e5bec30a8f2f2c55002e06380110ef21704029802b0226006408080150016032c00b86d30bce031435c849b014a115c06680f522de2b6c46e887b0025002e000815304b2087c0fb800b2df6607200cc00100221de400c80ab01c90066063801100a600ac24d81130ef252b445488ad113e238c5d080ed0b5a0056000852101fe039c0f7874f2601004ec1785ae8023000405f84bd01de001400b81df019a039c3a1800f005603fc2be80c7317a116c8db88d308d6125c08a8119014a038c17a822129ea032a007c0b30003000400b8024800f0edc00840038b4616d42d681b50af602da000c013000664344a389031caa004c2d18001015a001c001990d128e240c45186cb2e1e0124bcd924124de0b1c1eb9065016e15ec0a880830029000600b8023001e1dac0098003321a251c48188ad1146168c36586b1094e5e6c000970f003a15ec37d87110b06132c2e4824903d20aa44cc87b908ae57f430f8efd04de120c204857707e6006200ec00f003e004c001990d128e240caef8633094e250c5ce88a30d963854290993100ee024c0138015130e172430140018026000cc8689470b460084365826500021bec00a843680030994007801f0026000cc8689471206577c31986cb2f3608b425386b1004613bc4a488290fee251443188ad1146168c3bd970f005216cc2da801d0b060004290843d0c7a056c15481e9035a64c403b82f5295a115c24f815f31021cfc1a08483041214e42fd8147065500a613281b50052004c001990d128e240caef86cb2f3608b425386b112921fdc45688a3036e06e41688859005a269c06895fc805b1a3c35e81e912c2505a014c013000664344a389030d965e6c163801f0046577c1168633094e250c5ce800f0ef60a4419c808f0d1e1af419b81e907c6160c0ae8e152a4a148421e81452622066cc98805d1ff65a2433940238026008c1b284a706721832011c6b1001e008c3a78013000664344a487f7128e240c00f860d05d60c7a011c013000664344a3890306921abc011873b31061832011c00f0ed6000cc8689470dc60acc3064003875e000c1da80d70046173401486cb001e245c4a2936918265a0cac18659210a084a014c01f075e000c01083b50b4a035c01185cd0026168c4499321005200b401a8c130ec600ba01ac003076a00842d280230b9a17042e580d7003e003c3b496832b060d24c908754805f007c1d78003076a035c007801326be251c481802f00f65f3416387550d6607c2017c01326be25243fb81b50c1a128417585b2805b04b426587ad001e150c08b816500ad00a6265800f23ce3ea41ae8253182607ec2a185450a7e059403d4023875e003c277807d002664944a288c10eca003c001876d076a035c1d7801f0f46172c12b934d09761d2c09383611f520bccc1d8c128027004c01540218046005c010860c804f181418e83ca8047005c009802b08b61b2c01182650afe00544ef402380420e8c3598257002600ac250845b100e00841b286cb071a00f446780470ec6091416383af041500860098f350055007e1c0800e80271f8c007401180060ed41b2400f806a168c00780170045003e00b800f0bbe0ed406e8011128e22b42f7819d13e1004600b800f0bbe0ed406e894700260be400b800f0bbe00441da80dd128e22b412882d9006a014c2f789f1056202d411f83a880270044132800f0d9600542f74011802e003c2ef83b50d9617dc3598249002216e406e894712862e740274011801e17dc11980170bbe1b2c2e4854b0402003c00b85df006a014c05085ee801f027c01a81c10b461d7400f8013076a58fc4a389451286214c4768b9d005a18cc326864b0c76003c02980430042113c22383ff012a0f2c3a282f500220fb408194b702ba0b340c9819107b25a24bbe803a8043010c016863b0c96004c1da963f128a23b44a38903115a007c3ae86cb00420a44b41802709021a6415a83ef26ba127cc8082088043010c01a800f00a6001c010802d0c66004c1da963f12862e7400b809f038200bc0148001007e05740c9819100f25a24b1683d500763a240cd85c71f5d00a62ff815d286e00a41f18605081a02f42929024808700d4007805300421eb4016863b0c66004c1da963f128e22b400f8017013e07043e48043003a068c23c856b1e5d010e04a83cb07da02f44f8400f80260ed4b1f89432676007c007804b00a209aa007c02d0c76192c3268013076a58fc4a4882912862e7499d801f006a013497181670086) (ReplayFast.packedGroup 5 0x182c00ac001077e001c0ef8009027a002c01584bb20fe0c1447488b311ba24b4a338787056e0c940a981d5039d0046000800703be002409e87a30016005c01583470bbe17b425d82f520fe2cec298820d0bf90036000800703be18240008011000e003407583dd07ae077c2a38005245e483c8f790d516de08ac07b817920e900460008007001a03ac1ee81bd03be151c00287c92a0e58b40059111245e483c8f7893d20e9003600380ad00020f741eb81bd000a00ac060800d01c200441ae803902fa05ec14b85711ae245f46fb8710802300040088721037a0f5c1ee80c1001a03843d681df000e151c002802b2a0e01841ad8739057601cc0c4856f1ac5004600081bd07ae0f74060800d0f5a06fc00381df000a0d7c1b083fb2a0e018408d85790222054c1538989042224cc1c58614801b028cb95400b8002001c0ef8608800f00043bc8017000e00ac00a80090032002c12b81e9076a43746b3826b128e02ac45694ad0ae5002e00a80090056005c0058b050c19002e000802b002a14ac00c80090eba00343a08779002e002c00383b521ba544439e8947128a250c42988ad116e23b45ce8283320208bc00880ab0e1e0c0c1f1824b0b0652b4ada84870d7a066c05c401180122c140084019800200ac00681df001d0056000800d03be152c3bc8017000e00ac00485df0bde1e6c36a89470b9222b42fb80ab011900362e080068017002400b8001001a002c3a2802b000e0054008877901561c3c00c858303d1005601584a30a661b546b3845712b6251c21895e680230f2c94b860c8017000400681df0bbe0ed40058947128622b45ce831d0bee00ac25180010056077c00285ef060e115c271851d016a07441df94ea801b000400381df0b82152c3ae802b0a661d0419b98f712b6251c21888ad0b4d001e015801100121d7437d8007001a0ed43dd89490fee005429985ad08761cf442b4015802a0044004800d000e1bec00d875d076a1eec4a288b7003a25243fb88ed128e23ec00f8857005614ac9f0866d00d616c200fc983133e580c1008a3c8037004437d800700121d7400683b50f76251445b801d00360114020892a803b121c42b401b80121b5c00a80110eba00ac00683b50f76251447680070df6215c9f0866d00d656d200ac001002200243ae802b001a0ed43dd89490fee250c5ce894511da251c42980070df6005c1898745252e0054331866b02e6215c29593e1320219b42d885ad056e08bc0dc843b0c7201549e086d731b500663ae802b0a66128c00d400d800e005c2d240078df60024008802b0292001c00b802b0b96048c12b40078df600240158149002e))) (q (ReplayFast.packedGroup 4 0xad425484a31f6a50acb664011801200043a18005001e0ddc00683e1000e0464bbe800b03be151c07c81810dea3db4075855f0c260d5c3ad83af0af60454189802b0f761cf44a28949236222dc47687f729ca00dc6348787000616c4219861117b9003e000800b002e001c0ef802b001204f4008800f0026152c20685cb0d6e1a9c154862509760eccb6186d70e7a42844a2822f11820ae4942938907de10c430e96cd038a033c49540138002077c0038009027a002c006801501f215ec00981e8802b000400a800f03be001c004813d0016005c00c85cd06ca1b5c3db894511820ae460987010c1900660008015001e077c008800700120bd400c8617097641fc31382b9128a359c27f4019800200540ef8011000e002409e87a30016003401583b3062a5b0c36b824b128a252485080f9116e1fdc191857b0b5a00dc273846708e209e200ac001001e077c0088007001204f43d1800b001a151c00b802b068e177c2f6851d05ea12ecb618ab7128a2304492934d033238f2007c00103be003c008c741023e152a007c00103be00ac00780010012001c0ef802b00220ab40f480330daa00c416d4011800200440e8800703be002409e87a30016005c0158583160a00642e684bb002a1c6ca42894526d2304c3bb820d28de0d2200cc00705ea) (q (ReplayFast.packedGroup 2 0x1bd47b680eb0abe184c3ad800506ee0f841d7857b031601c401587bb291225142fb88c113520e6a008c0010006077c1a340038002003c00381192efa002c00681df0a8e03e40c086f51eda03ac2af86130eb63cbc1bb86fd000a0f841d7857b062600ac00880090f76251c4a488fb0fee000c2d8815b0c7a) (ReplayFast.packedGroup 1 0x101660024000800703be000c2f680110976003c08c977d001600342a380f90302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38442 : (runProg 6 (evenMask 217) (s38442,get4 s38442 0) p38442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h62 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38442 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R (R Z6998 u47 47) u94 94),(R u1 Z8 1)⟩,⟨Z924,(R Z4572 u106 106),(R Z7702 u47 47),Z924⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5417 u62 62),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2585,Z6214,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z171 68),Z3598,Z7179,(R u68 Z171 68)⟩,⟨Z1115,Z4674,Z1115,Z1115⟩,⟨(R u38 Z1946 38),(R (R Z5741 u62 62) u103 103),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u53 Z2727 53),Z6462,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3799,Z7365,(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5146 u62 62) u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2219,Z5818,Z2219,Z2219⟩,⟨Z2901,Z6666,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z685 78),(R Z4214 u106 106),Z7516,(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5283 u62 62),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u38 Z2353 38),Z5986,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3072,Z6858,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R Z7024 u47 47),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z4600,(R Z7744 u94 94),(R u4 Z978 4)⟩,⟨(R Z1814 u103 103),(R Z5557 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2635,Z6286,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3674,Z7200,(R u65 Z214 65)⟩,⟨Z1153,Z4694,Z1153,Z1153⟩,⟨Z2038,(R Z5762 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2747 117),Z6514,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3833,(R Z7420 u47 47),(R u78 Z472 78)⟩,⟨Z1299,(R Z5170 u62 62),Z1299,Z1299⟩,⟨Z2242,Z5834,Z2242,Z2242⟩,⟨(R u121 Z2930 121),Z6725,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4287,(R Z7549 u47 47),(R u15 Z711 15)⟩,⟨(R Z1497 u94 94),Z5307,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6042,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3102,Z6908,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3500,(R Z7079 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z4634,(R Z7784 u47 47),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z5577,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2677,Z6334,Z2677,Z2677⟩⟩,⟨⟨(R Z328 u79 79),Z3719,(R Z7262 u47 47),(R Z328 u79 79)⟩,⟨Z1179,Z4717,Z1179,Z1179⟩,⟨(R u57 Z2093 57),(R Z5778 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2784 117),(R (R Z6557 u47 47) u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,(R Z7444 u94 94),(R u4 Z561 4)⟩,⟨Z1338,(R Z5190 u62 62),Z1338,Z1338⟩,⟨Z2274,(R Z5850 u62 62),Z2274,Z2274⟩,⟨(R u57 Z2948 57),Z6762,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4398,(R Z7609 u47 47),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5375 u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2485,(R Z6090 u47 47),Z2485,Z2485⟩,⟨(R u128 Z3243 128),(R Z6929 u47 47),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3559,(R Z7129 u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z4653,(R Z7812 u47 47),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R (R (R Z5715 u62 62) u103 103) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2703,Z6394,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z365 68),Z3760,Z7299,(R u68 Z365 68)⟩,⟨(R u96 Z1216 96),(R Z5071 u62 62),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2154,Z5798,Z2154,Z2154⟩,⟨(R u117 Z2843 117),Z6614,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z612 15),Z4163,(R Z7471 u47 47),(R u15 Z612 15)⟩,⟨(R u91 Z1390 91),Z5232,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2323,(R Z5866 u62 62),Z2323,Z2323⟩,⟨(R u57 Z3002 57),(R Z6815 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z885,(R Z4540 u103 103),Z7661,Z885⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5401 u62 62),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2502,Z6150,Z2502,Z2502⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6964,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R Z7006 u47 47),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),(R Z4576 u106 106),Z7718,(R Z942 u27 27)⟩,⟨Z1765,(R Z5539 u103 103),Z1765,Z1765⟩,⟨Z2601,Z6226,Z2601,Z2601⟩⟩,⟨⟨Z175,Z3613,Z7184,Z175⟩,⟨Z1125,Z4679,Z1125,Z1125⟩,⟨(R u38 Z1950 38),(R (R Z5748 u62 62) u103 103),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2732 53),Z6471,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3805,(R Z7380 u47 47),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5150 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z5822,Z2224,Z2224⟩,⟨(R u128 Z2905 128),(R Z6678 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4238,(R Z7523 u94 94),(R u78 Z693 78)⟩,⟨Z1448,(R Z5290 u62 62),Z1448,Z1448⟩,⟨(R u78 Z2384 78),Z5998,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3078 u64 64),Z6869,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3465,(R Z7031 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z4612,(R Z7755 u94 94),(R u4 Z986 4)⟩,⟨Z1818,(R Z5564 u62 62),Z1818,Z1818⟩,⟨Z2658,Z6302,Z2658,Z2658⟩⟩,⟨⟨Z228,Z3682,Z7229,Z228⟩,⟨Z1157,Z4700,Z1157,Z1157⟩,⟨(R u38 Z2045 38),(R (R Z5766 u62 62) u106 106),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u117 Z2751 117),(R Z6533 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3841,Z7428,(R u15 Z506 15)⟩,⟨Z1310,Z5175,Z1310,Z1310⟩,⟨Z2253,Z5838,Z2253,Z2253⟩,⟨(R u121 Z2934 121),Z6729,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4298,Z7557,(R u15 Z719 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5312 u62 62),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2469,Z6054,Z2469,Z2469⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6912,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3530,Z7087,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z4638,Z7789,(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5581,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z6342,Z2681,Z2681⟩⟩,⟨⟨Z334,Z3726,Z7272,Z334⟩,⟨Z1186,(R Z4721 u62 62),Z1186,Z1186⟩,⟨(R u57 Z2102 57),(R Z5782 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),(R Z6562 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3885,(R (R Z7450 u47 47) u94 94),(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),Z5202,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2290 u106 106),Z5854,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2955 57),Z6785,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4414 u62 62),Z7621,(R u1 Z825 1)⟩,⟨Z1594,(R (R Z5380 u62 62) u106 106),Z1594,Z1594⟩,⟨Z2489,Z6110,Z2489,Z2489⟩,⟨(R u128 Z3292 128),(R Z6936 u94 94),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3581,(R Z7135 u94 94),(R u68 Z159 68)⟩,⟨Z1082,Z4658,(R Z7827 u47 47),Z1082⟩,⟨(R u38 Z1926 38),(R Z5725 u103 103),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2707,(R Z6410 u94 94),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z372 68),Z3775,(R Z7304 u47 47),(R u68 Z372 68)⟩,⟨(R u96 Z1223 96),Z5083,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2160,Z5802,Z2160,Z2160⟩,⟨Z2875,Z6634,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z631 78),Z4171,Z7477,(R u78 Z631 78)⟩,⟨Z1394,(R Z5265 u103 103),Z1394,Z1394⟩,⟨Z2332,Z5870,Z2332,Z2332⟩,⟨(R u121 Z3027 121),Z6825,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z895,(R (R Z4546 u62 62) u103 103),Z7674,Z895⟩,⟨(R u65 Z1694 65),Z5405,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6170,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R Z7013 u47 47),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R Z4581 u62 62) u106 106),(R Z7727 u47 47),(R u91 Z954 91)⟩,⟨Z1782,(R Z5545 u106 106),Z1782,Z1782⟩,⟨Z2607,(R Z6254 u94 94),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z186 1),Z3639,Z7191,(R u1 Z186 1)⟩,⟨Z1129,Z4683,Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R (R Z5752 u62 62) u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2738 117),(R Z6484 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R Z7389 u47 47),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5155 u62 62) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z5826 u62 62),Z2233,Z2233⟩,⟨(R u57 Z2920 57),(R Z6690 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4247 u62 62),Z7535,(R (R u78 Z701 78) u94 94)⟩,⟨Z1469,Z5295,Z1469,Z1469⟩,⟨Z2430,Z6014,Z2430,Z2430⟩,⟨(R u128 Z3089 128),(R Z6875 u47 47),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3471,Z7062,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4616 u62 62),(R (R Z7763 u47 47) u94 94),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5568,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z6310 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z268 78),Z3688,Z7239,(R u78 Z268 78)⟩,⟨Z1163,(R Z4704 u62 62),Z1163,Z1163⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5770 u106 106),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R Z6541 u94 94),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3860,Z7432,(R Z541 u79 79)⟩,⟨Z1317,(R Z5181 u62 62),Z1317,Z1317⟩,⟨Z2258,Z5842,Z2258,Z2258⟩,⟨(R u121 Z2938 121),Z6742,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4306 u62 62),Z7573,(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1567 15),Z5336,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6065,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u128 Z3198 128),Z6917,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3539,Z7093,(R u4 Z143 4)⟩,⟨(R u117 Z1053 117),(R Z4643 u62 62),(R Z7800 u47 47),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z5585,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,(R Z6361 u94 94),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z341 4),Z3735,Z7279,(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),Z4726,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z5786 u62 62) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),Z6581,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3967 u62 62),Z7457,(R u68 Z583 68)⟩,⟨(R u91 Z1379 91),Z5207,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2294 u106 106),(R Z5858 u62 62),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2976 121),Z6791,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4514 u103 103) u106 106),(R Z7644 u94 94),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5392,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2493,Z6126,Z2493,Z2493⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6941,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3586,Z7159,(R u68 Z163 68)⟩,⟨Z1091,Z4664,Z7835,Z1091⟩,⟨(R u38 Z1936 38),(R Z5731 u103 103),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2714,Z6426,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z379 68),Z3782,Z7338,(R u68 Z379 68)⟩,⟨Z1231,Z5087,Z1231,Z1231⟩,⟨Z2191,Z5807,Z2191,Z2191⟩,⟨(R Z2883 u64 64),Z6646,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4178,Z7484,(R u78 Z635 78)⟩,⟨(R Z1418 u27 27),(R Z5269 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2342,Z5954,Z2342,Z2342⟩,⟨(R u121 Z3037 121),Z6833,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z903,(R Z4554 u106 106),(R Z7682 u47 47),Z903⟩,⟨Z1706,Z5409,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6186,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7019 u47 47),(R u65 Z25 65)⟩,⟨Z966,(R Z4586 u106 106),(R Z7737 u94 94),Z966⟩,⟨Z1793,(R (R Z5549 u62 62) u106 106),Z1793,Z1793⟩,⟨Z2611,Z6274,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z207 65),Z3649,Z7196,(R u65 Z207 65)⟩,⟨Z1135,(R Z4687 u62 62),Z1135,Z1135⟩,⟨(R u38 Z2031 38),(R Z5758 u106 106),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u117 Z2742 117),Z6497,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3829,Z7407,(R Z461 u14 14)⟩,⟨Z1291,Z5165,Z1291,Z1291⟩,⟨Z2238,(R Z5830 u62 62),Z2238,Z2238⟩,⟨(R u57 Z2926 57),Z6716,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4274 u106 106),Z7541,(R u15 Z706 15)⟩,⟨Z1473,(R Z5301 u62 62),Z1473,Z1473⟩,⟨(R (R Z2449 u79 79) u103 103),Z6030,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u128 Z3095 128),Z6901,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,Z7074,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z4626,Z7778,(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5573,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,Z6322,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z290 15),Z3712,(R (R Z7254 u47 47) u94 94),(R u15 Z290 15)⟩,⟨Z1174,(R Z4713 u62 62),Z1174,Z1174⟩,⟨Z2083,(R Z5774 u106 106),Z2083,Z2083⟩,⟨(R u53 (R u38 Z2763 38) 53),(R Z6549 u94 94),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3866,Z7439,(R u4 Z554 4)⟩,⟨Z1330,(R Z5185 u62 62),Z1330,Z1330⟩,⟨Z2266,Z5846,Z2266,Z2266⟩,⟨(R u121 Z2943 121),Z6756,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4380 u103 103),Z7586,(R u15 Z767 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5369 u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2481,Z6077,Z2481,Z2481⟩,⟨(R Z3233 u64 64),Z6924,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3547,Z7122,(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),Z4649,Z7806,(R u117 Z1062 117)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z5710 u103 103) u106 106),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2694,Z6378,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z351 4),Z3741,(R Z7290 u47 47),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),(R Z4732 u62 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2145,Z5793,Z2145,Z2145⟩,⟨(R u53 Z2822 53),Z6594,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4128,Z7463,(R u68 Z590 68)⟩,⟨(R u91 Z1386 91),Z5227,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2319 u47 47),(R Z5862 u62 62),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z2998 u106 106),Z6801,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z869,(R Z4532 u103 103),Z7654,Z869⟩,⟨(R u96 Z1649 96),Z5396,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2497 128),Z6134,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z6952,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3593,(R Z7167 u47 47),(R u68 Z167 68)⟩,⟨Z1100,(R Z4668 u62 62),(R Z7843 u47 47),Z1100⟩,⟨(R u38 Z1941 38),(R (R Z5736 u62 62) u103 103),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2718,Z6450,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z392 1),Z3787,(R Z7350 u47 47),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5114,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2212 u47 47),(R Z5814 u62 62),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2897,Z6659,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z679 78),(R Z4183 u62 62),Z7503,(R u78 Z679 78)⟩,⟨(R u91 Z1423 91),(R Z5274 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6845 u47 47) u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z914,(R Z4564 u106 106),(R (R Z7694 u47 47) u94 94),Z914⟩,⟨(R u38 Z1724 38),(R Z5413 u62 62),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2574,Z6202,Z2574,Z2574⟩,⟨Z3339,Z6985,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z7003,(R u1 Z9 1)⟩,⟨(R Z938 u27 27),(R Z4573 u106 106),Z7706,(R Z938 u27 27)⟩,⟨(R Z1762 u106 106),(R Z5535 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2598,Z6218,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z172 68),Z3601,Z7180,(R u68 Z172 68)⟩,⟨Z1118,Z4675,Z1118,Z1118⟩,⟨(R u38 Z1947 38),(R Z5743 u103 103),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 Z2728 53),Z6466,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3800,Z7366,(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5147 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z5819,Z2220,Z2220⟩,⟨(R u128 Z2902 128),Z6674,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4223,Z7518,(R u78 Z687 78)⟩,⟨(R u91 Z1429 91),Z5285,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u38 Z2359 38),(R Z5989 u94 94),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3073 u64 64),(R Z6860 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3427,Z7025,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z4604,(R (R Z7745 u47 47) u94 94),(R u4 Z980 4)⟩,⟨Z1815,Z5559,Z1815,Z1815⟩,⟨Z2639,Z6294,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3675,(R Z7212 u47 47),(R u65 Z218 65)⟩,⟨Z1154,Z4696,Z1154,Z1154⟩,⟨(R u38 Z2041 38),(R Z5763 u106 106),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u117 Z2748 117),Z6518,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3835,Z7423,(R u78 Z478 78)⟩,⟨Z1300,Z5171,Z1300,Z1300⟩,⟨Z2243,(R Z5835 u62 62),Z2243,Z2243⟩,⟨(R u121 Z2931 121),Z6726,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4290,Z7552,(R u15 Z713 15)⟩,⟨(R Z1498 u94 94),(R Z5308 u62 62),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6909,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3501,Z7080,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),Z4635,Z7785,(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z5578,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2678,Z6336,Z2678,Z2678⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3721,Z7263,(R (R Z329 u79 79) u103 103)⟩,⟨Z1180,Z4718,Z1180,Z1180⟩,⟨(R u57 Z2095 57),(R Z5779 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2786 117),(R (R Z6558 u47 47) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3882,(R Z7447 u94 94),(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),Z5191,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2276,Z5851,Z2276,Z2276⟩,⟨(R u57 Z2949 57),Z6774,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4406,(R Z7615 u47 47),(R u1 Z814 1)⟩,⟨(R u96 Z1588 96),(R Z5376 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2486 128),(R Z6092 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3245 128),Z6930,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3566,(R Z7131 u94 94),(R u4 Z156 4)⟩,⟨Z1070,Z4654,Z7819,Z1070⟩,⟨(R u117 Z1917 117),(R (R Z5716 u103 103) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2704,Z6402,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z366 68),Z3761,Z7301,(R u68 Z366 68)⟩,⟨(R u96 Z1217 96),Z5072,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2157,Z5799,Z2157,Z2157⟩,⟨(R u117 Z2845 117),(R Z6618 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z613 15),Z4166,Z7474,(R u15 Z613 15)⟩,⟨(R u91 Z1391 91),(R Z5233 u62 62),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,Z5867,Z2325,Z2325⟩,⟨(R u57 Z3010 57),Z6820,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z887,(R Z4541 u103 103),Z7663,Z887⟩,⟨(R u1 Z1663 1),Z5402,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6154,Z2507,Z2507⟩,⟨(R u128 (R u96 Z3309 96) 128),Z6965,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,Z7007,(R u1 Z13 1)⟩,⟨(R Z943 u27 27),(R Z4578 u106 106),Z7719,(R Z943 u27 27)⟩,⟨Z1773,(R (R Z5540 u62 62) u103 103),Z1773,Z1773⟩,⟨Z2602,Z6234,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z176 1),Z3620,(R Z7185 u47 47),(R u1 Z176 1)⟩,⟨(R Z1126 u94 94),Z4680,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1984,(R Z5749 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2735 53),Z6474,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,Z7383,(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5151 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2225,Z5823,Z2225,Z2225⟩,⟨Z2908,(R Z6680 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z696 78),Z4242,(R Z7525 u94 94),(R u78 Z696 78)⟩,⟨Z1450,Z5291,Z1450,Z1450⟩,⟨(R u78 Z2390 78),Z6002,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u128 Z3083 128),Z6870,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7032,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z4613 u62 62),(R (R Z7756 u47 47) u94 94),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5565,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z6304,Z2660,Z2660⟩⟩,⟨⟨(R u38 Z244 38),Z3683,Z7232,(R u38 Z244 38)⟩,⟨Z1160,(R Z4701 u62 62),Z1160,Z1160⟩,⟨(R u38 Z2046 38),(R Z5767 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2752 117),(R Z6534 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3854,Z7429,(R Z517 u27 27)⟩,⟨Z1312,(R Z5176 u62 62),Z1312,Z1312⟩,⟨Z2254,Z5839,Z2254,Z2254⟩,⟨(R u121 Z2935 121),Z6734,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4302,(R Z7558 u47 47),(R u15 Z722 15)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R Z5330 u106 106),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2472,Z6058,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6913,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,Z7089,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z4639,(R Z7791 u47 47),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R Z5582 u62 62),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,Z6350,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z335 4),Z3727,Z7274,(R u4 Z335 4)⟩,⟨Z1189,(R Z4722 u62 62),Z1189,Z1189⟩,⟨(R u121 Z2121 121),(R Z5783 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2808 53),Z6570,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3886,(R Z7451 u94 94),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),Z5204,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2291 u106 106),(R Z5855 u62 62),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2956 57),Z6787,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4415 u62 62),(R Z7624 u47 47),(R u65 Z840 65)⟩,⟨(R u91 Z1597 91),(R Z5381 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2490 128),Z6114,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 Z3293 128),Z6937,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3582,(R Z7142 u47 47),(R u68 Z160 68)⟩,⟨Z1087,Z4659,(R Z7830 u47 47),Z1087⟩,⟨(R u38 Z1928 38),(R Z5728 u103 103),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2709,Z6413,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z373 68),Z3776,(R Z7329 u47 47),(R u68 Z373 68)⟩,⟨Z1224,Z5084,Z1224,Z1224⟩,⟨Z2161,Z5803,Z2161,Z2161⟩,⟨Z2878,Z6638,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z632 78),Z4172,Z7479,(R u78 Z632 78)⟩,⟨Z1409,(R (R Z5266 u62 62) u103 103),Z1409,Z1409⟩,⟨Z2334,(R Z5871 u62 62),Z2334,Z2334⟩,⟨(R u121 Z3028 121),(R Z6826 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z897,(R (R Z4547 u62 62) u103 103),(R Z7675 u47 47),Z897⟩,⟨(R u65 Z1698 65),(R Z5406 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6174,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3319,Z6975,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7016,(R u65 Z21 65)⟩,⟨Z956,(R (R Z4582 u62 62) u106 106),(R Z7730 u47 47),Z956⟩,⟨Z1787,(R Z5546 u106 106),Z1787,Z1787⟩,⟨Z2608,Z6258,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z193 1),Z3641,(R Z7192 u94 94),(R u1 Z193 1)⟩,⟨Z1131,Z4684,Z1131,Z1131⟩,⟨(R Z2002 u47 47),(R Z5754 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2739 117),Z6486,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,Z3826,Z7390,Z436⟩,⟨Z1288,(R Z5156 u106 106),Z1288,Z1288⟩,⟨Z2235,Z5827,Z2235,Z2235⟩,⟨(R u57 Z2921 57),(R Z6692 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4248 u62 62),(R Z7536 u47 47),(R (R u78 Z702 78) u94 94)⟩,⟨Z1470,(R Z5296 u62 62),Z1470,Z1470⟩,⟨Z2433,(R Z6018 u47 47),Z2433,Z2433⟩,⟨(R u128 Z3090 128),(R Z6878 u47 47),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3472,(R Z7065 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4621,(R (R Z7766 u47 47) u94 94),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5569,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z6313,Z2666,Z2666⟩⟩,⟨⟨(R Z277 u102 102),Z3707,Z7242,(R Z277 u102 102)⟩,⟨Z1167,Z4705,Z1167,Z1167⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5771 u106 106),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u53 Z2757 53),(R Z6542 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z546,Z3861,(R Z7434 u94 94),Z546⟩,⟨Z1322,Z5182,Z1322,Z1322⟩,⟨Z2259,Z5843,Z2259,Z2259⟩,⟨(R u121 Z2939 121),Z6743,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4307 u62 62),Z7574,(R (R u15 Z731 15) u47 47)⟩,⟨Z1568,Z5337,Z1568,Z1568⟩,⟨(R (R Z2478 u47 47) u64 64),Z6066,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3209 u94 94),Z6920,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3540,(R Z7108 u94 94),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),(R Z4644 u62 62),Z7803,(R u117 Z1056 117)⟩,⟨Z1865,(R Z5586 u62 62),Z1865,Z1865⟩,⟨Z2691,(R Z6362 u94 94),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z345 4),Z3737,(R Z7280 u47 47),(R u4 Z345 4)⟩,⟨Z1205,(R Z4729 u62 62),Z1205,Z1205⟩,⟨(R u121 Z2128 121),(R Z5787 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2818 53),Z6582,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4122,(R Z7458 u47 47),(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),(R Z5224 u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R u121 Z2977 121),Z6797,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4516 u103 103) u106 106),(R Z7646 u94 94),(R u65 Z854 65)⟩,⟨(R u96 Z1640 96),Z5393,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2494 128),(R Z6129 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R u128 Z3298 128),Z6942,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3587,(R Z7160 u47 47),(R u68 Z164 68)⟩,⟨Z1093,(R Z4665 u62 62),(R Z7837 u47 47),Z1093⟩,⟨(R u38 Z1937 38),(R Z5732 u103 103),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2715,Z6430,Z2715,Z2715⟩⟩,⟨⟨Z384,Z3783,(R Z7340 u47 47),Z384⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨Z2198,Z5808,Z2198,Z2198⟩,⟨Z2892,Z6654,Z2892,Z2892⟩⟩,⟨⟨Z644,Z4179,(R Z7486 u47 47),Z644⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5270 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2344,Z5958,Z2344,Z2344⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6835,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z908,(R Z4556 u106 106),(R Z7688 u94 94),Z908⟩,⟨Z1712,(R Z5410 u62 62),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6190,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3327,(R Z6979 u47 47),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,Z7020,(R u65 Z26 65)⟩,⟨Z970,(R Z4587 u106 106),(R (R Z7738 u47 47) u94 94),Z970⟩,⟨Z1799,(R Z5550 u106 106),Z1799,Z1799⟩,⟨Z2613,Z6278,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3651,Z7197,(R u65 Z208 65)⟩,⟨Z1137,(R Z4688 u62 62),Z1137,Z1137⟩,⟨(R u38 Z2032 38),(R (R Z5759 u62 62) u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2743 117),Z6502,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3830,(R Z7413 u94 94),(R Z462 u14 14)⟩,⟨Z1293,Z5167,Z1293,Z1293⟩,⟨Z2239,Z5831,Z2239,Z2239⟩,⟨(R u57 Z2927 57),Z6719,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4275 u106 106),Z7542,(R u15 Z707 15)⟩,⟨Z1485,Z5302,Z1485,Z1485⟩,⟨(R Z2450 u79 79),Z6034,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 Z3096 128),Z6902,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,Z7076,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z4629,(R Z7779 u47 47),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5574,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2671,Z6326,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z296 15),Z3713,Z7259,(R u15 Z296 15)⟩,⟨Z1176,(R Z4714 u62 62),Z1176,Z1176⟩,⟨(R u57 Z2086 57),(R Z5775 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2780 117),(R Z6550 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3868,Z7440,(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),Z5187,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2267,Z5847,Z2267,Z2267⟩,⟨(R u121 Z2944 121),Z6758,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4382 u106 106),(R (R Z7594 u47 47) u94 94),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1581 96),(R Z5370 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2482,Z6078,Z2482,Z2482⟩,⟨(R (R Z3234 u47 47) u64 64),Z6926,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3548,Z7124,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),Z4650,Z7808,(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R (R Z5711 u103 103) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2697,Z6382,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z352 4),Z3756,Z7295,(R u4 Z352 4)⟩,⟨Z1211,Z5066,Z1211,Z1211⟩,⟨Z2147,(R Z5794 u62 62),Z2147,Z2147⟩,⟨(R u117 Z2833 117),Z6602,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4134,Z7464,(R u68 Z592 68)⟩,⟨(R u91 Z1387 91),Z5228,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2320,Z5863,Z2320,Z2320⟩,⟨Z2999,Z6802,Z2999,Z2999⟩⟩,⟨⟨Z875,(R Z4533 u103 103),Z7655,Z875⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5397,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2498,Z6138,Z2498,Z2498⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6953,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3594,Z7173,(R u68 Z168 68)⟩,⟨Z1101,Z4670,(R Z7846 u47 47),Z1101⟩,⟨(R u38 Z1942 38),(R Z5737 u103 103),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2724 53),(R Z6453 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3789,(R Z7357 u94 94),(R u1 Z395 1)⟩,⟨(R u57 Z1253 57),(R (R Z5138 u103 103) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2214 u47 47),Z5815,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2898,Z6660,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z680 78),Z4186,(R Z7509 u47 47),(R u78 Z680 78)⟩,⟨(R u91 Z1424 91),(R (R Z5275 u62 62) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z5974,Z2348,Z2348⟩,⟨Z3052,Z6850,Z3052,Z3052⟩⟩,⟨⟨Z915,(R Z4566 u106 106),(R Z7695 u94 94),Z915⟩,⟨Z1726,Z5414,Z1726,Z1726⟩,⟨Z2576,Z6206,Z2576,Z2576⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3357,Z7004,(R u1 Z10 1)⟩,⟨Z940,(R Z4574 u106 106),Z7708,Z940⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5536 u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2599,(R Z6222 u47 47),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z173 68),Z3602,Z7182,(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),Z4676,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u38 Z1948 38),(R (R Z5745 u62 62) u103 103),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2729 53),Z6469,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,(R Z7367 u47 47),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5148 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z5820,Z2221,Z2221⟩,⟨(R u128 Z2903 128),Z6676,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4228,Z7520,(R u78 Z689 78)⟩,⟨(R u96 Z1433 96),Z5286,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2377,(R Z5990 u94 94),Z2377,Z2377⟩,⟨(R Z3074 u64 64),Z6861,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z7027,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z4608,(R Z7746 u94 94),(R u4 Z982 4)⟩,⟨(R Z1816 u103 103),Z5562,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2646,Z6298,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3677,Z7221,(R u65 Z219 65)⟩,⟨Z1155,Z4697,Z1155,Z1155⟩,⟨(R u38 Z2042 38),(R Z5764 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2749 117),(R Z6524 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3837,(R Z7424 u94 94),(R Z490 u106 106)⟩,⟨Z1302,Z5172,Z1302,Z1302⟩,⟨Z2245,Z5836,Z2245,Z2245⟩,⟨(R u121 Z2932 121),Z6727,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4293,Z7553,(R u15 Z716 15)⟩,⟨Z1499,(R Z5310 u62 62),Z1499,Z1499⟩,⟨Z2465,Z6050,Z2465,Z2465⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6910,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3505,Z7083,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4636,Z7787,Z1023⟩,⟨(R u68 Z1854 68),(R Z5579 u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,(R Z6338 u47 47),Z2679,Z2679⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3722,Z7266,(R (R Z332 u79 79) u103 103)⟩,⟨Z1181,Z4719,Z1181,Z1181⟩,⟨(R u57 Z2097 57),(R Z5780 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2788 117),(R (R Z6560 u47 47) u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,(R Z7448 u94 94),(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),(R Z5192 u62 62),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2278,(R Z5852 u62 62),Z2278,Z2278⟩,⟨(R u57 Z2950 57),Z6781,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4410,Z7618,(R u1 Z819 1)⟩,⟨(R u91 Z1590 91),(R Z5378 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2487,Z6094,Z2487,Z2487⟩,⟨(R u128 Z3247 128),Z6934,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3568,(R Z7133 u94 94),(R u4 Z157 4)⟩,⟨Z1076,Z4655,(R Z7820 u47 47),Z1076⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5722 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2705,Z6406,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z367 68),Z3762,Z7302,(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),(R Z5078 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2158,(R Z5800 u62 62),Z2158,Z2158⟩,⟨(R u117 Z2847 117),Z6622,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z614 15),Z4167,Z7475,(R u15 Z614 15)⟩,⟨(R u91 Z1392 91),Z5234,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2328,(R Z5868 u62 62),Z2328,Z2328⟩,⟨(R u57 Z3011 57),Z6821,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z888,(R Z4544 u103 103),(R Z7670 u47 47),Z888⟩,⟨(R u65 Z1689 65),Z5403,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6158 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6967,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,Z7009,(R u1 Z15 1)⟩,⟨(R u91 Z948 91),(R Z4579 u106 106),(R Z7720 u47 47),(R u91 Z948 91)⟩,⟨Z1776,(R Z5541 u103 103),Z1776,Z1776⟩,⟨Z2605,Z6242,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z180 1),Z3632,Z7186,(R u1 Z180 1)⟩,⟨(R Z1127 u94 94),Z4681,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1998 u47 47),(R (R Z5750 u62 62) u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2736 53),Z6478,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3808,Z7384,(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5153 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2228,Z5824,Z2228,Z2228⟩,⟨(R u57 Z2916 57),Z6682,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4245 u62 62),(R Z7527 u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1452,Z5292,Z1452,Z1452⟩,⟨(R (R Z2395 u102 102) u106 106),Z6006,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u128 Z3084 128),(R Z6871 u47 47),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨Z35,Z3469,(R Z7034 u47 47),Z35⟩,⟨(R u4 Z989 4),(R Z4614 u62 62),(R Z7759 u94 94),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5566,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z6306,Z2661,Z2661⟩⟩,⟨⟨(R Z249 u14 14),Z3684,(R Z7235 u47 47),(R Z249 u14 14)⟩,⟨Z1161,(R Z4702 u62 62),Z1161,Z1161⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5768 u106 106),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2753,(R Z6537 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z529 91),Z3858,Z7430,(R u91 Z529 91)⟩,⟨Z1313,Z5177,Z1313,Z1313⟩,⟨Z2255,Z5840,Z2255,Z2255⟩,⟨(R u121 Z2936 121),Z6736,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4304,(R Z7561 u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5333,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6061 u94 94),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6914 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3534,Z7091,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4641 u62 62),Z7792,(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),Z5583,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,Z6354,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z339 4),Z3729,(R Z7275 u47 47),(R u4 Z339 4)⟩,⟨Z1192,(R Z4723 u62 62),Z1192,Z1192⟩,⟨(R u121 Z2123 121),(R (R Z5784 u62 62) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2809 53),Z6577,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3954,Z7455,(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),Z5205,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2292 u106 106),Z5856,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2973 121),Z6789,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4418,Z7641,(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),(R Z5388 u62 62),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2491,Z6118,Z2491,Z2491⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6938,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3583,(R Z7149 u47 47),(R u68 Z161 68)⟩,⟨Z1088,Z4660,Z7833,Z1088⟩,⟨(R u38 Z1929 38),(R Z5729 u103 103),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2710,Z6418,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z377 68),Z3778,Z7334,(R u68 Z377 68)⟩,⟨(R u96 Z1226 96),Z5085,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2162,Z5804,Z2162,Z2162⟩,⟨(R Z2880 u64 64),(R Z6642 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4174,(R Z7480 u47 47),(R u78 Z633 78)⟩,⟨Z1410,(R Z5267 u103 103),Z1410,Z1410⟩,⟨Z2336,(R Z5872 u62 62),Z2336,Z2336⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6827,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z899,(R (R Z4548 u62 62) u103 103),Z7678,Z899⟩,⟨(R u65 Z1700 65),Z5407,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6178,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z7017,(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R (R Z4583 u62 62) u106 106),(R Z7733 u94 94),(R u91 Z958 91)⟩,⟨Z1788,(R Z5547 u106 106),Z1788,Z1788⟩,⟨Z2609,Z6262,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z202 65),Z3642,Z7193,(R u65 Z202 65)⟩,⟨Z1132,(R Z4685 u62 62),Z1132,Z1132⟩,⟨(R Z2003 u47 47),(R Z5755 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2740 117),(R Z6493 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z3827,(R Z7392 u47 47),Z440⟩,⟨Z1289,Z5162,Z1289,Z1289⟩,⟨Z2236,Z5828,Z2236,Z2236⟩,⟨(R u57 Z2922 57),Z6694,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4250,Z7537,(R (R u78 Z703 78) u94 94)⟩,⟨Z1471,Z5297,Z1471,Z1471⟩,⟨Z2439,(R Z6020 u47 47),Z2439,Z2439⟩,⟨Z3092,Z6895,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,Z7070,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z4623,Z7770,(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z5570 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z6314,Z2667,Z2667⟩⟩,⟨⟨Z281,Z3708,Z7243,Z281⟩,⟨Z1169,Z4710,Z1169,Z1169⟩,⟨(R Z2081 u103 103),(R (R Z5772 u62 62) u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R Z6545 u94 94),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3862,Z7435,(R u4 Z548 4)⟩,⟨Z1328,Z5183,Z1328,Z1328⟩,⟨Z2261,Z5844,Z2261,Z2261⟩,⟨(R u121 Z2941 121),(R Z6745 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z758,(R Z4308 u62 62),(R Z7575 u47 47),Z758⟩,⟨(R u15 Z1569 15),(R Z5338 u62 62),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6070,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3211,Z6921,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3543,Z7109,(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),Z4646,Z7804,(R u117 Z1058 117)⟩,⟨Z1871,(R (R Z5708 u103 103) u106 106),Z1871,Z1871⟩,⟨Z2692,Z6370,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z346 4),Z3738,(R Z7284 u47 47),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R Z4730 u62 62),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2131 u106 106),(R (R Z5788 u62 62) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2820 53),(R Z6590 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4126,Z7459,(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),(R Z5225 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2316 u47 47),(R Z5860 u62 62),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z2979 121),Z6798,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z859,(R Z4524 u103 103),(R (R Z7649 u47 47) u94 94),Z859⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5394,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2495,(R Z6130 u94 94),Z2495,Z2495⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6943 u47 47),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3589,(R Z7164 u47 47),(R u68 Z165 68)⟩,⟨Z1098,(R Z4666 u62 62),Z7838,Z1098⟩,⟨(R u38 Z1938 38),(R Z5734 u103 103),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2716,Z6434,Z2716,Z2716⟩⟩,⟨⟨Z387,Z3784,Z7347,Z387⟩,⟨(R u57 Z1242 57),Z5112,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u47 47),(R Z5809 u62 62),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 Z2893 128),Z6657,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z645,(R Z4181 u62 62),Z7501,Z645⟩,⟨(R Z1420 u32 32),(R Z5271 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,Z5962,Z2345,Z2345⟩,⟨(R u121 Z3039 121),(R Z6839 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z911,(R Z4562 u106 106),(R Z7691 u94 94),Z911⟩,⟨Z1720,Z5411,Z1720,Z1720⟩,⟨Z2560,(R Z6193 u94 94),Z2560,Z2560⟩,⟨Z3331,Z6980,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,Z7022,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z4588 u106 106),(R Z7739 u94 94),(R u4 Z973 4)⟩,⟨Z1805,Z5555,Z1805,Z1805⟩,⟨Z2623,(R Z6282 u47 47),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3671,Z7198,(R u65 Z212 65)⟩,⟨Z1146,Z4690,Z1146,Z1146⟩,⟨(R u38 Z2033 38),(R Z5760 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2744 117),Z6506,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z464,Z3831,Z7417,Z464⟩,⟨Z1294,Z5168,Z1294,Z1294⟩,⟨Z2240,Z5832,Z2240,Z2240⟩,⟨(R u57 Z2928 57),Z6720,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4282,(R Z7543 u47 47),(R u15 Z708 15)⟩,⟨(R Z1495 u94 94),Z5303,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6038,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u128 Z3097 128),Z6905,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,Z7077,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4631,Z7782,(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R Z5575 u62 62),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2672,Z6329,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z301 15),Z3716,Z7260,(R u15 Z301 15)⟩,⟨Z1177,(R Z4715 u62 62),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z5776 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2781 117),(R Z6553 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3875,(R Z7441 u47 47),(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),(R Z5188 u62 62),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2268,(R Z5848 u62 62),Z2268,Z2268⟩,⟨(R u121 Z2945 121),Z6760,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4390,Z7601,(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1583 96),(R (R Z5371 u62 62) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2483 128),Z6082,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6927,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,Z7126,(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z4651,(R Z7809 u47 47),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),(R (R Z5713 u103 103) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2698,Z6386,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z353 4),Z3758,Z7296,(R u4 Z353 4)⟩,⟨Z1212,Z5069,Z1212,Z1212⟩,⟨Z2149,Z5795,Z2149,Z2149⟩,⟨(R u117 Z2834 117),Z6606,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z599,(R Z4150 u106 106),(R Z7465 u47 47),Z599⟩,⟨(R u91 Z1388 91),Z5229,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2321 u47 47),(R Z5864 u62 62),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z3000 57),(R Z6803 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z879,(R Z4536 u103 103),Z7656,Z879⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5399,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2499 128),Z6142,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6955,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3595,Z7176,(R u68 Z169 68)⟩,⟨Z1103,Z4672,(R Z7849 u47 47),Z1103⟩,⟨(R u38 Z1943 38),(R Z5739 u103 103),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u53 Z2725 53),(R Z6454 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3791,(R (R Z7359 u47 47) u94 94),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z5142 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u47 47),(R Z5816 u62 62),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 Z2899 128),(R Z6661 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4190,Z7510,(R u78 Z682 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5276 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2349,Z5978,Z2349,Z2349⟩,⟨Z3061,(R Z6853 u47 47),Z3061,Z3061⟩⟩,⟨⟨Z916,(R Z4568 u106 106),Z7699,Z916⟩,⟨(R u38 Z1729 38),(R Z5415 u62 62),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2581,Z6209,Z2581,Z2581⟩,⟨Z3351,(R Z6989 u47 47),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3359,Z7005,(R u1 Z11 1)⟩,⟨(R Z941 u27 27),(R Z4575 u106 106),(R Z7715 u47 47),(R Z941 u27 27)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5538 u103 103),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2600,(R Z6224 u47 47),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z174 68),Z3603,Z7183,(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),Z4678,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u38 Z1949 38),(R Z5747 u103 103),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u53 Z2731 53),Z6470,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,Z7368,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5149 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R Z5821 u62 62),Z2222,Z2222⟩,⟨Z2904,(R Z6677 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z691 78),Z4230,(R Z7522 u94 94),(R u78 Z691 78)⟩,⟨Z1447,Z5289,Z1447,Z1447⟩,⟨(R u78 Z2378 78),Z5994,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3075 u64 64),(R Z6866 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7028 u47 47),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z4610,(R Z7754 u94 94),(R u4 Z984 4)⟩,⟨(R Z1817 u103 103),Z5563,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2649,Z6301,Z2649,Z2649⟩⟩,⟨⟨Z225,Z3680,(R Z7224 u47 47),Z225⟩,⟨Z1156,Z4698,Z1156,Z1156⟩,⟨(R u38 Z2044 38),(R Z5765 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2750 117),Z6526,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z493,Z3840,Z7425,Z493⟩,⟨Z1305,Z5174,Z1305,Z1305⟩,⟨Z2248,(R Z5837 u62 62),Z2248,Z2248⟩,⟨(R u121 Z2933 121),(R Z6728 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4294,(R Z7554 u47 47),(R u15 Z717 15)⟩,⟨Z1505,Z5311,Z1505,Z1505⟩,⟨Z2467,Z6053,Z2467,Z2467⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6911,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3506,Z7086,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),Z4637,(R Z7788 u47 47),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z5580,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,(R Z6340 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3725,(R Z7269 u47 47),(R (R Z333 u79 79) u103 103)⟩,⟨Z1182,Z4720,Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R (R Z5781 u62 62) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2806,(R Z6561 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z566 4),Z3884,(R Z7449 u94 94),(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),Z5201,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2289 u106 106),Z5853,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2954 57),(R Z6783 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4413 u62 62),(R Z7620 u47 47),(R u1 Z823 1)⟩,⟨(R u91 Z1592 91),(R Z5379 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 Z2488 128),Z6102,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3263,Z6935,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3570,(R (R Z7134 u47 47) u94 94),(R u4 Z158 4)⟩,⟨Z1079,Z4656,(R Z7824 u47 47),Z1079⟩,⟨(R u38 Z1925 38),(R (R Z5723 u62 62) u103 103),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2706,(R Z6409 u94 94),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z371 68),Z3763,Z7303,(R u68 Z371 68)⟩,⟨(R u96 Z1222 96),Z5080,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2159,Z5801,Z2159,Z2159⟩,⟨Z2859,Z6630,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z615 15),Z4169,(R Z7476 u47 47),(R u15 Z615 15)⟩,⟨(R u91 Z1393 91),(R Z5264 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2330,(R Z5869 u62 62),Z2330,Z2330⟩,⟨(R u57 Z3013 57),Z6823,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z891,(R (R Z4545 u62 62) u103 103),Z7673,Z891⟩,⟨(R u65 Z1692 65),Z5404,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6162,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 Z3311 128),(R Z6968 u47 47),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7010,(R u1 Z18 1)⟩,⟨(R u91 Z952 91),(R Z4580 u106 106),(R Z7724 u47 47),(R u91 Z952 91)⟩,⟨Z1777,(R Z5544 u106 106),Z1777,Z1777⟩,⟨Z2606,(R Z6253 u94 94),Z2606,Z2606⟩⟩,⟨⟨(R u1 Z181 1),Z3633,Z7190,(R u1 Z181 1)⟩,⟨(R Z1128 u94 94),Z4682,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1999 u47 47),(R Z5751 u103 103),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u117 Z2737 117),(R Z6482 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3809,(R Z7385 u47 47),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5154 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨(R u57 Z2917 57),(R Z6689 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4246 u62 62),(R (R Z7528 u47 47) u94 94),(R u78 Z700 78)⟩,⟨Z1459,Z5294,Z1459,Z1459⟩,⟨Z2428,Z6010,Z2428,Z2428⟩,⟨Z3086,Z6874,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3470,(R Z7050 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4615 u62 62),(R (R Z7760 u47 47) u94 94),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5567,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z6309 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z262 78),Z3686,Z7236,(R u78 Z262 78)⟩,⟨Z1162,(R Z4703 u62 62),Z1162,Z1162⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5769 u106 106),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u53 Z2754 53),(R Z6538 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3859,(R Z7431 u47 47),(R u91 Z535 91)⟩,⟨Z1316,Z5180,Z1316,Z1316⟩,⟨Z2256,(R Z5841 u62 62),Z2256,Z2256⟩,⟨(R u121 Z2937 121),(R Z6738 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4305 u62 62),Z7567,(R (R u15 Z729 15) u47 47)⟩,⟨Z1553,Z5334,Z1553,Z1553⟩,⟨(R Z2476 u47 47),(R Z6062 u94 94),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6915,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3536,(R Z7092 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4642 u62 62),(R Z7794 u47 47),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),(R Z5584 u62 62),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2689,Z6358,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z340 4),Z3733,Z7278,(R u4 Z340 4)⟩,⟨Z1198,(R Z4724 u62 62),Z1198,Z1198⟩,⟨(R u121 Z2125 121),(R Z5785 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2810 53),Z6578,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3966 u62 62),Z7456,(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R Z5206 u62 62),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2293,Z5857,Z2293,Z2293⟩,⟨(R u121 Z2974 121),(R Z6790 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4419,(R Z7643 u94 94),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),Z5390,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2492 128),Z6122,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 Z3295 128),Z6940,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3585,(R Z7155 u47 47),(R u68 Z162 68)⟩,⟨Z1090,Z4662,(R Z7834 u47 47),Z1090⟩,⟨(R u38 Z1935 38),(R (R Z5730 u62 62) u103 103),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2713,Z6422,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z378 68),Z3780,Z7337,(R u68 Z378 68)⟩,⟨(R u96 Z1228 96),(R Z5086 u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,(R Z5805 u62 62),Z2189,Z2189⟩,⟨(R Z2881 u64 64),(R Z6644 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4175,(R Z7483 u47 47),(R u78 Z634 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5268 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2339,(R Z5914 u94 94),Z2339,Z2339⟩,⟨(R u121 Z3036 121),Z6831,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z901,(R Z4552 u103 103),(R Z7679 u47 47),Z901⟩,⟨(R u65 Z1703 65),Z5408,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,Z6977,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,Z7018,(R u65 Z24 65)⟩,⟨(R u91 Z961 91),(R (R Z4584 u62 62) u106 106),(R Z7735 u94 94),(R u91 Z961 91)⟩,⟨Z1789,(R Z5548 u106 106),Z1789,Z1789⟩,⟨Z2610,Z6270,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z206 65),Z3644,Z7194,(R u65 Z206 65)⟩,⟨Z1134,(R Z4686 u62 62),Z1134,Z1134⟩,⟨Z2030,(R Z5756 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2741 117),(R Z6494 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z450,Z3828,(R Z7395 u47 47),Z450⟩,⟨Z1290,(R Z5163 u62 62),Z1290,Z1290⟩,⟨Z2237,Z5829,Z2237,Z2237⟩,⟨(R u57 Z2925 57),(R Z6702 u47 47),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4258,Z7540,(R (R u78 Z704 78) u94 94)⟩,⟨Z1472,Z5300,Z1472,Z1472⟩,⟨(R Z2448 u103 103),Z6022,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3094,(R Z6898 u47 47),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,Z7073,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z4624,(R Z7773 u47 47),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5571,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z6318,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z289 15),Z3710,(R Z7245 u47 47),(R u15 Z289 15)⟩,⟨Z1172,Z4712,Z1172,Z1172⟩,⟨(R Z2082 u102 102),(R Z5773 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2760 53),(R Z6546 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3863,Z7438,(R u4 Z551 4)⟩,⟨Z1329,Z5184,Z1329,Z1329⟩,⟨Z2264,(R Z5845 u62 62),Z2264,Z2264⟩,⟨(R u121 Z2942 121),Z6752,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4310,Z7576,(R u15 Z765 15)⟩,⟨(R u15 Z1573 15),(R Z5366 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2480 u64 64),Z6074,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6923,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3546,Z7119,(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),Z4648,(R Z7805 u47 47),(R u117 Z1059 117)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R (R Z5709 u103 103) u106 106),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2693,Z6374,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z347 4),Z3739,(R Z7287 u47 47),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R Z4731 u62 62),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2138,Z5789,Z2138,Z2138⟩,⟨(R u53 Z2821 53),(R Z6592 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4127,Z7462,(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),Z5226,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2318 u47 47),Z5861,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z2981 121),Z6800,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z864,(R Z4528 u103 103),(R Z7650 u94 94),Z864⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5395 u62 62),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2496 128),Z6133,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6944,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3591,Z7165,(R u68 Z166 68)⟩,⟨Z1099,(R Z4667 u62 62),(R Z7840 u47 47),Z1099⟩,⟨(R u38 Z1939 38),(R Z5735 u103 103),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2717,Z6442,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z389 1),Z3786,Z7348,(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5113 u62 62),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2211 u47 47),(R Z5812 u62 62),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u128 Z2894 128),Z6658,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4182 u62 62),(R Z7502 u94 94),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5273 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2346,Z5966,Z2346,Z2346⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6843 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z913,(R Z4563 u106 106),(R Z7693 u94 94),Z913⟩,⟨(R u38 Z1723 38),Z5412,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2573,(R Z6194 u94 94),Z2573,Z2573⟩,⟨Z3337,Z6983,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,Z7023,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4596,(R Z7743 u94 94),(R u4 Z976 4)⟩,⟨(R Z1813 u103 103),Z5556,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2634,(R Z6284 u47 47),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3672,(R Z7199 u47 47),(R u65 Z213 65)⟩,⟨Z1151,Z4693,Z1151,Z1151⟩,⟨(R u38 Z2034 38),(R Z5761 u106 106),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2745 117),Z6510,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3832,Z7418,(R Z466 u14 14)⟩,⟨Z1296,Z5169,Z1296,Z1296⟩,⟨Z2241,(R Z5833 u62 62),Z2241,Z2241⟩,⟨(R u57 Z2929 57),Z6723,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4283,Z7544,(R u15 Z710 15)⟩,⟨(R Z1496 u94 94),(R Z5305 u62 62),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6041,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3098,Z6906,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7078,Z88⟩,⟨(R u68 Z1013 68),Z4633,Z7783,(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2673,Z6330,Z2673,Z2673⟩⟩,⟨⟨Z304,Z3718,Z7261,Z304⟩,⟨Z1178,(R Z4716 u62 62),Z1178,Z1178⟩,⟨(R u57 Z2091 57),(R (R Z5777 u62 62) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2783 117),(R Z6554 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,Z7442,(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),Z5189,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2273,Z5849,Z2273,Z2273⟩,⟨Z2946,(R Z6761 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4395,(R Z7602 u47 47),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5372 u103 103),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2484,Z6086,Z2484,Z2484⟩,⟨(R Z3237 u47 47),Z6928,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3551,(R Z7128 u94 94),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z4652,Z7810,(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R (R Z5714 u103 103) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2699,(R Z6390 u47 47),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z361 68),Z3759,Z7298,(R u68 Z361 68)⟩,⟨(R u96 Z1213 96),Z5070,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2151,Z5796,Z2151,Z2151⟩,⟨(R u117 Z2836 117),Z6610,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z611 15),Z4158,Z7470,(R u15 Z611 15)⟩,⟨(R u91 Z1389 91),Z5231,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2322,Z5865,Z2322,Z2322⟩,⟨(R u57 Z3001 57),Z6812,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z882,(R Z4538 u103 103),(R Z7657 u47 47),Z882⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5400,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2500 128),Z6146,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨(R u128 Z3307 128),Z6959,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3596,Z7177,(R u68 Z170 68)⟩,⟨Z1114,Z4673,Z1114,Z1114⟩,⟨(R u38 Z1945 38),(R Z5740 u103 103),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 Z2726 53),Z6457,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3797,Z7364,(R u1 Z404 1)⟩,⟨(R Z1256 u27 27),(R Z5145 u103 103),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2216,Z5817,Z2216,Z2216⟩,⟨(R u128 Z2900 128),(R Z6662 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4212 u103 103),Z7513,(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5282,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u38 Z2350 38),Z5982,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3068,Z6857,Z3068,Z3068⟩⟩,⟨⟨Z917,(R Z4569 u106 106),Z7701,Z917⟩,⟨Z1736,Z5416,Z1736,Z1736⟩,⟨Z2582,Z6210,Z2582,Z2582⟩,⟨Z3352,(R Z6992 u94 94),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38442 ok38442)
