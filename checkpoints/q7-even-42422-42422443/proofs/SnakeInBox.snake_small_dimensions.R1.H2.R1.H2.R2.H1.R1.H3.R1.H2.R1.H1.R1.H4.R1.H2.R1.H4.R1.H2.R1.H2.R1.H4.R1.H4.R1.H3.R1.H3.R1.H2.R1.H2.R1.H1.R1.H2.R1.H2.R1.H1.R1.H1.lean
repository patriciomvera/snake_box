import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s23831 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1135007170581987382) (lf 155659) (lf 155659)) (node (lf 3288719405) (lf 1135024762163740718) (lf 3288719405) (lf 3288719405)) (node (lf 52232641372183) (lf 1022413883442593828) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248755897) (lf 8191327250706466537534) (lf 17248755897) (lf 17248755897))) (node (node (lf 13624270987) (lf 1144040758115811430) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 1144014369366638646) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 124809468772446) (lf 69825364451415) (lf 69825364451415)) (lf 3178765)) (node (node (lf 963870385950048390) (lf 125356808634426) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 9298239989218691383372) (lf 4228309039) (lf 4228309039)) (node (lf 62129454227529) (lf 7010555466210603302938) (lf 62129454227529) (lf 62129454227529)) (lf 3375461)) (node (node (lf 125906229436579) (lf 837768490630152236) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 9298185957018279116896) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992432) (lf 7010609516003201613862) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 16107233392))) (node (node (node (lf 1597603) (lf 981896874993221639) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 819754093865517108) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 124805710676006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020088513050675347516)) (node (node (lf 927820697673220230) (lf 14630469676) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825655861) (lf 8855355991966666555450) (lf 3825655861) (lf 3825655861)) (node (lf 1144037465621479630) (lf 122055186694156) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3359011)) (node (node (lf 14563877013) (lf 119860592590926) (lf 14563877013) (lf 14563877013)) (node (lf 4228358177) (lf 9371954909019137376334) (lf 4228358177) (lf 4228358177)) (node (lf 2056429) (lf 101165807632416) (lf 2056429) (lf 2056429)) (lf 3457393)) (node (node (lf 1035927981128999046) (lf 1135009369000722476) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893198019) (lf 124803965845516) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 103365904662576) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 8926167084))) (node (node (node (lf 1171591) (lf 1035941173053407310) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 9298086853637220974644) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1022424879901212728) (lf 1794139) (lf 1794139)) (lf 141304358756543)) (node (node (lf 1204243) (lf 15435874350) (lf 1204243) (lf 1204243)) (node (lf 94905178124557991190806554) (lf 9371927876426256826426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140752589668512) (lf 6789122476433113088020) (lf 140752589668512) (lf 140752589668512)) (lf 3424565)) (node (node (lf 12684894363) (lf 125358687682646) (lf 12684894363) (lf 12684894363)) (node (lf 14161600707) (lf 1080987063388209236) (lf 14161600707) (lf 14161600707)) (node (lf 7584194637) (lf 10738270240) (lf 7584194637) (lf 7584194637)) (lf 3473789)) (node (node (lf 11879653541) (lf 1135026961187029036) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 124804502716436) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 11812012080) (lf 8389566517) (lf 8389566517)) (lf 8926167086))) (node (node (node (lf 1384593) (lf 1026938371845161046) (lf 1384593) (lf 1384593)) (node (lf 9002857885867424759972) (lf 9371972909123995729972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402715) (lf 1022425980218163268) (lf 8389402715) (lf 8389402715)) (lf 141304224686305)) (node (node (lf 46732801155093) (lf 112162400469046) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064504365) (lf 1144026463994544204) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008066820260036) (lf 7969849205141493235732) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567)) (node (node (lf 15100813457) (lf 131956697071716) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 1153024869706203172) (lf 7584211023) (lf 7584211023)) (lf 12483338298)) (node (node (lf 90671650296583557193433100) (lf 918836583665713198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698602707) (lf 15234973722) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 8191210156016643063868) (lf 7986667575) (lf 7986667575)) (lf 1026919680013271092)))) (node (node (node (node (lf 1138821) (lf 918836587625283642) (lf 1138821) (lf 1138821)) (node (lf 3288702993) (lf 1135026961187029038) (lf 3288702993) (lf 3288702993)) (node (lf 122610110882003) (lf 1022425978070679588) (lf 122610110882003) (lf 122610110882003)) (node (lf 135256306548920) (lf 13154189380) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1155085) (lf 1144046255673950320) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 9298140897932261146678) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195727) (lf 87970325725196) (lf 123710025195727) (lf 123710025195727)) (lf 3211535)) (node (node (lf 5972893719) (lf 139650460008506) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 1080977167783460942) (lf 69823216705591) (lf 69823216705591)) (node (lf 909421) (lf 6936714450018637217824) (lf 909421) (lf 909421)) (lf 3424615)) (node (node (lf 1026919682161262724) (lf 1008905279020367916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270277) (lf 9298240000213807661152) (lf 14564270277) (lf 14564270277)) (node (lf 132507124990128) (lf 1153025969352065062) (lf 132507124990128) (lf 132507124990128)) (lf 16912539772))) (node (node (node (lf 172037) (lf 1026932874287022156) (lf 172037) (lf 172037)) (node (lf 12550840499) (lf 7600896326860307644468) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 1022420481317765168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153060609606975676)) (node (node (lf 2214731791) (lf 16107044908) (lf 2214731791) (lf 2214731791)) (node (lf 12416639157) (lf 9298086856935755857978) (lf 12416639157) (lf 12416639157)) (node (lf 6510338137) (lf 6936723447322287325198) (lf 6510338137) (lf 6510338137)) (lf 3162407)) (node (node (lf 1269787) (lf 138552290541646) (lf 1269787) (lf 1269787)) (node (lf 4094107697) (lf 1026938369496236116) (lf 4094107697) (lf 4094107697)) (node (lf 2056431) (lf 7010609512704666730528) (lf 2056431) (lf 2056431)) (lf 3391859)) (node (node (lf 3288670247) (lf 1008918473160097836) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 9530269710) (lf 14698504331) (lf 14698504331)) (node (lf 2007219) (lf 104465416306736) (lf 2007219) (lf 2007219)) (lf 125353251864620))) (node (node (node (lf 598033) (lf 1144027564110495822) (lf 598033) (lf 598033)) (node (lf 103916265447603) (lf 1144013269855010868) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825607806998102042) (lf 140752723574840) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445881521099734106302)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 9298185936127558189114) (lf 103916399648923) (lf 103916399648923)) (node (lf 811043) (lf 7010555462912068419604) (lf 811043) (lf 811043)) (lf 3309881)) (node (node (lf 10805747853) (lf 139652339056726) (lf 10805747853) (lf 10805747853)) (node (lf 55531042054213) (lf 1135032458745249876) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 1153012775078117412) (lf 7315693613) (lf 7315693613)) (lf 3408255)) (node (node (lf 1400875) (lf 1135030259721961516) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 1022418280549646358) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2072821) (lf 7010609525898806263864) (lf 2072821) (lf 2072821)) (lf 131950321729582))) (node (node (node (lf 1646761) (lf 1135026961925505114) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424645268) (lf 9372080995515052818484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256205) (lf 140752723673156) (lf 6510256205) (lf 6510256205)) (lf 3227907)) (node (node (lf 10182981059645284720644) (lf 123157516910646) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8389107765) (lf 8486484170782192386124) (lf 8389107765) (lf 8389107765)) (node (lf 9003074083391570215076) (lf 87970996813846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490127)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 9372081014206750490710) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927727) (lf 17181212708) (lf 7449927727) (lf 7449927727)) (lf 13825531982)) (node (node (lf 90673421238057828838834188) (lf 113255335444526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 1022413883174158368) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 118759872987196) (lf 2023607) (lf 2023607)) (lf 1080962875541815348)))) (node (node (node (node (lf 1204359) (lf 1080966174076698682) (lf 1204359) (lf 1204359)) (node (lf 16107577512) (lf 1080989262411497518) (lf 16107577512) (lf 16107577512)) (node (lf 135804653084887) (lf 124805576458276) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040507) (lf 13288407110) (lf 1040507) (lf 1040507))) (node (node (lf 9731940491) (lf 1144052852877934716) (lf 9731940491) (lf 9731940491)) (node (lf 105015642841239) (lf 9298194941127789690934) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862863) (lf 91268860657676) (lf 140202833862863) (lf 140202833862863)) (lf 3277077)) (node (node (lf 3825475609) (lf 123158993305676) (lf 3825475609) (lf 3825475609)) (node (lf 12819316918) (lf 8265105228598277226574) (lf 12819316918) (lf 12819316918)) (node (lf 909411) (lf 6936768493214165762080) (lf 909411) (lf 909411)) (lf 3309929)) (node (node (lf 88858040197222780681601030) (lf 918834384642424876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 9372026978707803340900) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 6936804530807277813808) (lf 974965) (lf 974965)) (lf 9060073516))) (node (node (node (lf 1220741) (lf 1135019265209892940) (lf 1220741) (lf 1220741)) (node (lf 12282388643) (lf 8855274923874838855732) (lf 12282388643) (lf 12282388643)) (node (lf 103971162662587912732344344) (lf 15235153968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 14093884496544902529118)) (node (node (lf 3288604689) (lf 12214255662) (lf 3288604689) (lf 3288604689)) (node (lf 12416622745) (lf 1080966172667183162) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315872) (lf 101164599672846) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391789)) (node (node (lf 14698111123) (lf 15033172052) (lf 14698111123) (lf 14698111123)) (node (lf 1441185969646010416) (lf 1144031961552699476) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859755) (lf 1153024869437767712) (lf 1859755) (lf 1859755)) (lf 3252619)) (node (node (lf 3825541157) (lf 117653516222508) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1022413882368851988) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 7969876242132420296752) (lf 2056419) (lf 2056419)) (lf 138547391594540))) (node (node (node (lf 1253511) (lf 125353251864660) (lf 1253511) (lf 1253511)) (node (lf 103915996995733) (lf 8855419039062914973748) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410684874907) (lf 15235252284) (lf 120410684874907) (lf 120410684874907)) (lf 17249067261)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 8265069198701746569292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 8191147083631627206676) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 87971266199692) (lf 131956025983066) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907571876035) (lf 1135039055815114836) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177957) (lf 7231916400593078714404) (lf 16175177957) (lf 16175177957)) (lf 3539327)) (node (node (lf 12550758563) (lf 1135039055815114796) (lf 12550758563) (lf 12550758563)) (node (lf 999912930287337614) (lf 1022435872735952918) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549813) (lf 855785091249979448) (lf 16980549813) (lf 16980549813)) (lf 139647037456430))) (node (node (node (lf 5033271307) (lf 1144037459580928096) (lf 5033271307) (lf 5033271307)) (node (lf 34638441930775) (lf 9371783759039157452854) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 124807858159686) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 8412724216084984234060) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 96767089967126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211609)) (node (node (lf 12013854883) (lf 139654889193596) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 9371954915616207143002) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194343) (lf 792724800862027814) (lf 16175194343) (lf 16175194343)) (lf 14630821978)) (node (node (lf 34637904994343) (lf 1135020364117164078) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 1022424878290599968) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 1153040264479834172) (lf 16577781975) (lf 16577781975)) (lf 837769595174993974)))) (node (node (node (node (lf 1335435) (lf 112155823800327) (lf 1335435) (lf 1335435)) (node (lf 131953274978448) (lf 1135039055815114798) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976631447) (lf 1022421580158320678) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 17181638744) (lf 2089211) (lf 2089211))) (node (node (lf 1171471) (lf 13690830892) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 918836584202731578) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699579599) (lf 101164465455116) (lf 140202699579599) (lf 140202699579599)) (lf 3227927)) (node (node (lf 12416393367) (lf 138552156323916) (lf 12416393367) (lf 12416393367)) (node (lf 17047216310) (lf 8855419053356566134862) (lf 17047216310) (lf 17047216310)) (node (lf 614443) (lf 792721502327144480) (lf 614443) (lf 614443)) (lf 3285391)) (node (node (lf 127005875298467) (lf 102260219002924) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 1022407284762116108) (lf 13893214411) (lf 13893214411)) (node (lf 974931) (lf 828759095439196208) (lf 974931) (lf 974931)) (lf 102263507337260))) (node (node (node (lf 122887) (lf 113258758045774) (lf 122887) (lf 122887)) (node (lf 6863008549520194945170) (lf 8265060178308352278580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384921) (lf 140749300326448) (lf 14564384921) (lf 14564384921)) (lf 115457101795695841518534718)) (node (node (lf 10805715085) (lf 688174) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 9298122885732774887482) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345441441) (lf 9530310670) (lf 141302345441441) (lf 141302345441441)) (lf 3359023)) (node (node (lf 120409073868947) (lf 16912449620) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 1135026961187029076) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023323630321834) (lf 107762877497376) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375485)) (node (node (lf 7046897705) (lf 138546787287084) (lf 7046897705) (lf 7046897705)) (node (lf 1062962225558880396) (lf 1022424877485293588) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056518695862450) (lf 8191246178216592326704) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100064484048942))) (node (node (node (lf 1253509) (lf 138547525812308) (lf 1253509) (lf 1253509)) (node (lf 134702591025317) (lf 9298167918430513791028) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020317460381850) (lf 12751495230) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249067233)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 1026932871938080844) (lf 1548349) (lf 1548349)) (node (lf 64328208785445) (lf 7231970434992514236436) (lf 64328208785445) (lf 64328208785445)) (lf 3375425)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 9298140915524447191126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 7010591500505180471332) (lf 15906676941) (lf 15906676941)) (lf 1105966)) (node (node (lf 33538393350181) (lf 1144013269854748718) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1022413882771505178) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8191327247407931654200) (lf 8523800663) (lf 8523800663)) (lf 918833288956182580))) (node (node (node (lf 11476770955) (lf 1135032459349426276) (lf 11476770955) (lf 11476770955)) (node (lf 34638307581975) (lf 8043708257722201391158) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001999) (lf 1859688) (lf 53332690001999) (lf 53332690001999)) (lf 3227913)) (node (node (lf 819738705199775878) (lf 12482936890) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 9371954907919625748556) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 7010609507207108591638) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490139)) (node (node (lf 29140078370853) (lf 119852807602220) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 9298239996915272777818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 7231952430489609371686) (lf 16040911055) (lf 16040911055)) (lf 15301910628)) (node (node (lf 91277957943850287122169894) (lf 125351037141038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1022439171941974048) (lf 1761367) (lf 1761367)) (node (lf 17249001657) (lf 118760007204926) (lf 17249001657) (lf 17249001657)) (lf 1008906381149601846))))) (node (node (node (node (node (lf 286731) (lf 1144014369836744758) (lf 286731) (lf 286731)) (node (lf 62125695688749) (lf 1008926169741606958) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1022418281489170468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753999134936) (lf 108864805060676) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 11476885643) (lf 1144040758250029158) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 8486466144289054965814) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451407) (lf 17181728872) (lf 69825364451407) (lf 69825364451407)) (lf 3195149)) (node (node (lf 1677910037) (lf 126456320278586) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 9372026965513663807564) (lf 8523341879) (lf 8523341879)) (node (lf 62129454227497) (lf 96767358402586) (lf 62129454227497) (lf 62129454227497)) (lf 3391845)) (node (node (lf 810740302977712260) (lf 918833285130780716) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 9371972933313251541088) (lf 7047159881) (lf 7047159881)) (node (lf 1657386792662171696) (lf 1153024869840420902) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 16912449541))) (node (node (node (lf 7158066364012550996100) (lf 1008918475643289676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959840803) (lf 8486322028001467220020) (lf 3959840803) (lf 3959840803)) (node (lf 8191327264458147414166) (lf 140752723427366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304224653501)) (node (node (lf 113259362508934) (lf 15033172012) (lf 113259362508934) (lf 113259362508934)) (node (lf 3825639449) (lf 9371864826031473524794) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446862) (lf 9396092940) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3424547)) (node (node (lf 12416458905) (lf 123159127523406) (lf 12416458905) (lf 12416458905)) (node (lf 4228325425) (lf 9372026966613175435342) (lf 4228325425) (lf 4228325425)) (node (lf 1941707) (lf 8191183119025716002848) (lf 1941707) (lf 1941707)) (lf 3482023)) (node (node (lf 1035927981061849222) (lf 1144016568389681196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 140752723214348) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 8191201142220318539824) (lf 2023669) (lf 2023669)) (lf 9060384812))) (node (node (node (lf 1237127) (lf 1080977169192976462) (lf 1237127) (lf 1237127)) (node (lf 33538661720085) (lf 963869282075836468) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087579) (lf 12348842040) (lf 6376087579) (lf 6376087579)) (lf 140204310257855)) (node (node (lf 1543675923) (lf 16107044910) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559987) (lf 8855446063959214129210) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752589619360) (lf 87970862596116) (lf 140752589619360) (lf 140752589619360)) (lf 3473717)) (node (node (lf 10403094669) (lf 126458199326806) (lf 10403094669) (lf 10403094669)) (node (lf 8338874188302428700867) (lf 1135030259721961556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194605) (lf 17181179936) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 12416524453) (lf 1144034160575987756) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534031) (lf 1022405086409916438) (lf 52232104534031) (lf 52232104534031)) (node (lf 7852564565) (lf 17181311024) (lf 7852564565) (lf 7852564565)) (lf 117656670355502))) (node (node (node (lf 1646737) (lf 1080981567373705302) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759956) (lf 9298194940028278063156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107603021) (lf 15235317828) (lf 6107603021) (lf 6107603021)) (lf 17248952545)) (node (node (lf 10182836929063844724740) (lf 113261912113206) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860085) (lf 8265105227498765598796) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 107762072190996) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342661)) (node (node (lf 123156108083344) (lf 138553766936676) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687948871) (lf 9371954913417183887446) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 104464611000356) (lf 7584210991) (lf 7584210991)) (lf 12483354682)) (node (node (lf 90673421238059478307651620) (lf 1144016568389681198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 124804905369626) (lf 14430134467) (lf 14430134467)) (node (lf 2089207) (lf 855787290273235004) (lf 2089207) (lf 2089207)) (lf 1026919680147488820)))) (node (node (node (node (lf 1204357) (lf 102263507550266) (lf 1204357) (lf 1204357)) (node (lf 7583703085) (lf 1144034160575987758) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 11006664740) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753998905528) (lf 17181474884) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 9887652990688889487364) (lf 1144046255204073479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107859607) (lf 9371927874227233570870) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 6493992581253686394892) (lf 140202833862875) (lf 140202833862875)) (lf 3244303)) (node (node (lf 2214797333) (lf 13690896460) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 1135020364117213262) (lf 69823216705583) (lf 69823216705583)) (node (lf 893027) (lf 1153011675298037792) (lf 893027) (lf 893027)) (lf 3457383)) (node (node (lf 1026919682362613892) (lf 1080962874132037676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118760746303684) (lf 9372026976508780085344) (lf 118760746303684) (lf 118760746303684)) (node (lf 1153054011731837104) (lf 1153029267886997542) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 17046741118))) (node (node (node (lf 303109) (lf 1035940073541779532) (lf 303109) (lf 303109)) (node (lf 12148170915) (lf 837768492375031860) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1022421580829409328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606910140)) (node (node (lf 3288473615) (lf 16912449580) (lf 3288473615) (lf 3288473615)) (node (lf 12416639145) (lf 963872580610719802) (lf 12416639145) (lf 12416639145)) (node (lf 6510338081) (lf 91268994875406) (lf 6510338081) (lf 6510338081)) (lf 3227943)) (node (node (lf 50031738707987) (lf 139651802185806) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094107681) (lf 1035945568885194836) (lf 4094107681) (lf 4094107681)) (node (lf 1958091) (lf 103364830920736) (lf 1958091) (lf 1958091)) (lf 3424627)) (node (node (lf 3825541159) (lf 1035940071326973996) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 15234875406) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 7969849220534656024624) (lf 2023651) (lf 2023651)) (lf 126452763508780))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573268) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 101716973740197) (lf 8265105214304626065460) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066955) (lf 1022421581634715708) (lf 122610245066955) (lf 122610245066955)) (lf 9445881521099733975230)) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 9371972912422530613306) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 7231916391796985692180) (lf 1876195) (lf 1876195)) (lf 3359035)) (node (node (lf 12684894357) (lf 123159932829786) (lf 12684894357) (lf 12684894357)) (node (lf 55531042086981) (lf 1144039658134208596) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389501005) (lf 6789194542823244169252) (lf 8389501005) (lf 8389501005)) (lf 3441023)) (node (node (lf 3154485291) (lf 1144037459110920236) (lf 3154485291) (lf 3154485291)) (node (lf 122609439695047) (lf 1022420479572934678) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007269) (lf 103366441533496) (lf 2007269) (lf 2007269)) (lf 131950455947310))) (node (node (node (lf 7379454317793767374980) (lf 1026943869403299936) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 8389402709) (lf 15235334214) (lf 8389402709) (lf 8389402709)) (lf 3416479)) (node (node (lf 12147925139) (lf 125356540198966) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 8855419052257054507084) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 6936723451720333836310) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 8486511200076538052698) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735119) (lf 6789194543922755797030) (lf 8523735119) (lf 8523735119)) (lf 1089620)) (node (node (lf 90673421238059478307602444) (lf 1026933971449659438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981902380672499858) (lf 1022418281220735008) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114783975) (lf 122058407919676) (lf 17114783975) (lf 17114783975)) (lf 1135006071070359604)))) (node (node (node (node (lf 1335431) (lf 1135009369605242938) (lf 1335431) (lf 1335431)) (node (lf 131953274978448) (lf 1135032458745249838) (lf 131953274978448) (lf 131953274978448)) (node (lf 122610110881943) (lf 140752723410980) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007707) (lf 17181491270) (lf 1007707) (lf 1007707))) (node (node (lf 13758472331) (lf 376876) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 9371981917422762115126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099727) (lf 6936768482219049484300) (lf 122610245099727) (lf 122610245099727)) (lf 3326229)) (node (node (lf 5972959257) (lf 125358016593996) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044470) (lf 9298122896727891165262) (lf 139650796044470) (lf 139650796044470)) (node (lf 909387) (lf 7010555469509138186272) (lf 909387) (lf 909387)) (lf 3359083)) (node (node (lf 88859811084653856798556166) (lf 1008906378532012076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214723) (lf 9372081021903331885156) (lf 5302214723) (lf 5302214723)) (node (lf 958547) (lf 7010591507102250238000) (lf 958547) (lf 958547)) (lf 98964972404780))) (node (node (node (lf 1351813) (lf 1135019265344110668) (lf 1351813) (lf 1351813)) (node (lf 12282388627) (lf 9297996781644673400884) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210304249880) (lf 1022435874480783408) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 14093884496544902529086)) (node (node (lf 9731956877) (lf 12482723886) (lf 9731956877) (lf 9731956877)) (node (lf 833265998702641304) (lf 1135009369000935482) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345490649) (lf 7010609502809062080526) (lf 141302345490649) (lf 141302345490649)) (lf 3440941)) (node (node (lf 12550627467) (lf 15301640276) (lf 12550627467) (lf 12550627467)) (node (lf 1441185969646010400) (lf 1008926169741606996) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 2056395) (lf 104464342564896) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 7046766629) (lf 119852807913516) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 1022418280415428628) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 8191237171017337569328) (lf 1859795) (lf 1859795)) (lf 139646903238700))) (node (node (node (lf 1384583) (lf 126452897726548) (lf 1384583) (lf 1384583)) (node (lf 103916265447589) (lf 9298140896832749518900) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331868874) (lf 1022435875286089788) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304359002353)) (node (node (lf 12013723795) (lf 119858847760436) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 963882476215369804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1153018271562596372) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 103364831690900) (lf 138553095848026) (lf 103364831690900) (lf 103364831690900)) (node (lf 125907840311491) (lf 1144046255204073556) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980517101) (lf 96768029491236) (lf 16980517101) (lf 16980517101)) (lf 1089580)) (node (node (lf 12550758539) (lf 1144046255204073516) (lf 12550758539) (lf 12550758539)) (node (lf 1071970524325265550) (lf 1022439171270885398) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443547829) (lf 1153025970560024632) (lf 16443547829) (lf 16443547829)) (lf 819754097153851444))) (node (node (node (lf 1812062219) (lf 1144037459715145824) (lf 1812062219) (lf 1812062219)) (node (lf 65425170178103) (lf 8855355989767643299894) (lf 65425170178103) (lf 65425170178103)) (node (lf 53332690034775) (lf 140752723689542) (lf 53332690034775) (lf 53332690034775)) (lf 3383707)) (node (node (lf 10256632912558071889926) (lf 139650191573046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16980091067) (lf 8486511192379956658252) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 1153018271696814102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277145)) (node (node (lf 8338730055520019054755) (lf 98959536537644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 8855464095949909688410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114734831) (lf 1153018272770555942) (lf 17114734831) (lf 17114734831)) (lf 14630838362)) (node (node (lf 26941189316623) (lf 1144027563506122798) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433477) (lf 1022425977802244128) (lf 7852433477) (lf 7852433477)) (node (lf 16577781943) (lf 107764890763326) (lf 16577781943) (lf 16577781943)) (lf 918834388467810358)))) (node (node (node (node (lf 1597579) (lf 112159246417996) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1144046255204073518) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1022424878693253158) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 14899019870) (lf 2056411) (lf 2056411))) (node (node (lf 9961448974183116652550) (lf 13825065004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 8043699252721969889338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9371954918371161194702) (lf 7010609501709550452748) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277079)) (node (node (lf 14563877015) (lf 139651667968076) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044470) (lf 9371927887421373104206) (lf 139650796044470) (lf 139650796044470)) (node (lf 109412288176133264657432618) (lf 1153018272367902752) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375473)) (node (node (lf 819747502366670982) (lf 981886979388424236) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980291) (lf 1022413881831981068) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 1153022671488221232) (lf 974899) (lf 974899)) (lf 112159112134700))) (node (node (node (lf 188423) (lf 963883579015348302) (lf 188423) (lf 188423)) (node (lf 1482805) (lf 8855355988668131672116) (lf 1482805) (lf 1482805)) (node (lf 15101272265) (lf 140752723509296) (lf 15101272265) (lf 15101272265)) (lf 141304358953183)) (node (node (lf 11879456909) (lf 14362001454) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 8265123232001670463546) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668568) (lf 17181032462) (lf 140752589668568) (lf 140752589668568)) (lf 3408175)) (node (node (lf 981886983751221386) (lf 17046683732) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 1144034160575987796) (lf 13624713411) (lf 13624713411)) (node (lf 1941613) (lf 108862389141536) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 11342766245) (lf 139646433132588) (lf 11342766245) (lf 11342766245)) (node (lf 129756131049612) (lf 9932922900) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007157) (lf 1153030368069730352) (lf 2007157) (lf 2007157)) (lf 102263507337262))) (node (node (node (lf 1384581) (lf 139646903238740) (lf 1384581) (lf 1384581)) (node (lf 134702591025301) (lf 9371954894725486215220) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 15235268670) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304358904033)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 1035940071327039564) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280644) (lf 7969840197942238478356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 9371927891819419615318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484301) (lf 828752498369429540) (lf 16980484301) (lf 16980484301)) (lf 12080685108)) (node (node (lf 26941055082509) (lf 981884780365135918) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1022418280818081818) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 7231979464182001549372) (lf 8523800631) (lf 8523800631)) (lf 918833289090400308))) (node (node (node (lf 13624254603) (lf 1144039658604183652) (lf 13624254603) (lf 13624254603)) (node (lf 65425170161703) (lf 8265069186607118663734) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701911) (lf 2097379) (lf 69825498701911) (lf 69825498701911)) (lf 3260681)) (node (node (lf 963853893275631750) (lf 117660227125306) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341815) (lf 8855464088253328293964) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 104463671476246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 55528894341157) (lf 123151745138732) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 9372026973210245202010) (lf 4899528773) (lf 4899528773)) (node (lf 17114718415) (lf 101166210285606) (lf 17114718415) (lf 17114718415)) (lf 15301927012)) (node (node (lf 91277957943850287122169870) (lf 131948912214062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721031) (lf 124805308022816) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248985305) (lf 122058542137406) (lf 17248985305) (lf 17248985305)) (lf 1026920779524898870))))) (node (node (node (node (node (lf 286739) (lf 1144014369970962486) (lf 286739) (lf 286739)) (node (lf 7583703087) (lf 1026940568519524398) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151126) (lf 1022420480512458788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134904) (lf 1153030369411907652) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 13624369291) (lf 1135039056419192944) (lf 13624369291) (lf 13624369291)) (node (lf 105015777091751) (lf 9298122883533751631926) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 78074720927756) (lf 69825364418639) (lf 69825364418639)) (lf 3244301)) (node (node (lf 2214797335) (lf 131953878499386) (lf 2214797335) (lf 2214797335)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 13282160193960348811304) (lf 8191147086930162090010) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424613)) (node (node (lf 1026913085091496068) (lf 98961684070444) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 9298194964217533874272) (lf 13490512069) (lf 13490512069)) (node (lf 140753663541484) (lf 7231979452087373643814) (lf 140753663541484) (lf 140753663541484)) (lf 16912523388))) (node (node (node (lf 1089541) (lf 1008918475777507404) (lf 1089541) (lf 1089541)) (node (lf 3959840787) (lf 9371765743541136310324) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 1022418282294476848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609606975724)) (node (node (lf 1187857) (lf 15301640236) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 8043708259921224646714) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1144036915530088654) (lf 17181016076) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3195173)) (node (node (lf 14563942553) (lf 126457662455886) (lf 14563942553) (lf 14563942553)) (node (lf 4228325409) (lf 981902372551442516) (lf 4228325409) (lf 4228325409)) (node (lf 1941675) (lf 828750299346173984) (lf 1941675) (lf 1941675)) (lf 3539313)) (node (node (lf 1384489) (lf 112155823800364) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1022408384407977998) (lf 13893197963) (lf 13893197963)) (node (lf 2007267) (lf 1153024870511509552) (lf 2007267) (lf 2007267)) (lf 117656804573228))) (node (node (node (lf 1368199) (lf 1135020364721520718) (lf 1368199) (lf 1368199)) (node (lf 93091568025198314593337380) (lf 1080962874132299828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107521051) (lf 15235219512) (lf 6107521051) (lf 6107521051)) (lf 140203773386943)) (node (node (lf 1812111379) (lf 16912449582) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 9298167921729048674362) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 6493992585651732906004) (lf 827491) (lf 827491)) (lf 3424567)) (node (node (lf 12684845205) (lf 131955757547606) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 1144037459110920276) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 6789149506826970382372) (lf 8389501029) (lf 8389501029)) (lf 3359103)) (node (node (lf 12416589993) (lf 1035951066443415596) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 1022407285433204758) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564533) (lf 1153040263674527792) (lf 7852564533) (lf 7852564533)) (lf 125353251864622))) (node (node (node (lf 1384601) (lf 1008926172358901850) (lf 1384601) (lf 1384601)) (node (lf 9002839869819446395028) (lf 9371981916323250487348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389353557) (lf 1022435875822960708) (lf 8389353557) (lf 8389353557)) (lf 1157564759124345056)) (node (node (lf 10182981044251920580612) (lf 12214501430) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570860077) (lf 8265123241897275113548) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062975421309026468) (lf 17181081620) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162439)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 9298194958719975735382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 107763145932836) (lf 8523735143) (lf 8523735143)) (lf 13691297868)) (node (node (lf 90673421184014633310388236) (lf 112155823800366) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134419) (lf 1022407286104293408) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 7969876248729490063420) (lf 2023655) (lf 2023655)) (lf 1035926879268028468)))) (node (node (node (node (lf 1335429) (lf 1026922978548154426) (lf 1335429) (lf 1335429)) (node (lf 7583703081) (lf 1080987063388209198) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748119) (lf 15235055652) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753864687800) (lf 140750642544708) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 9887797105876965343236) (lf 1144046255808168048) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669463) (lf 9371954895824997842998) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025162959) (lf 90169349013516) (lf 123710025162959) (lf 123710025162959)) (lf 3195157)) (node (node (lf 3825410069) (lf 117661435084876) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672815) (lf 1144027563506171982) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007725) (lf 91270202834976) (lf 1007725) (lf 1007725)) (lf 3178857)) (node (node (lf 1368103) (lf 1135006070465789996) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9372081019704308629600) (lf 1663051) (lf 1663051)) (node (lf 140753663541424) (lf 122056931524646) (lf 140753663541424) (lf 140753663541424)) (lf 17046757502))) (node (node (node (lf 565253) (lf 1080976069681348684) (lf 565253) (lf 565253)) (node (lf 12148170899) (lf 8043618184630142189620) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1022424879364341808) (lf 1777753) (lf 1777753)) (lf 1139548161054703804)) (node (node (lf 2214731789) (lf 17046683692) (lf 2214731789) (lf 2214731789)) (node (lf 12416639129) (lf 981886979388637242) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018337) (lf 6936768483318561112078) (lf 53332690018337) (lf 53332690018337)) (lf 3260711)) (node (node (lf 50031738707979) (lf 14362001492) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094042145) (lf 1080981565829988436) (lf 4094042145) (lf 4094042145)) (node (lf 1958059) (lf 7969840204539308245024) (lf 1958059) (lf 1958059)) (lf 3473779)) (node (node (lf 7046766631) (lf 1080976068271767596) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1022405086275698708) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 1153025970023153712) (lf 2023635) (lf 2023635)) (lf 131950321729580))) (node (node (node (lf 1106053) (lf 119855827861588) (lf 1106053) (lf 1106053)) (node (lf 101716973740181) (lf 9298122882434240004148) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 1022424880169648188) (lf 122610245066907) (lf 122610245066907)) (lf 9445881521099197104318)) (node (node (lf 12013707411) (lf 113261777895476) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 9372026955618059157562) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 96766955749396) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 12684894349) (lf 125358956118106) (lf 12684894349) (lf 12684894349)) (node (lf 97926090784102505085681668) (lf 1135033558256894036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389500973) (lf 6936768495413189017636) (lf 8389500973) (lf 8389500973)) (lf 3473791)) (node (node (lf 3959791659) (lf 1144039658134208556) (lf 3959791659) (lf 3959791659)) (node (lf 122609439662223) (lf 1022425977131155478) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007221) (lf 8191201146618365050936) (lf 2007221) (lf 2007221)) (lf 138547391594542))) (node (node (node (lf 1006739467) (lf 1080987064931844192) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 7600896327959819272246) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402701) (lf 1022435875957178438) (lf 8389402701) (lf 8389402701)) (lf 3482023)) (node (node (lf 12147957909) (lf 126456051843126) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 9298140910026889052236) (lf 68723570810925) (lf 68723570810925)) (node (lf 65427989127207) (lf 91269531746326) (lf 65427989127207) (lf 65427989127207)) (lf 3424599)) (node (node (lf 12013838499) (lf 138554572243056) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 8855446081551400173658) (lf 127007486173379) (lf 127007486173379)) (node (lf 8523735087) (lf 6936768496512700645414) (lf 8523735087) (lf 8523735087)) (lf 1106004)) (node (node (lf 26941189349415) (lf 1035941170838618158) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973385285) (lf 1022420480244023328) (lf 5973385285) (lf 5973385285)) (node (lf 17114783959) (lf 17181409340) (lf 17114783959) (lf 17114783959)) (lf 1144013270325116980)))) (node (node (node (node (lf 1597575) (lf 1144016568860000314) (lf 1597575) (lf 1597575)) (node (lf 16107577488) (lf 1144039658134208558) (lf 16107577488) (lf 16107577488)) (node (lf 119311441649815) (lf 1022418281623388198) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 8191327255104513048646) (lf 1007675) (lf 1007675))) (node (node (lf 13758505101) (lf 12080021548) (lf 13758505101) (lf 13758505101)) (node (lf 9076653869361651925158) (lf 9372026953419035902006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612375) (lf 96766418878476) (lf 140202699612375) (lf 140202699612375)) (lf 3162391)) (node (node (lf 10268893333) (lf 126457528238156) (lf 10268893333) (lf 10268893333)) (node (lf 139650796044470) (lf 9371909873022863589454) (lf 139650796044470) (lf 139650796044470)) (node (lf 909355) (lf 96767761055776) (lf 909355) (lf 909355)) (lf 3391851)) (node (node (lf 88859811120682653817520134) (lf 1144014369366392876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 9372081023002843512934) (lf 6107553867) (lf 6107553867)) (node (lf 958515) (lf 101166881374256) (lf 958515) (lf 958515)) (lf 100064484048940))) (node (node (node (lf 1613957) (lf 1144026463994478597) (lf 1613957) (lf 1613957)) (node (lf 12550824099) (lf 9371783757939645825076) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 1022439173015715888) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902398014)) (node (node (lf 10805715087) (lf 13690830894) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 1144016568389894202) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 104463134605326) (lf 123710025179297) (lf 123710025179297)) (lf 3457325)) (node (node (lf 14698111115) (lf 15435874388) (lf 14698111115) (lf 14698111115)) (node (lf 1441185969645944864) (lf 1035947767908483156) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 2056363) (lf 8191210140623480274976) (lf 2056363) (lf 2056363)) (lf 3187075)) (node (node (lf 3825606697) (lf 123151745450028) (lf 3825606697) (lf 3825606697)) (node (lf 129756131049668) (lf 1022420479438716948) (lf 129756131049668) (lf 129756131049668)) (node (lf 1859763) (lf 1153029268558086192) (lf 1859763) (lf 1859763)) (lf 139647037456428))) (node (node (node (lf 1646727) (lf 131950455947348) (lf 1646727) (lf 1646727)) (node (lf 103916265447573) (lf 9371927873127721943092) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126021967331868826) (lf 124807187071036) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304359002337)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 981896874993287244) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 64328477483045) (lf 7010591491709087449108) (lf 64328477483045) (lf 64328477483045)) (lf 3522875)) (node (node (lf 103364831690892) (lf 139652607492186) (lf 103364831690892) (lf 103364831690892)) (node (lf 125907840344261) (lf 1144052852273938516) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177933) (lf 792723701350400036) (lf 16175177933) (lf 16175177933)) (lf 1105964)) (node (node (lf 102266058326154) (lf 1144052852273938476) (lf 102266058326154) (lf 102266058326154)) (node (lf 1071978770998050958) (lf 124804636934166) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 122058139484216) (lf 2023543) (lf 2023543)) (lf 819754097288069172))) (node (node (node (lf 9597722763) (lf 1035953267547095140) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 9371864823832450269238) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034767) (lf 15235481688) (lf 53332690034767) (lf 53332690034767)) (lf 3178761)) (node (node (lf 10256777027746147745798) (lf 112162668904506) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 8855446073854818779212) (lf 16980091061) (lf 16980091061)) (node (lf 1108016365720846534) (lf 6936804516513626652694) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359067)) (node (node (lf 1351717) (lf 100059182383148) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9371972930014716657754) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 6936804525309719674918) (lf 16175194319) (lf 16175194319)) (lf 15033475168)) (node (node (lf 34637904994319) (lf 119852807913518) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704818709) (lf 15235022880) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 7969876249829001691198) (lf 16577650871) (lf 16577650871)) (lf 100064484294710)))) (node (node (node (node (lf 1335443) (lf 963882479503720524) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 1144052852273938478) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 11140882470) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 17181687902) (lf 2056379) (lf 2056379))) (node (node (lf 9961593089371192508422) (lf 688172) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653868811560468630) (lf 8265060181606887161914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708973774) (lf 104463000387596) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211553)) (node (node (lf 10805780629) (lf 13825114190) (lf 10805780629) (lf 10805780629)) (node (lf 4228358201) (lf 8855446074954330406990) (lf 4228358201) (lf 4228358201)) (node (lf 1958125) (lf 6936804522011184791584) (lf 1958125) (lf 1958125)) (lf 3408241)) (node (node (lf 1035920284480454790) (lf 1008908577555300396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 1022424876948422668) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 7010609521500759752752) (lf 811059) (lf 811059)) (lf 112159246352428))) (node (node (node (lf 319495) (lf 981897977524863054) (lf 319495) (lf 319495)) (node (lf 33538930286629) (lf 9371864822732938641460) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272217) (lf 1022420481854636088) (lf 15101272217) (lf 15101272217)) (lf 141304358953151)) (node (node (lf 11879587985) (lf 14630469678) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 8855419042361449857082) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958062240) (lf 5903633724897170210836) (lf 123709958062240) (lf 123709958062240)) (lf 3457327)) (node (node (lf 10805797013) (lf 119861129461846) (lf 10805797013) (lf 10805797013)) (node (lf 14161584323) (lf 1026943867054456916) (lf 14161584323) (lf 14161584323)) (node (lf 7584194661) (lf 118757993938976) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 11879653543) (lf 1008926169741606956) (lf 11879653543) (lf 11879653543)) (node (lf 1062962225558880396) (lf 15234924564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566565) (lf 118759067680816) (lf 8389566565) (lf 8389566565)) (lf 112159112134702))) (node (node (node (lf 1646725) (lf 139647037456468) (lf 1646725) (lf 1646725)) (node (lf 103915996881045) (lf 8855464075059188760628) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510305365) (lf 1022435875420307518) (lf 6510305365) (lf 6510305365)) (lf 17249050865)) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 1080976068271833164) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280612) (lf 7231979442191768993812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473729)) (node (node (lf 1297089471455625232) (lf 138553498501216) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878448541828) (lf 8412724221582542372950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211047) (lf 7010609514903689986084) (lf 7584211047) (lf 7584211047)) (lf 12214902838)) (node (node (lf 33538124849165) (lf 1035927976698888238) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 1022420479841370138) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 104466221613116) (lf 7986798679) (lf 7986798679)) (lf 927840488345157684))) (node (node (node (lf 10403045515) (lf 1144039658738401380) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855654) (lf 9298086854736732602422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701903) (lf 1022439175700070488) (lf 69825498701903) (lf 69825498701903)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 119859250413626) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341807) (lf 9371972922318135263308) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 122055857782806) (lf 62129454243941) (lf 62129454243941)) (lf 3473761)) (node (node (lf 88253503491431971867082756) (lf 138546786975788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 9372081016405773746266) (lf 7047028807) (lf 7047028807)) (node (lf 1974385) (lf 828753597881057318) (lf 1974385) (lf 1974385)) (lf 15436144742)) (node (node (lf 91277957943850287122137102) (lf 138546787287086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775720983) (lf 140752723378208) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248985273) (lf 12751536190) (lf 17248985273) (lf 17248985273)) (lf 1035927978779656246))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918836587491065914) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288703017) (lf 1080983764853276718) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038389123694614) (lf 1022424878559035428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153056760913395896) (lf 122058944790596) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 7453250302387237781643) (lf 1144046255204073477) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091735) (lf 8265123229802647207990) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 81373255860236) (lf 123710025195735) (lf 123710025195735)) (lf 3293453)) (node (node (lf 3825410071) (lf 138550948364346) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 1035941170838667342) (lf 34638576148527) (lf 34638576148527)) (node (lf 13282160193960214593576) (lf 17181130778) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457381)) (node (node (lf 8412526037914533249156) (lf 981883680853491756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 9371981940512506298464) (lf 14564270279) (lf 14564270279)) (node (lf 1153054011731837104) (lf 104464745218086) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 16912449543))) (node (node (node (lf 106501) (lf 1026932874152804428) (lf 106501) (lf 106501)) (node (lf 12282405043) (lf 7527109350565335220276) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 846773493613166640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345131196)) (node (node (lf 1140973581) (lf 15435874348) (lf 1140973581) (lf 1140973581)) (node (lf 101717107974297) (lf 8265069188806141919290) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 87970459942926) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 14564139161) (lf 131955220676686) (lf 14564139161) (lf 14564139161)) (node (lf 4228259873) (lf 1008923970718318676) (lf 4228259873) (lf 4228259873)) (node (lf 1958115) (lf 1153022670414479392) (lf 1958115) (lf 1958115)) (lf 3359091)) (node (node (lf 2751782949) (lf 981896874993221676) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1022421578547707918) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 7231979457584931782704) (lf 2007251) (lf 2007251)) (lf 119855827861548))) (node (node (node (lf 1630343) (lf 1135020364855738446) (lf 1630343) (lf 1630343)) (node (lf 93091568025196665124454420) (lf 1135006070466052148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 124806918635576) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099734106334)) (node (node (lf 1812127763) (lf 17046683694) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 9371954898024021098554) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 7010501419716539875348) (lf 843875) (lf 843875)) (lf 3227961)) (node (node (lf 12684845197) (lf 138552827412566) (lf 12684845197) (lf 12684845197)) (node (lf 55531042021443) (lf 1080989262411497556) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315693645) (lf 7010510435711887654948) (lf 7315693645) (lf 7315693645)) (lf 3383707)) (node (node (lf 828759099802173604) (lf 1080987063388209196) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12322920488879339946054) (lf 1022408384944848918) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852433461) (lf 140749300367408) (lf 7852433461) (lf 7852433461)) (lf 126452763508782))) (node (node (node (lf 1646745) (lf 1080983766396960858) (lf 1646745) (lf 1646745)) (node (lf 9002857884217955877012) (lf 9372026952319524274228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389353549) (lf 124807723941956) (lf 8389353549) (lf 8389353549)) (lf 3162371)) (node (node (lf 83418980840614172431630340) (lf 119858981978166) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074925) (lf 8412697194487219961932) (lf 4094074925) (lf 4094074925)) (node (lf 1099004218327990436) (lf 6789122477532624715798) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457359)) (node (node (lf 87650737709102135901454371) (lf 131956831289446) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 113812943986883) (lf 9371981935014948159574) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449927759) (lf 1153029267752779812) (lf 7449927759) (lf 7449927759)) (lf 13691314252)) (node (node (lf 90673421238059478307651596) (lf 1144026463994478638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569923) (lf 1022408385615937568) (lf 14698569923) (lf 14698569923)) (node (lf 2023639) (lf 1153029269363392572) (lf 2023639) (lf 2023639)) (lf 1035926879402246196)))) (node (node (node (node (lf 1138823) (lf 1035930177802911802) (lf 1138823) (lf 1138823)) (node (lf 11879645328) (lf 1135030259721961518) (lf 11879645328) (lf 11879645328)) (node (lf 122610110881991) (lf 1022435873675477028) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 122059079008326) (lf 1024123) (lf 1024123))) (node (node (lf 9887797121270329483268) (lf 1144052852743716988) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015642841255) (lf 9371972910223507357750) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862871) (lf 1153011673955860492) (lf 140202833862871) (lf 140202833862871)) (lf 3227925)) (node (node (lf 5972893717) (lf 119860458373196) (lf 5972893717) (lf 5972893717)) (node (lf 140200551866551) (lf 8043744299713359953998) (lf 140200551866551) (lf 140200551866551)) (node (lf 892971) (lf 6789194540624220913696) (lf 892971) (lf 892971)) (lf 3211625)) (node (node (lf 56628540203047) (lf 1144013269854748716) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 9371981942711529554020) (lf 5302231115) (lf 5302231115)) (node (lf 140753663525040) (lf 17181229094) (lf 140753663525040) (lf 140753663525040)) (lf 8925855788))) (node (node (node (lf 1155205) (lf 1080976069815566412) (lf 1155205) (lf 1155205)) (node (lf 12550856883) (lf 8264979113515059462196) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1022425978875985968) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 3288473613) (lf 12080021550) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 1008908577555513402) (lf 12416622761) (lf 12416622761)) (node (lf 6510288929) (lf 96766553096206) (lf 6510288929) (lf 6510288929)) (lf 3375405)) (node (node (lf 12550627475) (lf 14630469716) (lf 12550627475) (lf 12550627475)) (node (lf 3825606689) (lf 1135024762163740756) (lf 3825606689) (lf 3825606689)) (node (lf 1859787) (lf 8191201133424225517600) (lf 1859787) (lf 1859787)) (lf 3539315)) (node (node (lf 3288670245) (lf 1144026463994478636) (lf 3288670245) (lf 3288670245)) (node (lf 5167947789) (lf 1022407285298987028) (lf 5167947789) (lf 5167947789)) (node (lf 2023603) (lf 107763951239216) (lf 2023603) (lf 2023603)) (lf 131950455947308))) (node (node (node (lf 1187975) (lf 123154362794068) (lf 1187975) (lf 1187975)) (node (lf 103915996995749) (lf 8265123228703135580212) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245001371) (lf 12617277500) (lf 122610245001371) (lf 122610245001371)) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 12080283700) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 8043708269816829296716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 7969786154746709934100) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 12684796045) (lf 126458467762266) (lf 12684796045) (lf 12684796045)) (node (lf 97926681115943860034904068) (lf 1144040757645852756) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315497005) (lf 7010555471708161441828) (lf 7315497005) (lf 7315497005)) (lf 3506559)) (node (node (lf 3959808043) (lf 1144040757645852716) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998051014) (lf 15234940950) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549861) (lf 104465953177656) (lf 16980549861) (lf 16980549861)) (lf 139646903238702))) (node (node (node (lf 1812045835) (lf 1135030260460388448) (lf 1812045835) (lf 1812045835)) (node (lf 34638441930791) (lf 8264979114614571089974) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389304397) (lf 1022439174492110918) (lf 8389304397) (lf 8389304397)) (lf 3514795)) (node (node (lf 810731505810817156) (lf 131953610063926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107381) (lf 9371927886321861476428) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 7010555464011580047382) (lf 57731273252903) (lf 57731273252903)) (lf 3178841)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 9298167939321234718810) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 96768163708966) (lf 7449731119) (lf 7449731119)) (lf 14362402902)) (node (node (lf 26941189349391) (lf 1080977167783411758) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973385237) (lf 1022421579755667488) (lf 5973385237) (lf 5973385237)) (node (lf 17114783927) (lf 8191327249606954909756) (lf 17114783927) (lf 17114783927)) (lf 1144013270459334708)))) (node (node (node (node (lf 1204363) (lf 927853682484691020) (lf 1204363) (lf 1204363)) (node (lf 131953274978448) (lf 1135033558256893998) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976631495) (lf 1022420480646676518) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072827) (lf 122060286967896) (lf 2072827) (lf 2072827))) (node (node (lf 918813498284261508) (lf 12482723884) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 9372080996614564446262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612367) (lf 1153018271025725452) (lf 140202699612367) (lf 140202699612367)) (lf 3211543)) (node (node (lf 10805780631) (lf 131955086458956) (lf 10805780631) (lf 10805780631)) (node (lf 17047216314) (lf 8265123242996786741326) (lf 17047216314) (lf 17047216314)) (node (lf 811051) (lf 8191147090228696973344) (lf 811051) (lf 811051)) (lf 3457387)) (node (node (lf 88859811120685952419553286) (lf 918836583665713196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214667) (lf 1022405085738827788) (lf 5302214667) (lf 5302214667)) (node (lf 974947) (lf 8191183127821809025072) (lf 974947) (lf 974947)) (lf 100064618266668))) (node (node (node (lf 1105927) (lf 1144026463994478599) (lf 1105927) (lf 1105927)) (node (lf 12550824083) (lf 918833285667848244) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 124806381764656) (lf 14564384969) (lf 14564384969)) (lf 14093884496544365527102)) (node (node (lf 11879456911) (lf 13825065006) (lf 11879456911) (lf 11879456911)) (node (lf 32439015923739) (lf 8265105217603160948794) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490593) (lf 107761669537806) (lf 141302345490593) (lf 141302345490593)) (lf 3522861)) (node (node (lf 14698373275) (lf 16107044948) (lf 14698373275) (lf 14698373275)) (node (lf 4765294659) (lf 1080983764853276756) (lf 4765294659) (lf 4765294659)) (node (lf 1663147) (lf 1153025968949411872) (lf 1663147) (lf 1663147)) (lf 3219847)) (node (node (lf 7046832169) (lf 131948912214060) (lf 7046832169) (lf 7046832169)) (node (lf 112713499443340) (lf 1022421578950361108) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 108863462883376) (lf 1728691) (lf 1728691)) (lf 98964972404782))) (node (node (node (lf 1187973) (lf 138547391594580) (lf 1187973) (lf 1187973)) (node (lf 101716973625493) (lf 8855446060660679245876) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331803290) (lf 140752723607612) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249067249)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1008918473160163404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 7010609506107596963860) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 103364831641740) (lf 125359358771296) (lf 103364831641740) (lf 103364831641740)) (node (lf 918844288368394372) (lf 8265123247394833252438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980484325) (lf 1153018272636338212) (lf 16980484325) (lf 16980484325)) (lf 1089582)) (node (node (lf 26941055131661) (lf 1080962874132037678) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998018190) (lf 1022405086678351898) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523800679) (lf 17181376568) (lf 8523800679) (lf 8523800679)) (lf 837768495663366196))) (node (node (node (lf 10403029131) (lf 1080989263820882020) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 7896134305132256542774) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701915) (lf 15235530846) (lf 69825498701915) (lf 69825498701915)) (lf 3211529)) (node (node (lf 118209782145171) (lf 113262180548666) (lf 118209782145171) (lf 118209782145171)) (node (lf 138551150198964) (lf 9298167931624653324364) (lf 138551150198964) (lf 138551150198964)) (node (lf 1108016365720846502) (lf 101165136543766) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391835)) (node (node (lf 29140078338083) (lf 5637521452) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466157489772093574) (lf 9298194960918998990938) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114718439) (lf 7010591501604692099110) (lf 17114718439) (lf 17114718439)) (lf 15033491552)) (node (node (lf 34637770711055) (lf 123151745450030) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974708232082422267924) (lf 1022435873407041568) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17249001689) (lf 108864402407486) (lf 17249001689) (lf 17249001689)) (lf 100064618512438)))) (node (node (node (node (lf 1597587) (lf 981896874993221637) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 7600878312461798129716) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 15235072038) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 2097256) (lf 2072701) (lf 2072701))) (node (node (lf 79174434898054) (lf 14362001452) (lf 79174434898054) (lf 79174434898054)) (node (lf 1515577) (lf 8412634134196832010298) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 107761535320076) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277089)) (node (node (lf 12416393365) (lf 117661569302606) (lf 12416393365) (lf 12416393365)) (node (lf 4228358193) (lf 9298167932724164952142) (lf 4228358193) (lf 4228358193)) (node (lf 1941731) (lf 7010591498306157215776) (lf 1941731) (lf 1941731)) (lf 3441009)) (node (node (lf 8486322021408760414342) (lf 1080966172666970156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 15234859020) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 7231970450385677025328) (lf 679987) (lf 679987)) (lf 113258757996588))) (node (node (node (lf 581639) (lf 1008919575289135182) (lf 581639) (lf 581639)) (node (lf 33538930286613) (lf 8486430114392524308532) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008925627905540248) (lf 1022421581366280248) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304358887615)) (node (node (lf 792721505079378060) (lf 15033172014) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 94905178115550791936065562) (lf 9298140900131284402234) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1153045214564909216) (lf 6789077440436839301140) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375413)) (node (node (lf 10805797005) (lf 123159664394326) (lf 10805797005) (lf 10805797005)) (node (lf 13624729795) (lf 1035951066443415636) (lf 13624729795) (lf 13624729795)) (node (lf 8389533805) (lf 122056528871456) (lf 8389533805) (lf 8389533805)) (lf 3441021)) (node (node (lf 12416524455) (lf 1080983764853276716) (lf 12416524455) (lf 12416524455)) (node (lf 129756131000460) (lf 1022435872601735188) (lf 129756131000460) (lf 129756131000460)) (node (lf 8389566549) (lf 122057602613296) (lf 8389566549) (lf 8389566549)) (lf 113258623778862))) (node (node (node (lf 1253521) (lf 1008923973335646294) (lf 1253521) (lf 1253521)) (node (lf 6936804533563976614036) (lf 9298185932829023305780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510305357) (lf 124807321288766) (lf 6510305357) (lf 6510305357)) (lf 17249050849)) (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (node (lf 8389107771) (lf 1135019264605585484) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076771388835266596) (lf 104463537258516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 15100813465) (lf 139653010145376) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878649892996) (lf 8855446079352376918102) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523751535) (lf 8191201135623248773156) (lf 8523751535) (lf 8523751535)) (lf 12214919222)) (node (node (lf 59926403915789) (lf 1135007169977434158) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 1022421579353014298) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7969849227131725791292) (lf 7986798647) (lf 7986798647)) (lf 981883683873701940))) (node (node (node (lf 11476787339) (lf 1135033558861054054) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091763) (lf 1135007169977679926) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909938767) (lf 124809066119256) (lf 52232909938767) (lf 52232909938767)) (lf 3326217)) (node (node (lf 963870386017198214) (lf 123157785346106) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341883) (lf 9371981929517390020684) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498697) (lf 17181098006) (lf 57731273498697) (lf 57731273498697)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 139646432821292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 8855464099248444571744) (lf 5973286981) (lf 5973286981)) (node (lf 1657386792662171752) (lf 1153022670817132582) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 16107217008)) (node (node (lf 1450033) (lf 139646433132590) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1022408385884373028) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443449529) (lf 17181425726) (lf 16443449529) (lf 16443449529)) (lf 1080963975053443126))))))
set_option maxRecDepth 524288 in
private def p23831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18847508f069bc73d446f146e78e461b9a7a9c30505fe1eea7a8c4d71bb53d3e24086309dc73b8c3654f4d8e8619c41984ed58c1e3b5431046f187e21bc2702c40b0b71362e6c584ef1c093d060bd8f409e9708e42dc4f498fd63cee2e68f3a9aef063c1508d769e8f08a417782669e8b0914383c7070e461b0a7a1c1cd05ba3c027a0c5c5098a152410081cb05ce13740f18f3f8e0a1ccc3594f3384023cca79ece9f0da1398e73185a09e7700c401982271e751ae63a386b89e770aa41324b5b834e3082047c04b16b6023a79cc5750b0935e62b986489a8b00cc01a8d451afa135c6bc4f378ae213da79ace5d0db135262628033006a352427884d71b153cce0e581f889c3132c2704f31845e0a52270c5cb09c13cbe02b805b041d3cb639187068cf31cc433c804a9e5716f42a284c504ca098c0ba82d909ba188438287330e7d1bbe37786958e6a1a5278ec43d00d51cde0918f1c8e531cf439485a08cf719ec02546f188660394378868d8e6e1a325b1c46516e110ce1bf843296b71a0c33b4b1788c22c5a590cb3308de2b9258bc46708ca2b5a58ac0c301e92c46588847308ea11dc58a4b1196222c8423f8b62962312042418b10961f2c5c2428b5695ef2d6c23c8b1a95db11ec23e8b0e95bf2bb456f8af708c62d0a56fc45d08be2b7a576cb6f15da11a459c4f29823603e2362c7330d893c9e2e2872b8e661cac2d04f259e1a1b42341c7370d053c8e18b82949e4311745594f1f824a3c7605e806a8d23117442c467b8cf6039438c86909e3714a42c24f19838a083a353c7310d4d3c5e43d887d00d53c5630c861d062d38be71783309e27049c0354f11839a0b9415e4f0f87c20d041b846378c2611dc31b46ff817a058a376c7330dd91ba637f86e88dab1b8436a4f0d8e461c2a35ec51b0d7a1b42751c61506123a8a785c20103f518de17f86369e130dbc27a4f078e8a1b2c782c6110c66166c15c4f039cba1ce2780c61505f63a8a279c4c709e53bfe2eb85650c613bf629785b308b13bee27e85809df30bac10083349def0e641da4ecb8c3a38a416a8e2b046a08dc7654e979d2e012a714c61d0a6e07440e98e288d8f1cc436346c98df61b22339c6730d5d3bd62aa85849de7157c3184ef18e2e146a777c5730c8d3bb631485a708a53bae2f686469dd3183c2ec86349d9318742db8235046e3b2422d473b8c3a1cec22a4ee78c3a04dc22b84550a6e1cee2db82d68cd719ac39d4ee58b7a3b8e33987390c411bd63a386f49dc3184431b4edf8ad618da72ac61d1ca93b7619a8edb8e761cf436d44298bb618d210ac42f0809084610a80610421108e21485ad08453b662b686110bb60c343194ed7874a0e840114ed59d563b4e30885d70aca18ca768c4cd0af20dbc2f884fa9d9f06ec2714ecd9c6e18c2389c6730e26146a37cc4cd09a20672337c66f0df13ade30e8eb68def1cf437b4ecb87523b261d380229d8f0e7c1cd80229d8b150c3a286730e363b0e10585808e131c243a54ec1899e13440114ebf8bb212143184ebd8e761cf438e4ebb9c5a1c6a75cc6b90e8e1c6a75bc2f30c593ad62af8eb38c2218ca758c20b0b053abe26585cf0aae138a756c09907a53aae75087448cdb184433647098e661c22754c1cf03f13a9e0e5820303f11c5638a851a89e70d8c2794ea58176085a336c1cb060a19b235ec7230e2d19b631c874d0cda1af410081f89d47088415c42c1839e0884160440387b6100a318c6110c613a863a387389d3f1c8c35e4e9d8d7a1c8c3a64e9b819203ba74cc04503353a5e38c867a9d2b0ce41b94269806606ec0b4818684bf097c2d482689d2701140de819a8d3b1a3439b869c9d230f8422a4e8f819e03342dc4e8d84520b3a745c0f90bea03ea744c227052d3a1e2d785b70841349625b858a8823102420885b89a33349468781b91a3134960da81b71a493a160b481849d0717341314e81808e0cfc1cc83709c4b132c26783589a8335041c08d3887970f2c712837506720ed2712c38507690f2e1e58e249cff15e473ec3990a7139ee02281bf00d539e61ce85388837106c20b85b89cef133430c85eb0b7139d61598e738b9a099a738c13d0282099a737c253056539b60a4814d04cd1a9639b86a49cd306ec7344e6b8246058a734c04502d2067a733c045037a0682372c7350dc9399639c86730d961c9c15c85170b41142e285850f0b420ae4731c72b0e661b3a730c05f087d397e1ed842f080539763a386ca9c4f389c22d4e5b8c220c2c2b681cf0c6e391415e4e3d898a17142a48e3c86670a841994e598452099a72bc4cb09c1395616882d30b5214943164e538d321cc43454e518bea16e2727c1ff03cd393630d839d08b11b7e3a883350ce319c436f4e4b8712180a1a9c3530045392630d83e109260e8c2294e478c360f8424983a308b539062e0854d05da1882366c6111c8219cc39c8e3b0d9a19ac3a486350c6e164428486209c770aec2ca8e3a9c8b1d24721c73d0d99390630886cb0e8a0aec2cd86349c7f087c15c4e3d82f6137a71dc2bd0a1e188271cc6110ada072c3198e378a361d2438ac73d0e2938d61178235033d38ce19c83850b960d6a718c2010ada0c1419886331c5f1b64716c7470e8938ae22c85b705a938a622c8e2787ce0fa40114e25867e0de2711c5ef0c9d388602f80650431) (q (ReplayFast.packedGroup 6 0x1ccc0b346c18e661b02375c7330dd51b8e39987048daf1b5c37146a98df61c42040c73501011a8e39a86a88b431cbc2d046a18e5a168233fc7270b41059e35181668cfb1a840b3404b8cfe012a33bc67d009519d633b804a8cd319d402540078cd2001a794c7510c713b7e3088ede8573185415c42bb8c2a0aea15fc615057d18e630886388893184c22444dd898a137226fc4c509bd0cfe023833e9e4b010c79445df8c32177a6bcc6191af13c762668f369e1f011c7874eef8c323bba775c6191dd53a2e0218e8a9dfb06ec74c4ecf89963b3a74dc0311d353a560238e949d7f15ac75f4e918c363a42746c61d1d193a160dd8e84833b01140ce419f808a067a0d1c04503450dd6023837486f3011c1bc4373808e0dca1b8c04706e10dde02383768c97186432546498c321922326c6190c99191e30c86468c9f18643274e238c32388a0d0c0450341061601981849c6b011471a44578c36115a22ac61b08a90b5e30e82d688b7186c22d44538c36114a22cc61b08b118a630b862882e713440b94343899e0d0a27dc4cd09f503ee02180fa81fb010c07e41018086040207fc04301fd028e02080a2813f010404f40a18082028204bc02f012d03be01880ee81f3010c07c44e38996138a273c4cb09cd13e626684f889ef133427b44f5899a13d20c1c0330305062e019818a830f00cc0c34189806606221acc03506b10d5e01a835686bb00d41ae435b806a0d6a1afc03506bd0b3e30e82ce85a3187416842d38c3a0b4a16ac61d05a939063078e4089cb132c27244e9899613a2316c6170c5918ae30b862a8c4f185c31346258c2e18926c1c60f1b051f1e01987c69c6715442704e258c363bf237cc0450df1286601a8e248ccf00d471940818cce001a03fc09f00fe020429c49d193a225f6102820b12f9274650c820113a10d061ba84cf068216e2784c5b901b63b8a783c53103a607442dc8ee587c60f940114ee38a623b8a378c10f005a1bc2771c52f010e3b02750c15702a601dc04b433f867e0dca71fc5a50b56180a706c5cb0996138c30281c3024d362e4948485128d36262e586029b0b15240bd81e29b07184c3088b7c9aff179c2ba8d77899a3c226b3c04708452d962eb85d916c918366c58e0c8c17182c2d1860c9ac310ec78e4d498236046430341278c06181409382b29a8f15d4692c39907a91f4e2f482ab0c091f1e0298013030d1d16021804505391b2e3078ee28d7b183c75046738ce61b2a35ac6bf048a0a7c30246338b7a1514310c60f0c41146e266851a8bbf178c6bc44f18d86075e39186b4809b0134293805700b6066e1078586809b1e1401a84e11e36075c27885df0c5e0134006805b1ea61f4c79d819b0626146c6c486330f8a1eec3e385450b7a0b7c76a46338c660b7c407818f0fe118ce2b6860f0d7a176c0c7863310ea1d142a28ee48fa73d4c30787e10f6e1f5c2a285bd0ada0b7c783470b85de35122efc4f1006a1384026800d00b6177c0cd851b0e160c0c18287b88e17013402d800d03361c2c3e287c70f6e15142de8d4505b23b52385c60f006200cc38587e50ffa17341148d450bb6099416c829f1c621eaa385c56d0bae3b4c3a687230e161f4c6a282d91a491f4e3f087d3031e35226a2c0310066173472c4d259da61d34391870b0bae15b435e818f1a92360c17787e08d7b1fec2de8d248bbf015c02d8f3b0bbe1f941078f588bbf13c479d87b7060a00d427087e10b7a151476a82eb0f2513c66a2804d00b6003435e819b0a3600d42708d61009a016c006819b006600d440187cf10f622041898815060213142b485df031e36146a382df039e135c7808f2509e1351601880330eb617347a346bd9e761d6a0ebc785006a1384026800d00b6075c0cd851b0d7a016411d805b0566013402d800d033617041748d450f8a1ee43e3854506063b526a2c2e90b82183c1828d250bb60a847188d7f031e1eaa692c7fb0ffa151476a46bd809a016c00681d70336146c01a84e100b2015c78d86bd1a8a178c6924d4580b208ec02d82b3009a00340cd88030f9e21ec44082a1031e351235ec04d00b600340eb819b0a36016411d82b31e361af46b0880306261f3c44083011aed35862f183111af1342e018802f02a1323e0e78f008e2f073c71f46bd806a138478d86bd0bc635e4018802f0e2e0b1c0a84717806200bc0ab46bd9eae21ea28dc5e51e6d075e35e87850b8200d4270805700b6083c7ac81d70f8a1ea443a82e9060a153476a41d78a8a3d6c0bd82ed098a015c02d820f0b82183c0178033006a18846b38c8f1aae1d040eb82010e461f1c38b85650a360ebc1c683bd0f791af678d85e91a16358401a84e10d7a21ea6b0c05900ae016c692ceef0ae6083c69281628d7b08ec3c280570066016c78d84c50a8a358410782f71eb21af26b0c5e900ae00cc02d8f510f9e083c7aa4d0b806a13843bc85e90f0a170411d805700b63c6c2a2820f1eb23d7417b8d0b0a8a131401986bd8d7a0bb40bd8d608d7b003400481d50c1e1ecc3cc878f0f5615cc16f81cf043e0bf42b4853905720e3435e4f5d80ae016c10785450b823d447ab8d0b9eb60bb40bd80331a16355c10083271daa1f1a7adc5c10f1e1eac17483051da93d662b885869eaf015c02d820f00661f3c7aac7b3040205ec6ab4f51861e35e2783c1cf1d43) (ReplayFast.packedGroup 6 0x3b22210c3e1084140fe1b785f108413d3e2ec8f4ea07b11347654fbf8bd23efa73fc4cd1cfd3efe30e8fbea0771b543a88eb2a073121c748503787460f3a81ac3031d6540ce27e855d1d8540c60e0820ea05f121c7bd502d9d66145415c502b8416078a167c22f059d3b0e2a18ec2a05315cc77546a18e0a1a82725ce4b06bd409e2458646a04b157c17f8fe0a0470bfc0e68fd69e6b3cd419850218c3217bc80fc2270b7140761058330a037073415c50198b5e0982370c6e10e39405e2d68608a02b17a41548e88a02717041718620a02304dc807c3e11c993e9630e8fa4a01b403480789b308c226e2807c45d08d62702806c9b5137a11944e4500b81aa034c2dc43bf877e148c1db5009845608c41594693846a074416a434d86f60cdc0728693069939f61ad83570ab239f21ebc5250a6e0eea1e8c3d107ad401e2bb864ea00b0c1417e830114e1400e0348065087d001607980050321400609281629fff085c0e2860a9ffb15ec6924ffb8a3a14ac1dd46938dae1a4a7fbcff71ff3082c10288929fef370c2be821086670ccc76d8ff58a7e170417486209fe7089c78a4ff18df61b7214dc5d10c590a4e14d85af05252cfe0598b3e9fdf035c2dc4fed8ab23fae2e584e29fd30a3414185b88d2f1a5c34680e49fcf01b47f346898d061a227e7c0e31f9e03d27f3c09d0d121a0c0464fe580ea02cc0504f059c5a397478246db8db61b647218e2d1e093f8e2da85ab05313f8630a8fdd0e0a1b443a68f049fbb165c2ce8fd79d663f3672282b89f1f070c0c24f1d843a0a841224f158bd20a525b5c0bd1cd528ce51982dd13192cfe03a809682df15d42aa816f0b112cd65b58b3f08c22cd25b5c46b08ca2daa354c3e10849106e1f585b886d33f34198416f8aea0e640b78fe507a905be1b485550aea16247f185750aaa1624320836907320f4c2fe85f902de3c5402381c51fae0c6413f841b068105be0e2851b0cee3a64189816f0c3a14e233bc289050a3c7220bc0ab01523452039c07301390da62be85750aaa105c2c484cb099e0e647ee8fe7073213347c78fdd06d20f547f08c75038a132c26880bb030a307c7358c79007a0e0c0d685050d522fd46068bab022600ac05486769fcf0ee41c2835a86d316ac2d884cd07320f3405b8369013e1cdc03a83b89fbb07141cc8fdd07a5105e2aa83990aea105c1e985891fcb07147ee4fe3816e3c5403f4fdf8a9a16fc3104fd9839e07ea39bc3850e6d0da60e2804707323f641b4806b023210942d385b70b663f7a7f0c48d079505f60b2817c9fbf106c7ee83d489d70d6c1da44178cae17f418c82ad0aea15542c481c5008e0e647ec84eb06d60da403580b701760f541dc8417062e3f54265835a89d715d42aa8589038a13ac1cc8fdd07960f527eec0b7041d3f6e17582df05d226027ecc035005e0ee27ebc063041d3e3e1428f8e9fab18741178e509fa715e40cc84fa9fa3038c7e7c68d0d2d3f3635886da9f9708bc14b4fc9845e0c3c1684fab8a8e3eaa7e3c21f05b60aea7e2c5c90c053f0e2ec86349f83034407d4fb585523ed2399c2df0e653efe11785b89aef15e42f88d769f7b05ec2e284dc9f77166c31c4fb985c61c5a7dbc56d1dc13ed61138e829f6717243034fb1846206727d7c227055209827d6c17b04893eae1a584de9f530c647ca4fa785de3a327cac2ef1f293e961148f071d190cce17483329f470b242dc4fa19e0e0b527cfc3991ef315e47bc4f9d8ba6395a7cdc11501f13e6611482d49f2f063c0fc4f9584520b4239ec56f0e7908561ed82149f27088415d4f91823603fa7c7c1bf03413e3610083309f1708a41314117822e03e27c4c68d0ce93e1e2ac835a9f0b04dc7654f83826e39327c0c2dd039a0af27bfc2c706293df611485b89ef70e742294f7986de0f3a7bbc33d06ad3dd62f585770c8d3dce2a682eb0c413dc672286349edf0d8427a4f6d9d5618827b5c16d03053da63108f0305753d9e2bb85eb070e13d27b2c34d0dae012a7b1c5570b9e18927b0c07f07a53d7e2ac83551cad3d7639487489e8f155c7a34f5b80fa027a7acc2f106213d5e2e48ea69eab0bbc16a4f51838a0aca58ac54716293d1e2e78e569e6f01f40504f2b8a461892788c5e30c8d3bc62bd8eea9ddb156c3154ea78ab61892737c57b0922191a71dc1c1031538c62e486049c57121c713c3e108a52c561a584da8e8f15ec32340a3816e028a39ec1cb0e090f4629583d08e6f0ce41ba46b58b8a1ad2047c027011d1cd63078f2a80ff010403f450d8c36389a285c50d0a151cce3078e3a8e631844718472f8c363bb2336c56d0cd90f2e02383ca8e5b187471547278c323d4238bc6150e2d1c8e01d8b148e43071439b47198c2a3c42388c5631d4d0b0618382c0885318442144703838639ba15ec6150579136e26284da81c700a4071417f805605fa0bec02b02f90d36016834c8117009c045408d804e023207ac03b01e903ce01d80f281cf00a4073409b8072026a04ec0390139064e01e8192832b00f40ca4191807a0642074c02901d10d3e016834e832f00f40cb40e5805203921b2c03f06c918d630886348d631cf435846e18e7a1c0a33fc7470cfd19f63a3867c8d5b1c6435640078e62001a355c7310d551a6639886988d1f1cc434746b78dc21ada382c7231de11bee391872082cf))) (q (ReplayFast.packedGroup 6 0xb42898ccc907de36aa50dca1b2262274a890c65f224144ee09080eea19f0b9c8675139837e067289bc52b08b538561b18e14a26b14f427e90330dc23ef27b0c52d0a6214dc7b05133823603ea50dc20b0402286a39dc73b0a6e115a898c20512fd44be17990649e4b3a1c792842aa25b231c18088f2a257060c271512991e20c0446251278a86079a763c3bf077600d4763512580360faa891d0531d920b5a1a9c18106a5448632c8970a0a30c0c828511f9d864476389871aa23706340fc50198b46406228ac6330e72397471685bd0a8a3da415e859b0a2a3aca26ec5450b7a1372851c5632145446688a906308aa115c1f491178752008a88ac3e7074e114a889c0eb02a544462ba848907a910c630a8430a21f0b6c29e91090ce64392590c55f05ce082c590510d85ce08040e58d84a2170b7c0e786331e063c02884c17b039a40aa883c2df0c421ce472e82ff0bb63c0428a8f6ca1ef1ce428a90f69df7081477d51058ad213f4851502f87c240ba87ec137045e0b52397c62b0a461cba87dc2ed0396080c7208d850d6f1adc3a14f6d9eda3aca877d0131e063ee2872c21f05c2406a7d0c61d1f4138de3088e36a1c714cc87d425b86f6096a126c11f04994266029909881cb042c0724f078c3a3c1a1a0c04706813a8e2ed8ea2a1bb029c87750b38a7e4392851c53f21c53f7616e90a28a2314447ee50a1844243f2828c55f20a13f9e14f90a08993029c7f341678992059a33ec4c90cf90a6e17a829a834f0bc486e41878386061a08ac115216505f60d3817c9fe70aa47f94fd38be63f4a881c1c103091c8e0818722858318541605101838a3a92393c5ef0e4d43fe32f8f56a0c30e14830503b871241ca803c5eb200d3c6e2908f1a9dfb05a477e4e95870a3a52742c0331d093a8e184903b1d4543f60e68309057138de2638e371da543ee7f78085027543e617482051e9a3fd2115c22d04552cf659e8b410a8626d2777c5e31ddd43de72e82b8967b26d42a68b430cba26d42a48b3d0a9a3d8c5a145098a12143c7eb50f58be613ea789c1c51e25432e1ab90cb06b53e760c18f9d030943ce2f284f4a1e302dc7ad50ef875e3f9a876c5e7085508ae1158022a1d715d41cc85550a7104e609c80229ddf195c7774f7d8c3a3df2874c133025e3b02873c0b700fd43961058f731d7b3af42c150e3840a1602870c5a70b5a181a729c949125611fc4aa407380e6031c72941fb8ac607ea86fc4c70aba1c4a832c55720c9437674685d10a4a18b286dc7511dc1436622b845907c2128a86bcf8707750ede1db83bb0ab2418286acec10cce0ce42dc82350045434e79684dea1a30f8424a8452a19f05ec6a6469781861a5a866ce8b01aa16e220ec41d01f50a1e08c828701f13a061e8873721823a042bc83d48d071a0c85e4fef81b23fba865c55909c543261c3806aa18f12dc0b150c59d2e1a7c0ae50c38bf617dc8054e539ca603ca860c339070a0d5a85fc389087d42f6037808ca17717b424c90a6a173110c4a550b7824a423605a81628d2f040c34b908ca16b402c07d45df8cae177a1b8c38706e142ce06480fa85130a2413f85b88f171e343c5806aa16305b411c42598012003c035424b84b2092c2dc4f6580be018413f82490565096e01f83371ec9061e1258186849b03bc126825b0b7142be2bc84f6a15b01e403d8538a15706ec82d467b805219ea854c11b1f81429e2bd864ea14b0b6c17e8716a1470bfc0e68f049de312647784b218bb60c0c1508e2f1d652b7e19e835c8833106456f4b178aa23ce256fcadf164211ac2368ad488332c5c56f434d818a07ae1fa834c83c3078428781ea81ab106406a80fa9cc30344792469d80c639820bfc1a702ca05fa072c15d0d3a0392850d09f064a312a614d0a118520cbc61e50a186560cb4612509f86560c8461f509d855231ba84dc043008a3f8a84cc04f042d425e84a890905f623ca84ac2ff0606237a849c2ff060629ba843d087180630f41218bb2a12302a45d5508f975a043c5fb40e3847e0434071508d818603ca842c4d71809420e8418c7896b742145ad8c10a117044c0858bbe816702cc03ac075013d42260558baaa10f421c5da823d175d421e11f8241180942160d981ad17fd420e1c08c62a10302b45cf409d8d16027283fc25718dd2e9601e80391749419e1c390668ddf031437844318e0a1b4415f40f581ea1bbc2184c6f89961344637507d9cba1afa5f8c4d717e130d61978c34a0f700fc01d8bcca0f32fd483bc4af18e941d65f883f117ed41ce26584cf06b5419e26684cf081e0dd236bc03120cd0d3e6088bc10482311a025c04b0dae0d3a838c4cb099a2d2c5a984fd169d41be3a48e43057541b6623832f186d310660184d7188141ae0ce829898fb12144914c6f8386061a587c62f16222c3a5e9cc6f18fa0ffc5e95069837a0672833c0cb00ee3b02832c5cf0c59418e09a81310045418619c835aa0bf0e8c1ea505d837e067a74dc1151d35416e0b481829adb07dc6b650598bf217f42dc5057816a3d6a82ac39d08ad3b262db8ec8a0a714dc0e881d30a19388e1878e22a0a3176c759504f8ae21612826c5e9052d163e7b686308b1b163c28e858ca09716dc22690499c520b5a823cf731d7a3b0a822c5c90ca23a9a821cd151a660c8c6905041823203fa764c45b0752) (q (ReplayFast.packedGroup 6 0x148c316457f8aba15fa743c6190bda16e42158e870236402c07c4fcf8206030c7e7520d839e0ae22f8c5f12419485e59b84771681485616d8244a42715d41e952118a82160a07ac10901e9483e352870e8ba317443144a5d8a9229727c4c47d1dbd1b4e36a87510da619bc1ef84810c72144e289844881cf3e24073520d86de10aa795c45508ae169c795520b8ad6121431c49f18ada27c28e0c221061247024f8c56b13e1482604a8156a40f032c89d52058abe15ac4934f9f891a3e7a8ebc093073e0eea7bdc3e11ef545068eb91a88ba7174c8a052018a123db28d7c011240114e624b83a30a7246ba901c5a7145f148c22c499d933a3904517520180a203ba8ffc1cd1d453dbe1c78f6f078d47f60e682e523c63c0c15c4e5585e6395281fc5f106de40fc730842aa3f717441788fa4a3f3157c7a751f79d0a0a628facf3f1b09458e2f99162a3e7156c316507d843e07340bd82bf20fa091a7ebc30b0ada073c7eb4fd587c23f52350c611098e159435051f19cba1c028f7c5d105ea189a8f6ce4321c947ae2b7838f0e25445e88a911708a547a609a83a908b5479e240893ea3cb0c2c8df4ad187762b428f1c2e51fbd478629e8704a2d708c48b546cd85fe1b328efd0d10a5646a28eed1b123520b1c8ebc52b23ad476e2f685b8a3b33f7435747199e061c628e9c56b237147362a791cca28313a48a0514f849e16e22cece430b3a1c527cbc1cb04023e5a72ac1371caa453c32086290b4e16a48e951d787c2125422d513d826e08a489e51d59c5a1aba8e9c13705aa14dc22c51d1826e391a8e7c0330062099a8e6c56b071e3f82783cedb1e0d472e24b90a6a393397487251c7860a46fa71bc5651c6d47162b68a02941b271c1008a0ca38715d42c445a18c2216828e0c509220d3ac62a18eb0a37f15b47594c7d98fa24fa816c55f0a7e3db21b4c2e7221a08041b445178d9e145a2d0c5110b421cac36a85178e9640b2288c5170a2146f68de8a5905ce27228dec2e905d626228ddc95f1296120c49151b98a9a0bac7b651b7837a083a8dac2df05ba27228d9c39d21a146c62f684950c9546be24b8746a35b0bcc31551ab826e38a28d4c4951dd5469e17e88bea34b15548ab4f0785d63c1a4bdc20b040a25ea7e8c0c302063f428d1c2770e550a9e11380ed054e098a8d0c57709e9451e1029146a33f0e241af519d840a158c2c144e9806a00cc2745141a282138a685c6631a15466e0278022a3330e741dd51658a9a3dcc10081cb22ca1d027c6c13705de055206dc0f707ca036a783c3011f1939962fa8f068a170b7c30782fb044217842858e650c41465e29785b89a171964685896ea2ef179c2e682291e0e3d528b1c57909e944b611585b8a24316fc30783db22c5167628b859d05713c061d184568d0f0a94343808c9a1719646858f0122370bf44634f019e02448429f8d0b0cb2231c87788dc8d0302043404f019e0244842df853f1a160b7c31087411d3e0ad432c8317118e3fcc0e782050ac6446a780d1210cb2342c16f85bf0a7e188439c88f31cba3c040e788c69f3310d42f386a89a17342c32c89089a17342c7cc50498bd2173415486089a170be432c91771dce04dc25b8d0b225a17a4117874520914656022802281fb10f421a80fca3272a2c1808a0aa2ef448432c846512a93e6632c890922ee12cc89086592326465c29f85bf026e3e6431087430ce2286c198829f233246548c889e6a33326bc8c8ce4d202f169c80b4f9985b20bac8c88f991a8a1ed47145197a24219642df8465232d3d561148f549f330b647cc9190a32f270c50591958ac642ca8c9c46f22414646174918d85d6263a364c1cb20551a1e3648686939b273427e89ce83fb00f401c81fca30f16a42d78608a2ef448432c85bf08de11948bb9191141545de8c69187040a17a429f91770c421d0c3388331066a0a7c0ac84bd086a246c7bd90550b6e04dc8548317052d46368c68a0b121204dc82a914f14ea26bc177901d054228f28c8c9e322f6279a8c7c2a1066146368c383191dce24228bbc2d905d645dc4d151878ac6081429f918723173af431051898df6160a8c3c2eb13851ab67818f728d37011402384fa83230644356869aa30b46144544a07937e080450351858402230a8c1c5d31ef946060b48298a2ff05a40ce517d85de3e1280ecf731db640728bdc13720a945e609b9038a2ef04dc8a74fd19fa203ca4bac20b040a25d280ec2eb2039458e2639162a2eb04a48b9c3a30912115a7a5c01f00423d2a370c5c30a821b8458a4e638c2a08847a185e11cc53ebe2e68faea2e317e4126516f85fa073c15e516d87c216e2210c487084145ae1198022a2d3156c14d516785f20cc28b2c1d703cd3cd616e8f3521c9458674f91610e21458e2ee872aa2c3063427b515f8aee17ac27b515d819603ba8adc38906ad45661df8385076d4496892813aa2af0e641dd5155803e04ea8a9c90705ba22aa73cc5551cf10196032805f041d454605d8096a29f115422b85b70a6e0b521a9c5d306a533861fa8ce08a7316b422d43b392d223c40c788c487630ec41d985389a3f37246c9832d1a3d1b863708580a29b147429583b4a2970cec1ae514987120d6a8a3c5630b0145162f284f6a287055c05d8ea086a7156472b835309c545060c08022a27f0cec1ab513d8632) (ReplayFast.packedGroup 6 0x147c2c283410cc644127f1c4cd09a241a47f14bf197e22f92882cb8d111e22442d88b7d08ba2d52836c4610b622dd2639c52f0a3e49fa2d8c4d1099e4aca23fc51f0b4a18921a0c47f055241b44b785ab0b4a0d042d886030cbe342c2668b5514922d3c7fa87410df644144ff45b18c0246546414341855616ac2da85b1099613342d28b8f1696342c6418e3f087610d41a08c7309de1be4611506d88fe0aa44b784cb099a4ad423f8c7b0c0225bc95e92b9042241b295cc04f00ae018c39092b8a56f132c2668aff15fa44d451e506d92de41b495b52bd92de11fc1558219257141b683692bd139930b65d883f118594af610584af17d14ade63f92b718654aee28f85a5029a18b295ccc7918624ade10589cca56b2e0c5c38a5b226a272a8cad09d1826135c81d8c689747304c61d81db174530a66858b5488ff16ac2d2860512de30a423f909b0b56132c26884cf0b4a182432f919520e240ec4e6820b0422300461684d710f62e0c22e8b752567418c71249cd899613344e65195842241b650d8c369e4741b45fd4c8185e6240a23fc5ab0a4e14bc2d985b50b6213342d286050c123c8c332843b09660d0422983cf08fe4a94640447f9a1611fa370c4fd0dc111fe5988b0d08fe2cea614c4cb09a230a40c44f238b5616943028609086a1992614c4cb09a206142da91950b5606ec7914bed98522fb45f5832917d14ac626584d12205465617785310b6a169416a8f8b232a04f462b8c4906562ff28cac5a51f1616d429882d5019600cc2d5851f09a2133c304862d0cca10d408a8133232a3f8a957c17b13a5486e0e6821f065e0c9490d8d84a55b16ac2d28604a557342c5a952a9843e17140e6817b1b0a13c412252a78a5e132c28f84cf07760d72952cd0b20e12fbe61f8c2b065e2fba87acd0b0cc90dbe2bc836f21e93f1621a8fc49f4b17348e78fa4a547123c32552a1817a3c626d6c305040a36b294fca49169e26ec5a99135169535a66e18d6903b6329294ec5ff08214a6e18290f89c3312bc70c52998402082c3e4516b84aa0aca728d16b1ca14a5e65d83c51c2543b6023804307c243b294ac5ed07c24a42949c05500a210fa8e8c575008e01041cc83d28bd715dc2f5869a9e4b0e1c1e74f03840a3c0c8ce4c919922327464c8285037e3a62785c1cb1e150b3648282cd1e4a45e48e852918086011c21551d192de256c23e91d1124d3c96166896f1e4a4a3e4a2847b12b53c961668905026e3c92945c1151f693c964b79173128a121449345678b5e3c92166c905251611c4461830f1caa24dc3c0877f059a23bc4b685bf026e3d5446c856711514a3609b9172a51724142388ee69f3703247cd50c9808e432281fc3e1207d4a263a48e43250f0bfc8725285a14a19cc88652798ad249e235ec2e5039a0c2c2b686bc8da7176436951978b2a1882279c5dd09e544b62e6861b0a5e0ea4896445b8c36465c22d528387b617642d046398bae18e2940c5ad089a191a829c3e707d2148c82951e1898a478293fc09307791b2e36582bea20f16f48834fcd839a0b9417f86bd8d7a49fc2ca8fcca4ff3acc2c886bca4fb14fc310527b8aa647ba93cc307191e063c79e81f88deb173477e8e99037e098211ac23503a20b5a2b3c2a11e0d144e71686f507be12042898f4e89e7159c27944e38c46138a900c30121f145b603b8022a1ef15b418286388b3f186c8b6459985ba0ae22c9c59f0b32164c16f850985fe142490090f70c4149de2e680330062099257bcb1115ed414e1d485d29fe312ac19a4f039fe20cd277ccf032419379605d820e99b7336c1fa8de49deb15cc77a42cd859a414a76dcf731db63be2933c4c524cd49d629b83b4a4e736d426b8d56a4e302dc8db526f85be0bfc7b64aa588fa2a928e9c30323a549b618288b8a4d707a405781e2a4d319b44dc52678a921cf21b5c36b079d499618288bca2230e8c88852638abe15b44fd52578ada0c147704fd39d563b822f8ced3120503de2f8836f1ef23f4c07b8ed68cb7196c92b4687815a056c3434de39bc635727ddc4831dbd1c16308856b071e1c14368874d1f760ae228ac2ff0a2949862af8ee0a4bf080c0fd457f89fa15fa92ec53d05be18cc92dc74124b31bec8ce51e3892e478a783cf071ee5478e1d1845a8e331c648f152578ae6409a92ac56b090618c2929c2210e5127ce2b0856313e5428e3a086fb214549462b99248a49f0e1c1ba524d8746125c229524b8bce1822924c5510b09491e05e8218a48b01f409d52438cbe3d8a91ec55324791d1e2f186510e8d490623d85d91de548f62e4923ca47f198c6c4523d8cba189291dc205066940d62ed9034a4730a8487c46998bc6193a002c6990d56001291bc06d013548d607f80f90bce402a919c5c90c4948c62ff840d0b71374e1938dd281cf043c06280e6a45f07fc0f051aba3564862916c5751de948ae061867a8d5b1ab47a152299d5e42ac27b4e798c3639e2905c5d92415460e26591829f57170c7d54f99890e3e6258ac5c316293ef62a48fbc830f05b40c3521985e604dc16a85a924321cb286ac04721a910c61c784309e8b15247de817b1e89489e2aa8586a44b11942378aeaa44714ac22951a18bd64682910c3110c9510c62b084308ba30bd42e8521f8caa3d8a868d0d11c920cfa90ec55709d1486e33982b8a433)))) (q (q (ReplayFast.packedGroup 6 0xbd45ca4587899a0d0426881a303fe0c4c60c84cb031e2e3c885808e83ff1a942c392b103fe063c26684cb171e16d429882d500ce0bbc53289cf0d770a840bd8c0283ff16d4298858705aa0b6435281ff099a13441a081a300ce132c60a82a105e60bbc4c78a6514c229a40e5856903f2466c35d4587899a13441a081a30b0e0d042668883031e220487446a580ce0d0435286d706322fbc615905703e62e9a36bc3410a6216d418c82d68d4b133426883410346161e18c8c18870b2f2c13a8c1687074ac461b408f9206063c4f14067811e019c0c9c5ab0b4a40ec301406780ce198c9528c7880cf064c04783410706019c03482b30996133c8b4835c83270d045c184cd03262e540478383070a141a26cc4d917e50e0e839808e8327023c81d8e3f011e132c830819284cf31e41c18c74832719942c3910503fe071438681930f6a023c14f834104ce05f415942678d4a16d42d282d90dae099a386c4cb011e133c1ae852f0a3e0eea352c4cd09962e3c1a08a930a623d3417c82fb1f4e240a2c3c3411706141e635850598f213bc60f44d997ce13bc5fd41d996c62d120c9c08f00aa41ca0bec06720e5039e26884cb0309023e073808f0123094c637408f81ce13641a085270996147c047887d012205f40e285870cba198c6288b928123024430084cb011e2d2c438816587da0fd45df408f81221334047834117062ffc0738b9902fa141c0ec84ef06fa13642be85ab0b6618045a78d0b17222e1c632842f139a2d9c0b2842704760464159417d823e45aa0b2c4cd172a16f41a08a9317062ffc5ad829f169e18042828b910e1a1c3c60386a30d4a05940c98f0702f92e66047834117062ffc28381d909de133428f84d90a4e07142c38b4f1a162e1c32e846b17292e0e26684d120b921c65dc83ef18c9141e26c80910cc602444e6804706fe10642d888712566223a1bfc52f0a3e0ed20eccc6109ae3022073c5ab0b4a0764301808f09b219745d7907f06fe2e0c5d7907f06fe136432e808f0afa0d0426684d104760abc0cf8b5b0a0e2d5417580e68a0f31346028c170702135c0bf920f0a0d0dfe0ec8b9d06fe0fb4629437f973a2ebc26c865d06fe023c297851f17ca2f8c2658b9901ce135c1758b9297cb039c0ee8c0c973b2ebc26c865d06fe301c6268be5173a07740734be58a5e147c5f1c143076a389420c4baf89b219740ec808f0b6a132c2d287b504ce2e0c6198baf1722301c5dc8243231a29a25c8c4d717212ebe5c982e914c12e4660783f1175d2e0e2658b5516962924174908518991ed626584d11f1d0dfe26c8663012107663008091a32a1362047cc830c02319c1a084cd09a231fc047819f0122308403381d922d62e420eccc8309b20d04047809100ce198c159805d00aa2e0c2da84cb09a2061473a80eb1d8216c4639841881cf1ed44ea408f868213340e181c5037e304461b8c21011e31540ec8995139e063c4bf408f837e308401e81c5186e070c60881a518ce31fc1bf802d0996023c5e083f1169626ec0bd820903b6039c5d0814717c5023e0df8c21007a071461b81c3182206941bf82551d36052c0a78bd517f62e8408480b103b60ebc047409197060d04609811f22d60acc62a803109a2132c0c2809100d61ed444840918062013c93f80eb17b202445f24c1389a213341a0819f184231fc6338b9197820fc48f889fe9707320c4e6c65d09b1220e4028883031e1f4226cc4d109963e3c28f85a51722273426c92a50c5a199226cc9cd0a3e16943168b911826180426c49cd9722304c4e686650c024a9426cc4cb099a30446338c7f07da2d2c5a78b5509b2157482389ba939b2e4426584cd05ea4a7c30089cd18ce0fb463f49cd97220bd432f86010996133494f8c130a5e147c4e6820b18360ef45c192b6983744040a78c2c975b41d45d64c139722132c60986651846304460d92ae9847304c5c5888d111241c422e85b116f5304e9558b9097e3320c63484d718252e465c884cd068213440e2819f0996320c6348c131846135c5c78a8f031e28525f4cbf117f52e462658c8318d2304c61d84d71722081450a47b585b20bac3da8be89867314c62683f1176930b66168c32a55f2e449578a66a4ff14c42da927ea3e32d3c0c78a8090b73ef48f890e48683216c1a085a50cba147c3124c1b8a3e0a6a5c1c4cb183621ec43e8b830b62117c5ba519b8cd618ca36bc5310b6a1b5c16a8be985be0bac4d14be59742304462a81dd13aa0b7c4d1485b90b631e25edcb8d15f211bc5a24b97972e2fa40ed8be497b31344267805723351ed62da853105aa1ed43d990e897af2f645ed832f17ad4ad60d881b518014416293851f0b11216e88283410b56169442d86090a4e147c2c492b12076306a8b2c2eb22c9306e60684d718c52ffe5ff84d718354ace235846d15c14416882885b2136132c1a085ab0b4a18143318c5198a22e0a836c4cd09a241a2628c4cb10f641b242dc51f0682149c2c481ff053e44141a0851f05524acc628804d0cc621c4235885aa56716ac2da84cb0fde21f43a282e905f23d367a6863298a307fc2658c5112c9459e7b986b72219314615491050a6216d48b38c5124ff43a416a4c519fb631428b3d1050b7a1514154829f0a6216d416c82f70c421d0c33890e922ce0b5a8cac5270a3e1612882c3410a4e) (q (ReplayFast.packedGroup 6 0x11bc3b549eb88de1f024f1cf3b0f71273e2ec89ce93b33cec3f845718ae243ca4e7c47b0c6127362aa879a932b00d4719851b10e925fe2e584e69283155402648f38f620d3c3d44883853e3d32440c65d24f521f6181820b1c5e4142438c5db05be4702402ce2f1dc11fbe2af85808fbb157c76147d7806a21e471988848e1f00ec38744e58aa213923e3c55f0a7e163a3dac2f30fad1cd62628f2689d314ec2a2853f09d221da36bc21f1ed11aa61788d4483471fb411381a28d3f11e470a46898bda1aa2341c363080519ee406834f1025141e3fd834f1001022e03680a7011648da282c4c50e261abc6c2442586e610aa1fecfbd05c247d21f8c65f24650f362fa85cd044e167a1b2c34b1c790d3e2e7921c866f0bd40c9c5cd044e473a0c8c65f1f8904763b784850ed103d63b484830ee5029604b81508093012405280c7257616cc297845900720d1428f83b50d49031e0c88bf4814b064409f8bf48093031c0248b9f015e064405280390b6a16945fa8bcf186231d48368c1f1cd631147f1827502c604745de92b104ca0fc460682411441031e0c88bf5024a01240c9407580720d1426b8bff188209d45e24049809206445fa84b918f501260c885ab0b66012421286d717e901260248b9f00720d14297851f07722f3c6358c7507fe31d401c83af07da2b4a024c4a7173e029c0248039068a14bc28f84cd099e0de41dc8bcf175631d463c83cd18ee0ff40638be100fa2ef41f88074818f0ff401c84cb018e03d44a0834b1219064e0528162832342048488039068a0d3a0bec33706c903ce0c880f2822706940db81b30225039606280e48073318c81d80388227132c26881851801043e0d284cb09a206145ad40e78d0619d203ac5ab099613342d28b2b16522c9c27e86030cc62cb2034c113020a2f4201cc0751756043c63180350996147c26884cf0072044c845810517a20324021802323ae0d7201cc10f18c601a407380752122099c83b803882bb26a457a8a3915e244d4579407598c641cc0318075254e318a034c06920e500e601c810f02ba1a7c0be8e97005630320bec1a50df22d6a087cc6303262fd408780b50a4e14bc265817d20c24a9c7f290c7079d043e0878baa8327064c631410f98c6133408783c11d2a2fd481d868918ee141425b8e3e8a0b318c8398063207616ac2d28e6b0c110a2e25a9000850f0f0423e91ba821f043c63184cb20c231aa087cc6317ea043c0a492a6821f31e41be852f06c2149c04c83d3099a2ef40878c5b050e048c28280bd0516141c60f81f713d90a2e01a8e7b033e0e24135828b18ea2f3c1f786968a0b316c63c85270996147c2668589186207d44f589ed09fa27ba143cc5b0a5e0d84293809907a63114143832318610a1e6228bbd006a16ac2da84cd0b4a4ac46068265048228fc3ee8505037a18241c48f1e821f2ef4297852701320f4c2da84cd09a2169408790690a0e0a1c62292b1181a09941208a3e850f13344208bbd006a1c841c48c7507de2c1a087cc79007202646189089036e1cd481d8c75021e0fbc387867b179e03041434735a0761c8e2d585a50c111c3e081922a8e1b15142de8ed48daf12dc63d46bb95da2c3a1fdcbd30d760fec1fe8bcc8d7731b42008bd0870b010c06883848d130f14635408b8d12022a352c6a50d7624e4233892e8d77118c23789528d4b24644878465121513762d585b30086011c21344db966a2e145a6845d16ed01f6020807c870b1344267802f22d90e0e1fc8722869f14bc28f83b5167d0d0636f8ed284c7147c2d2862c811f427c7f38c3c8023023c0088301118d023e1a088f280230044047406797660cbc5d84011868200442668a9309962a3c03384fd152a197454b8663151a0d04401880504c5019e1a0801109962a3c62f834f152e26540338383182205ec17a8a248707132c268818905e20c4a033c067188e0d0400888050b6a169462a86a506520e0c130434f868200442658a8f0a8a16f41c282d90c661d0479684dd09b605d435d834109962a3c03385b50b4a0d3c39a8a248d770d141a0852f0a3e053c5d083bd075e29d21c2c3410022200c4028c5505be49fc538426388c216c4545419f899a13440de819e83ff16f435641a3a4ee1fb2047c067255901f601884d1099e01f406580228023023c00881a305de25fc2658a1500ce13440c486bb13b1068e04781a3143a132c50a85bd13c61ab44bf41a380220bd40478067099613440c481a3180607fc50a817b12fd07fe0d1806703fe197462441ff8996019c53084cd14ca299c27e8c468347004426681a3054229920d1c51f0b4a189426582a105e607fa008c0111896068c1a0831283ff28d44c78a611e8619743688a670df640ca0d1c01100ce30f40ff834103460a843f6927e834716d461e84cd0b4a09841318e69034507fe02180450709004603384cb03fe1b5c00880510f8e1fbc07790868daf07fc352c6a50fda263c16e927f14691a9617382db0f6649fc4d14587978e2f542778bcc83ff023c3e885b5011e14c40ff82d50b0e0b7c4f145878b4a147c316808f143907fe2d2851f03fe18b450e41ff80ce16d493b82df21d2278a0d1cf9b0709023e1a084cd09a2068c0ff83131832063c047858718960b744e74587899a13441a081a303fe0c4c60c818f00ce30fc1508a650b0e) (ReplayFast.packedGroup 6 0x7b6018802f0066321c1218c8c80bb00bc01a8cb7075e321202cc5410ade0e3c02b800b00b20024050875b001a016c3a087390dce1bec2c1805d07922ea41b091eb234207b40ce8caa80bb1504018800d0066016c0fa81ef03e647ac60e8c591776302c74c82850482310a005c00b00b3009402688890eb600cc01a805912fe21ea02cc0250f9e0cdc4478ff50e82075c88687b280170164005804d0a0d0166005804d25321eb2005c3370f0a15ec3ad82e90bc60d3c7fa87430ce20164198829f054214fc006805b0eae1d74877876100ba002c8d0819c80b301642f182f923961dd42308770869f01343bf40598bc61964737404d809a01643db80250fda195c79787930402371a02cc025009a1fb43db8033006a0d3c3f086571e5e1e4c100927280170164005830f1c4608bc20e8296869f00cc01a84e480bb17bc1878f30809b0cdc01280351c66013444787cd10f2177c2e287b1250a44340bd82e710261acc18786c11e3a2002026c0351c66009402c805700b6017402687cf1e2e0d3c3d9404d806a38cc3bc804d13d6177c353846f0f411a9e17485c1250a44340bd846f10161acc18786c11e3a1fd2026c3370cae01342aa85df0b8200d471989cd0f7a209c1749285221a05ec40386b3061e1b0478e8337004a200c3f9865712811a3e872817b1cba1ad233dc51b0bd2195c2ef82850c090d3e2e09166866f015c02d83370d1e085a19bc67b0d1e4a6419b834f005e00cc6d28c9703ba355a347c34f0c4d19ee1a7867b0c4e1eb233dc34f00661e3c30f88f3066e00c401a82050a7a36946698d5724e6451c121871f0f261b8c8b4879b162a1e8219bc651066d0d3e17a834e8a0f4a64102878e8a0b073c93c434f85e61d6c1a787610eae1d4c9428778875b17147d64337804a0d3c43d87cf0f663cbc1008505075a05ec3f683371a8a0c4c8028da88a0b00943d9834f10f61f3c17a82f30fda4a1440a43ad804a1f3c3d982011e5e00cc6a682dd05ce205435487ec8327152428240e98aea122481b402583260eb43478765004a3cec07488f30f2614f40fed0a524b21b42074c193075a1a3c2b685431fba1c6c8ce4025875a0ad40c9868f040a0c1402b805b004a085c074834f0ada1d943178033006a0c4c6a78da70cf61c6c35387a903fa141a353c53d09ae451a33dc3ad032615b47168fdd0ed50eb60c9868f040a0c1402b805b004a085c074856d0eca18bc0198035075a1aa479d867b0f320c4c3f88d4f1b4e3b6426b8ec4875b0eb43a943bd8b921a9a1d6c1930d1e081402b805b004a085c1de83ac8d4f197c31443bd805e00cc64a81dd1aa50eb634785430326072c102805700b6009410b80e90ada18440178033006a1a9c6a68c931b3e309c38b817b09ae447c1c683ad0fb2156c1de471781d20d3c3bc46a781d21d9438b86a705e619ea38bc7b501d11a9e34785430326072c102830500ae016c012821701d215b4308802f006600d47a0910d02f6141493986af03ae322c6a8838d0c46197c71686dd075a0ef44118ff124c11a3e02b805b004a085c074834f032615b4308802f006600d443b868f10221aa43f487ad05ce072c2a48f4102f64a649398c8b1aa235342828623075a0e341de882c8d1f03a41a7802510ee064c34787e9250a1eb2347c025032615b479d87ad0ffe07f616e91fe83f314f4182856d1df63aec76940e983f2009402b803300b607f410b80e91aad07f63b28025110a08140c941f981d21d940fe87eb03f21ec20fec05700b6009410b81930eca22146d6862f1e761c2c18941f98eca05ec43c81df8b9605fe019803509cd03a63b28025110a064c02b805b042e08140bf8857006a00c466580e907da333a0bfc765004a22140c9820500ae016c10b876510ae03a41f7803507ea36c2074c02f006600d42fd84e7077e21e4418834b1b5d01b610f8fd6804b1d940c98717060a1eac0e5856d04021f5c8e3874d1d3e07e43f281fd1e163cbc018802f004a00cc01a86270cba0b646ab8cd31b6a325c61c87310362077c053806d021a38e41d6808d0d0a1a3c353867901d20d240bf47e5831a1fac28d8f3b10fe063c40047d78e2e1d942ed87d71e9220023ebc5d70bb61c5c2a9865d209e1f9479d87fc8e2f1eac0c98201060a15b43b287170bae1f5c2a9834f1e5e00cc32e904f1aae05ec43a47d78afa21fc3eb851b221a063435786b91e651c5e0c987ab05ce0c142be8765238e1d343a481d71c86443438b867b0fae1f0e17986268f571eac3b287b10c4f154c2e486268f571d943d587b08f83090466947ab85ea1e4c2a982d903260c1432e904f0f563b4c3a48e430e2e0bcc3cc41938eca1f343e081930f86154c2e686278cba189a3e1c7650f9a0bd43e041938f821f0c3b287cd0f92157c3c7819305e21eec8ff89e283271f043c787c90abe1f0c2e680310066064c72c87b923fe1eea3e1c5cd006200cc16c8e590f760b743c747c18f6e1f04173878e8f8327b43e487650f9a0d3c3e280350f861f0432e8de706963bb43de47c38eca1f3417987b70eca1f341a787c50f1e05ec4f687c90b8a1eec10f87c11ea64a1c9418e5d0f86172432e85e70d6927b63e0857d0f6e1d943e6834f0f8a015c0188033006a016c10b878f02f6082c6a883f519891d963b28795805e00d41df476b8f1e3b643ca47658eca))) (q (q (ReplayFast.packedGroup 6 0x18443f088a711ae15347b981cb1db608048b287410e721c4c056807103ae3a7c71681e31e663c2c770817902ee06541e186ab01391a2e2eb809b0bb2250c3be822f0baa172417987b68137175c09b894f126a1a2c4b482f301351a2e2eb80f388ca24d204dc5c923e6001623189148007175c18288c0800306a4002868b0136000400180f28dd3048485f42ab8e9e1ba41b182aa8e9f11dc3a788231dc1209e2e58604904711dc3a7926108c2208c2b688c29047209c91e84770e9e208a413c827105a48f43a784771f862802416d23d08ee1d3c31c8d7f142e209e23b874f1f6d208e4f88ee08c73159431c4815839a157c10591d9224d204e6a380b323491d962ca927c8e8f11c423a876510263dd43a3865108c224a23a3c47108e60dbc2308747128d204e238876508ea2494230874712d11d963b2847712d506ee0dd917e8ecb1d9423b8475125520462a9865d209d1d96238847706de1ad623989488d3742b404b436f8be615e434d836f033203dc3da83a51ef103de2f985790d3603da348c5c502f61ad43b28691064e472435f480f8bee200a406c5e7086a48fa405c5e30cb5201e1818ed290073a3c89d44078dda0f6c203912090030a7c305440784ee101a210c5e708411ffe12384f103d11ff613a8fd08013002487447fb801249fa2d8c0090b611fd6004912c8fe7002486447f18012394207bc00901ed1fb600491aa8fd7002488b47e9801247ea3f2c0091cc91f8600491768fb300248be435380120d4a3ebc00922851f3e00491188457002411547cd80123c4a3e4c00921a91f160048f848f7f002483147bd8012412a3ddc0091d911ee6004903c8f6f00247d047b580123b923d9c0091d411ec60048f088f5b002477147ab801235823d4c0091e3d1c8600487208f430024714479b80123b2a3ccc0091dad1436004850c8f2b002473d40238012008a035c00900d51e4e09e879280b3016464a479382823ed418c8793017a013c0b080091f6a1e3c32b858b0aaa189c1888f8508311e4e2e687930cae3bbc2f186050c0612d4735479382823ed418c478f8ae60c623c2c61923b51c26279870924151dfe33184ba8e5313142e2821d0e511de67e9927c8eeb179c918477184523e9235ac2dd2435159e2db85668d5b129c57b45358a6a1ad209cc5490d59020e04181388ed71514883476585c24aa2143c62f050d1d86249903e8c1f0b84307475d8b9a39c20bec37b02f91a2624a86888eb717b495142338abe27ca06dc23301b50a9e2e682a68eaf17347c547538b9a3df238fc5cd204109862e682608e2f125494a470b8aaa1622350c5d70d411b26177913c8d6b14947b046ad85b64422354d0731cf91a9e2e68e6c8d23087c90a460f8b8a41f22b7c5432055143e29790e284b700b412d4509a2a6141e16f82eb112d13ae3358e43043e404c28782b889d3176428444e5801204dc8259122884f156c73f441f8b923ada20ec5c90c590f261e484610d210f26426846b10d1003e027800f012d0f1e28e852307a50a463bb82910ece11a43b64291878e1ddc14883c90f110ff62d185a7084d0a46148801500aa0e742ad84ea878f0f1c3bb83c988d61db21e3c3c7069e1e221e3c7890b9e004c00a805300aa3d1c0c190ca869f155c14d429185221dda19bc051009e058a148c77308ba1db2132c8a711360d8c44f41398012074409c40ff852216e207cc5cd04c902d605a8e6a81ab046406a8fe901f203fc20f900a855715ac23e8395078d039e1e08287237611d44aa4027804e039a149c2ab1e2907be2f4860883bf0a4c7d882968347121449e417f815a42f202ec5610dce3dba02dc38f0ac20f1a02bc5430d9101365a5928513fd00d62e282e1039a0ff47a2832310b500ce0198d370646349a019c32f1ba500c6849895e804b198c2c6400d80123c4c302400b8aa23faa004c0090b9a00cc01a800b001a139c3e2400d80ba002c3dd804d0f7200c42de86ad0f1d002e005802500ba002479d82128017002c02b82fd00620b7c0e780090b9a13a40f786330c4216fc0bf88508017002c02e879880170174004800b05fa0c044ec400b83be080401882eb004a0174004800d00b6068c40685bd1e9a0a7c93b82271d320cdc4088563208e457c005433780120a7c93b8227004a0174109c3110bbd068e0ef81cb040200c41758009001a016c0d181ef0c6621dc79d8e990ff614144ca41ef80121ce43a18e5d0ce20ae4198821b053e49da0d1c1cb00620bac2a6800903464074310829f0e7249dc72e821b0571068e0ef80310b7e16f44284025801217340128033006a1f3c3d982010346139c43d41a3804a1f3c02e881505fa00c416f8009047607bc44181a283df00c402e8025102a1f3c885880280bb1c2c0044057a532141c3d6404d9e760022018c3370f09002619b878500121e54026882d0f7a14fc3ad925b1fe900be8518ff48017203c27e880c8013002c00487bf009a210c2b18337108a152c3ad8ff5040a3af2004c009009a1f242b0875b066e1f342e090b30f1d002602b804d00b6084c3ad8035001200bc018820100b30ebc6d74031809a0cdc3d680590f6100be018802f001a00cc6438c8d192a09040fa81f31921002602b800b0012028402e41ed875e323202cc5410eb600c401980350c1e170402c862103da0ebc6b2824319c5) (ReplayFast.packedGroup 6 0xee20d9c07921521a7480186010ca201e40d98097200218fc2fb8b6302ae0b1c0da82f706e213d4188863d1086089c0c0906a836701e485481b2812f01dc04b41b38d3a01e45b186990c0217ec28e8a3f1e6e15f48018219200e17dc0ef81a10c321c3c72b81b302d51c3e1c4919f22b63ddc7f5809b036a460c7b5463d85de0ec61888843044e47da0eac20b065e0a1203cc63d170617ec03c8a0101cb40ec1bf407996c618043288b830c7a18fc51f869d0afa400c10c8b671fca01e482a816b1592105c0728daf07ea33320b5c0ab0e1d01e630c903b076201e40a982c505ee0754188816b10850e7e1df801b073e435a31ec6510bf617dc3008b630d32149c80390030c7a077c5414b838d3a19449498b6316ce025c00c8b778f9e10625b3c69d200205425b1c4b30d3a40042be900304321804583c6410df12bde235891c9593082c8064a839506068454b4a8391d223c423588e4947f1a748004a258646344226cc275000110062668bf917d62fcc5e18be709b2100413a8a8286fb0df4862470f99861c3c1fa8d3893e70e2489f48eb87120cf486541b5a22a2bb20d9ca9711d628fa058c0b1036a352c0d98d9891d723ac57b463d8236289222dc63d0b6a149c22d82c70d3118f630c85b90c7a0b2489b86989283419c4a0404b809627ca546cb07151923ae47684fd11d5289630c80fb1f2217bc8054103944a040a1bbc38706ed280608d8a0093433f6c16d8ac9219e26823ccc79907a52d2e1878fca851f4684147840f200d2cd60b690b1013509e667a8dc904f235d2595c97b0a6611844e84b15912e0b8c4554b119b5e36dc6578dbf192a0f1486e437d87020df4701408b81163272583cb071b9e0c846e546f9a08628fc19783271b9d0a066668d950482354a057c2810df216e2054c0a9015d2c3e708837b1c112c1e192832b1bb9040e0818cbd020e330257bc327065e3742546cd331a420c7469540b1836a2a32054c0b1015102be05480af19112bb600d9154851f457c73b8171051e08e2569cbe9172e229254bca971b9e33ec13a8d86952f2a5c67b826f19d92a5e13882791af52a562929274952704140888cf6951f133c7a5470f8e1e330a025c04b1b960cb46ca470f9a321c3a4f9cd1513e6348234bc69719e1105e0588416815702ac20b4a2582162892072ca21199a0394681463d8c3218f416185b8836b06dc0d781b50352356a546c1a9151905b60b6818909a216e20d4c1a520b606a2546c1b103723552025c32b065e3682015c02b09ae0e040254a7586fa00a2387cd410e1e33a246bc8d715e129c602281bd00d529a62d690a694cb327c0458cb682070434085810319cd1ff63fe8ccc84b3096404b41ff9146257447f895703fe23a23fecd9519e21ff46b74a619c3e0df4709425f8382071412f40a99a2a02b464a40a7815232240538ca6815302b40548c84947f36541928da88d2f1a5c6ca82711b51215e2f48856944b04440828cbe944312ac6df4417882e32ba50ec4af1b7925e60af816100d514ce105820512f1148629085330775285e6eb832f1a8502ae0558ca69403186407d863d201505a6022816883b7076c45241698456008c0b48e728f23082c102879093e70ca46954695a18603ea1c1c5551ded00a601d80290cd21a541c1843e93e3049485f45298c3214a429086170b1219924f5c28701ce24aa121cd231a2e0ca469741a9848627ac0db81a91af927ae1218d6b035a3662121c1ab037206d46b8423f847e090c6ac4027815a00fc01347e5845e1f92000c1f3000103fe20680fe89330aa47ac42859932022c658418b8ca217242f1818b0c4a147432384b50c05062e32885e30b92185c4f58499024618947b186290a3a147c2918525029a192405a8163010e17440318061009e3d940c582b30b720a140b987b5124a180a4f6ce0b075e32924f5c65110a3172442849e38c92147431244998ca217242f1860486d715ec24c836a93b318540e78563223a4672339c1cd05ba3d0c339856e939b0b940e6854d232e0ae24cac20b12ed25fe32b9250928717348a746bd8a9a1af24a0c52f0a4e0f4a492c125087d13a610f82db0b8213a248ac17b1b0a3cfc7d540178032005a479c5db0bae176454148838d6a220c4af4017802e08e246bc4fd15e5223e2bc887a82db05b40c44889843e1a3e170868e850f129c14348858b86171c5304883a3ce252a383c3ad0e0e38f20eec1dd09ae2292026ca491376013455a46b591061ad44aa488388f611dc49e487f8612231a13ec5db04f921ee2f292288d7731f423e847b123d03d607a8e528d5b2c443564287850e11dc49046ad8d761ab45b8487985e60ef243bc55b083d21d66ae8dc90482335a434cff31d0a210a42dc3e10f09215e2e682a90c0921460a08628909b0e9c3fa4845861e177a02fc05f0565210e11382a901f100d610f80349063157c1058fdd105b1c6c2c148238b8e087c94147e1878e162a3b0c21f0e691c4e23d847716b11a2e23d848116dd13ae19e835a832b116406780ee81c7154c2b986530b09030e06180e282f315048c4417785c613aa07bc3e11c8e124c07b8760813b1944778409b8996172c2dc4003845e17642eb85d50efa250c04d868b12d2000c17482d911ae17343db40038bae1a2c4b4809b118215b42ec89430efa000c2ed85970b22)) (q (ReplayFast.packedGroup 6 0x184045841501b603fc08684a1162227ac4bd40ff94320d7c91a834d1d5d036e18a80db0f5a03fa045c4a10bce10dc19d831701160f8a019c5e70afa0fe40728521077e04ec38791991ef646cc2ad84130cca40440a082f7079a209c18a803282773fec21b813b216e06241cc83b707a5062609d8141216e3fec2f381b30312104c20a864716ce341c70e844323760a1c58d419d9f7e48d20c4c1b3077e179c0c486670c0906260d98189087204ec0b1806102820efc2908ffb0bce102420780a50c920a14161809b2292468401084db1592067420b42859ff6179c0d9813b028202943248189077e148407282f710860c420d9c1890a423fec07284390afa17ec33282c90366104c7119234836704ec16482ef031215f433281591ff6179c5a581b30c9e0be4142863f052906ce0c4857d0cca0b2409d82ef0bf610e40b180610a420394207841123423dac71a8ff903650b260c4857d0cca17ec21c813b02c6013c1df8521086e0e7c07285e705ee1fcc16483c90ab20d4c7f583e512850b262be85fb0312199407282f7087204ec0b1804f0a4210dc1cf840908221c7c116835311d607fa14ac8e5119e0ccc49c428592ba235419988e883ab0c0417e88de831310e409d816300c242dc1df8521086e0e7c7fd80e50bce062c2e4855b05ea0bcc25083bb07364524865880f24523dac85581d51d2a0a54142413b877e0f5c2908ffb086e15f409d839922ae1aa41b5855b0ab20084332815115da0bbc0c48d69201904ee1df8521086e0e7c7fd80e50bce15f4287815102760b242e591491a862bb416386490942387425591ba859315f40728ffb086e0e7c290850f02a204ec2f386048277179c2fd86651fde04ec16382c908221a62287c5e70b92156c1dd82f30a1e0542019c0331aae2e643e08d9a901f10e440749f585ee1c7c18849dd91f211ac47f4975917e22e422e88bc91d718fc59a487b921e246c23b8910901f010c91a840d0fe11fce30c8439246a103438f40a5881239342504017881210441448f65002e02923afc97513ee27f423089f48d2f147491944d7951e1d7a1c4ccf1199a36dc53a8dc084bb11fc30b849084a30e2483985fb101e097412883a511d61e120f6c3871706082c4528a6509fa135c0f689aa87c733343f98696838f05c40e34285952e022c6d48dc11b6e35bc80284ef13b9022e105820501160c8c142408b811632d21e4d14920c20f8c21543738792213c437846510c90cee7bb90c10855075621b83bf1ff60eec19d9149219621ec855837303aa10aa333c5e70b4e199c2154b9999e63f3c66944f782e213da5cbc3d10352381226ccd0d19d2136465341a98a5e149c1ea40b1835202c25cac61d1f4507560ea83129723270c22e89ba92eb25d422e846b141125d65018465141d0e9617a866483bf077c4f683bf12160e9444c47b38e262df2086cdd51bf62e44191810c83bf3d8c1c487b3233d06860ef81a103662a5c4ba4b9382a2049425c908c8fdf3ad475d87ee8d2f1a5c6664ae395f22b942408ae2972332841d78e06869b42ac7b58294821b36e46cb8d0519a236cc086834c971f04dc24f4b8785960c525c1cca3197243747044b778a7a150c4524b67a52e38721d2c20b0749210e1548843104f250c19e882696c714fc8c54827904e452259ac933117223e492e893883d727b46eb8ce51c26382c08681ea96570f146574b0f9e7a3f62541c2c90ff928fe2269124944324c44ae846f1221285e4f68d691131280680689f18416370a3fec24905ed1fce1fa8dae86fb43141be8b0e87d70cf41f5475f966a432a0c7c77d031e1d7a03cc57d042201e23d9c3bf0ab63d8c1dd839b06b50b9646d889505ca232a03cc0791ff2370a387ce4d077e46641f383891f0d105e20b8dc68dd30bdc0a944179ae613bc6dd40ab882e02aa34dc6051d1e093231dc8a11146117444e45f78b9218a2006c0bb001912662e682550c0912462e482f51005106e05d800f00190ec62318898874b334c1fa8db4824f16e43028249024d0e862be82f316550e1e64a8059099232ba05bc0b700190bc6178849907610a0629580bb0d35093e50b8dc283670a043fe4149849e3daa03cc149024201e41d280cb028a03bc0d98659024215ec21f8f2507460e820d9c5cd036615ec24b84910c8218ec21f83870836491428783d2883714d474643a5829201e45b18f01074304842bd86190cb217dc2fd843f25263c9429783a1074a3a3c401822b083505260d9814916c601e42bd86590bee17ec34c90010dd23d6c82f850f07a91ba61638f5b1ffa1eca31fc46b08ba254a0a4c659029118f65648a2082932d8c03c857b0c322e0c0a4826581663ff20eac5b7053106d6235889c8367196434e4149877e0f5c1cc83890d520ce41e740a18ab60eea03cc65920061a7403c86010afa08640508149029e012a050d2930d3a01e4374865116c606cc0508019077e2dda0d9d00325261a7403c812100d63d9c3f986e90c0215f410c8b6302c62c44102820b03aa099469d40798d3a15f480182190c0201e4800870f0d3a01e431e9001036617ec32885f725262d8c30c8157058e0bdc1df81b520760e241ad8fef073e0d4a31ec57d0d3a01e40d985f716c6193c31e86012006086431f870f828e012a31fcb630bee193c7fd81b28c7b14ac28e813f13e2) (ReplayFast.packedGroup 6 0x171c2a781cd0d1e1a845bf8189911e259a0c3c00105b206a455e8aeb137e294458c8187031106a600082d9035211745618af5163a295c4e3818985fe0622106cb53160611a45c541ff92b607b64b6846d122d06962f3800105b206942fd8665074a0bcc0d98e491ef6403c2cf84710252086c4b7890505fe396c15d86d50ea23b7c4f741b3800206cc0e341eb92b6077e22e8950838f2d4c90b8ab1136e291417f92870daa1d447698edf12ce35dc58441b380020b640d981c715862db44e38a5705fe0f7410f85c7250e168436a85d70ea2259c6bb8b1d03523b7a0e3c00108ba2af44df8a5105fe4a1c36a87511da6259c6bb8b19030e3b7a0d9cb8b08ba2dea0d2c0011eae06cc80881a483673d5c00082d903663dec8078471025225b44b786cd120906ce7ab8001034b06940d9816b168106ce232846b16d906a60d4847709062c720d4cb8b08ea2c8a0c3cb7b030e2db20d2cb8902fa2d420d1c4691231068623e8188832305d47f541898ad6153c0e690e50e0a1b542cb8f28830f11f458c417d88ba2de20b5c461166d05260e08148814b12840a880a50502436205bc041016d04ee09286fe824f17b432540018afa084400040db81b60c34459410d840a1412073c0e723760a1c49541038b62106207fc55f0ef1036e183887e81ab150441840c58906068a05fc2df0a2902ae4a081a8811710d421040338cc62c5a014c5e70321005e2e784e28003005c0008e4901610006000860118f6005c2ff85e7087210dc019861b07c2167c062869b0522339405f8d430116042c7f2814701563a446e1840f19fe08345308028817f0f8430d85e702c605040308459024e0ea41d387f0811718042ff8c7b0c361a6c05f40338002180463d8017087210dc20c80d5029a051c04a803301161e5430c840f253a457c3fe84db0742105a06ac001002e180420c8c7b0bfe179c21c84371ff60efc29080d50c8e1924204929d05121c0c12482c3151e432a06ac0010c0200ca062c5ff08721dd41419234817f2a0c0a840b180f602a64ae894b010b1194498407b8c7e24bc2308938802f00042ff86010bce3d5c23f92331ec6148c725801707c2167c22c8187028e285a00bc5e7000217fc3008f571ec6392c91985230a3a097423f8617086e02140a68b3f028e022c06a8409081e4a741a184f5078e092403d82f3002e1922042c0010c0248cc28e85e708fe185c2ff808500660bcc323864908120a2418840858002180491985230a3a021485b83c7081e0f52042c6012466148c28e85e704ba11fc30b85ff010a0f3c08683d4810b179c300825d246611fc30b85ff0812103c07f83c68067128470e91bb050e27c45c840018002052c1278001029605142be80330cca02141f0849508a902162be8001029600cc294814f04a20efc20c4033800214a42f384910ca2053c81d80e5028a38942d984cd099e10dc5fa80a905ea3a6c0588a9300f60f041fc8085081e00cc63b4085807200b4841907b0cd231ac372817c80f71284212403390f600e425583af12f62e6a000c001028e00cc74880bf083200cc04285e724661474323807a817f02140198e911eae2802045cd431c3a341c25590b8810b00040a380331d22022c20c857d01161994019800104ca022c21c8001029a00cc74884371fca02ac05f840d0816040c04a837300d6069404240bf81ca15f404586650a5217ec21c8033000205343c280bf0fe6067437440bf8bce4a447f2857d0cca3a442158093017e0b0c11b87c9229a1a6205fc6e90e3e08b4115835303fe0ce431e816a80f700040a6807a811700040a6865100f70bcc06d4033800205341278001029a00cc2be8b070cc900ce29485fb000205343288033028e0a4420484591c4a01ec1d387f10fda0c5437c40338872104c2078001086e00cc0a68b3f0156040c17a80b1010b18ec1058388806705341488103012a01ac0d280b301563fe41c440018afa022c1f08001006611540428141049d02161f085e7222a43b422987f508aa0214297861b086e17ec3328fef172a1fc414790d11d0d00ce000808b07c200cc2be8495081e199405f814108b227cc6838ce5018a07aa05fc57d0cca093a000c5e71c6204ec2e4808b1c920f8430d85e7086e0a440008453222a14ac29780850fea1fc42dc8fef172a159c11c84f7067d000621c813b0282194414886230b92022c72483e10c3600cc2f38437081e104c22782f5026a16c42dc80011e6e01847b58eaf233e0d0c3f88b870df100062e4861b0fda04c405480bf00d600042e4861b0b6216e47a3834302da071c3df4001834a0d7c26b8ecf04d6040c1c48001065e1362000ccb119ee00046bd413b8b92022c1f0861b0bce10e422c8e2508aa14dc29583a9074e16e424a840f08260a443fa87f109ea05440b1921900c20c547b581a0811700cc0458418821b102c07fc1511fde2e54922408b83be00cc20c82f30066106404585fb0066194417a813b01fe10e46bb83c10a52179c5c9815107a22e5c0b190c100c23dac086413b85ea194404585fb006603fc2098409052210e46bb83c10a52179c5c981510f62058c0308f6b1d5e467c086ceaf0c760e1c10181ec811700cc04582f30831022e01984190bf600cc32882f5011603fe0a080db862e1be2045c65109420a4429484390bce10dc5c9815102c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4032049c09908322d845c685d90d162dbc1ef8d83237a27240bb8b1f072a49543a687490dee1124094815502a6024c0758a0f06a6499c5c0417796c217642ba83990706071c507409981b602640cc86650312068c20c846b08c2187487591a5039202245928b3b02ee26cc3af85d90a9a0c148df81b3a3aa079a0d1c6ad093607aa0c4c0990312127c0f5409981320bac2358461136502660d1809903b219945bc8a09040a06ca0ecc41901322df42ec8189167210bc4e081d90936385a0ecc57507320e0c50481c7860a43dc2b6866d0e9a063474f851b1e161cdc7564099813219944e881b38422346c2578dc4813311745aa841901b6062422e8099148e0b9c806409988ba49b411485d907be11743a786350cde1d3474f809916160e541558449169a04a428d869320921bd204cc5550aea0e644dc875f0cda15b4785818d0132146c6a383cb07a5062638981c716d1036e0c480db03663c8455f41b381b606cc0ec822d895212ac69641d981b606cc0c481990cca068c0ec8b7d05fe176431a87491c8608b4529806d141108b64e08f4320922a220ecc1eb0936360c22e83df03b22d5417f85d90c6a1d343a5874903ae390c20c8575234a0224116800b02ea04d4917900c845b08b40e6928714be1524727870a845b22943b0898c83d734bc2578dee83b311745aa845d05fe176431a87491c8640347a1904914fd071e23987b283670b7480641a396b21174597418981b611842358aad08d6118459d846b08c22c9423d8188833337c42578d3081b7036c4ae81d9034606645ab8593166616fc2859049150d062617f81888333119459382ff0902062677487491c8619ac4e6900c81b7066406d81a31589036e06d8b6114b22dbc5c685d907be087c17f85a10b8e2d0a06dc18908ca06a406d8481164d036e59382ff0bb2036a0c4c189149d06a62328b4483472aec2328aae833346d45628abb08ca0b7c557418996ae13a45b8402b807200ac12d8c08830f00e41d78b9e82ef4034100875e81b718d43a48e430cd6036c0c38177139a26220c3ca5921ca272206dc99d1589029601c838106f631c2018c031014a036a0bec84f10d60d2c41240db81b600c400082f305ea11fc91e865103d6071a09dc45d08d22baa06dc0310162029614885b0806300c491e80da8063029449880a50276036c0be803120222f6c0c3895d03663aac0c44187827643b40c3418988e2103c77f857112b1061e09d80db02fa00c409b85e70f76389c2cf85230a56068a0bec4951ddd00c60528931014a04ec17b83cd031216fc01887630ff221c4439403185b2179c05280db05ee173409d83cd0b3e086c0c483e10c36250c005817d081e15c40cc88ff0062061a0cccac7139600c601891fc831302944ae4187914a264c4e283030e19052636a90da8277061c06d40a98332008a052c0a505e60522052c5e7029202c41f0875301b6187405481371c9204ec0c4849521b2148c29580a51006068e2fd85848313052409b8e90829302a40c480db0352186477785c90822195c2b991a90bce104c0a4800b043618642e484910cae35e417c82f11eae068c47c889d119e1a3c49941a38b92195c6bc82f9034a11740d141a98312179c06d86571af23bbc20489f48313036c91e8188834b11a447a41a3929a228444488d28313036c0c485e705ee02c430d83e1079a250c00582390bce0624058846b0f1205f424981a9034506260d2893a82e3014c107416d80a6013c107416b920a0c2c46140db842202a62f380db0c3205ac0b681710ae6195c6bc8eef23520b0c20885c9015105b606d817102da06220efc4631221062606d822d02e305ac000895a82d7062417980db02d615cc32b91a9244e10620b5c18901b600040ef817102d62d420efc5e707c212548ee85fb08b505c600081708313036c0c481df02db15cc0b641df83be000449b41df81b6062432891df031248f400081de8313036c0008189045a24da0c4c0db031208b677784090cae179c4fa8d78831311ac000896c82fb0f8417b884d1c4d05c6235817c81b7036c91e8171031208b449890111272093e236890a845b05c41168930847323e449c88e50ed624ca116c1891c9205c449d88f91272247417f847d1dbe1d24721866b139a22720b8c0db247a05c2106c2ff060a22ca0d9c2d908de3f7c4d44171836605c451041ff82ea002c5c04171831240440ff80db036606241f0861b0bce0b647bd8471081e15c447f895d12b20bfc2c985bf098e1c340b889570436026a0ffc95f036706cc23581a2836706940c480db026a404423581a9920e24a417f847d1dbe1d24721900f02523e0445541a588d625c20d0c305116d062606d8187a47a02c20b8c6110bae3d7477f416d8cba154c2c541358aaa470a098c2fd2419036e00081a501b60bcc0ff40db834a000416c80db074a06cc724896f12b6241417f891711b222a40d0892681b706942f3800105b207fc30b82f50b92061c1f0859f0c4a3d8c28e8523233e05b41488e2708b211c42078129028e04c409a834300461fc40b888ef09f6259c4b780db0c721d247218f931ad2267a0c3c001030e2d0456e845f166d061e00082f5041a17242f3818703522af44df8a5105fe4a1c10f868f0daa2dcc3a88ed3031106a62e482f507ba11745618af514ae271c17f8391043e) (q (ReplayFast.packedGroup 6 0x102a008d09d002106be01c8c530de22ed2084c03918a62ed43778bdc80130024391406982124ad40d78c028013002413384a7099a134483f82551d3644e401e804916b600ee01d82b2807b01a401e42b3807200b48628e9717ee1bcc159400980121c8a008c40900210ace1f684328013130c32c865f08260544163800900223dfc84a8c5a80130bbc004805300a20aca163c2a905ee16ac2da8009058e1d12204c313212a1022209c1471c4a130c01c83450a5e147c1da865f0d49103e845908e881700e41a28bac881300e462e8bb70dde2f7a084d2b5184900f65fb8109178500ee01e803b178d041e5f88ba3114904160828beb020e2f0a082c10502222f221fbcff923090a76250900f09450a5e14e829687cb168c2d68a2f0c4907d62aa91988003000403c406183ea0182180ca81060227fa13cc5e7086a3eca138c5e70b9218ac018860684df09bc13c8cf904ea3602120ccc91b2609046a7426f84f209c41378cea83eb07c40fa423f9b0236740f98cb2847b08fc663823d19a907d60fa8ca880c335b4656405f80c2017a1f1c17b0a9207a21ebc38d03250c2e2ee868282930c2c0a4920c87ab18442b683cf83963b321e5c305237e3a7479943c988761f321b6c3050606276a054c5f322c642bc1b680a8876f0c042b48f96874b08040e581e2874315541dd439b8bb23db2101c5430406072c0f343898aa619843124387a04a02241c683ba870719849554381839e0c2c7f0437b8bb22a121b9c7ab0c050dc6150920086d715e48a2434d84020c148e381590dbd0a7689c829c867f4754886433b8bca172c30442c385fe41bc77042438586090a19cc02106e10cce291852b0b090c7e2d78604863b169c2d6860483b7076c6ce42c3858637341978da283ab075445982fb11610c3649b889d126a233c89a8932860f074c04342f18f7a116206cc0d9147d076e6f18d5d03b6326a172c5230a56162214ac29505c906260c48859031211a441941dd9bfa358c6ee8c9d03ba37ca164c5e9049d0626235846d1035037606e818885870cb41958d968577149429685888347068c6948a251a390aae2fc85fd023242d2066d171019a416214acb1505c20bb4483428f91fe257c4ae88a30d7a22fa143ccdb07da0fbc66c42858b82087c365428399c237d2140ca1d1a29096e11885e9013509466fc84af1a65093e2e6901e834f098480c85b7109a116206ec46b049d024e0498039068a0dfc04985a50a3e18b420c85b10127024c06e8251083a156c141825b0c4e10742ad852520ca0a040d3822d06310a0614090650c2e0a1416a81530b5e16dc11b824d230d0a160948b8f1106256c2af820b12960a145ae8a4b05ce05ec6d18e3b1abd0a161ef85131e9e1abc3a486f7089214641c88af114720b9c6c2425b883a189c2ad825b05072dc45a2846315f1096e140828305ba096c094828502aa022440a428596da2bd42318b4085072aec54e8463155d0a064de89b508c626a212ec5d9251218d212dc2ff1f021b543a8825b01aa2b8c930425b96be1b4c5b642518f8a0374049841d0ab6189c47f895b12be244406a88a281bb037424f80da81bb1f1406e41ff9362035459641a98c2a1d8206ec09320ca10742ad80dd0351076648482dd115906a624f81d90d6a07fc1168281035107fe0ff82dd05ce232a0ffc8a108be22620d4c3151a6a12bc70040dd812607fc06e8949083a156c0d2c8fb128a243406a889e81bb419406e81a5045a2424456828105ba06a2116d28b04710696026842f034a24244b288dd0d2222b20d2c25b04a234b206ec47b0bb210742ad852320ca08b41408635034a1d2c09486eb02a6116413280dd022a0f6411c81a905ba23e4480825d085e170c1fb41a9862a06a4694428185f2425c43481152029069623d85d90c6a1d2472182651f02069447c4265913a11a444c4239844e0aa47d785e923ed08b623d85d9083a156c2919065045a04a40a98459032a047c80b422d8472097417f8f710459097647c8901069623d212dcacb146a268c566817b05ce082c6848e3b1a21094616d82dd131d08e611c8ef302d618d211cc74d0e923cb4721822d1196240471e8896845b0bfc7c08fc7112907fe313809283d716fc93e41e18a7e157c7e6417793720b74559409381261f140bb88ff03c205dc04988a312be25742a682ff1f9a15ac4918f0102521c6449841e182ee23fc238817712ba228c4af893f05fe3ba43a48e430cd627320e3c5a70b5a180a0bbc0930f8a071a06dc17701b5076611681ea838f14240d9cd2b095e37a20d4c4af212e377a0d1c1a3063e0c7468741a39a3e0ca468941999c32350a06dc0db1a7d062648c8469127105de25484ab1a79036e2578e16813338847a840938132024c06d8665042236945648a0c81b7106444180db0132024c0bb819916ae2dc44de85d9031215342df91c50b1d06660bb846501b6026404981a9164e062630e85d91bd6126c87591a5039202244da8b3d0ebe08040d990f682ef106404c8093171a2dbc6c18b6107be12044e48177163e0e5475f874d0e92075c37b8449025205540448a0f0402499c0ff81e081270624049866501322d845b78b8d1712157c7a7874d0df610645c689c9237a1f742e6860b0c060abc15885e5170a13f45c085591ebe3fac03582572411024e049818985d6) (ReplayFast.packedGroup 6 0x17641268eb50e921d2c376874d0df60a2c15582f50c221f744d283db077a26a423d821501e20d3c11c88a5132213142e1925285570aac486824d247a28ec2ec8eb50e9a1bec4c182b38abe3ac2155c24d121a0b6c41185d900da2792145c24d121a27842ec828b144e0bd41de862715322a7455083db08f649043a586ed042a03c417a8a990c220d3c54f8997047213142e1803f234629aa145c5c90bb20a2c54e924307122a7c5508997067e3ad2145c5d908f643dc3a686fb247a265c55085432339093618288b4820317a43318e330136362419e915a81a70404069824c8513390c335876502610a1617f8aee84f3153431042718be642ba00bc56f02ea005a133c2eb1ee6082c76e426381623934008426186663c92127c5e90b9a059411c419f8bd217340b29014818b394c0cf8e53018a120448f424d9f364104741424b901a00cc252406580ca3d420dfc5c1119d06e62f387b5021506be2998a06835b0bfc16d8822835708144ca419f818a24820cec4831251002600482aa8313002416441878012093a066c009019905f6004819c82cb002485a415d80121a520adc00910b5054e00483cc829f00242cf4149801248d2092c0091fa9047e00490e68227002473c410f801243aa085c0090ea50426004824a820f0024144410580120932081c009219903e6004900a81eb002438f40e580123efa03fc00900fd031e0048e8e8187002420840c1801216e205bc5250a5a161200dc01b00420e9c28640afa38e40d44ef40ab801229f41e68a40814f251c2408952814b0bfc47e4097890a2342048c89f090a226a047d0951a160c0203ec5bf205901de685893a80eb23cc759406985c60a12033c56d070101262b68148807f15b41e5403d85e21cea016c02d04e100ee32a838280730b7c366403785ba2052016c65f04f100ae0df80ae804f1784203401181ba2882004c009004e004401584b9066d00ae0158011004e013c02a80090b5616cc492828b252100ae0138041002202ac00485270a5e16cc21a84b508a63c4407a8c768023169401c83450022009c28f837f00d200ac31640119c7e009c26e80470086002401c8345096e0dfc008402b8012009c0a5814d005a061c40d401187f60042013c0270b62147c01c834506fe10743524027804e00c400481250b561694015860509721a740b1402b804e0024293851f0c0202442c2814d007607149234027804e16ac2d28609038a002405e8e3f007a00aa013c0090296147c2938589004e00e41a2837f0996133401b82f5030e00b456c8adb146e269489a8adc806f38fc015c02b00720d141bf8102805700e41a2837f001214bc2d9865f096e00aa016c1650071009e0a680098b6a009c01f806700fa009c01f80670012011403b8047014a00e401680370086012408286750d1a46bc84d8047008a010c2da84cb099a4ac407c90870faa1f8c3f380750b0e311c62a80c317810026013851f083a16c40048039068a0dfc20c407780ee06e40d68c1480ef311c0d58c208013002403b8067007e009c26584d1086a1964259809722061fec26684cf249e16d41308e9b1fc6067c2008313011d025e3fd815302ae0e147f18311151901f6958826080ef16ac2d280670c0901a601c84cb031205f2033c0090c0231ea01fc009007e009c3008bec807f009c03b8bfc8057114c3524027801203940048031004e00ac34e90032526040c01ed23d043100ae013802b0cc60842015c009006200ac293851f0b0a009c004843b007a16ac2d280b70a3e48cc01884c1015642642d884a500f201f201ec43b0b56169420d402ba526147c9198102804f00fc004803118f618040158f230a3e149c2c48039068a420c1bf84cd099e493c26584d1200605145eb8f9d00d2053c0c38ad3007a31ac0ad8027173d00f626584cd11ae2bd2015c00918f61804791851f018e00e41a2837f007e13342678031249e132c2689003012e061c0898f9d15a600f403383f5103200aa04bc009006200fc63d860100720d141bf81471c4a10643288b3f0156126c3568bf5186a311201fc0c70012129c26684cf0062493c63d86011e46044c6228bf502220cbc04b803f185d025e01c8345005a0df203ec18715ba48945804031886a00c201ec10b02222eca01dc60100720d14265810680131c8c01d800900720d14265851f007a05141bf9079083a01f201ec03b001200e41a2852f0996147c266803d077241e4712815504aa10640c3923d02b900f601d800900720d1428f837f1c4a053c01e407d82fa040a03bcc3b065a315a01dc00900720d141bf9079007601dc0c3816515ad01de01c84cb02fa16c428f8147007b107420c403b801200e41a2837f1c4a106423f865d0a3e0a6c26584cd12b6255c4ac830d122215744bd86e0802300e4265881d10960d2c43040098e46099c25384cd09a2004408f907f00760024065807d014e03bc154905d1f362d6c5d2803c801300240aa803b8012098c0088039068a0dfc0a1803a807b00f4159403b9c4a1a92008c0110012055a008c40f04ce129c26684d100220e140248077213a4174087803a80ef004471f86630cbe00e41a28009094e0dfc8808077012e013c5ec87fb01820b1c0d740119c7e1964331865f0012129c29885b505aa04240089101058f16d473984cb1fb628cc0bb89a1065a))) (q (ReplayFast.packedGroup 6 0x13e2083c04f0086014c3d18219041633c2042c3890cb2010402383d10ed20e2404280a10bd6011c3b9877d0e2e1dbc23c83631c1d02160428475014102161c485eb020e011c0428e0f08ba214c1c38e1a810b02144374389820e0e243c484650ed90e2608387890eda0a443b98385008e010423783d1071204748178766871311bc1c490550ecd0e26094813700721d8a10bc83b21da20f2083c1070cba085a1c3c04509de363210bc041008e0f4410b86511091085e328888d009e011c02080530fa2085c1028db7165636fa083c65f0082011c1e88043020e20e441f838908460e1c217883a8713172441c9293006243b48f9883d08c6205a1c3c041008e0f440218423107611ec70b41078cba17241c38389074243b4083803123e61e8c3d384630f390e86023804319fa014402a843f1c2e383c1ff87a487130e1c02780470086014c10c8dbf071210b421183a1041621b21d0c20b10c610bc42a4389809e014c10c83871b7e385c949820b21da21b442a845d10cd0e1e23e84850906217c8768864870b342c42e43838ac2160a04dc3e10c36179c04d437f82aa481c0ab43778422286c6e142fb85f63cd2115c5cd0456030219fc39113b10cf61758998859715040fe42ab808e006c1bc428f8916115c22a852b0b5a409a127c1a90e95073e2ec8a4c83630ddc301415b8a86073416e8387006d033e2e68f550fca0bbc153861d049e0bbc7da861d0312033c7aa852503a6174c19e84e0822f082c16a40b98172058a016c5c92362056c8a08495059600b2088c1cb002d043677c862081430434050923d12b5028608680a1058e257a050c0a1022e23fc17f855f1d661d3437d82b311450286088895f021a175c4ac881112b6045c47f88a3039a0b7406a80370a8640944888089071a0282088c2c7021b24c44ae811711fe22fc0e7828f055625641bf82df067e195c4ad853f040a06c4086846f0e82075c451811103cd0cfe08b88ff117e0a3c155895906fe0cfc46a838106b6256a1c0c5df10ae0c4219fc95d1262087c7dc86cf0daa44843a1893f1fea256c32b833e86ff22fc08b82fd11fd0aae45f811711fe0bf44ae811711fe0aac3688741139a228a155c8bf051e0aac46a85cd1262257408b88ff114615dc2f191fd22c208844ad867b11d10aae498895d022e23fc10f91fd11450a3e08b828e83bf08040e58300822f24c40ef82ab022d077e3bb895f0702256c1bf87ed129624c417985c923e6077a1c0c7c3022f045c4ae89310b7e0b6417788a30702257c1bf895b1fbe1d0439f873903ae1b0471688a311aa0e0c0058957221a22fa1c1c8d502ea42ac78e851b11d2000c8e388be87030bbc46a895d0eee02c400881370f420e7482a803d0c8a0be41878113117e23a491c895a822f1ddc08b437f8afa18bc33288bf06b7081416ac2111b85045e3e280b081a3034408b42d393a2370a0c3c2e705d222aa064c121022a3e6c0648e9b1d1610340c3429386da464a137c5530ca647ba080c5510016172c00f86631e36383408087d31ed503f600f861f0d4903ee21a866301fa03ea0b8d2a10b1903f630592a1004903ee21a8663098503163b3876d08c61dca00fc663004a0ccc1d080fb0cc60ccc1d08025003e03140a685e9017615542c2852d1dea05c42d4820f027e46dc14982d5062d031600f80250cc60ccc1d085550b0a48b477a90ff04be03f40a680bb0a5a3c641bf813f063a10d425a8459018a0c641699097052a378212fc0bb206103f6331802506660e8405d80fd0b9a05c42d786a7003d05c630183c90c0903f6012866306660e8407dc0531bc9007e012866306660e8405d8171004a198c19983a10176130c21e843b14e210d42aa83b50f561f340e08feb06b6007c07e85e90fa616a407d829881fb009433184c3087a10ec19983a10aaa0ed405d87ab03823fac1ad801f0f9a0c745388435098248b477a90ff01fa070425283191f06393484b8143028e097c14a826f10ea23221bfc60b2542130a1bec03124950cfe8ef80b0866f15ec29c928124990cb621a8078861b35240b243018a9a09e435b81e2824f1e243c687590eaa1af43b141078086359a016c5b70b5e16a430c86511dd6049c910851d020e00b2178c2fd161e04c2163c931055619442f188ff056e0bd446a88a3234e17244448f6312ad0ade32885f68557194472a8f5703be252a152c2e7221a13c41d6429d853a4152133c5e7029d0856175887c83d70adc22441b185be07aa00bc1d7002d044617581cd0b7e49f43a081d70ade1ce472e871904ce4074872811102fe06c434286c7054903c607882f3077a0852054d163008e02a210ac911042a1174485424d89aa1caa10ac0f1121a0854126828b08f6176475a874b0dda1d3437d912f083e2b9c28e89a720662ba487983611cbe2b52145d2190a4a107a10ac0f105e6189c41787ed15d621e457a845d15b903c614580f1121a08541ed82ab05ea185c14d834f0aa62bec4d684c50b86398c53982a7135a24341ed8afb0b861314731824f14e5085615582f50c4e2b72078c28b049a24342ec8eb50e9a1bec07882150566269210ac2ab049a243410a85d91d6a1d3437d82c70593197c2e842c7856626a210ac90d0bb2093475a874b0dda1d3437d82ab08f6397c1b082b305360d3c28e88a521e613f44d540f1921a) (q (ReplayFast.packedGroup 6 0xb748e64007805e001c00f80fd000e119422e923d1719001e01a810d000e03f4017887708ba2b1a01ac02f21fe03f42328c2906ed001e01780fd000e00d44c7803b14b6342c08b403b88ba03f201ac02f01fa119401a89d521fe11744e5403585b6087c01780fd000e134c442817b006a04e2003c4d3110a0eac53389d3255e222c443821f05b615240e6800703c600d635986e30d82037c71e4007806a4a140e682db043e0f742628613040e08240968707075a0d241a386c30d7e02040eb8e5d0cfe03841f18f43057e0f1c037812b0d0a1aac01d8006825b082410380350a920c8c15190e501021b441a490d2821b19941bb40fd89a6110404680fd156a29242e2854505c6087c4ff82fd021903f6524844103262d544dd82ed02f617140ef89fe811b03f45aa403b832e19f2017c02f06ca171426984c50c2600ec02683dd077220dc41a89af154615240bd821f05c207341c3812d1b0a49ac0f481b7010201bc04680e10d0a091c30786ab0d861afc0958f2d1cba19fc26f90e5068e001c33e827b03e2065a096c2e1043e05ec2a485c50d661b8c36084df01bf0fd41234081839a0b8410f817b0a920f742e286790cd21a1435183c701be0f240f486b30d5e1b8c36081a91cba091415f90e5025a09cc942819709be059c1a38080832f13b40cb43c980de02321e3c1cd05c2087c0bd85490b8a183c3ff812d01190e1e27f850115fe2c0c2328811160901be170806f070d0ee6269803b08c6013201dc91b0882118c0c983c6805f00bc1b289e71e8226ba017c46300760d9422084d301fa2d5401789fe807700ec48583b9078f119c5aa43b98076134c22080fd8326013201dc3b908c62c0c1b28441007603f4582403b9606154c01d91ad135e00d455143b988c6117457c4365947a118c524434b839a087c1a58365122a1c1c380832323910e1e0e6821f0c1e0afc3688f2d07ea38f20c9c1930f8624da1acc65106c5064e0c9892f225e22942e481170cbe24c41ac83c912150d662538386868b0e1c48541938afa064c3288358832724bc1dc89bb041627fc2b181cb078e2b848b489bb0396158c10584d30afa184c30b929f14920b9c88681930d660e543718b0d1c7a109c1a28a94878f14f426286130722447490843b9925e0f1c1dc43c985e647ca1e3c3c70e9a0bcc2af86fb0b9206ac90891f312150f1e23b925711710ee643c8930876b11dc050438987c247a4007438788be118c498438588e20dbc441433f867e27fa165c2cb14150a3622f890a844f089c2e6811502ca0a34741437381e22c0a1b1c57d06b306ac16a4353802e1d32088c2d902210c2e21a84bc8523123c2f686550d2e191a144c55f071109d629f82750e3a467213ac2df051109662ca859105ba408a115c1750add0576018811b02b9012610f82db0091045e2be8116805b19447ab802d1216086622f892e801f003c11540cf801e033a0dcc00f0371006e007801a842f003c3cc4215801e0dca01ec00f0079024e0078092834f003c0d341f7801e3b1a006c00f001907ce00789788107003c041419b801e13920c7c00f109905b60079052824f003c3cd411d801e1faa083c00f0fd1038e00787d8818b003c1a940c3801e1f3a042c00f0f9901ae00787c480b7003c3de4055801e1dc2029c00f0f6d014600787a8809f003c3904047801e1e82011c00f00450116007806a8087195c17782290b9a186402190290bda030c3014043801e155400f85e31dde042c3dc8eef0cae3ce424e40418a7a15fa00ac55b02b5004e8f6871c801f004c0078041009e014c10c80148083013c02982190f5e370c10087ca802b1e446e1400f801e004c0428041197637fc0fb8758801f004c0238041001e11c41e88b671dde212400a883f08ee11ec10b401588e23bbc42480fb0239003e007805b0086011400a80e3108d0056009800f008601142b9804f00a600542aa819a802b004c0078043008a15cc924804700822d9c32182f9002a20cc414879d0aa647bc3e185c90fb62224404401580a2013c02a805304b200541ac801313d9011691e88908087003c028804f00a601543c58013008232ec17c85730bc6492404280c505be1dec2a285bd020e3d3414f82b505f2011402183110eb20a6410d810c820f07cc3ac40c5810a011c2b887630e4e063c3ac4085808a363a02dc041008e484c1d191d10189003e007801f0521003e009800f0082011c2ba816d0fc1003e009829101f6005402a8357008e15c417c805b0e961bb4022800f13da24344158817103618341f6830a80b73bfc76f8840804f1c6c9084013852202141c383850966197c33187810f1214fc2388eff0e9a1bec2b280130f221602009c4711dfe1d243358ff50c5e011c02084fd004e016c1e380132092011c02783190a6a3e9c09340138026014c3f185cb2255009e27e84711dfe1d243358ff5008e010c013810707fa121c925829f042a0ed423387de842b412413a87f7042a1e8a13ac5bf08ca3dcc3d3405b9072016c3cf410790961e9402dc5bf1ee5009e27e8eff0e9219ac7fa874d0dce0d8c02d83b520923bfc3a68f0d09e60d8c3a4866b0e96009c08387f70f4609d410a40278b7e009c7b98796876b004c02987e30fb6172c2ac912a870b19641c24387870e1df21d0c00312050e267ee871b0fb90e1e02380450bca) (ReplayFast.packedGroup 6 0x22cc0358a0508ca27e20d3c55f034e06a67ee871b1d61069e0d389010516064c231894c834f00542e491f31225031e10580c7020a0a7c1be419585fe065200ac1a7002a258a0d3c2d90416157c5b185bf126506960a19050832b0bcc45940158c5e0bcc4528901002a06520cfc03502fa06740be854303fa28520cec19d002f073485280170da106764ff845d141500d67b18034804f157486f8026806b08446e1820b0069065648980d512c9062e15082fa8307194408b417d8ca248f47b18961001a00020b2c55702ca4304270416589f242ac757414d861242847228428828f064c55a40ef81e22a8a063c2ff1e6900d61008a1080570844014c3f71b8500360068291005601e432f85d1001a487c2e490ff0bc648f443c89e305f200a42fb82d9018d00ae32f800d0316130a014ca3b15422bec44489ac801b490c87f800d059200d4015802901e100d6164800d0882490c32f861f004a118c0c9808d006a03bc2ec83df0902051c1b18ab0828f051c5228b47136e06a43679286828f0bfc06a9261114a093c4c24121926e23e406a889c806b00342208463032600d2077c1ff1555031e09088d8806b23e421a82c924860034220861f011a197c25d848d113a00d448e400da1fe0034921865f0ba20ef443c82d9125e234c45088fd121e0d2c4a6404d9f2217a40b2400da47a013400680ef090e031a077c65f1e56050439740c78cbe214487f80f12486197c0be814d018e1894291845915be27b2063c5a7032a1162006c04d0cbe031c07781510986197c0be82d91e5611c487f903901e20f9414592430306069409085d90abe18c421d85c907e21d2c00685231b86116410583d9114a06a444b4121926e22a44b0834b120903be921804d21fe03bc243865f01e2130c8cf85f7028e27b2077c65f0981031e32f85d10c2e04848ae80ef07ca17240634195a29627b2090c1210985060e145865f0ba2232c32f85d1247a0fc42918e2b21fe03c444a80d511b105f631492030c55013632f85f705b2060c0be865f0ba20a2c921804d115a24241a588dc8307490c4b2417da1fe246a0bbd285141505ce10881af1b8505c668586591275059e2af81438e9a1bec75840d1a072121c06880c8823b0bfc2af8f051059041606a801501e104061458192802f0b6400b40ed92a606744b840e985f23b9a06fc4af1b55035e0a980ca81a316dc11880d70239032e7cc84872072034473084bc819317d40a740c182ee0b7c19e406180c208fa05ec29f05b20cac0d140bb8346347c19083271b21013e106804e816f173412480c08167032c08240a782a6089a051c13d0eba070c7414085856203b43ab40518746156477b83bb06aa02cc740404fa2362422019d28f12dd00be0538970805700bc57e4025809e198c00f890b0066146c2b890c10056182c21e843b004a02ec538402b8066013c00f890b0146119c49785710a3617943318f1b01f6009493891111e32018c05e8f0f098601442ff802a807748f4027803b16aa03ec5978481247a03ec0278b2f00762d542ec80330a36063493489fc807748f400f80b68067013c91e801f0076032491e80fb009e00ec5978b4d0bba131c00f890b0c22159406f8033010a2d244978547072212044dc83cf13f9037e91e804f00762c2c91e80fb009e00ec5978485003e242c1c78611169a177426389fd137243dc2a7873d0e9903265aa80b782fa3bba051c04f247a24e201dc04f003e242c233892f0cc60ccc2c680a3038a02dc42b82ad0192198c22c81c7087600ec0ca40c98bd2198c42b81010b1a0ccc042880b247a007c07d81371f82457418b80c901be0d74074803b038103a6261838b03e5037e2f4802103060a5c2d48e4a819317a41bc81b1004216a414b40b78cc6163405181c50666013c00f890b08ce24bc40580b708b2169c2d683e7038e08548ad80bb817627b205bc467125e04dc0de831b1bfd028e3318333009e007c4858467125e202c07d831d0c16037c22c90a9026e0c5c8269097062e37fa042c66301f615d424480e90efe4454130837480a3399c74983390ae1013e0128171087610f40b3923d0cc63c6c00f819f0d4a202c051803b0fae032402780bb0286454412f8085034e0ea40ca404f8d4a01ac2848317233e0dfc11c90971966376c64d83f3075e437448d891911c204e444c403b8876198c25a80510076013c06f80c3016e05ca0cfc171087a48f43318f1b003e03ec352880b03c604dc17b8317033e425c6ff41e3887610f433181f103d20ccc0cac459032a169c2d681e283e312d4199845683d3173419984590b5a12640f1c00d02a1028e05190f122e5077e237846505d6269a0e0c2f70fad05c6331817082cf198c0b381718c1605c426141bd826e425a0b3c01f12fe002c331843b249216340e0816710ae06f43c78dff01c6425a0dec1bd12fe092a0dec01f1c66002c33181bd06a2077c260800b0cc601442c641df897e182c0e181f2837b456c25d40d3844e034a0dbc8ad1142120444f419984220b4a0cbc2f7052a37b20c1c3e7068505f6352848b0021059e0c18e3b00420d5c71941398bb6474a096c61b0711039e1c280e68257011c396410d8c3a05f2070c367042d037e2d4831e810308f443a406f88ee2a92028c1c100a100ee0de8050800319440c582b70002066201ac2ff039a)))) (q (q (ReplayFast.packedGroup 6 0x2ae2e483f9000202b432e8ea7015502b603983f9000229448b480ab81e20226234892e80e7176423d82ff0c6a1d3437d83f9000224bc23480f1056645a44c3405d8082176423d8611000201cc02e82db043e0bfc28b86350e92390c94388a50e6a0f7c497405d808201cc02e80010431017602083f901e201740398877247a2ac45bb91f90e9a1bec8ce88b280e70fe40d6846901e2117402ec55b0002187c43b923d083a266c55e8055805e0152020c00d0141004e0d180bb017a0c941978d9c8003004c32885d10026178c32885c9001a0284039923d051600047b188a9120a236444489608067073416e86150ac2082c75885430e3a1c9472186b10b3a19c47c082b9224e0e3c1c98397066a0894111868102fd004e02082f5051601cc01985c9247a004c02e88f7124e226c06388cc80bb0034050803300e60a2c02082f500260b6423e8edf0e92390c02e88a9120a236410f901a80bb01cc019828b00820bd4009800d014211f476f874d0df6481416c8eb1112e225410f82c3011204a41f08e4d04c9004e49588ad121225bc46e856100263ac2020c28b001a02842e48627083a47cc291804108a60f84056800d0142039c07840418066003420e852321b204a429d851d0b9247cc3139065051601cc23884a30156179c10d80af240a3b843a687490df6390c077889b113222a4452805d0082229a077ceb11f022412057c92b115a24240ec896f12360734627843081571724133407380e60be42e486510bc6278a039c28b009d00ce0558033051601cc46580331c920034050828b22d203bc23488f880670a2c01980ab015e0a6c00680a10aa645a4456889901cf11a409040af806601cc44a4033815648f47248073001a00cc08288dd22d20284056c93b08d2246a019c0731c920b7400688d912de00cc1a782f5029a08b44774073801a01cc1458e49247a02ac482896f00662514454816b04b9022617f82db113e208c44e40738112392414583c1001a02ac03981050142227c449847b009101ce2be821114360c5c88d82db1b3a22b479a818b0a8643940e6829f05461b4472e81d71d3e1b642b781e7066a05d40568241022a05146778d0100e6497c46340ab8ca20cda044c28b01120a2c45982050afa08446e186511211022645982050afa084411d861f0c5e0c1418b8dc3112e0b9c0178d9d0222223c3a685f080eb37ec65a83c51bed01c62f4861b0b9a054c1869014809b0bcc30f8071225e0132038c55f0516050c93084771179015600a82d905e6065445980378416150c2af81cd006e0a2406a86db204a3a8c88780710a060cc43438334805f013401782d9060a150c0b38f0309564982017c04d002a02bc0178055023a039a02ac015022e07e4006862315e6056c640402f802a013416c80af020e17642ed859b0236045c0e581f9060a00bc006862300ea1b443a6859924c211c402a4075820e175408d81cb060a157c30881d723c24584101838d0af20224568402f815e041c073804d05b2005408d81f90416157c2cd85d9005e01d401b84c905e100be00a81170afa17a4317866502360c140558b130af245843a6802f24c1047616c81cb03f2082c2a18107023a0e82083c3050abe050c75940e7809a0b6400a81f90abe039c5488b2123fe298c177890281cf0b6408d83050abe179407381070af245843a6903506f63ad2083c11b060a131410585430abe184453e8b2120a2176c8ff887d14821d343a587ef007e2aa4136810b03ae0f64126805681cf0b646bb8a7d164221f4520829f0b9a0df2057c04d002a046c0fc83050416157c06a81790e9a40d475a92610bb211c402a81af002a07e408d804d01aa157c10581790e9a40d41828eb50bb24984238805500ea000c00a81f902360354182855f041601340bc874d1d6a176481a926108e2015408b862f0afa199403a80ab162600be946802e8157046c6bb80aa80eb2aa44818d771571015600682f3120629bc553836f156d01362af804d00aa3ac2037c319020d015600685c9002a046c0fc83050abe1c7438d86b11c5a1ae47ee910d1d6a4984388818d00aa01bc13883a080df1724006807500de0e8203ac00d0d7501be3178075154e28a40a9806e80eb04940734055860a1c6c35c8711031a38b475a85d924c2157c81a80150e3a1ac48868fdd023601541b58a6d14f6287c53b84770452099c53c4055860a1c6c7168eb50baa157c81a80150e3a1ac48868fdd03f218bc03a890314460c6402a404d802a046c0fc83050a86157c0d4804d233a1c6c71686b9206a02bc3888a9114fa17640c68ed1150906be5488a7d1aee2a120d4c55f0351046e0e58305098a150c2af8611233a1c7438d87151c5a1ae493083c324bd013602681170afa17a4317866504220054182820b0abe2aa430e822f0156046c58985d91d661d340eb81af221a180421e8a41044e0a62055c26b0afa045c317866503960c14105855f0c2210d40d7874d24c203b40558e2b05ce0f5a0d7c1d7221a4124520404d802a07e40268d7712d101362be8211002a07e4105855f023609c4026411b831a3a1401f8faf219e073a026c30512062d9430e8eb30e9a075c8868a630b9a08e4824811b009900560d381af12c615f43178211060a005410582eb1b3a0c5c00a806b129a06c62328932835f069c00a8a1303c2) (q (ReplayFast.packedGroup 6 0x44b4408d80020bda044c00111b5020e000891880e7000445540658002258a003c00100ca001c17b400985060fb41f78cdc800f186c2fe8007001204641f0810c800f04dc000806505b2001c45c88c50b7e01cc041866300dd020e00088c7118a19944618f9922e6016c119853f11760be41cd40738002001c46288b90cb201be23580a0800f000415a8065053e001c05086590cc601dc7cc830522e601bc1668d8b21f2025c466406f860a15b416c805f87ee201202dc047046a00f416b83a7075208dc01140078002129c00383e104c5001e25380650bfa18040378073000e1cec02d80e500be026473583f70501001e00084a70cca0c3c320805f013239ac0034073894e180414f865709461cec18c8677055601cc49d8949125625ac217869e80e7129c16c80030e620a74132406f8002129c2fe860100de01cc072819b02de0042039c65707460c6401e406f80020e8c332849708ad0196000806f0cb201ac14a80650c0201cc09186ff07ee3682039c1b3014101be000806b052a0c5c0394007800e0282032c0010112019433186570bfa18040378083052a01ca041c22f01ca0b3c16883e7010501be5b5827f00dd0226000865700ca0aec87e8317052a195c15d90fd00e7013c6ee406580e6019409b82e5025501ce00082950cae0c4c84b8ddc80df03240494067862e3a2202ec23123010156000896c80a717bc32d404d82aa055c06c80b2808300041d940378cb204dc147403580020302016c001032d009e07c9132802b00044b8400d800219940cc400787ee0152000c001000e2272000c015001a0b1c003800108ba228200bc2d900a50056003889d000e00044508015000e0ec400683b522d221dc44a88970092224a00ac00d000e272c0008b90800f010400a8017000e00b417a9169000224bc48582dd189e009c4408b52804f153c19f4007800e010400a8017005a073430a8001001a187c5988931125e023407e8a490b9e179c91e803516a6150c1058027033a47ca013c001125e242c0b28391004e2d3a016c001028d005e02080070002064c00b8aab0b9219442f18359165a25fc2ef826f16520be44448a42802f0104006802d12610056020801500ba005c01b8001125e013436a87510c6e48f4931404da50e48f452240378002064c91e8ab0802f010400a916905ea242c313854f000224bc1c8819315620b7403389fa802b010402e8001001a00548b48345125d005600a8017020228aa00bc01705ba0bfc01b81a6802f07342af82dd1fba1abc04440158abe0b9c00b81cd1fba0bfc88786af0112005200bc101002e000449784771ec6013483240178c3e005a02ec041001a24c2026c8b305b2187c0e5802f06a6495a020c0411eae010400680a110ee45a432e86510002117402e8a55009a02aa02ec55b000223f40ad8950809b02b402e4041a47a0134020806f00e6000409d407380820134037800700e611a4000890d153602740e682dd15de0a142af8fdd006e1abc573808984563aba039c041009a01bc0008469103e208454d8acf0066060c142406f800200345728abb16da03541638b70809b01043e1804d000219440b9404d800e010403987c301120004006804d16ae2db454385e7164201bc527404d808201cc3e1808900022544000829300990226000800d16e211a457740738082000403989550f860034000861f01122db4501912f005d02263e1800112a20004932804c80e717a42e4830f0ca2278a02acd151b7e12b46de4041801a11740504017805e22ca003d23d0082015404480af002e08ec039800712c9005e03985cf017602f400b91f3018e11745a940c7800211740a3819d1375005e05d80bd00e60fe40008373002e2a8c22e8192802f41944d7801713cd02f62e784d31d4e00d44d740bb88be01ca057c04100aa01cc22e845f0b921944753890a8113010402a807308ba010402a8073051a45a402a90451492010402a845d00e70004039808922d202ac8228a548157000443b8f570ca2270c5ba81771581022605580010ca2022457740aba47a00040b940738002134c03980ab015a02bc05d89c3247a00d205dc4d302f902be328800115de19741658b7a815b173c269800123e63a9c32889c30cba067c5bd40ab87f201cc05580010c2e19743288b7b1386295417a80ad15163ed40c480eb07d63d1a056c67302ea3aba055c557000247bc4c3923d022e2942039d12f00022b04328897f02e501762e780011d4e44bc3288ac080ab010400080550b9e017403980ad23e63a9c897899b247a02ac55e40ad80e6000449783f908d203c2039c5cf00e647cc753912f247a11745588999015749043a68111116501ce1fc845f01e1017602e805500820fe4039845f01e211742e791f305b2176423d82ff0c6a1d2472183f9015601b494389768157261491e8105148901ce000892f0082017400081ad00e648f4528405d869e0156020805507f221dc07880010159015602e804101560fe4000805522d203c4056c45f011101562e483f90002187c4c08a2d08be03c48f9923d00aa28c2055c5c900ba01041fc80ab08be03c48b491f3247a0b64056855f0ada275a056c2ff0bb211ec31a87491c861bdc1ef85110c221d2c056872b015e0af405d84450b3902ee5bb8a5d131502be28c81ea815b165412c813112e5) (ReplayFast.packedGroup 6 0xe4025843501f601ac00189270676412414f88cd253622da035c48308ca22e449b803702ce495a02ec0390bae131c23280370a9a017448e8483072a0f5445c405d8072012c23280370bae0024246830b069a22e2001c0390362000c17f80090e1a01aa001c00300b901ae02e8d77126a119401c405d807206c401c80090c661ce4716805d08ca49b47dd405d801218cc3a086fb0a8a012c45b80fb233a249a001c039036235dc00486330e7238b40018903041a3b4a001c04b1aee002431987410e7238b437d8003238e00dc07d88c12066230a01cc077125e16fc035803908e201740254077809640bc04590c11f32035c74d843507c2186c035803908e20024061825b207204a403b828702820c2a03bc8f9017e24ca01cc04b00ee40bc81c8129007223e423788f480ef012c004892f014a16fc07f808680d7012c0358077125e16fc03f808781f6254203fc00924ca03fa03bd179009501ae0259179009624bc2df847100bb22f407d83050012254493e87430ce210d491d81590979012e02580b080a7253c40388e68097012c1f08051826e03c2025c0a100961d24721866b08d623e417f84610e6624bc09483e101e1012e05880a1041a3b4c7c4846b126a03dc48e40198d3a0062022ceef00b1008e44e8037115a11940114037808a226401b8467114100de02288990a9600dc00481b5014245e406b9039006a225c44a81290b760bfc36b4045806e06d4050902f008900de022804b1132014c44a80e3112e00dc23880911e02014409480bf114900de0da80a100a6225407188970096226444f8039025245cc01b4053836a02840258899113e13a444b928d006f226c2b58036809711bc44e4037801200dc45081b50142176400f88a90a7e22742df858f24de40b423880e9112d0116450803788ca2272011c8a1036a008c01b80a08047028432c805311260d6c45440138cae21141c04009801201ac175863a801300240128058801301ac17482eb0012261c232898480130b64283808504521734035861d00ee004c02280231eaa002408181330bd20aa47d7829900ba06ec0dc80a90949011609791128047141c012821105b201dc01182af0095008e28381d303a2008c0dc852d0a4a141c035804500fe02540fb407f80d6077c49784671215011630e8045094a01fc0704077845205840af80771f520024099812f0eba028c29281d1004601140c2835109c101de7da813d019d004e012821105b2021c18c80770025021e03582eb05b20aa4121830b036d01ae28382d900d501de25e8601098101d630d82a7014d014e01480530621018e24b8a6923c500ce019807280c3026402fc45d013900a62ef802900be01844a8405f805201542328936805319643ad80790052017c32c875b00f2130a030c6590916192c32685ad244500a632c802880b70c3c031806100b2028402d80d880c7018402c80a1026e0362030c05900c204dc498892f08c20262030c3f7061e08bc7e48f9505ae0b640e48525126e227445c88cf013243ec2e08301032224ca02fc1611ffd016632c802a809b1234409403581a2032a00ec5cb03dd0066801820e801f031c16a400986323e9a003c00701c6001c007865705520c4c30080070012006400786570552425c12880a0801f180400c80070176186c15882a90bfa17e400481490d120abc071801d0c82003c75280a103aa0fdc06f8d1280430c448e5401d81b6028200cc00701c6035400382a90c02002425e84890cb2038c84b84710cc60a7c03b920500bd003e30d8f8d009a095405b844d02a1002600382af0032198c92380190cc6196400785f9000e063c22882a90012049c18a909701aa0fdc6ce4009803219642fc8007001e063c1ce816d22960aa4300825501c60c440478009117223e404c89332216239200cc5f9000e003c0c7844b0a560ac415486ff01c60b9405d83110d31003e30d800705620aa42fe85f90c0201640108019003a003c04380e3006a02e40b1806300c20d5c04f80750302139a04fc0e303a901d601082b102c6018c00c801d017201841ab86ff00ea027c0a580d503b5027e00480dd126101d61298257016901861df80c509d500d6003805901c6021c2fc82b1055e4024010861b0032003c00e82a90c02196433184b702c2425c22b8141027a1d7409f81690302491c04f80b522b23fec6928075006a0fdc8984035806a01844f440b595be00240764087800e0aa4071831080b3001c15485f900b2042c0ea861b0c02001c0808059019a11642fc80b70212042c06182b102c6018c37f80b9010e1e4c0fa800b06be076c0048034810f186c06685f9000e02dc0858601017619046ee8cdf1bf20fbc01a4059800e040406186010562058c03180b50dfe02e415482af07d20f9c2268023010e0c1c1cf852505760d5c18884e11f3a075402c814b03b90166004890b126201640d580ee820312dc06140ed806a3772000c00101d903f600090f481f300040c340f18002098a077c00103d9037600080dc81d7000414a40b1800202c2073c00112f901ee000807a8023000400840e580021a9206cc0010c7d035600085088193000489440c780022742060c0010f0d02f600087828177000433240b38002251a057c001125102b600088c481570004478409d8002254a04cc0011271025e00089068127))) (q (q (ReplayFast.packedGroup 6 0x186c018800d00e240540ae9048800f002c15a8001006217a4007800701120aa403a8066800f002c00a823b000e0bfc009400780160ad400080070041004e006823b00160ad40008031002a03ac009904d1e2a026474d8823010202cc04d82688027002c15a823b01d637b400a85a90026012c05080ad009201b423d847d0bae02cc00280570125004e007800b000200540288035016606b404c400d80160ad400783168017003c04b8013001a00c411780010c3617a400b800701c60064032800b0b96026c00e90ab004e0a6200cc0310002038c0448007002a02b42b68013014201cc11785e9221a006435785fb1c5a053c4e780b2803301cc0008137015a072c100809901f224548c88082802f00c403980ad0402005401480130bd2215c04480f900323624032880106d1004e0128001026e01cc018822f00020054056802f013645cc059800502ce3afa000c01f000201dc03080a08003027400980830722005405683050001004e00a8029002e00060398543041600542af801f001e00c4056800d039600bc21a8e37012635dc19d8001053e0aa40098804802f007c007809d006217a400a838d072a0014039820b007e02b4006802f1aee12342ac85cb01260c2c0ad83bb02b2025c09f8341045e005a01fc0290029007e059809d002a0394058801f23f2059c03940318156014c01f8065098a010404c85c300be02cc018808307b601f4042808880630f6c30e80150606176c308803100f61d2c376872b003e0284217847b080610141b0827700ba024c384800500860e64035811f07a5017e04c805300fe173411480870142099c02f40878082007c041805300fe0264042c00f08c61b2404e407f813200fc03280530156022403e83d907ba02748bc80a11f0611a4041407d802a176c30887290e9201ea01fc03f008301cc00a855f034a02aa01fc0730016005405585db015a3bf4020803e80f7005418185db237e02b2029c0150156176c18180531d6a1d3437d82b30035014e0558097044200542ed80531fae02b2029c0ab012e08840078315002a0c0c03d832900a637fc13e804b0d8a02843a58f8908523b4c002847b0126015c059407b812e02ac00a83030bb602b42b691e50e9a3a7c754818d0081014e0c680e70083014c02040398afa00e2015c57d005500362be800c80470e0401140378afa00da012c025004501e62be80fc803f007c011407781f6008a035c1350045002e005802280bb15c4011405b8226008a02cc10f0045015e6bf802280ab177c01140538a36008a028c57d0175013632b80228097198c01140438aea008a01ec573004500c62aa8022803337b46e18031003100e601c803d000602b201ec02b118d00e601588c7005600e44638481117500e645e88bb08f61214050928d000900ae015803d0c5e0164025402b80860e7401c917b0c8200aa021c0590085012e050801508da22d2021c975007b00f432c8043008b038c058404380b600f432c800f0142008c23588cf06e2239201ec35b004500ee1778084804724dc02a846b014201542df846508de254448b902f073a251401d805900724a344b782f9240a008c2ec91b88077015423289510076122c022403b920a0154232895108de245c81789450b7e25bc2ec816b004646e438c9175240900e609b803c8067177c0154029860a02b2010c0eb1bd9005600780148037008c039401381f20222007c01b0026031c00786fb00aa02b42b192110106156474f81d700e6150c0e583831fd605d402b81e501aa016c26480c903f5006e00980c7001e1bec02a80ad0ac6019429e8582801f006c05086590026003a00dc6dd002600a400d805b018e008404e80e300720222010c0ab00260154056856308e611d405980051aee024c0398eb11d720eda00dc0290da2006c04e847308ea02cc00290bb0622006c04e8473016611d400290bb05f2025c0098055015a1d1c26380730a863e0422389d88037025c0098055015a006c0108079214a41240444021815a054c019401b812e11c405680ab191e0b04094801b0bc600840028479016604b407540218bc6008201cc0ab01f203248c740298052025c253801301620144008917b033619040074029805201ea019d0a5011100a6014801300aa001405680bd01820bf401940298dfa1b44056801300aa125c72483371e0202cc03c8007013204a4217916f09620cac6ec4013807200a404b897f0026019404480ad250a01ca01cc213005300e40448043005100e64bf884500ca02b405582a1043a0a940394029810602640148469014100a6405803b01390016057800515ee0282002c91d000a238c0578009004a249c2df927d0e7238b48288059125500160028029125606840128005005224ac0578009124e000c01c4029861e00a2002c0af004a249c002892b0cb2045c0114039923e176403e891c800b009449380af11ee078444d40038096000c06580050072014c4728303123a01347dd40538096000c065800508ca00e6473892f124216fc09c88a0800b012c00180cb001200e40028053125e1d242df866b04f22282002c0390096000c002846511ca201c026c0fb006f24dc0b380368073012c00180cb1f3e0392002c04b0006002447689350606176c2df902d12ce013400240038072000c6bb805d01e5000e01c805d01e6) (ReplayFast.packedGroup 4 0x3fda001c0010012000c0058305001e17043e385d90019003e0058305000e22ba005c003000e0004004800b01fd000e0038003001e005c00a85d911a1005e000853f001217047fa902d0e82176437d919d117500562af80010a7e001c004800f1eda16fc467400f800a0c1401c4005800a22cc0008007000a232c7fa87410df6075c29f80090ac6081490888f500360e940bd81751fda2402003c005000e005400b8909003203d4154800f0142196419690e0801f0004003800e8033001400380171212000400c865913b900660028007002e24241888032802f0014003800311f6176431780150002002447c85bf009e40b200ac0070027000401280a1001f001423588f8800f0114000800905de37b40b88007001e038c30e803b01a6004c497893d0b7e176481682f9202a0db2009c00100120bbc6f6800f008a05c40038465125a00dc8fc400f804a0112001c0030001003600188ba801716fc0df400580360014000800b0142003449d86bd117100160078005000222e415a8275009a008a007c001001601ba002c00b01420014467800d88d60002002c2b50002002c01681cd0a9a390403487410e7204a437d8e5d21ca0be4026820b0706001403180b08017000401281e102e2045a003c001000605c2000c00b056a001c04680070002)) (q (ReplayFast.packedGroup 1 0x4dc30d829d008e0162000c003000e013401680010012000c0268ded00aa00f401282c5000a016c008400580060094058400380060014015893b00f2) (ReplayFast.packedGroup 0 0x18013000a000400180250022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23831 : (runProg 6 (evenMask 217) (s23831,get4 s23831 0) p23831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h46 h64 h78 h79 h86 h87 h96 h104 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23831 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4362,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1184 32),(R Z5283 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2207,Z6354,Z2207,Z2207⟩,⟨(R u124 Z3097 124),Z7788,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z214 65),Z4706,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1369,(R Z5472 u106 106),Z1369,Z1369⟩,⟨Z2413,(R Z6702 u116 116),Z2413,Z2413⟩,Z3372⟩,⟨⟨(R Z545 u79 79),(R (R Z4973 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1558 32),Z5703,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2678,Z7334,Z2678,Z2678⟩,Z3775⟩,⟨⟨Z899,(R Z5074 u86 86),Z899,Z899⟩,⟨(R u4 Z1834 4),Z5841,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2881 u64 64),Z7588,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4108 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4483,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z5317 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R Z6442 u116 116),Z2236,Z2236⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4913 u15 15) u79 79) u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1395 32),Z5528,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2451 u79 79),(R (R Z6871 u40 40) u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3477⟩,⟨⟨(R u68 Z587 68),(R (R Z5004 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1609 32),Z5737,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2739 117),(R (R Z7438 u40 40) u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩,⟨⟨(R Z968 u87 87),(R Z5113 u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1909 117),(R Z6022 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2929 57),(R (R Z7646 u40 40) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4150 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4536,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1302,Z5371,Z1302,Z1302⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,Z3247⟩,⟨⟨Z387,(R (R (R Z4932 u15 15) u79 79) u87 87),Z387,Z387⟩,⟨Z1473,Z5565,Z1473,Z1473⟩,⟨(R (R Z2504 u104 104) u110 110),Z7071,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3566⟩,⟨⟨(R u78 Z681 78),(R (R Z5023 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1700 65),(R Z5770 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2756 53),(R (R (R Z7477 u40 40) u104 104) u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3877⟩,⟨⟨(R u68 Z1008 68),(R Z5170 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,(R Z6162 u116 116),Z1977,Z1977⟩,⟨(R u57 Z2953 57),(R (R (R Z7676 u40 40) u104 104) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4214 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4600,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1336,Z5407,Z1336,Z1336⟩,⟨(R u46 Z2351 46),Z6602,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3304⟩,⟨⟨Z456,(R (R Z4954 u15 15) u79 79),Z456,Z456⟩,⟨Z1505,(R Z5671 u106 106),Z1505,Z1505⟩,⟨(R Z2607 u116 116),Z7140,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3620⟩,⟨⟨(R u78 Z799 78),(R (R Z5043 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u53 Z2809 53),(R Z7530 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4066 u15 15) u79 79)⟩,⟨⟨Z1097,(R Z5223 u87 87),Z1097,Z1097⟩,⟨(R u121 Z2121 121),(R (R Z6270 u40 40) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3015 57),Z7738,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1196 32),(R Z5290 u87 87),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2216,Z6374,Z2216,Z2216⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R (R Z7806 u40 40) u104 104) u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z228,Z4718,Z228,Z228⟩,⟨Z1374,Z5486,Z1374,Z1374⟩,⟨Z2429,(R (R Z6787 u40 40) u104 104),Z2429,Z2429⟩,Z3384⟩,⟨⟨(R u4 Z555 4),(R (R Z4978 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,(R Z5713 u106 106),Z1566,Z1566⟩,⟨(R u53 Z2721 53),Z7401,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3787⟩,⟨⟨(R Z915 u86 86),(R Z5081 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1859 68),Z5848,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7604 u64 64),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,(R (R Z4116 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4492,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1268 121),Z5329,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,Z6454,Z2240,Z2240⟩,(R Z3207 u110 110)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u124 Z1424 124),Z5540,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2455 46),Z6961,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3498⟩,⟨⟨Z599,(R (R Z5010 u15 15) u79 79),Z599,Z599⟩,⟨(R u32 Z1617 32),(R Z5755 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2743 117),Z7444,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3835⟩,⟨⟨(R u4 Z976 4),(R Z5131 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R (R Z6077 u40 40) u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2934 121),(R (R Z7654 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4552,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1315,(R Z5381 u106 106),Z1315,Z1315⟩,⟨Z2321,(R Z6530 u64 64),Z2321,Z2321⟩,Z3259⟩,⟨⟨(R u65 Z415 65),(R (R Z4937 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1479,Z5575,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7109,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3586⟩,⟨⟨(R u78 Z689 78),(R (R Z5028 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1726,(R Z5777 u106 106),Z1726,Z1726⟩,⟨(R u53 Z2760 53),(R Z7500 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3882⟩,⟨⟨Z1023,(R Z5176 u86 86),Z1023,Z1023⟩,⟨(R Z2000 u40 40),Z6190,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7688,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4238 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4644,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨(R u46 Z2359 46),(R Z6626 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3321⟩,⟨⟨(R Z466 u14 14),(R (R Z4959 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1513 32),Z5682,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2611,(R (R Z7196 u40 40) u104 104),Z2611,Z2611⟩,Z3686⟩,⟨⟨(R u65 Z840 65),(R (R Z5049 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5816,Z1796,Z1796⟩,⟨(R u53 Z2819 53),(R (R (R Z7556 u40 40) u64 64) u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4080 u15 15) u79 79)⟩,⟨⟨Z1101,(R (R Z5258 u87 87) u106 106),Z1101,Z1101⟩,⟨(R u121 Z2128 121),Z6302,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7754 u40 40) u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4406,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z5299 u87 87),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2221,(R Z6394 u116 116),Z2221,Z2221⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7821 u40 40) u104 104) u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z256 78),Z4732,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1379,Z5501,Z1379,Z1379⟩,⟨Z2435,(R (R Z6812 u40 40) u104 104),Z2435,Z2435⟩,Z3417⟩,⟨⟨(R u4 Z563 4),(R (R Z4995 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5718,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u53 Z2726 53),Z7424,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3799⟩,⟨⟨Z938,(R Z5090 u86 86),Z938,Z938⟩,⟨(R u53 Z1879 53),Z5859,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),Z7633,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4124 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4506,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1276 121),Z5336,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2264,(R (R Z6470 u40 40) u104 104),Z2264,Z2264⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4922 u15 15) u79 79) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u124 Z1436 124),(R Z5547 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z6986 u40 40) u104 104),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3528⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5760 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2748 117),(R Z7452 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3854⟩,⟨⟨(R u4 Z984 4),(R (R Z5148 u86 86) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,Z6122,Z1957,Z1957⟩,⟨(R u121 Z2939 121),Z7662,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4566 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1320,Z5393,Z1320,Z1320⟩,⟨Z2339,(R (R Z6546 u40 40) u104 104),Z2339,Z2339⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z4943 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1496,Z5656,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7115,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5032 u15 15) u79 79),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1741,(R Z5784 u106 106),Z1741,Z1741⟩,⟨(R u117 Z2780 117),Z7504,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3886⟩,⟨⟨(R u117 Z1067 117),(R Z5188 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2025 u104 104),Z6214,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u121 Z2979 121),(R Z7703 u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4670,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1347,Z5430,Z1347,Z1347⟩,⟨Z2401,(R Z6646 u116 116),Z2401,Z2401⟩,Z3339⟩,⟨⟨Z493,(R (R Z4964 u15 15) u79 79),Z493,Z493⟩,⟨Z1533,Z5687,Z1533,Z1533⟩,⟨Z2635,(R (R Z7232 u40 40) u104 104),Z2635,Z2635⟩,Z3726⟩,⟨⟨(R u65 Z851 65),(R (R Z5056 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5822,Z1813,Z1813⟩,⟨(R u117 Z2833 117),(R Z7576 u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4090 u15 15) u79 79)⟩,⟨⟨Z1134,(R Z5266 u87 87),Z1134,Z1134⟩,⟨Z2151,Z6318,Z2151,Z2151⟩,⟨(R u121 Z3039 121),(R Z7762 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4475 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5308 u87 87),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2228,Z6414,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7836 u40 40) u64 64) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z281,(R (R (R Z4909 u15 15) u79 79) u86 86),Z281,Z281⟩,⟨Z1391,(R Z5522 u106 106),Z1391,Z1391⟩,⟨Z2444,(R (R Z6833 u40 40) u104 104),Z2444,Z2444⟩,Z3425⟩,⟨⟨(R u68 Z580 68),(R (R Z5000 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5728,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u53 Z2735 53),(R Z7432 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩,⟨⟨Z958,(R (R Z5105 u86 86) u106 106),Z958,Z958⟩,⟨(R u117 Z1900 117),Z5974,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2921 57),(R Z7641 u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4516 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1282,Z5356,Z1282,Z1282⟩,⟨(R u124 Z2278 124),(R Z6489 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3237⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1469,Z5557,Z1469,Z1469⟩,⟨Z2499,(R (R (R Z7025 u40 40) u104 104) u116 116),Z2499,Z2499⟩,Z3536⟩,⟨⟨Z644,(R (R (R Z5019 u15 15) u79 79) u106 106),Z644,Z644⟩,⟨(R u65 Z1689 65),(R Z5766 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2752 117),(R (R Z7462 u40 40) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3873⟩,⟨⟨(R u4 Z990 4),(R (R Z5155 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1973 u104 104),Z6138,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2945 121),Z7670,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4194 u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4584 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1329,Z5401,Z1329,Z1329⟩,⟨(R Z2346 u110 110),(R (R Z6577 u40 40) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z4948 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R Z5666 u106 106),Z1500,Z1500⟩,⟨Z2580,Z7129,Z2580,Z2580⟩,Z3614⟩,⟨⟨Z758,(R (R Z5037 u15 15) u79 79),Z758,Z758⟩,⟨Z1761,Z5794,Z1761,Z1761⟩,⟨(R u117 Z2785 117),Z7513,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R (R Z4056 u15 15) u79 79) u87 87)⟩,⟨⟨Z1087,(R Z5207 u87 87),Z1087,Z1087⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u57 Z3011 57),Z7724,(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4686,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1358,Z5456,Z1358,Z1358⟩,⟨Z2406,(R (R (R Z6666 u40 40) u104 104) u116 116),Z2406,Z2406⟩,Z3353⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1553,Z5692,Z1553,Z1553⟩,⟨(R Z2663 u116 116),Z7248,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3739⟩,⟨⟨Z875,(R (R Z5065 u86 86) u87 87),Z875,Z875⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,⟨(R u117 Z2844 117),Z7580,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4098 u15 15) u79 79)⟩,⟨⟨Z1151,(R (R Z5271 u87 87) u106 106),Z1151,Z1151⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨(R u124 Z3085 124),(R (R Z7782 u40 40) u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4366,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1186,(R Z5285 u87 87),Z1186,Z1186⟩,⟨Z2210,Z6358,Z2210,Z2210⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7797 u40 40) u104 104),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u65 Z218 65),Z4708,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨Z2415,(R (R Z6710 u64 64) u116 116),Z2415,Z2415⟩,Z3373⟩,⟨⟨(R u4 Z548 4),(R (R Z4974 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1560 32),Z5704,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2679,(R (R Z7337 u40 40) u104 104),Z2679,Z2679⟩,Z3776⟩,⟨⟨(R Z911 u86 86),(R Z5076 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),Z5842,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7596 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,(R (R Z4113 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1253 57),Z5322,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2237,(R Z6446 u64 64),Z2237,Z2237⟩,Z3199⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R (R Z4914 u15 15) u79 79) u86 86),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u32 Z1406 32),Z5531,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2452 u79 79),(R (R (R Z6872 u40 40) u104 104) u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3481⟩,⟨⟨(R u68 Z589 68),(R (R Z5005 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1611 32),Z5749,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2740 117),Z7441,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩,⟨⟨(R Z969 u87 87),(R Z5114 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1911 117),(R Z6026 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2930 121),Z7649,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4152 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4538,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1305,(R Z5373 u106 106),Z1305,Z1305⟩,⟨(R u46 Z2299 46),(R (R Z6509 u40 40) u104 104),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3256⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4933 u15 15) u79 79) u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1474,Z5568,Z1474,Z1474⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z7076 u40 40) u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3568⟩,⟨⟨(R u78 Z683 78),(R (R Z5024 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1706,(R Z5772 u106 106),Z1706,Z1706⟩,⟨(R u53 Z2757 53),(R (R (R Z7478 u40 40) u64 64) u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3879⟩,⟨⟨(R u68 Z1010 68),(R Z5171 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1992,Z6174,Z1992,Z1992⟩,⟨(R u57 Z2954 57),(R (R (R Z7677 u40 40) u64 64) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4218 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4608,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1337,Z5410,Z1337,Z1337⟩,⟨(R u46 Z2353 46),(R (R Z6606 u40 40) u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z461 u14 14),(R (R Z4955 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1507,Z5673,Z1507,Z1507⟩,⟨(R Z2608 u116 116),(R (R Z7146 u40 40) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3641⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5045 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1782,Z5801,Z1782,Z1782⟩,⟨(R u53 Z2810 53),(R (R Z7533 u40 40) u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨Z1098,(R Z5234 u87 87),Z1098,Z1098⟩,⟨(R u121 Z2123 121),(R Z6286 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7739 u116 116),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4382 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1197 32),(R Z5291 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2217,(R (R Z6377 u40 40) u104 104),Z2217,Z2217⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R Z249 u14 14),Z4719,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1375,Z5487,Z1375,Z1375⟩,⟨Z2430,Z6794,Z2430,Z2430⟩,Z3385⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,(R Z5715 u106 106),Z1568,Z1568⟩,⟨(R u53 Z2722 53),(R Z7410 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3789⟩,⟨⟨(R Z916 u86 86),(R Z5084 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5849,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2909 u104 104),(R Z7611 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩,(R (R Z4118 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4496,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1270 121),(R Z5330 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6458,Z2241,Z2241⟩,(R Z3208 u110 110)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u124 Z1429 124),(R Z5542 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2458 46),(R (R Z6965 u40 40) u104 104),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3501⟩,⟨⟨Z618,(R (R Z5011 u15 15) u79 79),Z618,Z618⟩,⟨(R u32 Z1618 32),(R Z5756 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2744 117),(R (R Z7447 u40 40) u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3837⟩,⟨⟨(R u4 Z978 4),(R Z5133 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R (R Z6078 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u121 Z2936 121),Z7655,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4556 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1316,Z5383,Z1316,Z1316⟩,⟨Z2332,Z6534,Z2332,Z2332⟩,Z3260⟩,⟨⟨(R u65 Z418 65),(R (R Z4938 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,Z5576,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7110,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩,⟨⟨(R u78 Z690 78),(R (R Z5029 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1729,(R Z5778 u106 106),Z1729,Z1729⟩,⟨(R u53 Z2761 53),Z7501,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3883⟩,⟨⟨(R u53 Z1027 53),(R Z5177 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2014,Z6194,Z2014,Z2014⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7691 u40 40) u104 104),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R Z4240 u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4652,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨(R u46 Z2360 46),(R (R Z6630 u40 40) u104 104),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3331⟩,⟨⟨(R u78 Z472 78),(R (R Z4960 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1515 32),Z5683,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2613,Z7217,Z2613,Z2613⟩,Z3710⟩,⟨⟨(R u65 Z843 65),(R (R Z5050 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z5818,Z1802,Z1802⟩,⟨(R u53 Z2820 53),Z7567,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨Z1102,(R Z5262 u87 87),Z1102,Z1102⟩,⟨(R Z2131 u106 106),Z6306,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3036 121),(R (R Z7756 u40 40) u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4414,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5301 u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2222,(R Z6398 u64 64),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7822 u40 40) u64 64) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R (R Z4904 u15 15) u79 79) u86 86) u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1388,Z5502,Z1388,Z1388⟩,⟨Z2438,Z6819,Z2438,Z2438⟩,Z3420⟩,⟨⟨(R u4 Z564 4),(R (R Z4996 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5723,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u53 Z2728 53),Z7425,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3801⟩,⟨⟨Z940,(R Z5095 u86 86),Z940,Z940⟩,⟨(R u53 Z1883 53),Z5862,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2917 57),Z7634,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4508,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1277 121),Z5338,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u60 60),Z6474,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1441 u96 96),(R Z5549 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2486,Z6992,Z2486,Z2486⟩,Z3530⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5761 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2749 117),(R (R Z7455 u40 40) u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3861⟩,⟨⟨(R u4 Z986 4),(R (R Z5149 u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨(R u121 Z2942 121),Z7664,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4572 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1325,Z5395,Z1325,Z1325⟩,⟨(R Z2342 u110 110),Z6550,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3292⟩,⟨⟨(R u65 Z427 65),(R (R Z4944 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1497,(R Z5663 u106 106),Z1497,Z1497⟩,⟨Z2560,(R Z7117 u64 64),Z2560,Z2560⟩,Z3595⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5034 u15 15) u79 79),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1744,(R Z5785 u106 106),Z1744,Z1744⟩,⟨(R u117 Z2781 117),(R (R Z7506 u40 40) u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R (R (R Z4050 u15 15) u79 79) u86 86)⟩,⟨⟨(R u117 Z1069 117),(R Z5189 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2026 u104 104),Z6222,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2981 121),(R Z7704 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4672,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1348,Z5450,Z1348,Z1348⟩,⟨Z2402,(R Z6650 u64 64),Z2402,Z2402⟩,Z3341⟩,⟨⟨(R Z514 u15 15),(R (R Z4965 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u78 Z1536 78),Z5688,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2639,(R Z7237 u64 64),Z2639,Z2639⟩,Z3729⟩,⟨⟨Z859,(R (R Z5057 u86 86) u87 87),Z859,Z859⟩,⟨Z1814,Z5824,Z1814,Z1814⟩,⟨(R u117 Z2834 117),(R Z7577 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R (R Z4092 u15 15) u79 79)⟩,⟨⟨Z1135,(R Z5267 u87 87),Z1135,Z1135⟩,⟨(R u46 Z2153 46),Z6322,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u121 Z3040 121),(R (R Z7770 u40 40) u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4476 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z5309 u87 87),Z1235,Z1235⟩,⟨Z2232,Z6418,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7840 u40 40) u104 104) u116 116),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4910 u15 15) u79 79) u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1392,Z5524,Z1392,Z1392⟩,⟨Z2448,Z6839,Z2448,Z2448⟩,Z3427⟩,⟨⟨(R u68 Z581 68),(R (R Z5001 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5731,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u53 Z2736 53),(R Z7433 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3826⟩,⟨⟨(R Z964 u87 87),(R Z5107 u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1903 117),Z5982,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2922 57),(R Z7642 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4520,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1288,Z5359,Z1288,Z1288⟩,⟨(R u124 Z2285 124),(R Z6490 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3243⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4928 u15 15) u79 79) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1470,Z5559,Z1470,Z1470⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R (R Z7026 u40 40) u64 64) u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3538⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1692 65),(R Z5767 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2753,(R (R Z7468 u40 40) u104 104),Z2753,Z2753⟩,Z3874⟩,⟨⟨(R u68 Z999 68),(R (R Z5156 u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6145 u40 40) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2946,(R Z7672 u64 64),Z2946,Z2946⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4586 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1330,Z5402,Z1330,Z1330⟩,⟨Z2347,(R (R Z6578 u40 40) u104 104),Z2347,Z2347⟩,Z3298⟩,⟨⟨Z436,(R (R Z4950 u15 15) u79 79),Z436,Z436⟩,⟨(R u32 Z1501 32),(R Z5667 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2581,Z7132,Z2581,Z2581⟩,Z3615⟩,⟨⟨(R u32 Z777 32),(R (R Z5038 u15 15) u79 79),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1762 u106 106),Z5795,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2787 117),(R Z7520 u116 116),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4058 u15 15) u79 79)⟩,⟨⟨Z1088,(R Z5214 u87 87),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6250,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3012 57),Z7733,(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4690,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1359,Z5457,Z1359,Z1359⟩,⟨Z2407,(R (R (R Z6670 u40 40) u64 64) u104 104),Z2407,Z2407⟩,Z3355⟩,⟨⟨(R Z541 u79 79),(R (R Z4970 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1554 32),Z5694,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2665,(R (R Z7259 u40 40) u104 104),Z2665,Z2665⟩,Z3756⟩,⟨⟨Z882,(R (R Z5066 u86 86) u87 87),Z882,Z882⟩,⟨(R u4 Z1822 4),Z5834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2846 117),(R (R Z7582 u40 40) u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4100 u15 15) u79 79)⟩,⟨⟨Z1153,(R (R Z5273 u87 87) u106 106),Z1153,Z1153⟩,⟨Z2194,(R Z6342 u116 116),Z2194,Z2194⟩,⟨(R u124 Z3090 124),(R (R Z7784 u40 40) u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4368,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z1191 32),(R Z5286 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2212,Z6362,Z2212,Z2212⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7802 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u65 Z219 65),Z4714,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1372,Z5479,Z1372,Z1372⟩,⟨Z2418,(R (R Z6725 u40 40) u104 104),Z2418,Z2418⟩,Z3375⟩,⟨⟨(R u4 Z551 4),(R (R Z4975 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1562 32),Z5707,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2691 u60 60),Z7340,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3778⟩,⟨⟨(R Z913 u86 86),(R (R Z5078 u86 86) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),Z5845,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7597,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R (R Z4114 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,Z4488,Z35,Z35⟩,⟨(R u57 Z1254 57),Z5326,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,Z6450,Z2238,Z2238⟩,(R Z3205 u110 110)⟩,⟨⟨Z334,(R (R (R Z4915 u15 15) u79 79) u86 86),Z334,Z334⟩,⟨(R Z1418 u60 60),Z5534,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2453 u79 79),(R (R (R Z6873 u40 40) u64 64) u104 104),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3489⟩,⟨⟨(R u68 Z590 68),(R (R Z5007 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1612 32),(R Z5753 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2741 117),(R Z7442 u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3832⟩,⟨⟨Z970,(R (R Z5128 u86 86) u106 106),Z970,Z970⟩,⟨(R u117 Z1913 117),Z6050,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2932 121),(R Z7651 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4156 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4546,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1310,(R Z5378 u106 106),Z1310,Z1310⟩,⟨(R u46 Z2304 46),(R (R Z6510 u40 40) u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3257⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,Z5570,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7083,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3575⟩,⟨⟨(R u78 Z684 78),(R (R Z5025 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1712,(R Z5773 u106 106),Z1712,Z1712⟩,⟨(R u53 Z2758 53),Z7490,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3880⟩,⟨⟨(R u68 Z1013 68),(R Z5173 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,Z6178,Z1995,Z1995⟩,⟨(R u57 Z2955 57),(R Z7681 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4624,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1338,Z5411,Z1338,Z1338⟩,⟨(R u46 Z2354 46),Z6610,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R Z3314 u96 96)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4956 u15 15) u79 79) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1509,Z5680,Z1509,Z1509⟩,⟨(R Z2609 u116 116),(R (R (R Z7162 u40 40) u64 64) u104 104),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R (R Z5046 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨(R u53 Z2817 53),(R (R Z7540 u40 40) u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4074 u15 15) u79 79)⟩,⟨⟨Z1099,(R (R Z5248 u87 87) u106 106),Z1099,Z1099⟩,⟨(R u121 Z2125 121),Z6294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7743,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4398,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1200 32),(R Z5294 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2219,(R (R Z6378 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7817 u64 64) u116 116),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R Z250 u14 14),Z4720,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1377,Z5493,Z1377,Z1377⟩,⟨Z2432,(R (R Z6800 u40 40) u104 104),Z2432,Z2432⟩,Z3413⟩,⟨⟨(R u4 Z560 4),(R (R Z4993 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1571,(R Z5716 u106 106),Z1571,Z1571⟩,⟨(R u53 Z2723 53),(R (R Z7417 u40 40) u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3793⟩,⟨⟨Z917,(R Z5086 u86 86),Z917,Z917⟩,⟨Z1871,Z5852,Z1871,Z1871⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7620 u40 40) u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,(R (R Z4120 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4498,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1271 121),Z5332,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6462,Z2242,Z2242⟩,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 Z1430 124),(R Z5543 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2461,Z6972,Z2461,Z2461⟩,Z3503⟩,⟨⟨Z619,(R (R (R Z5012 u15 15) u79 79) u106 106),Z619,Z619⟩,⟨(R u32 Z1620 32),(R Z5757 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2745 117),Z7448,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3839⟩,⟨⟨(R u4 Z980 4),(R Z5134 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,Z6110,Z1931,Z1931⟩,⟨(R u121 Z2937 121),(R Z7659 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4560 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1317,Z5388,Z1317,Z1317⟩,⟨Z2334,Z6538,Z2334,Z2334⟩,Z3261⟩,⟨⟨(R u65 Z421 65),(R (R Z4941 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z5583,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7112 u40 40) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨(R u78 Z692 78),(R (R Z5030 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1734,(R Z5781 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2762 53),Z7502,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3884⟩,⟨⟨(R u53 Z1032 53),(R Z5182 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2021,Z6206,Z2021,Z2021⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7694,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4660,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1343,Z5420,Z1343,Z1343⟩,⟨(R u46 Z2362 46),Z6634,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3335⟩,⟨⟨(R u78 Z478 78),(R (R Z4961 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1518,Z5685,Z1518,Z1518⟩,⟨Z2622,(R (R Z7221 u40 40) u104 104),Z2622,Z2622⟩,Z3719⟩,⟨⟨(R u65 Z845 65),(R (R Z5052 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5819,Z1803,Z1803⟩,⟨(R u53 Z2821 53),Z7568,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨Z1130,(R Z5263 u87 87),Z1130,Z1130⟩,⟨(R u46 Z2147 46),Z6310,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3037 121),(R (R (R Z7758 u40 40) u64 64) u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4418,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R Z5302 u87 87),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7824,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1389,Z5505,Z1389,Z1389⟩,⟨Z2439,(R (R Z6823 u40 40) u104 104),Z2439,Z2439⟩,Z3422⟩,⟨⟨(R u68 Z574 68),(R (R Z4997 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5724,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u53 Z2729 53),(R (R Z7428 u40 40) u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3803⟩,⟨⟨Z941,(R Z5101 u86 86),Z941,Z941⟩,⟨(R u53 Z1885 53),Z5868,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2918 57),(R (R Z7637 u40 40) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4509,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1279 121),Z5339,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2274 124),Z6482,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4925 u15 15) u79 79) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1447,(R Z5550 u106 106),Z1447,Z1447⟩,⟨Z2487,(R (R Z7003 u40 40) u104 104),Z2487,Z2487⟩,Z3531⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5763 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2750 117),Z7458,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3866⟩,⟨⟨(R u4 Z987 4),(R (R Z5150 u86 86) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6130,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2943 121),(R Z7666 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4576 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1326,Z5396,Z1326,Z1326⟩,⟨(R Z2344 u110 110),(R Z6562 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3293⟩,⟨⟨(R u65 Z428 65),(R (R Z4945 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,(R Z5664 u106 106),Z1498,Z1498⟩,⟨Z2575,Z7119,Z2575,Z2575⟩,Z3596⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5035 u15 15) u79 79),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1750,(R Z5788 u106 106),Z1750,Z1750⟩,⟨(R u117 Z2782 117),(R Z7510 u116 116),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R (R Z4052 u15 15) u79 79) u86 86)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z5192 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2027 u104 104),(R Z6226 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2999,(R (R Z7720 u40 40) u104 104),Z2999,Z2999⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1349,Z5453,Z1349,Z1349⟩,⟨Z2403,(R (R Z6654 u40 40) u104 104),Z2403,Z2403⟩,Z3351⟩,⟨⟨(R Z515 u15 15),(R (R Z4967 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u78 Z1545 78),Z5689,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2660 u116 116),Z7238,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3733⟩,⟨⟨Z864,(R (R Z5058 u86 86) u87 87),Z864,Z864⟩,⟨Z1815,Z5827,Z1815,Z1815⟩,⟨(R u117 Z2835 117),Z7578,(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R (R Z4094 u15 15) u79 79)⟩,⟨⟨Z1137,(R (R Z5269 u87 87) u106 106),Z1137,Z1137⟩,⟨(R u46 Z2154 46),(R (R Z6326 u40 40) u104 104),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3041 121),Z7771,(R u121 Z3041 121),(R u121 Z3041 121)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4480,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R Z5312 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R (R Z6425 u40 40) u104 104),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7841 u40 40) u64 64) u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1393,Z5525,Z1393,Z1393⟩,⟨(R Z2449 u79 79),(R (R Z6850 u40 40) u104 104),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3470⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1607 32),Z5734,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u117 Z2737 117),Z7434,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3827⟩,⟨⟨(R Z966 u87 87),(R Z5108 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1905 117),Z5998,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2927 57),Z7643,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4144 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4524,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1299,Z5362,Z1299,Z1299⟩,⟨(R u124 Z2287 124),Z6494,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3244⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1471,Z5562,Z1471,Z1471⟩,⟨(R (R Z2502 u104 104) u110 110),Z7038,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3540⟩,⟨⟨(R u78 Z679 78),(R (R Z5021 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1694 65),(R Z5768 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2754 53),(R (R Z7474 u40 40) u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3875⟩,⟨⟨(R u68 Z1002 68),(R Z5165 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1975 u110 110),(R (R Z6146 u40 40) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2951 57),(R (R Z7673 u40 40) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4588 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1331,Z5404,Z1331,Z1331⟩,⟨(R u46 Z2349 46),Z6582,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u124 Z3301 124)⟩,⟨⟨Z440,(R (R Z4951 u15 15) u79 79),Z440,Z440⟩,⟨(R u32 Z1502 32),(R Z5668 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2582,Z7137,Z2582,Z2582⟩,Z3617⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5040 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1763 u106 106),Z5796,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2807 53),Z7522,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4062 u15 15) u79 79)⟩,⟨⟨Z1093,(R Z5217 u87 87),Z1093,Z1093⟩,⟨(R u57 Z2089 57),Z6254,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3013 57),(R (R Z7735 u40 40) u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4692,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1363,Z5462,Z1363,Z1363⟩,⟨Z2409,Z6678,Z2409,Z2409⟩,Z3357⟩,⟨⟨Z543,(R (R Z4971 u15 15) u79 79),Z543,Z543⟩,⟨(R u32 Z1555 32),Z5697,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2667,(R (R Z7280 u40 40) u104 104),Z2667,Z2667⟩,Z3761⟩,⟨⟨Z885,(R (R Z5071 u86 86) u87 87),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5837,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2859,(R Z7586 u116 116),Z2859,Z2859⟩,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨Z1154,(R (R Z5275 u87 87) u106 106),Z1154,Z1154⟩,⟨Z2196,(R Z6346 u64 64),Z2196,Z2196⟩,⟨(R u124 Z3091 124),(R (R (R Z7785 u40 40) u104 104) u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z1193 32),(R Z5288 u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2215,Z6370,Z2215,Z2215⟩,⟨(R u124 Z3101 124),(R (R Z7805 u40 40) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z225,Z4717,Z225,Z225⟩,⟨Z1373,Z5481,Z1373,Z1373⟩,⟨Z2428,(R (R Z6742 u40 40) u104 104),Z2428,Z2428⟩,Z3378⟩,⟨⟨(R u4 Z554 4),(R (R Z4977 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,(R Z5712 u106 106),Z1564,Z1564⟩,⟨(R Z2692 u60 60),(R (R (R Z7387 u40 40) u64 64) u104 104),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3780⟩,⟨⟨Z914,(R Z5080 u86 86),Z914,Z914⟩,⟨(R u68 Z1853 68),Z5846,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2907 u116 116),(R (R Z7599 u40 40) u104 104),(R Z2907 u116 116),(R Z2907 u116 116)⟩,(R (R Z4115 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4490,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1265 121),Z5328,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z6453,Z2239,Z2239⟩,Z3206⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1423,Z5535,Z1423,Z1423⟩,⟨Z2454,(R (R Z6940 u40 40) u104 104),Z2454,Z2454⟩,Z3491⟩,⟨⟨(R u68 Z592 68),(R (R Z5008 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1614 32),(R Z5754 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2742 117),(R Z7443 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3833⟩,⟨⟨(R u4 Z973 4),(R Z5130 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z6066,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2933 121),Z7652,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4160 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4548,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1313,(R Z5380 u106 106),Z1313,Z1313⟩,⟨Z2310,(R Z6526 u116 116),Z2310,Z2310⟩,Z3258⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,Z5571,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7086,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3583⟩,⟨⟨(R u78 Z686 78),(R (R Z5027 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1720,(R Z5775 u106 106),Z1720,Z1720⟩,⟨(R u53 Z2759 53),Z7492,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3881⟩,⟨⟨(R Z1018 u116 116),(R Z5174 u86 86),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1998 u40 40),Z6182,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2956 57),(R (R Z7687 u64 64) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4636,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1339,Z5414,Z1339,Z1339⟩,⟨(R u46 Z2356 46),(R Z6622 u116 116),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3317⟩,⟨⟨Z464,(R (R Z4958 u15 15) u79 79),Z464,Z464⟩,⟨(R u32 Z1511 32),Z5681,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2610 u116 116),Z7191,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3684⟩,⟨⟨Z833,(R (R Z5047 u15 15) u79 79),Z833,Z833⟩,⟨Z1792,Z5810,Z1792,Z1792⟩,⟨(R u53 Z2818 53),(R Z7545 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4076 u15 15) u79 79)⟩,⟨⟨Z1100,(R Z5257 u87 87),Z1100,Z1100⟩,⟨(R u121 Z2126 121),Z6298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7747 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4402,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5296 u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2220,Z6382,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7820 u40 40) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4730,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1378,Z5498,Z1378,Z1378⟩,⟨Z2433,(R Z6805 u64 64),Z2433,Z2433⟩,Z3415⟩,⟨⟨(R u4 Z561 4),(R (R Z4994 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1592,Z5717,Z1592,Z1592⟩,⟨(R u53 Z2725 53),Z7423,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3794⟩,⟨⟨Z935,(R Z5087 u86 86),Z935,Z935⟩,⟨(R u53 Z1874 53),Z5856,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R Z7622 u40 40) u64 64) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,(R (R Z4122 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4500,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1274 121),Z5333,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6466,Z2243,Z2243⟩,Z3211⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4921 u15 15) u79 79) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u124 Z1435 124),(R Z5544 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2467 46),(R (R Z6976 u40 40) u104 104),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3527⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1623 32),(R Z5759 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2747 117),Z7450,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3841⟩,⟨⟨(R u4 Z982 4),(R Z5137 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1942 46),Z6114,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2938 121),(R (R Z7661 u40 40) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4176 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4564 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1319,Z5390,Z1319,Z1319⟩,⟨Z2336,(R (R Z6545 u40 40) u104 104),Z2336,Z2336⟩,Z3263⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1495,Z5655,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7113,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨(R u78 Z695 78),(R (R Z5031 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1738,(R Z5782 u106 106),Z1738,Z1738⟩,⟨(R u53 Z2763 53),Z7503,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3885⟩,⟨⟨(R u53 Z1038 53),(R Z5186 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2024 u104 104),(R (R Z6210 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2977 121),(R (R Z7699 u40 40) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4668,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1346,Z5424,Z1346,Z1346⟩,⟨(R u46 Z2365 46),Z6642,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3337⟩,⟨⟨(R Z490 u106 106),(R (R Z4962 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u78 Z1532 78),Z5686,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2623,Z7229,Z2623,Z2623⟩,Z3725⟩,⟨⟨(R u65 Z849 65),(R (R Z5053 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z5821,Z1808,Z1808⟩,⟨(R u53 Z2822 53),(R (R Z7572 u40 40) u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z1132,(R Z5264 u87 87),Z1132,Z1132⟩,⟨(R u46 Z2149 46),Z6314,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3038 121),Z7760,(R u121 Z3038 121),(R u121 Z3038 121)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5305 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2226,Z6410,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7834 u40 40) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4907 u15 15) u79 79) u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1390,Z5508,Z1390,Z1390⟩,⟨Z2441,(R Z6828 u64 64),Z2441,Z2441⟩,Z3424⟩,⟨⟨(R u68 Z577 68),(R (R Z4998 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5725,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u53 Z2732 53),Z7431,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩,⟨⟨Z942,(R Z5103 u86 86),Z942,Z942⟩,⟨(R u53 Z1887 53),Z5970,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2920 57),Z7640,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4132 u86 86)⟩⟩,⟨⟨⟨Z88,Z4511,Z88,Z88⟩,⟨(R u121 Z1280 121),(R Z5353 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2276 124),(R Z6486 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1464,Z5552,Z1464,Z1464⟩,⟨Z2490,(R (R Z7010 u40 40) u104 104),Z2490,Z2490⟩,Z3534⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1663 1),(R Z5764 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2751 117),(R Z7460 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3868⟩,⟨⟨(R u4 Z989 4),(R (R Z5153 u86 86) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6134,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2944 121),(R (R Z7667 u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4582 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1328,Z5399,Z1328,Z1328⟩,⟨(R Z2345 u110 110),(R Z6566 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z4947 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R Z5665 u106 106),Z1499,Z1499⟩,⟨Z2576,Z7128,Z2576,Z2576⟩,Z3613⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5036 u15 15) u79 79),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1760 u106 106),Z5789,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2784 117),(R Z7511 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R (R Z4054 u15 15) u79 79) u87 87)⟩,⟨⟨Z1079,(R Z5204 u87 87),Z1079,Z1079⟩,⟨(R Z2028 u104 104),Z6234,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z3010 57),(R (R (R Z7722 u40 40) u64 64) u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4678,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1355,Z5455,Z1355,Z1355⟩,⟨Z2404,(R (R Z6662 u40 40) u104 104),Z2404,Z2404⟩,Z3352⟩,⟨⟨Z535,(R (R Z4968 u15 15) u79 79),Z535,Z535⟩,⟨(R (R Z1548 u86 86) u96 96),Z5691,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2661 u116 116),(R (R Z7242 u40 40) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3735⟩,⟨⟨Z869,(R (R (R Z5063 u86 86) u87 87) u106 106),Z869,Z869⟩,⟨Z1816,Z5830,Z1816,Z1816⟩,⟨(R u117 Z2843 117),Z7579,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4096 u15 15) u79 79)⟩,⟨⟨Z1146,(R (R Z5270 u87 87) u106 106),Z1146,Z1146⟩,⟨Z2160,Z6330,Z2160,Z2160⟩,⟨(R u124 Z3084 124),(R (R Z7776 u40 40) u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4481,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),Z5316,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,(R (R Z6426 u40 40) u104 104),Z2234,Z2234⟩,⟨Z3158,(R (R (R (R Z7842 u40 40) u64 64) u104 104) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z4912 u15 15) u79 79) u86 86),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨(R Z2450 u79 79),(R (R Z6857 u40 40) u104 104),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3472⟩,⟨⟨(R u68 Z586 68),(R (R Z5003 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1608 32),Z5736,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2738 117),Z7435,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3828⟩,⟨⟨Z967,(R Z5111 u86 86),Z967,Z967⟩,⟨(R u117 Z1907 117),(R (R Z6006 u40 40) u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),Z7644,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4148 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4528,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1300,Z5368,Z1300,Z1300⟩,⟨(R Z2290 u106 106),Z6498,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3246⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4930 u15 15) u79 79) u87 87),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1472,Z5564,Z1472,Z1472⟩,⟨(R Z2503 u110 110),Z7042,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3563⟩,⟨⟨(R u78 Z680 78),(R (R Z5022 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1698 65),(R Z5769 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2755 53),(R (R Z7476 u40 40) u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3876⟩,⟨⟨(R u68 Z1004 68),(R Z5168 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6150,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2952 57),(R (R Z7675 u40 40) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4210 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4596,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1335,Z5406,Z1335,Z1335⟩,⟨(R u46 Z2350 46),(R Z6594 u116 116),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u124 Z3302 124)⟩,⟨⟨Z450,(R (R Z4952 u15 15) u79 79),Z450,Z450⟩,⟨(R u32 Z1504 32),(R Z5670 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2585,(R (R Z7139 u40 40) u104 104),Z2585,Z2585⟩,Z3619⟩,⟨⟨(R u78 Z797 78),(R (R Z5041 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1764 u106 106),Z5798,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2808 53),Z7528,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4064 u15 15) u79 79)⟩,⟨⟨Z1095,(R Z5220 u87 87),Z1095,Z1095⟩,⟨(R u57 Z2095 57),Z6258,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3014 57),Z7736,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4702,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1368,(R Z5471 u106 106),Z1368,Z1368⟩,⟨Z2412,(R Z6682 u116 116),Z2412,Z2412⟩,Z3359⟩,⟨⟨(R Z544 u79 79),(R (R Z4972 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1557 32),Z5701,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2669,(R (R (R Z7282 u40 40) u64 64) u104 104),Z2669,Z2669⟩,Z3763⟩,⟨⟨Z888,(R (R Z5072 u86 86) u87 87),Z888,Z888⟩,⟨(R u4 Z1833 4),Z5839,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7587 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,(R (R Z4106 u15 15) u79 79)⟩,⟨⟨Z1182,(R (R Z5276 u87 87) u106 106),Z1182,Z1182⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u124 Z3094 124),(R (R (R Z7786 u40 40) u64 64) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4354⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23831 ok23831)
