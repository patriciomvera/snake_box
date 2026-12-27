import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s41303 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 1153022670414479392) (lf 90117)) (node (lf 11476983971) (lf 963870384875814966) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9298122882434240004148) (lf 14161584323) (lf 14161584323)) (node (lf 140752589553824) (lf 1130517865746268182) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 1384581) (lf 3457325) (lf 855780692532379696) (lf 1384581)) (node (lf 12550758539) (lf 138547525812308) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 1035930175722389562) (lf 15638077641) (lf 15638077641)) (node (lf 15638241481) (lf 124805710594086) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3391835) (lf 140751984640088) (lf 1204243)) (node (lf 103916265447573) (lf 100061195714604) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412365) (lf 9298167932724164952142) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248919729) (lf 140752723673156) (lf 17248919729) (lf 17248919729))) (node (node (lf 50031738707987) (lf 119855827861548) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 1008908577555300398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691792317210438565912) (lf 1022405085738827788) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17114783927) (lf 1153029266276384782) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1138823) (lf 3244301) (lf 6789149506826970382372) (lf 1138823)) (node (lf 1026919682161262724) (lf 1008908580172857402) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840311491) (lf 7896044233139708969014) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1022435873004388378) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476770955) (lf 3178809) (lf 1153024871048380472) (lf 11476770955)) (node (lf 34637904994319) (lf 1026940570868416602) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 9371972912422530613306) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 1044959919931719728) (lf 1958125) (lf 1958125))) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170178103) (lf 1144026463994478636) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085556881) (lf 1035951066443415636) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 124809066037336) (lf 974947) (lf 974947))) (node (node (lf 12550627467) (lf 112159112134702) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 139646433132590) (lf 8389107771) (lf 8389107771)) (node (lf 137453652033690) (lf 1022398488803180558) (lf 137453652033690) (lf 137453652033690)) (node (lf 17248887001) (lf 7231970434992514236436) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1155205) (lf 3162391) (lf 8560172045895129923620) (lf 1155205)) (node (lf 1035920284480454790) (lf 1026932874152804428) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768159698950) (lf 1035927976699134006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 137999447474208) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918813498284261508) (lf 3473729) (lf 936852082894962748) (lf 918813498284261508)) (node (lf 11879645328) (lf 1035953267547095140) (lf 11879645328) (lf 11879645328)) (node (lf 130306155323533) (lf 8486466156383682871372) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 855787289937690684) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893331) (lf 3473779) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 1135026961187029036) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704933445) (lf 8486529212276024311894) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403))) (node (node (lf 103364831690892) (lf 138547525812270) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228341807) (lf 1144039658134208558) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 124804099981326) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089211) (lf 6936804516513626652694) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204805) (lf 3359011) (lf 1153025969352065062) (lf 204805)) (node (lf 11879653543) (lf 1135020364721520718) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 9371972910223507357750) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 124805576376356) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731789) (lf 3490127) (lf 1044939574134685758) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 112155286683692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232104501263) (lf 9372081008709192351820) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 140750105632828) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 1035926877187244078) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 8486529217773582450784) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 675618015739559950) (lf 16980549861) (lf 16980549861))) (node (node (lf 104464343318670) (lf 1026919680013271092) (lf 104464343318670) (lf 104464343318670)) (node (lf 4228358177) (lf 8043699249423435006004) (lf 4228358177) (lf 4228358177)) (node (lf 6510338081) (lf 1022431474555158548) (lf 6510338081) (lf 6510338081)) (node (lf 1153061709118619886) (lf 7305766421785276301338) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 846764697184600096) (lf 548871)) (node (lf 55528894308389) (lf 1035927978779656246) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 8486484157588052852788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1044959918186889238) (lf 843875) (lf 843875))) (node (node (lf 1646737) (lf 3440943) (lf 891809489551409200) (lf 1646737)) (node (lf 26941055082509) (lf 981902375571374166) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996995) (lf 8265105217603160948794) (lf 5167996995) (lf 5167996995)) (node (lf 909421) (lf 1022418282294476848) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 3162463) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 102260219002924) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632502259728) (lf 9298194954321929224270) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15638077617) (lf 124807858077766) (lf 15638077617) (lf 15638077617))) (node (node (lf 1270064576834265106) (lf 126450682658821) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 103916399648939) (lf 963882476215304238) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272279) (lf 1022418279878557708) (lf 15101272279) (lf 15101272279)) (node (lf 17249001705) (lf 140747018584078) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1204363) (lf 3162383) (lf 1153012775078117412) (lf 1204363)) (node (lf 56628003282983) (lf 1135009369605242938) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026930679425286276) (lf 7600977392753112088630) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 1022408385615937568) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624270987) (lf 3309881) (lf 1153029269094957112) (lf 13624270987)) (node (lf 61026049777679) (lf 1135026961925505114) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 8265069198701746569292) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 140754334122032) (lf 1941675) (lf 1941675))) (node (node (lf 10182981059645083369476) (lf 3228009) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 123151745450028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265082710607389065360) (lf 1144039658134208596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 679987) (lf 140754334449752) (lf 679987) (lf 679987))) (node (node (lf 10805797005) (lf 9060384814) (lf 10805797005) (lf 10805797005)) (node (lf 4094074925) (lf 1135024762163740718) (lf 4094074925) (lf 4094074925)) (node (lf 6510305365) (lf 1022407284896333838) (lf 6510305365) (lf 6510305365)) (node (lf 1153056760913527000) (lf 855765299369590804) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1105927) (lf 3293463) (lf 6936768496512700645414) (lf 1105927)) (node (lf 1384489) (lf 1135019265344110668) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 8486466144289054965814) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288199) (lf 1022408385884373028) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9961593089371192508422) (lf 3195205) (lf 1044938474623057980) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 1135032459483644004) (lf 3959873587) (lf 3959873587)) (node (lf 8707800064226900869260) (lf 8412697194487219961932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 891816086956720188) (lf 1941733) (lf 1941733))) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 1135032458745249836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704818709) (lf 9371981935014948159574) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 6936768482219049484300) (lf 1728691) (lf 1728691))) (node (node (lf 10805797007) (lf 819754097288069172) (lf 10805797007) (lf 10805797007)) (node (lf 8523341871) (lf 8264961099116549947444) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701911) (lf 1022399588717477908) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050675347516) (lf 1153024868766679062) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598033) (lf 3227941) (lf 7010591507102250238000) (lf 598033)) (node (lf 12416524453) (lf 117656670355540) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 918836584202731578) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059530792) (lf 1022413883576811558) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 5436088337) (lf 3260753) (lf 8560181070686570725444) (lf 5436088337)) (node (lf 31339638464533) (lf 119852807602220) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967751) (lf 1035941170838667342) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 1022424880303865918) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 8926167047) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 918834384642424878) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 9371981940512506298464) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 6125057700878335901710) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830169) (lf 1035926879268028468) (lf 6509830169) (lf 6509830169)) (node (lf 4094107697) (lf 9371864822732938641460) (lf 4094107697) (lf 4094107697)) (node (lf 6510288977) (lf 140754333892628) (lf 6510288977) (lf 6510288977)) (node (lf 1148555360443678910) (lf 6789194540624220913696) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 1153025968949411872) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1144014369836744758) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 9298167918430513791028) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 1022408385213284378) (lf 1892579) (lf 1892579))) (node (node (lf 7379454317793767374980) (lf 3391797) (lf 972874282844225584) (lf 7379454317793767374980)) (node (lf 90671650296583557193433100) (lf 1135024762768031830) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 8486484160886587736122) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 1130506872374657072) (lf 892971) (lf 892971))) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1135009369000722476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858316945) (lf 1026938369496236116) (lf 114912858316945) (lf 114912858316945)) (node (lf 1071986469257216176) (lf 1022435876628267088) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1532059) (lf 138547525812268) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029098) (lf 1008919572671741998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 1022424876948422668) (lf 15101272217) (lf 15101272217)) (node (lf 16577798329) (lf 6125057704176870785044) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597587) (lf 3293455) (lf 7305739405685070168100) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 927853682484691020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 8265060179407863906358) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229124) (lf 1022420480244023328) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887652990688889487364) (lf 3440955) (lf 7231979464182001549372) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 1035951068658057312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 963882476215369804) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 1022424879901212728) (lf 1958059) (lf 1958059))) (node (node (lf 12147957909) (lf 3359083) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 981902372551442476) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107619411) (lf 8265123247394833252438) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 140754334580840) (lf 2007267) (lf 2007267))) (node (node (lf 12684845197) (lf 123154362794030) (lf 12684845197) (lf 12684845197)) (node (lf 11658900734477227950124) (lf 1135026961187029038) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8389353557) (lf 846754801915494414) (lf 8389353557) (lf 8389353557)) (node (lf 1153056760108089528) (lf 693636812295585814) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 581639) (lf 3244315) (lf 7231952430489609371686) (lf 581639)) (node (lf 7046766631) (lf 1144026464598868044) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 8486484158687564480566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 1022420480512458788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13892722831) (lf 3342661) (lf 1153029269497610302) (lf 13892722831)) (node (lf 12550840499) (lf 1135033558861054054) (lf 12550840499) (lf 12550840499)) (node (lf 1695823) (lf 8486511192379956658252) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1022431477239513148) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429905047) (lf 3391869) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1144052852273938476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721031) (lf 9298167939321234718810) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566549) (lf 855760901323079692) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819112079) (lf 918833289090400308) (lf 12819112079) (lf 12819112079)) (node (lf 69823216672815) (lf 7527109350565335220276) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 1022408384810631188) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153060609606910140) (lf 891795195900248086) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 79791760605869320014184452) (lf 3211559) (lf 7010609521500759752752) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 123154362794068) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 8486421110491804434490) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 1130506871703568422) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879456911) (lf 3473751) (lf 8560226107782356140102) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 837768490630152236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071971074416656582) (lf 8412679181188222074958) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040927441) (lf 140752723623998) (lf 16040927441) (lf 16040927441))) (node (node (lf 14563877015) (lf 98965106622508) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 1008906378532012078) (lf 34638710399003) (lf 34638710399003)) (node (lf 972895731106496662) (lf 9372081021903331885156) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 1144013270325116980) (lf 1319057) (lf 1319057)) (node (lf 1441185969646010416) (lf 981883680853753908) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 12986944728738332016672) (lf 1022408384944848918) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2105597) (lf 7969786161343779700768) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1153035864554209312) (lf 1138821)) (node (lf 125906229469349) (lf 927843786880041018) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9298194940028278063156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1022424877887946778) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812062219) (lf 3408183) (lf 1153049059767681072) (lf 1812062219)) (node (lf 90673421238059478307602444) (lf 1008926169741606917) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 9298167921729048674362) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 1022431476434206768) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 3424613) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 981896874993221676) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 1035947767908483156) (lf 14027448465) (lf 14027448465)) (node (lf 974965) (lf 1044959922079203408) (lf 974965) (lf 974965))) (node (node (lf 14698111115) (lf 100064484048942) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 119852807913518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909840411) (lf 124803965763596) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248985273) (lf 6936768486617095995412) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 106501) (lf 3227925) (lf 1153024869706203172) (lf 106501)) (node (lf 100616656707747) (lf 963882479503720524) (lf 100616656707747) (lf 100616656707747)) (node (lf 98530627489893313900199942) (lf 8043708257722201391158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1022431475360464928) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797121270329483268) (lf 3309885) (lf 7969876248729490063420) (lf 9887797121270329483268)) (node (lf 3288719401) (lf 1135030260460388448) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082885) (lf 1035940071327039564) (lf 114912724082885) (lf 114912724082885)) (node (lf 1663147) (lf 124806918553656) (lf 1663147) (lf 1663147))) (node (node (lf 10256777027746147745798) (lf 3482023) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669479) (lf 1144031961552699436) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 8412724221582542372950) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 675616916227932172) (lf 2023651) (lf 2023651))) (node (node (lf 12684796045) (lf 126452897726510) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 1135030259721961518) (lf 16980091061) (lf 16980091061)) (node (lf 8389402701) (lf 1022425976594284558) (lf 8389402701) (lf 8389402701)) (node (lf 1040507) (lf 747680007824130070) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1630343) (lf 3244321) (lf 846767995719483430) (lf 1630343)) (node (lf 3825606697) (lf 981897977524863054) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 9298167919530025418806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 1022425978070679588) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 3260743) (lf 936853182406590526) (lf 1140973581)) (node (lf 12282388643) (lf 1144040758250029158) (lf 12282388643) (lf 12282388643)) (node (lf 44535523106831) (lf 9298185946023162839116) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 138001326522428) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 3539325) (lf 2214797335) (lf 2214797335)) (node (lf 3825639465) (lf 963869282075574318) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 9371972930014716657754) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 1153035863212032012) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819030159) (lf 98965106884660) (lf 12819030159) (lf 12819030159)) (node (lf 17114325175) (lf 9297996781644673400884) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357932668993614) (lf 1022420479438716948) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 14093884496544902529086) (lf 6936768489915630878746) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384583) (lf 3326247) (lf 7969840213335401267248) (lf 1384583)) (node (lf 3959808043) (lf 126450682986501) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 8265069188806141919290) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 1022425978204897318) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940557) (lf 3227993) (lf 972891875030270032) (lf 14026940557)) (node (lf 101716973740197) (lf 1008905279020367916) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071971074416623758) (lf 8412697195586731589710) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17248919785) (lf 1130517868833275972) (lf 17248919785) (lf 17248919785))) (node (node (lf 12416458905) (lf 112159112134700) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 918836583665713198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108003719927611542) (lf 1022395190134030348) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 7010609502809062080526) (lf 2023639) (lf 2023639))) (node (node (lf 87650737709102135901454371) (lf 837769595309211702) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 1144013269855010868) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 1022420479572934678) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162371) (lf 7010591498306157215776) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 7010609512704666730528) (lf 155653)) (node (lf 12013854883) (lf 981884783385329718) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 9371909858729212428340) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214162190496) (lf 1022435872735952918) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1646725) (lf 3522861) (lf 1153025970023153712) (lf 1646725)) (node (lf 102266058326154) (lf 139646903238740) (lf 102266058326154) (lf 102266058326154)) (node (lf 15638143177) (lf 1135009369000935482) (lf 15638143177) (lf 15638143177)) (node (lf 15638241449) (lf 1044959919260631078) (lf 15638241449) (lf 15638241449))) (node (node (lf 1543675923) (lf 3490139) (lf 140753058463838) (lf 1543675923)) (node (lf 101716973625493) (lf 981884780365135916) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523155985) (lf 9371954909019137376334) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906513073) (lf 140754334285892) (lf 15906513073) (lf 15906513073))) (node (node (lf 50031738707979) (lf 123154362794028) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559987) (lf 1135009369000722478) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691760790363645214744) (lf 1022407284762116108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577781975) (lf 1153030365788028942) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204359) (lf 3260685) (lf 7010510435711887654948) (lf 1204359)) (node (lf 1026919682362613892) (lf 1026922978548154426) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840344261) (lf 8043618185729653817398) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 124804905287706) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624254603) (lf 3211577) (lf 7674701319752812838968) (lf 13624254603)) (node (lf 61026184060943) (lf 1035947770123173978) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 9298194943326812946490) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 140749300326448) (lf 1941731) (lf 1941731))) (node (node (lf 10182836929063844724740) (lf 3539303) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 981897974504865836) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 1135030259721961556) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 138003205570648) (lf 974931) (lf 974931))) (node (node (lf 14698111115) (lf 113258623778862) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 981902372551442478) (lf 33539064504365) (lf 33539064504365)) (node (lf 137453651968154) (lf 1022399588314824718) (lf 137453651968154) (lf 137453651968154)) (node (lf 17248886969) (lf 7969840197942238478356) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1220741) (lf 3211543) (lf 1153029267752779812) (lf 1220741)) (node (lf 8486322021408760414342) (lf 1026932871938015239) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393167559) (lf 1135007169977679926) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 1044959918857977888) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171471) (lf 3522881) (lf 1153035866433257532) (lf 1171471)) (node (lf 1466419) (lf 1035953267681312868) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 9298122895628379537484) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 1022421581634715708) (lf 8389501005) (lf 8389501005))) (node (node (lf 118207768879251) (lf 3506547) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322647) (lf 1144034160575987756) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385285) (lf 9298185951520720978006) (lf 5973385285) (lf 5973385285)) (node (lf 2056371) (lf 7674584201973245181964) (lf 2056371) (lf 2056371))) (node (node (lf 103364428988556) (lf 139646903238702) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341883) (lf 1135033558256893998) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034767) (lf 1044959917650018318) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056411) (lf 828744801116946454) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335877) (lf 3424547) (lf 1153029267886997542) (lf 335877)) (node (lf 12416524455) (lf 1135020364855738446) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 9298194941127789690934) (lf 7047028807) (lf 7047028807)) (node (lf 1621353597059760168) (lf 1044959919126413348) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3288473613) (lf 3178833) (lf 140750239809598) (lf 3288473613)) (node (lf 1482805) (lf 113254932529196) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 963883575726997582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958119) (lf 140752723607612) (lf 1958119) (lf 1958119))) (node (node (lf 5972893717) (lf 3473791) (lf 5972893717) (lf 5972893717)) (node (lf 12416639157) (lf 1135006070465789998) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 9298185957018279116896) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 1153003977508569102) (lf 16980549813) (lf 16980549813))) (node (node (lf 104464343285902) (lf 1026919677798285319) (lf 104464343285902) (lf 104464343285902)) (node (lf 4228325425) (lf 8265060178308352278580) (lf 4228325425) (lf 4228325425)) (node (lf 53332690018385) (lf 1022435872601735188) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099734106302) (lf 7969849208440028119066) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1153024869437767712) (lf 155659)) (node (lf 55528894341157) (lf 1035927978913873974) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9298140896832749518900) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 140754333909014) (lf 811075) (lf 811075))) (node (node (lf 1384601) (lf 3457327) (lf 1153030368069730352) (lf 1384601)) (node (lf 33538393350157) (lf 1008923973201428566) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 9298122885732774887482) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 846773493613166640) (lf 893027) (lf 893027))) (node (node (lf 10403094675) (lf 3244383) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 981886979388424236) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 9372081009808703979598) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248690353) (lf 1044959921408114758) (lf 17248690353) (lf 17248690353))) (node (node (lf 1270064576834265098) (lf 126452763508780) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 103916399648923) (lf 1008918473160097838) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 846753702403866636) (lf 14564384969) (lf 14564384969)) (node (lf 17249001689) (lf 1153049057485979662) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1335435) (lf 3211535) (lf 6789194542823244169252) (lf 1335435)) (node (lf 30239724199971) (lf 1135009369739460666) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 918834385179476022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644005) (lf 1022413883174158368) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7453250302387237781643) (lf 3326265) (lf 936849883871707192) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 1144034161180262490) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5167996941) (lf 8486430127586663841868) (lf 5167996941) (lf 5167996941)) (node (lf 1958115) (lf 846777891659677752) (lf 1958115) (lf 1958115))) (node (node (lf 10182981059645284720644) (lf 3260777) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 125351037141036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1135033558256894036) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 127558583386206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894363) (lf 117656670355502) (lf 12684894363) (lf 12684894363)) (node (lf 8389107765) (lf 1144031961552699438) (lf 8389107765) (lf 8389107765)) (node (lf 6510305357) (lf 1022408384407977998) (lf 6510305357) (lf 6510305357)) (node (lf 1153056760913526968) (lf 1153025968144105492) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 122887) (lf 3326231) (lf 792724800190939174) (lf 122887)) (node (lf 2751782949) (lf 1144026463994478597) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 9298122883533751631926) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 1022413883442593828) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9961593105863934074886) (lf 3227973) (lf 140750105591868) (lf 9961593105863934074886)) (node (lf 3959840803) (lf 1144039658604183652) (lf 3959840803) (lf 3959840803)) (node (lf 1062963875027697804) (lf 9298140910026889052236) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2072813) (lf 1022425979681292348) (lf 2072813) (lf 2072813))) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1144039658134208556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974708232082422267924) (lf 9372081014206750490710) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056518695862450) (lf 1153018271025725452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12819112091) (lf 837768495663366196) (lf 12819112091) (lf 12819112091)) (node (lf 34638576148527) (lf 8486322028001467220020) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 1022401787740766228) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153060609606975724) (lf 855766398881218582) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 335897) (lf 3260709) (lf 7674674293757002055728) (lf 335897)) (node (lf 15637749925) (lf 117656804573268) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 7896125300132025040954) (lf 5973352521) (lf 5973352521)) (node (lf 1621353596925313064) (lf 1022418281623388198) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5436219409) (lf 3342673) (lf 8560226106682844512324) (lf 5436219409)) (node (lf 33538661720085) (lf 123151745138732) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858267791) (lf 1135020364117213262) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 1022431477373730878) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893333) (lf 138547391594503) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 927841584031383598) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 9372081019704308629600) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 6493992582353198022670) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830161) (lf 1035926879402246196) (lf 6509830161) (lf 6509830161)) (node (lf 4094107681) (lf 8043708256622689763380) (lf 4094107681) (lf 4094107681)) (node (lf 6510288929) (lf 1022401787874983958) (lf 6510288929) (lf 6510288929)) (node (lf 17249067261) (lf 6936768493214165762080) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 7674728328156437577760) (lf 548883)) (node (lf 99517145063587) (lf 1144014369970962486) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 9371954894725486215220) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 1022413882771505178) (lf 1859779) (lf 1859779))) (node (node (lf 1138699) (lf 3424565) (lf 1153040263674527792) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1135024762902249558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 9298140900131284402234) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 1022421580829409328) (lf 909411) (lf 909411))) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1144016568389681196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448521) (lf 1135024762163740756) (lf 14027448521) (lf 14027448521)) (node (lf 1153052362329948336) (lf 1130522267685158992) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1794203) (lf 139646903238700) (lf 1794203) (lf 1794203)) (node (lf 9224227824150620029082) (lf 1035941170838618158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008925627905540248) (lf 1022425976460066828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577667257) (lf 7231862348601457147924) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1597603) (lf 3326223) (lf 8560118002699601379364) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 112159112200268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990211) (lf 8412634131997808754742) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074085041039229092) (lf 1022421579755667488) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887797105876965343236) (lf 3473723) (lf 7674701321951836094524) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 1135030259721961477) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7315529805) (lf 981896874993287244) (lf 7315529805) (lf 7315529805)) (node (lf 1859787) (lf 1022425979412856888) (lf 1859787) (lf 1859787))) (node (node (lf 810731505810817156) (lf 3391851) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 1008923970718318636) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586627) (lf 8412697199984778100822) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 1152999579327774732) (lf 2007251) (lf 2007251))) (node (node (lf 10805747853) (lf 125353251864622) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 1144034160575987758) (lf 12685107381) (lf 12685107381)) (node (lf 8389353549) (lf 1022420479036063758) (lf 8389353549) (lf 8389353549)) (node (lf 1153055660596461752) (lf 720658410059857942) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1171591) (lf 3277083) (lf 8560118003799113007142) (lf 1171591)) (node (lf 3288670245) (lf 113258758045774) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 9298140897932261146678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 1130506871569350692) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13892706443) (lf 3162439) (lf 891817186132803646) (lf 13892706443)) (node (lf 12148170915) (lf 1135033558995271782) (lf 12148170915) (lf 12148170915)) (node (lf 52232238784587) (lf 9298167931624653324364) (lf 52232238784587) (lf 52232238784587)) (node (lf 16980484301) (lf 972880880249536572) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 819754091852234798) (lf 1515577) (lf 1515577)) (node (lf 65427317923927) (lf 9371954915616207143002) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566517) (lf 1153025967607234572) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111055) (lf 927840488345157684) (lf 10403111055) (lf 10403111055)) (node (lf 12819325111) (lf 837768492375031860) (lf 12819325111) (lf 12819325111)) (node (lf 69825364418639) (lf 1022413882368851988) (lf 69825364418639) (lf 69825364418639)) (node (lf 1139548161054703804) (lf 936831192174034966) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1106053) (lf 3227943) (lf 7231970450385677025328) (lf 1106053)) (node (lf 1400875) (lf 125353251864660) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 9298077849736501100602) (lf 14027399367) (lf 14027399367)) (node (lf 1908967) (lf 1022421580158320678) (lf 1908967) (lf 1908967))) (node (node (lf 14026940559) (lf 3490135) (lf 1153035867104346182) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 918833285130780716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 936862535504150670) (lf 9298122896727891165262) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17248936145) (lf 140754334236734) (lf 17248936145) (lf 17248936145))) (node (node (lf 10805780629) (lf 102263507337260) (lf 10805780629) (lf 10805780629)) (node (lf 33539064422427) (lf 1035927976698888238) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108004270019068054) (lf 9372081023002843512934) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986667575) (lf 6936768483318561112078) (lf 7986667575) (lf 7986667575))) (node (node (lf 1843361) (lf 1144013269854748679) (lf 1843361) (lf 1843361)) (node (lf 1441185969646010400) (lf 1008905279020630068) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 141302345441489) (lf 1022413882503069718) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249050849) (lf 792721501656055840) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 972865486751203360) (lf 1204357)) (node (lf 810740302977712260) (lf 102263507550266) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115941660810297348) (lf 9371981916323250487348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162274341) (lf 1022425977399590938) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 2885804043) (lf 3424567) (lf 7010609525898806263864) (lf 2885804043)) (node (lf 26941189349391) (lf 1008926169741606919) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698537163) (lf 9371954898024021098554) (lf 14698537163) (lf 14698537163)) (node (lf 1007659) (lf 1130517867491098672) (lf 1007659) (lf 1007659))) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1008918473160097836) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 1135026961187029076) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 1130531063778312272) (lf 958563) (lf 958563))) (node (node (lf 14698373275) (lf 100064618266670) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 123151745450030) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 1044959917515800588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443580633) (lf 1153018271562596372) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 172037) (lf 3277077) (lf 855774095462613028) (lf 172037)) (node (lf 127005875314855) (lf 981896877879017548) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 981884780365381686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130517866417356832) (lf 1892455) (lf 1892455))) (node (node (lf 9731940491) (lf 3350935) (lf 1153029269363392572) (lf 9731940491)) (node (lf 3288719377) (lf 1144037459110920197) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 1135019264605585484) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 1044959920468590648) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 1008926169741606956) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 8486511197877514797142) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 6493947545257412608012) (lf 2023635) (lf 2023635))) (node (node (lf 846764701211852940) (lf 138546786975749) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 138551150198964) (lf 1144037459110920238) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389304397) (lf 1022431474152505358) (lf 8389304397) (lf 8389304397)) (node (lf 1007707) (lf 6936768487716607623190) (lf 1007707) (lf 1007707)))) (node (node (node (lf 139271) (lf 3277089) (lf 8560136018197622521894) (lf 139271)) (node (lf 7046832169) (lf 1008919575289135182) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 9371954895824997842998) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1022431475628900388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3293511) (lf 1153035866567475262) (lf 2214731791)) (node (lf 12282388627) (lf 1144052852743716988) (lf 12282388627) (lf 12282388627)) (node (lf 61029271347279) (lf 9371972922318135263308) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449927727) (lf 1044938474623098940) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 3359103) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 981883680853491758) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 9298194960918998990938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 140746884366348) (lf 2072821) (lf 2072821))) (node (node (lf 855771900466610318) (lf 963869285364187188) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 139650796044470) (lf 9371783757939645825076) (lf 139650796044470) (lf 139650796044470)) (node (lf 1843297) (lf 1022421578950361108) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 1153018271965249562) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1646727) (lf 3375405) (lf 846773493277622320) (lf 1646727)) (node (lf 3959775267) (lf 138546787287045) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 9371873833230728282170) (lf 14564270277) (lf 14564270277)) (node (lf 1908965) (lf 1022431475763118118) (lf 1908965) (lf 1908965))) (node (node (lf 11879587985) (lf 3277145) (lf 1153040265822011472) (lf 11879587985)) (node (lf 101716973740181) (lf 1135006070465789996) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071970524325265550) (lf 8486484171881704013902) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906709713) (lf 1022435875822960708) (lf 15906709713) (lf 15906709713))) (node (node (lf 14563942553) (lf 112155286667271) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 102260219002926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 846754801579950094) (lf 2023607) (lf 2023607))) (node (node (lf 11208532131) (lf 918834388602028086) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 8043744285419708792884) (lf 5033730115) (lf 5033730115)) (node (lf 140752589619408) (lf 1022424877619511318) (lf 140752589619408) (lf 140752589619408)) (node (lf 3187075) (lf 7674674284960909033504) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 7674692299359418548256) (lf 548869)) (node (lf 8338730055520019054755) (lf 1008906381149601846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 8265123228703135580212) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214162190496) (lf 124804636852246) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1253521) (lf 3359023) (lf 882802290296651824) (lf 1253521)) (node (lf 26941055131661) (lf 139647037456468) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1144016568389894202) (lf 1663051) (lf 1663051)) (node (lf 1908937) (lf 140752723427366) (lf 1908937) (lf 1908937))) (node (node (lf 1812111379) (lf 3539291) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1135007169977434156) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553310987325458780586000) (lf 9298185947122674466894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248886993) (lf 1022431477910601798) (lf 17248886993) (lf 17248886993))) (node (node (lf 1270046982567772170) (lf 125353251864620) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105016045559979) (lf 1144016568389681198) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792317210438467608) (lf 1022408384273760268) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781943) (lf 1153035863346249742) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3293453) (lf 7231871364596804927524) (lf 1335431)) (node (lf 1368103) (lf 1035930177802911802) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 9297996782744185028662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132933) (lf 1044959918455324698) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403045515) (lf 3227961) (lf 855785090578890808) (lf 10403045515)) (node (lf 25841409253391) (lf 1135026961187028997) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 9372080998813587701818) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056429) (lf 140752723509296) (lf 2056429) (lf 2056429))) (node (node (lf 10182981044251920580612) (lf 3178857) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 1135020364117164076) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206729) (lf 1144037459110920276) (lf 15101206729) (lf 15101206729)) (node (lf 974899) (lf 1044959922616074328) (lf 974899) (lf 974899))) (node (node (lf 14698373275) (lf 113258757996590) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 1008923970718318638) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020317460381850) (lf 1022401787338113038) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248755897) (lf 846758100114833428) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1351813) (lf 3227927) (lf 8560262117887677497380) (lf 1351813)) (node (lf 1035927981128999046) (lf 1035940073541779532) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486189767) (lf 1144014369366638646) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 140752723378208) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43433863553039) (lf 3547567) (lf 972880879913992252) (lf 43433863553039)) (node (lf 3691421747) (lf 1135032458745249797) (lf 3691421747) (lf 3691421747)) (node (lf 1062963875027697860) (lf 9371909871923351961676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389500973) (lf 882808887701962812) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282175639) (lf 3539315) (lf 12282175639) (lf 12282175639)) (node (lf 135801968320663) (lf 1135030259721961516) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385237) (lf 9371972927815693402198) (lf 5973385237) (lf 5973385237)) (node (lf 1859795) (lf 1153011673955860492) (lf 1859795) (lf 1859795))) (node (node (lf 103364831641740) (lf 139647037456430) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228309039) (lf 1144040757645852718) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701915) (lf 140752723230734) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056379) (lf 7010609507207108591638) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204817) (lf 3178789) (lf 140748629196838) (lf 204817)) (node (lf 15637749927) (lf 1144027563976278094) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 9371981917422762115126) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 140752723410980) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957261) (lf 3211601) (lf 1153049060707205182) (lf 5435957261)) (node (lf 33538930286629) (lf 5637521452) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300615) (lf 981897974504915022) (lf 114912858300615) (lf 114912858300615)) (node (lf 2089199) (lf 140750105829436) (lf 2089199) (lf 2089199))) (node (node (lf 3825475609) (lf 3506559) (lf 3825475609) (lf 3825475609)) (node (lf 12416639145) (lf 1144013269854748718) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 9371972933313251541088) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 1153006176531857422) (lf 16443547829) (lf 16443547829))) (node (node (lf 104463940632718) (lf 1026919680147488820) (lf 104463940632718) (lf 104463940632718)) (node (lf 4228325409) (lf 8412634130898297126964) (lf 4228325409) (lf 4228325409)) (node (lf 53332690018337) (lf 1044959918052671508) (lf 53332690018337) (lf 53332690018337)) (node (lf 1153061709118619838) (lf 855768597904474138) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 7674701306558673305632) (lf 286731)) (node (lf 88253503491431971867082756) (lf 1135007170581987382) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 9371927873127721943092) (lf 55531042021443) (lf 55531042021443)) (node (lf 811043) (lf 1022405086678351898) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3309873) (lf 936845485825196080) (lf 1646745)) (node (lf 33538124849165) (lf 1026938371845161046) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996939) (lf 9371909862027747311674) (lf 5167996939) (lf 5167996939)) (node (lf 1007725) (lf 1022420481317765168) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 3277151) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1008908577555300396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085573325) (lf 981902372551442516) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153052362330144976) (lf 140752723689542) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1269907) (lf 138546786959365) (lf 1269907) (lf 1269907)) (node (lf 105015911276715) (lf 1135019264605519918) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 1022420478901846028) (lf 14564384921) (lf 14564384921)) (node (lf 17249001657) (lf 675621314274443284) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1597579) (lf 3244303) (lf 6936768495413189017636) (lf 1597579)) (node (lf 56628540203047) (lf 1144016568860000314) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 7896125297933001785398) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 1022418281220735008) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3359035) (lf 140749837156408) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1026943869269082208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448837) (lf 9298086866831360507980) (lf 5436448837) (lf 5436448837)) (node (lf 2056431) (lf 1022420481854636088) (lf 2056431) (lf 2056431))) (node (node (lf 10268876947) (lf 3309929) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 138546787287084) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167571) (lf 1144040757645852756) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 17181925470) (lf 2023669) (lf 2023669))) (node (node (lf 10403094669) (lf 117656804573230) (lf 10403094669) (lf 10403094669)) (node (lf 8389107757) (lf 1008926169741606958) (lf 8389107757) (lf 8389107757)) (node (lf 8389402715) (lf 1022413881966198798) (lf 8389402715) (lf 8389402715)) (node (lf 1153056760913395896) (lf 140747421237268) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 188423) (lf 3162395) (lf 1153018272770555942) (lf 188423)) (node (lf 3288670247) (lf 1144026464464650316) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 9371909859828724056118) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 1022418281489170468) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593105863866925062) (lf 3260741) (lf 1153049060572987452) (lf 9961593105863866925062)) (node (lf 3959840787) (lf 1144039658738401380) (lf 3959840787) (lf 3959840787)) (node (lf 1062962225558880396) (lf 9371927886321861476428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 1130512370738184252) (lf 1941709) (lf 1941709))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 9076626847213796245654) (lf 1135033558256893996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 846753702068322316) (lf 2007157) (lf 2007157))) (node (node (lf 10805764239) (lf 837768495797583924) (lf 10805764239) (lf 10805764239)) (node (lf 69823216705591) (lf 9297978767246163886132) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 1022405086275698708) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345131196) (lf 1153025968278323222) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 598041) (lf 3309861) (lf 828759094768107568) (lf 598041)) (node (lf 12416589993) (lf 119855693643860) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 8265060181606887161914) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 846767996055027750) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 3424597) (lf 1153035866970128452) (lf 9731956877)) (node (lf 93089501971846011145191444) (lf 138546786975788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 113813078204559) (lf 8043744299713359953998) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 1130517868430622782) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 8925855788) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 100061195714606) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116066455) (lf 9298194966416557129828) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 1153011674090078222) (lf 8523800631) (lf 8523800631))) (node (node (lf 1297089471455625232) (lf 1135006071070359604) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094042145) (lf 8486430114392524308532) (lf 4094042145) (lf 4094042145)) (node (lf 6510223393) (lf 1022405086409916438) (lf 6510223393) (lf 6510223393)) (node (lf 2105599) (lf 7010555469509138186272) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 548899) (lf 3227913) (lf 7969930276531855818784) (lf 548899)) (node (lf 125905424130211) (lf 918836587491065914) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042086981) (lf 9298185932829023305780) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 846761398985261082) (lf 1859747) (lf 1859747))) (node (node (lf 1006739467) (lf 3473717) (lf 1044931877553291312) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1144031962022789206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 9371927876426256826426) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 1022424879364341808) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 112155823800364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206735) (lf 1008926169741606996) (lf 15101206735) (lf 15101206735)) (node (lf 1153052362061512880) (lf 124808529166416) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 12550627475) (lf 139647037456428) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1135020364117164078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 1022431474018287628) (lf 1794139) (lf 1794139)) (node (lf 17248985321) (lf 7305649324896429572116) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 1153022670682914852) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 112159246417996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687883331) (lf 8486421108292781178934) (lf 56630687883331) (lf 56630687883331)) (node (lf 8707908163813707907236) (lf 1022424878290599968) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 855787289602146364) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1135030260326170720) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 1008918473160163404) (lf 5436448781) (lf 5436448781)) (node (lf 1859755) (lf 1022431476971077688) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 3457387) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1035945568885194796) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 9298140915524447191126) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 12684894357) (lf 126450682675205) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021045) (lf 1026943867054456878) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510256205) (lf 1022421578547707918) (lf 6510256205) (lf 6510256205)) (node (lf 2056315) (lf 738672808569372694) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1237127) (lf 3178785) (lf 1153022670817132582) (lf 1237127)) (node (lf 3825541157) (lf 963883578881130574) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 9371927874227233570870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 1022421580024102948) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927820697673220230) (lf 3211591) (lf 1153030369009254462) (lf 927820697673220230)) (node (lf 12148170899) (lf 1144040758115811430) (lf 12148170899) (lf 12148170899)) (node (lf 44535523139599) (lf 9371954907919625748556) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 1022435875286089788) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 927840484519739438) (lf 3825655861) (lf 3825655861)) (node (lf 52232775720983) (lf 8486529214475047567450) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564565) (lf 1153029266142167052) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819062935) (lf 98964972666932) (lf 12819062935) (lf 12819062935)) (node (lf 140200551866551) (lf 8264979113515059462196) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913153249393756520526) (lf 1022418280415428628) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2089087) (lf 1044917583902130198) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187975) (lf 3260711) (lf 7305757426680649449520) (lf 1187975)) (node (lf 3154485291) (lf 125351037140999) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 9371864826031473524794) (lf 14564270279) (lf 14564270279)) (node (lf 15638257865) (lf 1130507971215212582) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715085) (lf 3178841) (lf 972886377472131142) (lf 10805715085)) (node (lf 93091568025198314593222676) (lf 98961684070444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781587041621250719886) (lf 9371909873022863589454) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248936113) (lf 1022425980218163268) (lf 17248936113) (lf 17248936113))) (node (node (lf 12416393365) (lf 102258474057735) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 1135007169977434158) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076770979996205891734) (lf 124805710831654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089207) (lf 1153018271159943182) (lf 2089207) (lf 2089207))) (node (node (lf 15100813457) (lf 1144013270459334708) (lf 15100813457) (lf 15100813457)) (node (lf 1441185969645944864) (lf 1026919677798547508) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123709622460577) (lf 1022418280549646358) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249050849) (lf 1153018272367902752) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1153040262600785952) (lf 1335429)) (node (lf 1026913085091496068) (lf 102263641767994) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943860034904068) (lf 9372080995515052818484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 64328208785445) (lf 1022431474957811738) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9597722763) (lf 3473719) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 34637904994343) (lf 1008926172358901850) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 8486529196882861523002) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 1022435874480783408) (lf 614443) (lf 614443))) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 1026932871938015276) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 1144034160575987796) (lf 14027432137) (lf 14027432137)) (node (lf 958547) (lf 140752723771472) (lf 958547) (lf 958547))) (node (node (lf 12550627475) (lf 102263507337262) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 125351037141038) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 140752723214348) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443580601) (lf 828743701605318676) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 303109) (lf 3293461) (lf 1153025969217847332) (lf 303109)) (node (lf 127005875298467) (lf 981896878013235276) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 1008906378532257846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427989127207) (lf 1022435873407041568) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13758472331) (lf 3375425) (lf 1153030368875036732) (lf 13758472331)) (node (lf 3288702993) (lf 1144037459580928096) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 1144026463994544204) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 140752723574840) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777044238889312262) (lf 3391859) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642841239) (lf 1026940568519524396) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 9298167937122211463254) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 7231844329804901122060) (lf 2023603) (lf 2023603))) (node (node (lf 87971266199692) (lf 138547391594542) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564735) (lf 1035953265466703918) (lf 1564735) (lf 1564735)) (node (lf 1567320846489043028) (lf 1130517865209397262) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1007675) (lf 792716004097916950) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204807) (lf 3293473) (lf 1153024869840420902) (lf 204807)) (node (lf 7046897705) (lf 1026933973798649934) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 8486529194683838267446) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1130517866685792292) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3342663) (lf 972881979425620030) (lf 3288473615)) (node (lf 12550824099) (lf 1144052852877934716) (lf 12550824099) (lf 12550824099)) (node (lf 52232238784527) (lf 9298194953222417596492) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 1044959920737026108) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 3383707) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 1008905279020367918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215151126) (lf 9371981937213971415130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 666610816484802574) (lf 2007269) (lf 2007269))) (node (node (lf 87971266216078) (lf 1008905281503756340) (lf 87971266216078) (lf 87971266216078)) (node (lf 4228358201) (lf 918833285667848244) (lf 4228358201) (lf 4228358201)) (node (lf 6510338137) (lf 1022424877485293588) (lf 6510338137) (lf 6510338137)) (node (lf 14093884496544365527102) (lf 7010609509406131847194) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1187973) (lf 3391789) (lf 8560136023695180660784) (lf 1187973)) (node (lf 3959775243) (lf 138547391594580) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 981886979388637242) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 1130517866820010022) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027071633) (lf 3293529) (lf 140751447769168) (lf 14027071633)) (node (lf 99517816152213) (lf 1144013269854748716) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 15906709681) (lf 124807723860036) (lf 15906709681) (lf 15906709681))) (node (node (lf 14564139161) (lf 8926167084) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 963872580610506798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 1022399588180606988) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 1153024868229808142) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 927841587856785462) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8265105214304626065460) (lf 13356277955) (lf 13356277955)) (node (lf 123709555343520) (lf 1022425977131155478) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195139) (lf 7969822190140798730272) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 7969840204539308245024) (lf 155655)) (node (lf 1351717) (lf 1026920779524898870) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8412697181293080428596) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 137998776385558) (lf 827491) (lf 827491))) (node (node (lf 1384593) (lf 3408175) (lf 1153029268558086192) (lf 1384593)) (node (lf 33538393350181) (lf 981902375437156438) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 8043744288718243676218) (lf 5302231115) (lf 5302231115)) (node (lf 1908905) (lf 140754334040102) (lf 1908905) (lf 1908905))) (node (node (lf 1812127763) (lf 3342685) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 1144014369366392876) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396576851988690042896) (lf 9371972923417646891086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248886961) (lf 1022435875957178438) (lf 17248886961) (lf 17248886961))) (node (node (lf 1270064574753816586) (lf 125351036813319) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105016045559963) (lf 112155823800366) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210304249880) (lf 1022413881831981068) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577650871) (lf 1153040261392826382) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3326221) (lf 7305658340891777351716) (lf 1597575)) (node (lf 30239724216359) (lf 1035930177937129530) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9371783759039157452854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 1022407286104293408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476787339) (lf 3277113) (lf 1153025970560024632) (lf 11476787339)) (node (lf 34637770711055) (lf 1135026961791287386) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448843) (lf 8043708269816829296716) (lf 5436448843) (lf 5436448843)) (node (lf 1941707) (lf 140749300523056) (lf 1941707) (lf 1941707))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65425170161703) (lf 119852807913516) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206673) (lf 1135032458745249876) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 140752723837016) (lf 811059) (lf 811059))) (node (node (lf 10805797013) (lf 8926167086) (lf 10805797013) (lf 10805797013)) (node (lf 68723570860077) (lf 1035945568885194798) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020317460381850) (lf 1022405085873045518) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 15638143161) (lf 1153024868632461332) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1613957) (lf 3277079) (lf 140748494979108) (lf 1613957)) (node (lf 1035927981061849222) (lf 1135019265209892940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 8265105215404137693238) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 140754333990944) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961448974183116652550) (lf 3178821) (lf 1153040264479834172) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 1135032459349426276) (lf 3959857203) (lf 3959857203)) (node (lf 936861435992506508) (lf 8265123241897275113548) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 1022424880169648188) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 1144037459110920236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 9298194958719975735382) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 6936723446222775697420) (lf 1859763) (lf 1859763))) (node (node (lf 10805797015) (lf 819754097153851444) (lf 10805797015) (lf 10805797015)) (node (lf 8523341879) (lf 1144052852273938478) (lf 8523341879) (lf 8523341879)) (node (lf 53332690001999) (lf 140754333843470) (lf 53332690001999) (lf 53332690001999)) (node (lf 2072701) (lf 846759199626461206) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335889) (lf 3195173) (lf 6936804530807277813808) (lf 335889)) (node (lf 11879653541) (lf 1144027564110495822) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 9372080996614564446262) (lf 5973286981) (lf 5973286981)) (node (lf 13282128667113555558440) (lf 140754334023716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288604689) (lf 3244369) (lf 7674737355146901635140) (lf 3288604689)) (node (lf 33538930286613) (lf 117653515911212) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858300559) (lf 1008919572671791182) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958095) (lf 140754334220348) (lf 1958095) (lf 1958095))) (node (node (lf 5972959257) (lf 3539327) (lf 5972959257) (lf 5972959257)) (node (lf 12416639129) (lf 837769590141796398) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 9298194964217533874272) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1153009475066789902) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 1035926877187244037) (lf 1318945) (lf 1318945)) (node (lf 4228259873) (lf 9298077846437966217268) (lf 4228259873) (lf 4228259873)) (node (lf 53332689952801) (lf 140752723279892) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153061709118554302) (lf 1153025968546758682) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 855771896439357472) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1135007170716205110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 8412724202890844700724) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 1022407285701640218) (lf 1876195) (lf 1876195))) (node (node (lf 1646761) (lf 3375413) (lf 1153035865627951152) (lf 1646761)) (node (lf 59926403915789) (lf 1035945571099918422) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107553867) (lf 8265123232001670463546) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 846773495223779376) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1026922976333217836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448525) (lf 1008923970718318676) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362330144944) (lf 140754334302278) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1269899) (lf 138547391594540) (lf 1269899) (lf 1269899)) (node (lf 105015911211163) (lf 981897974504865838) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 1022421578413490188) (lf 15101272265) (lf 15101272265)) (node (lf 16577798361) (lf 693635712783958036) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1335443) (lf 3260687) (lf 1153018272636338212) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1144016568994218042) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 8043699250522946633782) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 846764697520144416) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42332338626571) (lf 3391803) (lf 1153049060304551992) (lf 42332338626571)) (node (lf 91277957943850287122169870) (lf 1026943869403299936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 9371873843126332932172) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958091) (lf 1022421581366280248) (lf 1958091) (lf 1958091))) (node (node (lf 12147925139) (lf 3342697) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 139646433132588) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 1144052852273938516) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 140753059471464) (lf 2056437) (lf 2056437))) (node (node (lf 12684845205) (lf 119855693643822) (lf 12684845205) (lf 12684845205)) (node (lf 68723570810925) (lf 1035947767908483118) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107603021) (lf 1022418280012775438) (lf 6107603021) (lf 6107603021)) (node (lf 1108019664322756792) (lf 7010456384819777716246) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 319495) (lf 3195163) (lf 6936804525309719674918) (lf 319495)) (node (lf 3825541159) (lf 1144026463994478599) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 8265123229802647207990) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 846766896543399972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956875) (lf 3293509) (lf 882809986878046270) (lf 9731956875)) (node (lf 12282405043) (lf 1135033558256893957) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027648652) (lf 8412724216084984234060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484325) (lf 936852083230507068) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1144040757645852716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721043) (lf 8486511200076538052698) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566565) (lf 1153024868095590412) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819112087) (lf 918833288956182580) (lf 12819112087) (lf 12819112087)) (node (lf 69823216705583) (lf 9371765743541136310324) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1022407285298987028) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606975676) (lf 882787996645490710) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 598057) (lf 3162407) (lf 1153022671488221232) (lf 598057)) (node (lf 15637815465) (lf 119855827861588) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 8412634134196832010298) (lf 7047159881) (lf 7047159881)) (node (lf 15638257893) (lf 1022420480646676518) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715087) (lf 3424599) (lf 972885277960503364) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 139646432821292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405532684431) (lf 8265105228598277226574) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248936169) (lf 1022435875420307518) (lf 17248936169) (lf 17248936169))) (node (node (lf 12416393367) (lf 98964972404780) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 981884780365135918) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 9371981942711529554020) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798679) (lf 6936723447322287325198) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319065) (lf 1135006071204577332) (lf 1319065) (lf 1319065)) (node (lf 3825606689) (lf 9298086853637220974644) (lf 3825606689) (lf 3825606689)) (node (lf 53332287299617) (lf 1022407285433204758) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067233) (lf 7674638256163890004000) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 936836689732173856) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 918836587625283642) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 9371972909123995729972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1022421579353014298) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3522869) (lf 140749300285488) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1144031962157006934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 8486511182484352008250) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 1022425978875985968) (lf 909355) (lf 909355))) (node (node (lf 12013756563) (lf 3375461) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 963882476215304236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085573265) (lf 1026940568519524436) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153051262549885104) (lf 138002668699728) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12550627467) (lf 98964972404782) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 1144027563506122798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087579) (lf 1022435872064864268) (lf 6376087579) (lf 6376087579)) (node (lf 17248985305) (lf 8560027921910960783380) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1089541) (lf 3195157) (lf 846766896207855652) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 963882479369502796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 9298077847537477845046) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 1022425977802244128) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797121270128132100) (lf 3522875) (lf 1153025970828460092) (lf 9887797121270128132100)) (node (lf 3288719405) (lf 1135030259721961479) (lf 3288719405) (lf 3288719405)) (node (lf 5167947789) (lf 1026932871938080844) (lf 5167947789) (lf 5167947789)) (node (lf 2056395) (lf 1130517868027969592) (lf 2056395) (lf 2056395))) (node (node (lf 10256632912558071889926) (lf 3285391) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 1135024762163740716) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 9371927891819419615318) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 666609716973174796) (lf 2056439) (lf 2056439))) (node (node (lf 12684894349) (lf 126452763508782) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 1035951066443415598) (lf 16980091067) (lf 16980091067)) (node (lf 8389402709) (lf 1022424877082640398) (lf 8389402709) (lf 8389402709)) (node (lf 1024123) (lf 6936723451720333836310) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1368199) (lf 3211553) (lf 7010609516003201613862) (lf 1368199)) (node (lf 7046766629) (lf 963883579015348302) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 8412724203990356328502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 1022424878559035428) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3227975) (lf 7969930293024530235454) (lf 1187857)) (node (lf 12550856883) (lf 1144040757645852679) (lf 12550856883) (lf 12550856883)) (node (lf 52232238784583) (lf 8486529206778466173004) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 103360737558588) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 98961684070446) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 9298185953719744233562) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 891789698342109196) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819062927) (lf 98961684070407) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 8412553066105004310580) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932669026382) (lf 846758100450377748) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 14093884496544902529118) (lf 140747555454998) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1253511) (lf 3309863) (lf 7674692308155511570480) (lf 1253511)) (node (lf 3959791659) (lf 125353386082388) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 8043708259921224646714) (lf 15638012103) (lf 15638012103)) (node (lf 15638257833) (lf 1022424878693253158) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456909) (lf 3211609) (lf 140750776680518) (lf 11879456909)) (node (lf 103916265447603) (lf 981883680853491756) (lf 103916265447603) (lf 103916265447603)) (node (lf 1071971074416656526) (lf 8265123242996786741326) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040730801) (lf 1022431477776384068) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563877013) (lf 102263641554988) (lf 14563877013) (lf 14563877013)) (node (lf 32439015923739) (lf 1144014369366392878) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108004270018969750) (lf 138001326563388) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023655) (lf 1153022669206519822) (lf 2023655) (lf 2023655))) (node (node (lf 2617548835) (lf 837769595174993974) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1135006070466052148) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 846759199962005526) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105569) (lf 6936804522011184791584) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 140748226543648) (lf 1597573)) (node (lf 8412526037914533249156) (lf 981886982408585274) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342723) (lf 837769591886659638) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280644) (lf 1130517866014703642) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403029131) (lf 3522871) (lf 846777891324133432) (lf 10403029131)) (node (lf 26941189316623) (lf 1026940570734198874) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 9298185936127558189114) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 124806381682736) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 46732801122323) (lf 3424615) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930775) (lf 1135019264605519916) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101206733) (lf 1026943867054456916) (lf 15101206733) (lf 15101206733)) (node (lf 958515) (lf 140754334384208) (lf 958515) (lf 958515))) (node (node (lf 14698111123) (lf 102263641554990) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 138546787287086) (lf 4094124077) (lf 4094124077)) (node (lf 137453652033738) (lf 140754333827084) (lf 137453652033738) (lf 137453652033738)) (node (lf 16443449529) (lf 7010609506107596963860) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 565253) (lf 3326229) (lf 7305793448880598712356) (lf 565253)) (node (lf 819747502366670982) (lf 1008918475777507404) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 98531217821735768226848774) (lf 1026920777310175286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 124805307940896) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758505101) (lf 3408193) (lf 7969930291925018607676) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 1144037459715145824) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724033677) (lf 8412679180088710447180) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 140754334187576) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777044238822162438) (lf 3424627) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 1035947767908483116) (lf 100617327796375) (lf 100617327796375)) (node (lf 981902380672499858) (lf 9371954913417183887446) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 7674566187574735667212) (lf 2056419) (lf 2056419))) (node (node (lf 103364831690900) (lf 138546786975751) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228341815) (lf 1135032458745249838) (lf 4228341815) (lf 4228341815)) (node (lf 1567320846489043020) (lf 1022435872199081998) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 2072827) (lf 1153018271696814102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598023) (lf 3326241) (lf 7231979452087373643814) (lf 598023)) (node (lf 11342766245) (lf 1035941173053407310) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9298185933928534933558) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 1022435873675477028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957263) (lf 3457359) (lf 1153040264614051902) (lf 5435957263)) (node (lf 12550824083) (lf 98959536537644) (lf 12550824083) (lf 12550824083)) (node (lf 43435743043599) (lf 9371981929517390020684) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 1130531062436134972) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974313) (lf 1026919677798285358) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038389123694614) (lf 9372081016405773746266) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007221) (lf 1153002877996924942) (lf 2007221) (lf 2007221))) (node (node (lf 104464343318678) (lf 1008905281637974068) (lf 104464343318678) (lf 104464343318678)) (node (lf 4228358193) (lf 7896125296833490157620) (lf 4228358193) (lf 4228358193)) (node (lf 6510338129) (lf 1022425976996937748) (lf 6510338129) (lf 6510338129)) (node (lf 115457101795695841518534718) (lf 1153024869035114522) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253509) (lf 3440941) (lf 1153024870511509552) (lf 1253509)) (node (lf 12550758563) (lf 138546787287047) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1008908577555513402) (lf 14564335817) (lf 14564335817)) (node (lf 15638241449) (lf 1022435873809694758) (lf 15638241449) (lf 15638241449))) (node (node (lf 14027202705) (lf 3342681) (lf 1044953867785846872) (lf 14027202705)) (node (lf 103916265447589) (lf 918834384642424876) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523156041) (lf 9371927887421373104206) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248919761) (lf 1044959921273897028) (lf 17248919761) (lf 17248919761))) (node (node (lf 1269787) (lf 119855693643820) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 981886979388424238) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 1022401787203895308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 1153025967741452302) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 100064484294710) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8412679166894570913844) (lf 13624713411) (lf 13624713411)) (node (lf 140752589619360) (lf 1022431474689376278) (lf 140752589619360) (lf 140752589619360)) (node (lf 3227907) (lf 828750298675085344) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p41303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350c91d8709247e0ad4339868506a60e6c35b8c6f099610b2922c0710a16335e66b8814a48311ac0b385ef0b0e142c66dc8f919af251c4734c6f9b3e3c7c3e086b70f8a132478184b119ae31bc66d83c3247a470291fcf1f0d6e011c02084c91e06367c2588a40a4771ab4387870d01fe48e613682c090d3251c434523195962b340484d438f8a48c41dd4d0581e60242564c7c11ae21f1464f83c30f86355c3da87370e5e48e43d587ad0cba19cc6b686090dae1da45648d050ba21f7c4b189391242480c6a18589247d2b2635687b50f8235c43e18d570f8a327c1e187370e5e48e43d687ab0cba1a1c34286731ada48ec3898ac9158e1adc9209243812203c427b52418f86355c2c8923f9ac616a4693523ba476341428a850f1ac616ac66c523b8ed21b5c3048ac9158e17443ef8963127224849018d430b1a024469385230b5e336291cc7c11ae22b2456387c31aae0e6c356923b0e261c3c13886852472024428c8d050ba23cb291cd2390f821f141b383daa4772b2456387370e5e0ad4136923b0e1203fc3d4847f246948ee1a987c11ae21f1464f83c30f86355c356870d0ce61e9c6b686d72476358c90b923da21e0fc291dc1f30c0548e63e08d710f8a327c91bc3c31de548d60be8090a467174467952318e7e1cdc3af867b0f560bfc319522f84ee0e9c1be522d8a6a1014228522b84a60832914c2df05ba46d290bc7bb0b8a485a913c94911dd489648a88e0a44705f4136922181fe024290fc8c5116d487644e921b92722482445c69f111622ca8ccc7bd079a466290cc2b7055d485e1e187dca42b113c329521392b622b4908c7b90fb21c941bc520fa282253a906c7bd077e4662905c4371e19467e304919ea4131da436b87d6a40f1acc3a285a4a40b1c4415a83f4a40710dc32052018a1e13d28ffc3ad23fb0adc1fa51fb892213128fcc47d012146e63e291f3072e442c16e82df237147de42a884d929621328fad18700e147ce3e286b904fe0a0488448a5928e2292454c90f11511576298855c901f203c43d51f18d9a1c328f7c9350d3d47b637287e0a3d71dfc3f051b78f6e1dac3ed45a78f8a1d2416e82df236e169a8f4c54521b925463e289510b41479e3e2819b0b46168435c89518e920e62402c80512a1479616b91a6a3c7147c26551e18e9e203c4a787c8a3bf06448e951dd8f721f728edc6dd0fb9476637287e6a3af25444a988be92271db43ed480b9016244a8cdc7c505ae466a8eac57d0ab9474e3e282d707a60e4a8e8c7c507ae1fa28e7c0d10581473613782c0a3970b7c3a551c98f8a069488c45778f0e05441a845718aee1cec2b851c78dbe1ee43b683d10fb1471624e84990069470e48e91c18f721da436b87d88c8b182432251bf84ca097c31949338d3e0ab44998953110d24c634f894f12ba24c28dec6110c2a0902481c80b120546b63e291aca377254c48051b9894246de24f8034a36b125c2498034a347468c4b051b38c26185401a51b18ed6174c3eb51af833a068401a47fb8ff620a406451ad876e1f4a8d5c7b90fb146a606184f4a34f1e1c0a8834a923b464c4ad42b38c121a7c4998805110e24744af82b30c8a13843ef48af8e9215e2404c7b91011201e3dc87df12c2201c44d895f100a22bc13c82c9233a0de48d2c3e90651468e4a4891ea34309e4156519f886e1912478c921127223c2404c275079220228cec7df231e0ab2445c939126920263ef89631012222c15b82aca3370f4c1c8519985920de28cbc52d0ab5465629a878702a215e23ebc7b90fad464e4ae894ea32324e4445518f911624e44b1518d821204ca8c5c057047d462603888a7230f24dc40b518587fa114a8c1c04504be07ec10f4317866a0db2186c30d0e6a0c5a8c0c05704c208fa8bfc83722fb253442b418b8a6a16820c4c18b001606228bdc10f021a1d2a8bcc2d1072145de167834aa2eb010c0ba8090a2bf193423b915ea2e7184432786baa2e307ec10e821b22df1d94188516d83f608728b5c75f062145a602c8403092211428b3c47108e613128b2c041098203028afc05722bd458e02b82630121458624a86baa2bf090c0198454a2bb016423b8090a2b70db48acc75f0629455e0d981b70629219e4a68866a2ab097c02b81fb0485454e02b82610489234e4a588d28a37146c048515183e617fa8a7c7bf0d9e1d843e6514d890202428a5c94f101e22b449d83790d321caa8a4c68b0d22451e3958379228b24fc4a488b0a28702142c941a38a5a15f42ad419f833e068c01a511b8a6a1f0c88d85a7093e114a8a0c95d1159447e30387570d82447a89fc35507e544f60a88572a2770b4418a51398c1e18c289bc845128e20b289ac207056a0a4a899c7c3092a1692461c96707ea203640688c2a26311ec3d4512f884200d2896c7c30a6a126c2cf512b8f86446a894c7530d8a0ebc3e451238f7244a288ec7b92246203c4a7911d115e20144af91298fb61f7438c86890f9144761bd871f2239449e4af912592a622ba891c7b9115a256c1bd87250fb544861638378a23f082c311511d86fa1a443e4511b8936446629a85a6a22f1ee436f82750fb2445634f895f12a624ca889c3fd08e21d742145111856e1b7c1e483f10fb2443e45e910d92ba256a885c5a50e920e5a884c5a50a7614f401a510788061162882c7810fd1) (ReplayFast.packedGroup 6 0x382c6e38e8706460a7c4cd4d37820604e267ac7c11a6e33be67785c10b86171467a4cef99de340c2e68d3e99df173c2e88cee9a6f1f0c3e08d371aa63cc667b85d31a6134de3e187c111de31be69b85c719fd23be2e485cb19d9157651386730d0e19745508d070f861f043da87430e6e1ab42ae871311de48fc6378f311e5945f6930917d19a616bc691517d8b5216ac65d4f318e6e1cbc3d6925f24ba1f043e2917d0122146479883daa2fb16348be4f318e861d0439b923302a215e41a68f3108a549866a88ccb0b6a346a8bec17b22fa1784723517d8f861f046b58d510b9e34f240fd17d103d497e2c88e678a4e0242637c60700aa015c5548add15a60d3473386d70ed227045078ab9045a17146378642a4bb48fc77948ef91de48fe3e087c5247e32941e48b82a47f0f0c91f525b877e319a92cc7690ee2319a92ac32b161f258444dc949113523be51386730d0e2a8468388ef24aa2c3a477c6ad0aba1c4c28c8a270f4e3bcc47783351e5a1d0439b857324652c3e3d386070f861f043da87410e6e1f14048915d22c601545548add14562b4c2ba86d70ed22a4c58785cf0a620d8c3ef89ef12c20b1c92bc757127f252449f872a9123254c448525586ce23ba929c94711f1492642a9247929620a2921c8f9246f251c42c52338f861f049198d5f1a1617346a55233a46e48cc69a52378b9e174c67e48ef8f821f1491b455d944e2a842ae88eea46f0f6c7794c2587860f1c6124c6fa3461f7a477c6870ce61cdc39787ad11de1f14637836322a62c3c91b8ca3170630941e49248a46f1f043e283db246d2c3e3e087c507b62b4c4e08a0f07922c3a729d21b116531be30b87c50776088c6378b1117b2082c1d48e5298df1f141dd8c6f15f60e7477348ef8c2e1f043e28ca516a20e7c921836311dd490e3e087c5194a2f1c1e08d7315ba492463348ef8776088c60e820b1ca515762ae88ef248523c63b7855b11e21902921c7c10f86357c69785a91ad548fe1e08bc69e6300cc12048ef9a0e289c34387c10aba2b743848591012234bc07b87c10f86357c35b84cb0b5e33822aeca270e121a1c68387c30d6e1ab42ae85910b1223bc7964ecd91ca39d64a6881e91df23bc2e785d11526490c67948ef955234d404885d301e213dc67e455d8f8615746a88aa91d99157651387a70e1219cc343865d1542181c68387c10f6a1d0c39b86b70d5a1f147988c991ace1b5c3b4855d0b1a05c469e8d230b9e14c43aa83c30fbe258c4b089391292248449f86430e560894164834d18b1157655c809101e215742e884f71a01157664c83c317722d143b486d70af620243ef8225045a258462c8949069a0d2447781351cea157469e4f3195923b3276fc5a919053b366838a270e121a1c6a18f1f0bda391a73ac58d0b260f6c738c1510699350e0bd8bd781f60242564c5a91501289e5508d070e7e1cdc356872f0e1e1c343d58ac904da03fc5138d430122458c02c865517ae2b4a733c51f149216bc5404a27944e350e02280471e62399c30c8f02944f03fc39787370f5609b415a8ac90122458c356873f0e6e195402c874f0d7a1cbc3d583530f821ed43e28bd7144e2b641d083c307e2475c3e44bd79e623a1c31f8f0e961f08b473a4aa19a0e1cfc39b86ad0e5e2a845eb8b0f0cf61c3c38686310f5609b407f80470122458c6a187c51dce0eb41d089769a871ab439f87370caa01643e28ad31456350c1cf89909a873b7c738863f1d99341e39b86ad0e5e1a143868cf188fe1ea2664c0fd01212c3e55087c519923b9c1d683a1161d332655087c5193e2d24637c39f1dcd2f5e55087370f8a1cbc5648ee717ae1eb475f817b07d6391a5ebc67b06d62f5c64f839d18292f5e1b5867b07560e845eb4ac98e6e1cbc3d4817d0f552a8639b872f18de1eb45508ac902f6391a564caa10e5e1cdc63787ab0d0a1a1c6a18ac91c8e33c435b86ad0e263c7c91f80fb012245740298f0f09ea371c26c8a5c95431cbc39b8c6f0f5619cc34286870f5a350c56487c30d5a3afc55092470e263c7c66485891a0d332691f86b70d5a3324048915d00a62b0c5468f0f09ea10dc52e4cc981ee367c78f87c30d6e132c25a8cc90b6232da928c5ed1e3d493e40f894d1085491e38483ef1d5148ee0268843027134ce2e28d3299e31f0c92387c30b6216dc91d8a9e95432a84397873718de1eac33986850f5a350c56487c300fe01dc2c8858d02e205dc7058de9249e33c4287842d1e061524923d2470b5a345a678c7c308ae3cb47878cf10ab234ca927c7c31e3e341e2f68d4d0b62347a550c7370e5e31bc3d68d4315921f0c3e08d59154216442d68d6495431cbc39b8c6f0f56350c3e08ebf0d0a1a1c35b86ad24620fbc754870901e23c7c6e38d071e592a7e5508a9f012133c62e785d119e149365568aaf0121341e27b84dd1a0d492611687c10f8a0f6c924524b90ce204a924c2451ce948ee3e185230a4e333c2d98d4c98df48ec3d38f291a862b243568c6f0e264924723924b0f8649342d69246a49b1f0c68b524b8a8a06d46f452498d5a1c4c79487c3249217ac2d885bb1a9a147c6644817902e049449b883aa30f161c038918711f5492635687131e521f0c2f592479a2e347c2d9851f196d31be91d87a71e52350c3848c6f036e06e472386051bd217ac2a28d1e98df)) (q (ReplayFast.packedGroup 6 0x11c51d8ac70c3a26f40408073018a19cc00e824115a21cb439a875f0f3a29f44f68415148e1f74506822d06aa41523eec9ed0aba26f440a808100e60314339801d04822b440238a3b158e181c02083490fba132424a8aa70a5e0f4c5308279145129861e983d914522b6c3de839d058e1da48a3496ba28a1caa442cf35010201cc0628673003a09044de8ad1008e418c1168a0d10530d6441447dd8a3e1f741ec8ada86b3010c02282cf06b120561e48de90eea2b6a330c95d11090d661b18312818b03140228f471cc90ace1258e828413498c03840c5808e28ec56382b30ebe29f454882091e0627b41ac89bd102a0104022804701be03640628f431e82298420a8660902b0204039801d04822b4400f8083102a1054523854914da3afc2294815810201cc00e824115a22ad44b58041003e011402380831e823bcc04a8453102a13440644f2980e2498c05c46618a1e291a1acc9bd1e8e3ca44c7420995222b44159875f13da29f40238a3b158e010c022866104123e5c8208547208a1e7c1ac90329e8f0acc79ac75f105327b40238a3b10522b1a794c07d003201cc0228081056e0b043878f6b0dce0352781c82913d93bce0228047204a410431f903e9d7f1b9c287870c9bd30ef41e48adb0fc71b943f148298416263a40ac043008200dc0228047105a20a44a3894b102a207403881211e6a3e4c20a80b2956b0114023865f08264102548c2b314fa1cb40238a3b158e01fc041855d0dc6194c3868de90a1e145422791ed148e2ad4548859315b610542e4857d21dd37a66f48a0d05661cb470586e30e1a194c399807d00e6007c041855d08a23afc29491ed0fba2b6a75fc5890f620cdc2b94de98566011c51d8de9158d391e02280472042414c30c90509c171b8c32a4de986321d7c4f6807f008a011c040835506da42bc81a861921510ace2ae82b315b6367e3ba91ec9a0f450445e4cd78c0e011402390290c86186483144df84ea0ab2159c2b314c21b9c38685150a1e291c55a85b514f90ace15985cb0ba62ad454887790b121ea2159c04714762b1c03e8081131e0acc56886e305821c3a159c6c100321344039807d01aa26f400e80810c761da41208cd7056628343bd84df0f560ea41b189ec8567020c00f84d100e618ec229876904ea1b743dc8041008a0f4411682b3233a0a1c1448f4699af1da44de86dd0736137c506822d1011137e3dc877b0f560d4c88842b38ed21b743dc83d1045a3da481384df056529b602180451f2e3e5431f8f909477183c66b47dd956a143c53085cb09fa011c51d84850d5e1acc3ee8a6d158e335e3ae867b0c6129b656887690c0e26f41e4898f0d82445a470c07d01020b023eec6dd0f7219cc3bb8653085e138c470891512ca1f7251dc041008e13323eec7dd079226f22aec55d0082011c35b84cd0f8628ec5368aa70b5e29f2536c7c30b7629b2550c939123528ee5238a3b0b6229b651985b314d91fee02587fa944f0f3c77646418dae190247cc947102a01c242fc8eb03da22ec42f48f18a121ed666b80708abb37a439787371a0e289c34386ad1de61c4c550855d11e249dc339865d0f6a1d0c72388f90f4e367c04881771e06382c75f4f0f80e2492c1064f038e9e1af430383130622081c1cd86210f9224644a489549c171f141dd8e0a9b3f3afc0b28f1f01d203dc0788d9f1b8e025402580c91052252c42a925103d9382e1f58ee691f33c7c397873724ee391c07487ad1e5211ac0b385ef0a12239c4718947129623e441485870b0a1534705845507fa150c7814e0b9e1e01442ab8e0b02de024407b80f11b3e371c04a80c89bd31cbc39b8d07144e1a1c3568ef30e262a842ae88f124ee19cc2688f1f1c8e03a493e87ad1e5211ac0b385ef24fe115c9388f0f01e20144048917502de37a493a8e0aa4ff3c7c794846b09a21d0439b854d0b0a23e44a388e70a1649fc938857501e24a060b78090a4ff128c2299185005a3c0c2588d9f01ee030293ecf1f24fa163404880f11b8e1374796527d9e3e134422b8f0f09ae3cb293dc56703c5490e9218584a4f30d9c04852779a862f5c3d652758206155c2c2813924c323d4420c94b10813a1e2c8809097af05e45eb48f18d5a19cc32e86070d6e014c02c84f511e21e9c743927124c124f64a9893d0e5549c678f8f0f09b2371a930c74100aa016439b857514ae3ca42ab8f0e9d0f015470548f18d6e014c356805909ea015c02a87c30f821d0c39b872f0f5a0d344788e0b1d0e0c8c75f4e8780ae3a1a478c57b1426280c50589fd0dae17449308589140214c421b88f0a4c316b4502523389b2155c52b4ef3944e341c93087370e5e48cc3d687090d0e3aa4938809102f20d9c7798e46902f205c038527383da48de91b88449de71f043e283db07ce3bca938cf291d521d0439b805500a6015c02c8e0b1b8e3a1c7878575053e155c4d6526fa4ce0494936c8f7106f253441b526b8b62354a930cd071542289c91980f901fa149c2919260a4d316cc66a526788ce161a930c6171e52391c9308d9ea4cb01c405892639cea204a930c42d1e06150c25b85eb196948ce38487a7246603f475f92611d5148fe2d6923ea4671e9c38486871d7e3aa4919809102f649861f78e46a4bb34542dd8cc6a47f16cc2d88cb4a467014c02b80550e6e1d0c1a68ebf1d52) (q (ReplayFast.packedGroup 6 0xa4a890c2d707a615da877c7bb0f72357a857c7790dce18443399214a15301642b850638c0e18246b6505fa15a0fbc80f50538ed21dac6a350519efe0a7c8304f4786ce3d1a7b4cf690b9617246794f699a02174c69e46318eba44c4318414982923da23d9d0430f65411636f86d71785410e2e585c519f91ece68085d11aa11ec63d8872d0f6540fe24e80d3015540d623a847b08113a1e2c78e86a05305c40b787aca04b1ea43d5902382fa0db27cac6e7092213da7b4c58d0ae13d1e1b280909e871dec34383650f553d0603c8025043d3cd602a805706a13bce373850f0e25394e37385190e25391e3bd8367028a0d2a6cfc6e70d0a144c3864a7d84ee0f348cc88b7916e231453e495b8c121b6c3b8895a944b1d3c13c8923879e248a4adc22d0c85248e36f88ad8f6e3d02407c80f1159248639985630f59227e3038917111e1884177865d06a61eaa445c74f0d7a1f263db87c89103184444547e3912a1f6649c88808d3f0f1c34f4285a0723e9c17490a0847f0104023851f099d031606280471476157411f82850fb21ce4308889f12421f8c7298f031de1248639c91ed07b5227e1ac8f4312451f66142823f0e7218440628047147615743ec8f9523da394a3ecc0c50ea60a1411f87390c22011c51d855d07561f644d989b70d7a3cd481289c28fb308fc14282e3018a0eac1dd86ab00fa010c02380811d8e37643ec82c10e1e3a343d382b71daa151c4be4285847e1ce430880c50aba0a1444f895b1242335c4cb495b87360eb4820896e924301cc04091bd0c2240cc4908e85045a0ecc4f449218c2239bc820822d13d1227e0238a3b06b23d1c4f0899713d227c435e874f0792408a142c23f0c2203140238a3b0aba0a147b48739008e28ec308903f113d1f6602180451bb239441748eac850b03141d58753047e1ce435a87470c22011c51d855d1e8e0a143ec83bd07920e644d989b70d7a3bca3ecc3d31de10a1656589c300fa011404082c11326082c15b8e4a847f03140238a3b0aba0a146cf89210faa01cc00e80811e063d0c1ac823f07b6222c83087d9136626744db86bd0e9e0e846f447d98fb20e84512822d13ed1f6636f87b71c8e1db411687d91582256c35e91e09e873c0c3db89e1132e272c35e874f0dbe0e847a14cd7876641024e3c6e70e1d24866cf8047147601cc00e8081205208fc4458921078e0f244cc492180e6020400e823f124226cc4db89970d7a1d3c820839b1bd124863db8043008a24844f48a090ebe0b44820876d06260e6c1a991111315248636f87692382258c49c8921138e41041cd9034938f27844e3822d19ad410602180450ebe44ea81ad1c112c624e449087690dbe391c1168cd720ba0ecc4f04e47940e1d3c723502980fa02041ac902913d20b047c850299b3e0d644cb83c9008e28ec4f0874f0d7a408e6f483ad12dd367e81a807301020074814823f1116011c51d8d9f1ca701cc040801d047e01140238a1113862b2c56a83db145a0f1430386db0ee208b482f9023074209e430c920d1ca6190a81ad0350eea40fe1eb87e2a067010c0229033138d40d6021804513e240ce3af8a60a0531dec1ac8923a04a27c2142c0c5008e28ec039801d01020a1411f888b1ed2248a813d10f07e53e563ea807f05c602041b683db0ea60eac7818e4706aa429a7b4c07f05c602041b680730102007411f875307563da44d98999136e1af41e38de89ed30eac3a987b70792391c3b6835522224154116898a9c8f281c50486bd1bd1248e0398081003a0a1411f888b008e28ec2ae8d9f113f01fc171808106da01cc00e823f1422270c5658ad5078a0b141aa86070db61dc41168e470652197444f8643118a248a4c2c279241924d613c9120911719cc3bb8e0a850b222c0628753008e28ec03e808105823e4414289b3130a2b041d583c90d3f1b146f442858d7a3e5410583af0c0e01f404082c10ea61edc0208045008e1f248218f45205e255c14282b7127226dc49a86d70d3e12dc24284cd1341222e2ae877b23da011c51d8acb05c6031403e80450102157430386bd1ed20b041dd8f9111153da63bd807d008a02047a389c305823da2812c3d90fc5222e44583af041640e2445c01d00320a0c3db899312e625b44c586e5074209e416383c10db61aec1bc848511153e5e37385150e253e563a9896d13160eac1e48de89f2319cc7b5c6e30e1d3da64c982b7041640ba7a3c3d50fc53d0e13c8f418f92464c90948df9272237a79acde91e070f241e1899c9de70b5c0408073003a18ec12087b70ed21b5c6f487c90792253c4ae8577034a256c4d589af0b9e1f5a75fc959101a0fc26f4c7b723861f2255ac54724dd247e105891e9113082c4444aa785c21d2a548c9ed06b31d7c1ac4a7d92ce4702536d21d148d298616883b30629247e36086070eae0ea416283550c42246e177891b1272225230ec277073e4832062c61d010201cc0628673003a09044de8ad1008a247c4f6875f06b228341169028923f011c51d8ac7018a19744de861d131e22263ab86070d820adc13a83a90c420a4c40ac919129221fa30ec0c50ce62b444de86db0cba011c51d8ac70c0e157440a861d141a1dc41168643123e2524444898f09bf0adc26f4a47858a0d5419448858d621c4a414c2b7131d1876442861d10511f768c888b28c3b) (ReplayFast.packedGroup 6 0x44fa968c25723e90dee163839d06f54b3e3aa893ea59b49842c152bd8ef64af2965c76b0fb54b261aa82c506554b1e1b192bea57b1d7c95e52c58dd61e0c2278652a587082c3ab86208d3b1a741c052c18dbe477295fc2cf22d54af61b187aca5770b3c1b1830ea5731d943a552b781c202e295ac20b05dd45e61d99178a54b0ecc952513f875644fa959d1c50d754ac69098396a51b1bac94652af8eca44e2942c75d25094ab604e8034a5571ddc32d52a9845a0ab2953d1a312b54a96168839297af1b845eb52a385020e52950c8f91059475629691d4a53f0b241bd4897912e1caa94ec26304894a6e15b83f0a5330b441885297906e204294ac6d108514a4e0cd91b8a267066c8995291873e09dc1be47b58f6a141a947c4950b3d4a163bb9284a51b113c278528b88021092944c6c5075a1f22943c759127d4a16337927f8ca6196435091bf24fe462a48ec91d0f914a0e0ff821aa4ff07ec319527d87fa1142431c8f310c549d6132918aa4e31ea43af836ca4df105c4688070a4c71b3c3b087ca8c631a04318513d8eb644f292fc3b3072d4906136836ca45f204c43b822ea217094447c505fa0be425a35fc6bf221548ae3fe882aa40704ec4208800a3df1a9c3e551718a1a124427851498da61f4289ec6d30f95446e1338222a22314d42cf510b882a187a884c27907013ca63ba8d378dda1f825ebc275123113ce35784f292bb0ff422a489f8eae227a478c05111e1254e01c8f28900f0f3c403494d8a4a497a4a5c7c32211252602291708d1b1a348a449478f724442318c60f0c612516074924092871dbc90148098dbe20224a0c059223524ee3e2910a89cb182427249398f0e44f2490c73b124124d63de8934926f013469b46418c121902497c26d17ad24ae3de922e925300f4915431782de0c5a489c7b912250df63de837c8c3f181c30f41238076048a107c03d041d084601e8210841b00f41064419807e106220bc03f082d106e01f841a816b00e405a40b7807202da058c039016102ce01c80b2817300e405c413b809a04ea09cc04d027104fe026813e827b013409e4137809a04da093c03b024d031e02580c68193012c06440cd80960332065c04b019508c602782308467013c119422f809e08ba11bc04f046d04ae01d812a883b00fc20e4235809e08d2094c03b0251049601d81248877014421d443d80a210f221cc051087111060288440887f014421f47db8f721f6a43ec95310f9206e4ae881a9033257440c4017926e005a466c937119921d649b887490d724dc4354823926e208a48ac937125520be49b882e91d324dc47448d9926e23623ffc9470ffd235e4a389289197251c4654873928e21ca422c947108920e64a38838918b251c46b4897918a225a441c8c5110523ce48a88f2923324e48f741f9929207e2449c949112523b64a488ec9223252448c48bb91762442483c8bb120d234645d88d0925b22ec49748ff917623fa475c8bb11d5237645d88dc921f243c49648b9921e22e2446c90f111921de487887690db243c43647fd929a1ff2464c94d1191213e4a6884e8ff3252c3fc490992962422437c94b10dd1cae4a2872a90c7250c395486192821caa40dc93b0e5507e643181f8903321840fc4071903601c2409c81900e1204640980709003204403840179002005a401c803002d1ffe3ff80168ffb1ff400b490192be254c480859aa3b71ee48ed43798f7a0de21c0c7bd07010dee3de837a86ff1ef41bf47df8f721f7a2cdc7bb0b35188630386208c47181c311440380b2100a81ac6132069382e3088e0a9f2b143c7ca4ef38d9a3bca11fc6cd047d15763df855ca45b016491651d98f8247628f6c7c123d947ae3e091eaa4a3097c8c551bf8c1e46fa8c6c0432319461602c9184a3631b748d851198f8644620c5c7c3031545e63e29178a2db097c8b6515f84ca457a8b2c0f922c9090602b82408487015c121424780ae091a22ac05908a9116602c845888a70164229445180b2114222bc05908ad441e02c91068fcb1f043f247e78f821f9a3f0c7c10fc11fa63e087e8a20b1f04882424580ae091210ec0450439168e3e185a28b431f0c2d043998f8a0e622cfc7c30b3d16963e185a48f9f1efc3e742058c2a0812204c6130811035602980d48cb7184432d415380aa054a060c041018104ce02181328c67183c31946378c1e18da32cc6110cb1195e30886568cab184432a46538c22194a10dc0450435088e0228222843f011410f4221808a0882213c047084d109602384248857011c2154429808e10a2216c04708590e463e2839087271f141c943958f8a0e521cbc7c5072d44a63db91288c6b183c31a46398c1e18e23e9c7bf0fa51f463df87d08f9b1efc3e647cb8f7e1f2a877c7b721dd3d060228f4094771b2451d52078f86481a8dec0572379444e02391129e8b0a2c1438f448ff31fe400b48f188be23c2925c0a90d75487622a8613080a1d2a90ac74b0236470a909c6b5050209fc3a591e18a6e14e401a51c38d6a470a55ac163007e2ad28e1c6b3015646ca8ced04920ce0c8c7dd5193a01640c685083ef20fd4086014853e923f07140df809f0181190e1aa891f041640c431f902089cb1b5c321440389ca100c22951478e621ce43d450258eba183c31987ab04d240928a2c75d0cf61ea2898c6c10416)))) (q (q (ReplayFast.packedGroup 6 0x1d8c0938a7f107620fc46688ff082e16e42bf54018ca21d7c8c653ff87fa10a29fdc0511f0629d42b38f871f1215340278f71088e11dc239847122aa3e2c7c28f811eda178c30c854327e7002402e805f0afe106c6e3c8cd11f529d6328804f1ee201447c1915f1f16371c7c393f3011a023c0a9802f021229d412153f39b8e3e1c0288f83009e3dc48af8f8b27e6500c0a953f38ca201447c18031005e042422a8a759ebe01447c1804f1ee2193c396875f22261d749f98f811eda151c30c8a749b8f01447c1804f1ee2457c7c5865102e2054c084875f22261e7c3ae8f5f1f023ddc8c189e39eda0ba430c89e28ca3013c7b880511f06371c6e293fb02e2159c23a93ff02a600c49d0865108a94ffe02a8345067e0cdc3d5864d24394fee9ff8f67009e3dc40288f8328024fec0278f7100a23e0c6e38dc5280e00c40178113048650240478454a80f05b40278f7100a23e0c6e38dc502a650240e782031efe090c13082631eea0f8c7bb5401809e50047b853ff80a23e0c6e38dc5280e50249ff80511f06013c9fd8f70a81315ac2b6874aa80f013c7b8940700a23e0c19f820327f6090aa03c26104c63dd41f78f76a80b215c41b8122a7ff013c7b880511f0650048af93ff280705bc3d85401868a0cdc3d653ff82a6457c01787b127fb098c12153fb8c9a19443d4518d82d646329fcc1fb04354fde1539048a7eb0984137865896bf1d4c3a78b5ea7e7087c8c1826b0ca94fc616e827f072149d632d92750ca54fbe07b80ff09914fb63c687990e954fae38186f70d754fa602a805303c94f9e0d285a727c54f9624a85a2a7c706948f983988b4f1d242d353e1805e087a9e5c8811f224f7c13093caa7bf1b8c339870ca7bb20bc42953db8b36240c4b291b0912f24743eb47178416225a38ac7170d421c524a1c60912854f6616287731035169e2d284a10b4d4f5e40287c8a7ab47240d286b907314f4e90f896723554c760d2931ca7a309041a453cf878e46aa9e6c26705814f2e07f82c0a79346ac34b837886ef1a641bb893ca3d71b948f548619232218244bd317058a225a9e3c42d210d4f161358222a78711f421653c1878609dc99053bf8cde1eba46fc4372362174c4b188df09c5341e68383f0a77b0b3c3a553bb84ee0de29dcc7850e954ede28691faa76b44348d553b385aa04bc18853b18e761eba8bbc77b06c645da9d7c753074a1f229d6c1770b254ea69d493ad164e16b459653ad8b5216dc5a053ab8d0e031404853a996522cec2d88b44a6cf044c08a878ea5cf4d9c212478f8f361e3c3a54143805e00a40a192e6a74f0a9c11753a582de1e9c3cf87930caa0cdc9d1c15327430454089874aa73f10e4419c8dd10654e769c58800899f151c0818126898f133c35384c690bf03a442f8504a7370b4c16c836ca7330b7413f8396a72f11741fc812526f6105a9cac63f04614e4e07684bf09d614a29c8c85903d94e3e192863f04654e3631f8231087e237443c538b908204da312c03901ca200225ec625097a109a9c4c6490aca1152378c6fb0de21aea9c3c30302653f463b2863889f3237442544f389e613e2446c051009a3f42374c6e90fd10afe409888d057d4e161e483c1078a309a9b4d36910c949c6240847f011e02349385383811e022c2c95381826e0044117537f832616829bec6a10d5e132a9bdc8d1107d4de645e83f28ff702643fd537788c623e29bac3ab0f914dce1679314915f1e1c0a888af0aed4dc63b187d2a6df12ec26086ba869f095401e804d02b647d21a3c34f0e7a0d1a9b6c1630206155c09d536b80ca019c1ae536990de08c2985c0ed26154d9e2c9850d08a14d9608b874aa6c703cc9b0c4eb01a94d7e0818124a6bb07fc10f430b84d600bc8bd830b26b718ac10f53598eba18ca198c33b06621d2a9abc86d10494d563168428a6a704140925351905e24329a7c0a701a94d363378426a69719b4229534990864d1e41b8124a68b165c9965343801602ca9a0c103267f049441a933d908224da99dc211267308cc4378864a66f21b441e5335864607dc119533387fa25743378428a653025499453319cea20aa96ac12325aa04e2997c3fd08494ca6064932910554cb6083818702722114428532b8c5210a2994ce7501654c9e0c3884d10394846886914124214c9645f88bd224a443490853238e8e1ce41a647218e421c9c990d1ab263f449c1bc531d8936169298dc267043d4c66134821ca62f0b141aa82eea62b1dec1a4531382b24bf4083882d108a04e28fcc04723f14c3e3e28af10f8a1efc987931197b20e7c57d530f8f8a1efc986c3a9073a2c42985c09d01814c269848d210b5a3462984c5b70b62353a983c5310a5a346a982cb0d075a3262981c5c90b9e35324b5c96b12694c063928378a5ff041c09b52fd813203227c9c03b007e00f47c952fb88d63c6297cc26d25c14bde7838e7f0c7e3c9297ac54502494bce07b9238a5e321b440952ef9026243c33552ed9e2e155470052eb8d8a1d443e452e99176212a973d1e10ae54b963b491c123461902971c73d0e9215ca157c279055d2576238895c9a7307dc1064c078ea6301a699cd451a6634e2970c0f105812bc61d683a107562bc296fc0470082132296ec26d25b7022416052d98dd608f432d52d782464b5641b8842a5a71b7c3ef513fa3ae) (q (ReplayFast.packedGroup 6 0x41caa8ec47708a90be67488e8d05b654743a5802f04920be43ae821eaa3b0c64087951d1f31548683c87a520fd547603587911f76040409b8843106e54741718122aa3b0924017821aaa331e447dd810126911e461248e8d1d221e44a8e9067066e0cec8248251049641f4a8c902caa3b1e44a8e8e8d1d22093c12a825d209240b483e83452a411e46124952520ce05bc3c8836caa4f008c00d847919915496124802f049e548e8c59048aa4352bc9d0551f8f3e4e82a8ec1090f22044c8b54791aa3e41f43c882491d1a3a44a8e83370f0a4124a8c824b205954763c881151d1a3a44a90904904965474816552182de547c83e87910212044c1248e8d1d22192ca8c915aaa3f1e4408a8e8d1d22095c12e902d20ce54763bb82f88f230924017879120fa094412e904928de419a3c8ce8d1d221e443af93a0aa3717bca4c47918212044c39687910621546608a802f27420be49ad551784864122a8ac42520e5544e1fe8471084953ee83b94fb20e9544625f8528aa1f11ec2c9535181be13742ef859701924d442eb550d83523f62a85c0f51e9203bc7b9809501fa41dc0d395051fb220740839509909a061aa83c0e5096202caa82c1b3034e3d247ec80e5096a540e04b80b2a9c7057ca7155018efe52e2a7fc45f087153f60ac9273027151de1388090a693055c9a49476a9f712b49cb54f9866e53de131836ca9eb036425884dd265153ce23d8090a9e30254a77c0d9019153b633d94eb8d921c3aa74c7ed23b1539e3d387a12325539623a8450a9c7040ca4c54e1895a105aa6fc3f929bb156421c54db84d645723f3c7810fc91bb637687e6a6ef01449bb54d98036008c04843058032008404842f9860a0be43a554d788be135c282432d896e02ca17bc085010e0cb417b836ca9ab11fc07e8528a9a71de43bb8454a4df01441fc926ea9a30be410f430782660bec183874a9d0f145c74354cf8dd61952051c15f26a5028605080a30d7553363168426a9971374064535588fa4d52a64c2a7018d4fe612f93f8a98f136406454c5810e023c060802d0849205e01d8816a98700ec0b1846b102d53061fc863f087552fe02080f5012152f69968187297701944298823016552e637687e8a96f0e741e08934a4bb0f0c13b9210a47f1db41e38355247a46aa8bed23f22fa49742db85b9196548fe91f917c89db13b427786baa96b0414a59c549272d52c62ab8138897703e425d80a301814d5e05b93571a710a6608282e9024502d614480b485230a443488298a95f18ac8c154ad809e118c31f881310ee08caa55c03d02ba013423792d0a95305640839273026d529e0b18545294b0494936857ea94700b406a51438112450aa50c24b03ee0842a4fc27104d218ca9a0c15726815276294949b8d9a1332a4cc1ed22fe04928a6c0ff2299525e01f846723e9525604c80c6a92752241f28ec2a923374431f8ddea91f0f9c1f08e8ca91b186468f548ba9163a341f78eaca9170fac1f68e88a9130fac1f08eaea90f02948d9548581b64c4aa41c3632815520602a80572645518e0c791b29bab518c7268ead05d63752a3fc0db1b7551f66e681631c7951ee1738161024551e60ab9477820604daa3ac7390e8e07440e68350a8c31864728545da8ba3bfc2328f18856751841598e62a8e70bac69c547182ce057c6f1546f866e090aa36c83b024951ae0709469812e02c298dc60f0c2a4c6aa33c0eb01ba36eaa32c2eb17e9518ea318dd905ca373aa31c2e705d23942a30c25704a23922a2fc03f007a395aa2ec46d08d23bda787c1f71e1d516e07080e91b29516601d803f1bb9515e181940aa8ab3c642f78f24a8a7013c0258daaa8a3027406a544fa89e3a841268e82a89f096c1288e68a89b211c09c544b9bbe155c6e45449820a2ad2671c4d70aa2338aa23c0b1288b207c0f6540b8c1e1854a055443a282223aa20c4eb08a550fe30c8e34a87b056409c543b919a211aa1cc051009a37f2a1bc7390e8a15caa1ac54917e950ce06884f6a83750c4a0d8e3ca86317b42f58f10a85f183c30a826b043d50b678085471e4d50ae71a85471c7950a6307861308515096a128e28a84f243c40954258c7e38daa11c0f90e2529b6892837892b71dc41e2895b045a29b2a10cf271e3a17bc722541f88f2109aa0ec3231bd9506e2f48e38a7e7010c9f9541988f210a2a0bc3cf116e24d2a0ac1cd0695504e75d83ef1d41504672686191d61503e07c8528a81b1a143864cf18e721cc42408cf0a81709a410f4f318faa33bc79854079c5a389c1748dcca807391475e83ef1d4950067848f210aae38129fdc26104814fce085809f236529d63b087d293c7173c2e28c8893af321c2e48c8e8ca30db418c92cd02750b8602686511ec5080e10182e092d305c42b381528ca319443af804f1ee225a419b8f770ca201447c1918d1ebe275c7c391130eba1e6c7c0918313c63e2a4ebd18d1ebe013c7b88969066e3ddc32889d70a8e29d47c049d7809e3dc44eb82e91eda1d748c14a758ca201448898f8292d319440288f8312d2444c7c04969a8023d7c9fd80511f0629d42b38f871f121534328804f1ee2151c4b4940313ae501c9f9861723063db430c82e91f161e747bb540780aa17942f18f671f0a05b407e809122c6097c7bb82e91ed9500e2a3854d0012001c02e805f05c6) (ReplayFast.packedGroup 6 0x530e41692fd09c241ea811cf99269a41dc23f85810202008c00d802f2046035ca968091026e05f44219067106e048c17182e9043640b2811cf99028641f423180510b0200ec17c9022a69b3a34748934d1f7652fe83f94b38f2e1e2c9d0534d80a2050c83e84631f3200ec2c082f91b8e3fac07490239002210408081370632014417c814320fa118c2c08f99007647d441d810102460b8c1aa902320cd371e2c0814320fa3e6417c8023003605ec28b907708da371c7dd804d269a41d4a5994bf01223d2406b80ef0c4a3dcc92384d9012a0322a59c10108f641cc25694b2a69b371c7dd804d028641f428b907708da05ec2c082f90046006c23a94bf01223d2406b80ef0c4a3dcc9238095299641ea6e3c17b0046006c6e3907508ea159c04881f50b25371e0888fd9028641f428b907702f616047cc803b05f2008c00d80311b8e41cc23d94bf01223d2406b809726ee2084059916f894610926e3c1111fb218ae25694b48b033e640ab816302c23eec83c841d20cd145e23f916e883b3a34748834f8f26547a0a1cf990046050c1a7815f02c63fac20e9078899f155483d434f82863e641a784cf0046145a1a7c14300460d3c83c8517883a539a1a7c1011f32049441f88ff028600c41a7907308fa0c2c2c3858108c211ac2a6907520ee547425f934c869f3e640808125107e23fc933830b8bba41ea0a1c1430f2a41fa0a1cf992a363d241858f990202008c00d8031024a0d3c06b80e101ca03647f590771ee612048b7809120f205b4315907509d6145c0a1462baa5e3eea0a1c023003600c4275814308a10d3e7a4830b02023e641a782f90062205c22d8dc7094618ac23395148c573e647a4830b1b8e128c1a7810105f2205c22d8125106a210401890792a2a116c0188e8d1d221174232907520ee4e248b793a11fd63eec3d3862a8823128c22d86170822109c8394dc7869e0404092883b10463a3474880b3012e02547ec8f730222046408b8fbb0e96371c9dcc78f20f1371e08082f9102e116c0928031298654bc83b907509d6145e324845286173e6418584cf8a8a41e21a7c04d27723eea185c30b205a3e647468e91069e4d9c7dd434f89060be4080802f026a055c3d387a120ce0ba4091883b107a22a41ae83192a5a46748c98791069e45bc83a845f20ed1076241940486173e641858fbb083a00c47468e9126aa133c839441d9f320c2c7dd951b2772145c7f5816d083a0be408080230036371c40b907301ae02448ae848129f5546e0b1816120f21e9c83353b9805e00c4028804f277241d4824814f08ee193422a534b80a2205a28bc0312a4a0c2c7dd80230036145c9a59077090205060a08090a773014402790750f2241229a5cf9926c24d2c83c536181d2057c08093608a2f3e641858fbb02be107408080d70a2e41dc9a5907926c3151ca8d534b86164ae67dd8e8d1d224d9a28bc0d702be0be40808e8d1d2203cc7b9804b102e133e2a3936720f110761858fbb0062116c9dc90751b8e41cc233846520f241dc0b8856729b2103e22885170b250c2e7cc810100520c2c83a84771b8e41cc20e846708ca41e483b907b22de3fac20784cf02ae119c83c801b020200c4232907720f611dc8b78feb081e45749b08847105e4e24034802f1d1a3a449a584d125fa3f6408c811704364ae410e534b88ee00bc018934b0439103e232907700d2055c07980f91ee63d2404a840f10ae20ac42181ed0192171ca1e440f80d239d441b80b3081e04928b7c17b01fa536220ec02f083a1e9c10d821d05aa45ba9b0c17b1fd605f4315c101026a50f409b854d0632457c8ce441d805e41e420e821a899f4d847b9441daa5618ac30b8f99061641d46e390730a8e055c026803b05f200a400d82e305aa133c188883b119a47d420e80d70946457406081791e9203847f5552b861641d46e390731f32055c026803b05f200bc10f82e305aa133c41d91f522d6006c06b915d005e0dac10f430b9f3200c49dc830b20f254940ab8101005e0fe42a3952f099e0b8c10f8617083654ac463552f820220d4a95c84129610c2e9dc830b063204d401787a72a5554b618c81350046006c01780d7012205f4a95d18b23394ee622e8dc720e50c2e7cc815700760c2c83c93b92a47156483d543b8a92106a9dcc483009a0be40808023003604ec42391f501ae02440bd8feb01d241dc382907ea6db13e421e4dc780624d52185c02f006254949b68843106e055ca1d84cf0c2e0b8c10f42f985f2419c12e907d04aa40b4127904904923a3474893b9021e0c2c3968dc6aa33008c00d80ed025a02429dcc2f920ce093c8248249005e4ee4120543b8a8e0fe49b6943b08354ee617c906704aa40b412e907d005e09249dc866f043d50160bd94bea7730be416a916a9b8f00bc8c5824105b64ee22c1c583268e23da3cecdc70afd0be617c87a320fd1e46326824285f30be4124802f20fa0944a914629a80a07b219cc5e520f50be60148023003600bc0188e8d1d220b6c17c902d0496095c824907d067218a4326951d23c21e743a54651898a45f2314c2f9205a092c824833904ae41f418c87911f7601bc035824902023a34748907506ce0d8c3ce87a722f641e47cc85570ca2151c83980311d1a3a4423e84290c5245ec7cc85452a3154a623e842885f31dec17c5525a6aa))) (q (ReplayFast.packedGroup 6 0x15342288e870b250ce604c80db02b24c4c99685c329f904360a0840f1fd604b47b9800902123eec0858fd9021a41d406d8159020200c42f581ed29fa21542a6924708a2134497e410d881e3fac0968f7301b6001483b800902123eec0ac804d05f20404a588461108e47d4a4b803920e63d2407c810c8283103c7f5812d1ee6036c0029077001204247dd8159009a0be4080847308fe11e483a907920e652c4a4b8846825b001483b800901e60434839814320f2119c0968f490672210c464936120ea0fe4a8c8481028241f29b0c4732a310ce6004800520ee03cc0a1907902123eec2078feb02b204042678138825b00240029077028641e40848fbb081e3fac0ac80e1025a0ce40f641438046006c0bb847f012104b60869073007e00240848fbb081e3fac0ac804d05f2216442d88f9292e116c83c817729b104360029077001211e409694d8800b103c7f5800902123eec0858fd9021e043417c8101006203a481193891e92542c01f9073000a03b40a190790bde133ca7e41438046006c0bb94f2800b542c00293b920fa00c4004810d021e408c2078feb01d204247dd815902163f64080802f1ee64d8483a94fb09b220b446288450876050c09b5361aa1600fc839803108e21094a85803f20e611c4080800902123eec2078feb00620434087902301d2056425185ed10be4d84a7e550b80620024086810f2046103c7f580e902123eec0ac810b1fb2013417c8101100247d4923884110b604e42a6950b20ea54c47b992fd09a2114423a952b20f154c600481091f76103c7f58159009a00c4086810f204603a417c88012a1641d4080810b1fb24e247a48023003603b4a98907902ee54d623a8090aa630be400481091f76103c7f58031021a043c8118159009a03a48fa885b2a5717bc0f6550b801204247dd8101081e3fac0ac88412a4604e2a7dc099298d4ee60188009021a043c811840f1fd603a40848fbb02b2013417c81011d1a3a44a858801108253ec83a94b12771542e018803f007a41cc9aa902ca9f711dc08082f90012042c7ec81091f76103c7f58031021a043c81193891e9203a40ac8023005e491c420813702720c642a6879108a24674268917525fa03b47b9502388b611b422f907d204641d29c4c097007203a40ac804d100247d4408884d10b639d40c381ed265716ac05950239d1a3a44232846b20e64cac83c440f801205cc207902329b14cae99593890e954d86268854d08a1408e0858fd902123eeca8588638b2e41ea207c40f20ee0024017845b204641e4241847508f641f483a907307f204bc0d995051e92208425a88cb10c610629a5c7930f3e45ea811c40f20ee00240848fbb099e04247dd815d0b03040409c88431cea5412207c00902e604247dd80230036145c07e952720f20244839815d08b61204239907d20ea155c1fc840f118e05062a18140881f00240848fbb020200bc4698841087a04ec0a1c31920450506004802f0836185c30c902d025e087a004c2f90202008c00d8f99028641f42c0840f20f211bca959361028205b4004907701fa549c048907308e6151c9a59074a9c3128ca8140099f32103c83c85452a5605040b69361028641f4207907908de16047cc82f90202008c00d8817024a01440258009107641d47b988cd01de024423894e120e505069b0840f20f216047cc8feb028241dc2f781010a8a5262a22d44501650506a95811103763e64a959361028641f4207907908de160417c81010046006c07c94fb20e6151c40b805120ea11cc0a05361881e41e47cc854526c241d40a1907d081e41e423785811f320404a988582aa6741d4a98c55120f554b67f581cd1ee54d86a95840f20f23e642a2814d0b023e64080812501ae54ac0a1907d081e41e423785810046006c41f88ff26c241cc238809102da3fac19c8586a6c3103c83c8f99006254b47f5936101b641dc7b9952f88e613ac228552d907e23fca95907b01ae103c83c858102da536423990770bc6499aa95cfbb081e41e42c08f990202133ca92c545267d547e8fa951b91f61612a8bc5811f3211bc08085450b05545646e8070a9f700c4a73c479269b12fc212533da67a2002811c63b0c7e545a6e3c4a30165218e30b8619043e40b2207c14320fa103c83b846d1b8e3fac074902320ea11d42bd85811f3200ec17c803129f6114426888631f7604440b88fd929b2539c7b9804b25424bf2431c0e900760be40808e8f1d16013440091f5102e210441d81230eb24d3409c81370a5a1dcc2ad82c510c54d36074934ca9f703a42b38fbb20f64d362f3934ca9cf03b47f580e91f3200ec17c907b0bce4d347dd811103754d360268663a3ea216c0f6440fa04641d401493631f32371c7f5902320ea00c423a8581028641f401d82f90202008c00d8f730096036c207809102e205f47dd90670b1a1144268866320e611a440091f5108220ec09b83550245198e21284a3097e4ca47a4440f81b611d40808031081e176c2909499084a1524839440f881e3eec07c8f49012a036c025803108ea00ec17c8101269a134422884530a9a18eca1e88491086211c4878e7523ea02cc2088662a69b032441688452286153449b440f810a11d40188567081d408e2c0814320fa3e6401d82f9269a41dc23f90231f7604440b88fd929b2035c07993771ee6) (q (ReplayFast.packedGroup 6 0x41ec2f18125107e23fc2c342a580123eec152907701d2037ca9642a58062001404781410a9a11440048fbb20f6153c2a984550c7604640848f9902260be4080802f09d63dcc152907d055209a412f932b024a1cb441d8311122a088430b86668553050401880091f7641ec2a9854f054a036c7f581111fb20264002808f0a9a1144268811902123e64080902d0552098c83382e9039e049c8388835107a491c45480cd078a4daa154c005011e00c40a0854d29a64caa152c03100123eec0888fd90132016c002808f0282153422a863b08a2134408c81091f3200ec17c81011d1e3a2c7468e9104ca09ac1388649209240b483393a103ee0ba43a68127233a20d441d9073248e21bc3fc886b019a08cc1fd94a105520a9418d861b10c1050608c80091f7604247cc80050202050483a8411083a41f41358271069e40b4833907905d2408c093883f11fe0c2c2bf5023883a41f41a7907900123eec08485451f313d2673a9502883b107483c80091f760424a8b4d118d9218ca5ffc6191a21107632e814120ea00247dd81091f32001404780311d1a3a4420e856720ce114422a94d30dd64e8432a91130eba1d7c12f9073205a18641748bfe882300247dd8113022a0014045808f0062408c83b841120fa11bc234907920e6159c9734411806200247dd81150226408c83b8069023204247cc81111fb200140438101005209941358271209240b483382e9069e41e42a281271076208c43594a10822540c2338f49099e41ca1a7c009257105060048fbb022604547468e91069e11842318140869f00247dd81091f3200141a7904904c6419c12f902d05d204640888fd9011e0be40188299106a20ec469886b20f64d3421c801507f24d84108534d89c24d321a7c34f269b4d347b95361a0e6185c214534d80123eec0e680091f76044408481be869f00247dd81111fb202649a680db1fd6073c83d907109c20a9c1a780cd002a4e7a9a6c0091f7604447ec8051023204247cc803b05f223e4a61434f80a204640048fbb02123e6401d81111fb2001417c834f087e10e431f83f920fa41cc1358271205a419c8ce91f510760a628cec005010e00a406f80d920ee3d24267c4bf01810d3e0048fbb02223f6404c8051023204247cc803b000a023c17c81010062235446987fd10020fe406f80d920e641dc9a68f48823300247dd81091f323a34748816302c241e41a7906680133a34748800902ae056c0ae8f9920ce4d2c83c4009899e41e4004878b20fd00269b09067000a133c83c813505f204047468e9100120994135879b233a40b48bd8f9905d20d749c588a0801300242a68005011e00c483e93652656097c816938900121534267907926c241f49b280050062023c995825f271e01a408c8fd9205a115431d906705f23a347488667124e20dc9dc917b05323e629dcc9271cea4d84004854d000a023c04584cf20f204d439987350f2e046c2c991932a0a17d483b41199d1a3a4408c879720fd4e4ea138666a71f00c4002808f001215349b2907d099e41e4045938f08da11a483b92e720e54e3e0028031011e00242a693652656097c816803d08aa18ec83e804d05f2204c48786672713185c30c842920e54d96004952320e94d862679520a6571144a678454823304649b244cf899e0022431c4b50b0302549c440098b0241e40ae80091fd64cac7cc810b03663f647a4809710c64cb2995c58120f205740808545024a20d4420858120f2057408081388b034cac833815b00123fac2c085f5026a0014045808f031a164c7ec936103ca41ec9c78f49268b025c9a2538f805200bc00d802323c216040048feb026a001404781b31f32046c9a0873d0a9215e49c99072a7130364059536183a23dcc83d809926894cae0048feb02023a34748932b20e2072c0e88f7326c204e40ab934b1f314d867ec809920f60404421884f267b165c0c3532b800a098c8248269205a07dc138907d0b02023c17c8031064a4cac424887704664e3c9d3863b20ea51047b9532b820204fa2c0d0770b02055c0ad815d1f32419c83c8e911d1a4d2a338c6d10c6516063388f99001216047f54e8787f253fa338c005010e3a1c33880e501be3d24a288f72a627135ca7f46719d0e013449b884700760be408691f520e60014047803108da117c83e907508a619c4a944e878076013400282f900623a1c4359313021a47d4839846d20fa09941358271209240b483381f705d2084430b9528a62700247f580e51e92543426881010272212c45d907b025b177c2cb85d48013013417c803102b200247ec8119022e042c7cc803b025a41dc074902326793a1e4238936825b00247ec810b1f320564080943d1086210441b8855024a1524839812d20f5050683c878f20f904b6002808f0062109425f8f4901c217840f6400982b20404a1e884711b200247b9812d20ee05040348e8709a213ac83d90750872003c9a24e87800a021c01480d4881f07dc1174141820253f42f0907a825b040407485ed29f9043601f846523e90026080833920f500160808009021604247ec8fbb081e3fac0ac800520ee04b47b980db0132043483c814301f23d240a090752a4650f499694fd108639d49954141881e3fac004810b1fb2001483b810d20f205dc0a0812d1ee604247dd81010046006c018907b0672) (ReplayFast.packedGroup 6 0x1ebaae1c619083157062c8858902a556fe62a83c517654ec639993b0a4bf0b4492f55bd88da23e2addc7330b4956e61d68afcab6f11b428255b581be14143fdc7fb11c556ce027804b056156c639a873d0f5d56be1e991e6ab5b483c94455ab8dc22462ad4c35505e1196e02b80590cb5569e117887590ea211a42ec85d0421569604782409d9b3b3428255a392ba13c2ad0c1fb0481567e1d99292ab3b066c9f2555b8336556aacdc0c92b3349240f6559790aa07b2a22c09701c25112acad2d7026d564e08281228c5304140af8628a2ff45fc0f6559191ce232c20c558f8eca4ac2ac6c8771005562e24d85a2954f00c40198aa6a5771d7c95d5589878209e41be55838d822a843ec9583052a102c05684c6ab0f4ca414a5585a436250aac1c6c10c3d4a7e1df929eab03005c423557f8c121b6448c557d8a6a1d2a16dc2db006955ee3c28658aaf310a426346d38da65482abbc3bd07e155d63ec8294aae7064c9f25571a61606f2ab7c22506a60d22ab6c10b026555ae23d8424aad322fc1f84fd19fa218cc23e8424aacf12442655565873e2d02ab1c6a70e2145863669160aac31e0c705555f81ee0302aaec6c71231421684885432109556e2d085a30e921ae41cb512f8eca44baaacc6090ee208b444c50698ef215ca7fcd09b20d20fb47fc55578d421abc262555588f610a220ec41d072d554e33795518eee1952aa7c1c501ee247a897c6d1227244bc319554d842e00d21ffc3ff0849552e319863708e20ff436884249123224445f554982ee04ca226c059089a00d217cc3a905f143d621b90f4aa8f015402981e2880f101c29f495192a21ae42d1554583220e52aa1c1912a8144be10b912eaa830b5c1e98398913b0ca41569191113954fe81e828d1ea5307e60f83c3077e311260fcc85078e307aa9ec76d221a45048d58697241954ee290819f0b42168c29e9539894200d2290c53b093e167a28dc5210a3554de9cc821caa670ea415b8275226154c61d082791116483c906552d87421f244a7914107861db49068697123954364a786972a1954ae29a89389107220c4ac491d923a46aa733c5251ccd4eee16383a32775548e00b8853030d4eae34293aaa5631f149584e8f8f723a3a8a6c15f2299105e23384168b07058c2c1526f88ba49ba9abc24b26ad52b612894ac860f05d4183549982be5262973c47325cd4e36231938ca74b18449d252138f8a484a90ec0592439201e36f8806a3331db48cc4d07873a341a8f6c46f23d941f606c907ca4bb0e7c92e4339820e0ce2a7ec10729f94d4604c935093c71784a7149d782b207b246fc9e313ad1a6e36e88de86ef1a6c1bb532f88f24cba390c6930e41252612f8948a22b0b2488a53b982e24ee29c5c461271546760b0919ca0e711e4839479d80aa1e7214cc161053153ee06f94fa816b038c05a54c781be531aa65c0df2995530623494c0a9630574a585473849651caa49c35329254ca606c9328a72b09449ca533388fa4cca0fcc60d03f120663068818a7c705c49f1534988ee4d2295cc26b257112f624084bc89d311dc274552187724dc29adc26b26b5534613494d0a99b11f4a66479184ca1e42a6ac5f529a934e61258d38a70f05d49c3537386c64dca4a1c6d912854b663c292d8aa33099c10e44e58ed2139249bc157126d19063b48640a7ff1fcc89e534f81e24d3a170c04b05c14f4e23893fea4fb03b4a28477d88f650a2374c77d0dd14946238927c880711cc201455d8d4a1572914c1fb24a146162389184a2db01148b65199879a4f4c8cc511584ee0f341bc4e8f8c1244548e042d585aa3a3a0cad1b5245206541cb54a582c65292683c3c11a0e52da490c7751241545e0f881ef012154368a08378aa17544c329550596521b1469187f116521b0468f86c524c6348aa79c6890d224c82a61c7850cb548d61369234a97f109c01680c0a883099c10d53e38ad2054a44cc93d11320ca29dcc3370ac6054a338c4250ce210a29d0c46b01d620029c7c8c9124d4e2e2a884d708714e26026815d11f14abe10d92af04394dae04792daa6cb094430c936183ee083a925c0f101aa4d3c925535f88e64d363bb8652a693193422952f58b1215c295cc62d043d4a56082816325e947b612e816911f147a635886b909f5000e0008003030d4676174812aa29b1524a4c507d896e4ca283cc29f292941d6013842890bb21b442e5073808e03e425f8091004e109a824c7790af1408e14493a89fb303cc06a44cf81f2133a7ddc26f2299191e251951289d3191c27484529f3312fca894e91a37e0902747c2d300693326079852894eb1b9c24886cd0d751e760b68cc8882f1e7420b49218fda47b2454c19710c306548d9483d8ae21de4490856e8e9b184c30887450e7215bc324c47308a5186e06d882d0792032a2a9c3d32549153e3678a74883b1aa43e9441192ce47721fdd29509950d3e3a493e2863747a47d4430b8dc6194a17cc20b20590aa60c3884d10690a960819348828311941fc84d729b904660ab935e801313cc4ae951322d21bac27b40059d1a3a440048fbb000a52fc83c400580123eec0848f9902321514002411988c2104483a4005828254cc08c80091f7604247cc82f902020a940028f730096205a002c031000a023c0a0854d08a204640048fbb02123e6408084eb20ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1312b54c6b909895a9e8c891a0aa57421c30c902ea32b03c4afb4941aa56465423a8940ad4b0e841e1891cad47172c63b5625878e5892b50c29701c60a4ab4fc3a118ed0aee15d91f497af1b045eb569d8b3616fab4dc3c712255a4e1e19300ac5b1b7c1e491dc855f030c15a82aea5b3597c227928d25b2053c8e255eb8ed6587a980d1dd0fb61a5c98052d78206055c96b54ed8ba2476aa3bc76d2a59509eaf59288925724acb1653ff80a2013c3225223889215e23ebc6dd0ba21f5a3f2c3d70fc947be3ae86e50eea18c2651d4270cd1325e23a845499231de43d746318d9219eca7691450c621c3491187aa99031204a3b4c719902328c6488c9723de4ffc63851ef9922325c65187f32d2647bc65156958d965a52648cc910b6a3202b4cd1432cf95a563ad9694992331c464085a92ae63242651cca319025a642d88c90ad333204ab985bb18e15a5e36587caad2b1fc43e5493d858a1d6449e56938b5e3242b48c17b012211d423f84f2a79f1db49e7568f84c208048c54f0f84963c3a9c0c84510e64e02b46c095018d5a2e3ad87caad1311ec023805301e248d2b43c79f0ac61d2ab42d0931f36151c843567b87ce429a093c163020a049a38bc3a90e2d57be248850f098924eeaf7893aacef005c4298184a3e3143c37391f084130824a35565d8d9a59eaaf4c103102d56b6ad6861c9233122c48c536984964da220fc493083d570e23495c2a2c31f0c8b052df8ed6597211fc23f25bd19163b48644a9a31b34af448618d6a218235fc7550d7d4b0e36092c2a77304549dc41ff83fe534249dc3b703360e5c39a967712754e76027939c92371b04961820b12355a0e366870ead032ea45e18437172959feb0780f103c547be0c991eeacfb11fc294567b8a3e1c4ab3cc50f09e15536914954a8ec70ee43b146cf8d9e5532b3bc6a70fa559d62da8ce0ace702649964803921e200ab38c15725a959be0c981dca5ab040c96a566d84f20de2b35c57108e657f2b2fc7832cbd59a61fe84268d3b44948dd869caccf1b9c27a4b198b5a16e458c52b38dce4aca34ec69d0b35599643389268ec71d8c3e7558182ba5602b31c5cb23b5598628a8600a52f4c2caaf849d09ed342623788f8916b46ac8e086dd1a111a5690f8967116a240c29885cf0fbe1a542cd4127a52e049a9b4c1f726d20842b2fc44f0af147be2d085a30e6647bab2ec6dd0ba61f7ab2cc6df2cb154b616483cd2a59596e35386af0e1d596636e8b948ca71b8c32b44478cea1e0c37184470ca5595e28f86008ecb06340a681de8c6702f40c781c088431b443b29139084218cc10b912f23c20b54097818d2cab053408d444da3c246d42268034aca702f424b84caac9f1b448da964f006959460b58152ac9f1084262564d8d923f463b28fd0ac9753cc48e558f85a2563ab24c0232c9158ce3719632843f04cc045821ea5bf1b3496f4bd5961a44a45ea52df808e0104af492deac9301dc099564784da45d220fc51d083e1312204c4490811591602a805303b5590e13b9198ac83064cac5563f82de054ab19c6c92c6558f62408528ac7709dc1d3962d241e0de2aaec7bd04ee121caae5639a2da0d3240ac8152261572e3c295caa8870b1c13b820b06fe510c1795321879e1b7c13c9320ac6f450448b56358ec60ee43e656338cda1c3aad5c48f2b5558c63649138ac5f1d2416d849f0b4911362268421081154e629095390b3d06660cc84a10b49191636b864492470e9c13b86c5124558b61d392eaa0f3037483c42db85b20b6ab15c193031558a606d81eca23b0f0c88e5627834a062a974d2e90ba924ae907892aac4b1b74b034fd1aa9a3f42954c275056e4aa2b11d02723815886886887aa257066c89555eba3ae57aa93ac44f0f061bac93a561f879257e2b0ec6d71d1d586e36f891cac331b7c5d6550b8dc6542a499c6090db608b4499550b8cda542c89c560dac1a2f541d58c98a60b57d49825617a96e2eeab0ac3c707922dc2b09c6e70a1e1c42390c7b90e4154b6a79952cac230edc8ef55f98dbe46aa9e4c7851c151cae1d489468e431c84395893f243e25849e447218d321c825c0d5f919360f245c0560f83c6077c05280d4ac1b0e841ce8c10ac17582c60883a91689582e1d583ad15f1582686390bb0a8e3e9ab03c6c5075a24722a9c1910aa5581623e9428ac07063408d560188ee15c2affc7330af157f62b985710a6e114aafdd27d03b957e61e183c1177557de13082c0abeb0e84af9c39f16891dfe3bf87e4abe30edc3e855ef833647ca3c0c78107b21f928e8c77f23a14b7e0418047008201f4a4e92deabdb1b342879566abd70eb494d55e98a1e1244264510587b24412acac10302ae5652af3c2b71a0d0d86167813106c20c42af2c47b08595606ac08138a4771ff40ab923aaa9b011c02286389fa355347e855e387ae5742af0c0750069577e0ba8132abbb1b1494482b704ea55d44ab55db8c121b642478918a26b1b2438891350c6557663c38e70a5370f1494d48618e720b5c1e9954103423cd443055d78f0e484aaeac83911cd574e15b8bb2aba30644952514b8b7616c4666468d87421edc1df82c90ee61a348a587c8ab9f1acc3a553e787a64f9aae6c7790ebe0b44909925eab971bac32955c985aa1d2a393c6990e4e0de2ae3c7f9103957163bd875f06c6) (q (ReplayFast.packedGroup 6 0x328c3d5870b2e0e1d1c00292bb062606d4b8940058e72197417a873119461eac38597070fee49e418c9407000a1acc3a2948b035e1694a0a902313e65c3aa0acb470b5a2d0a4f9c0390c220a241058e891c5627cc60950239c9a392c1f78e26800b010ca4086b30e8a50540da81a7036621842d291c315e2001472890231b19501e17a92792e0e1d3c35a940703ce5c5c6ea919b16ca2bf45ed83c123ad501e39c87310cba0bd43d58ca30e165c54b8387af2e2238ac713940705122bf2b88c77d2e225042b8ad71505ea49e4b83874f0d6a5c5c6ea919b16ca2bf457895dcae2f1ad40d5954107755c5639c87310cba0bd43d58ca30e165c1c3d797138efa5044a1f971187de462672586191d2927ce0b2825d183627cc1ae81eb0cbe46229e8c4bf084d328eb8387390e62197417a87af0d561a8c388932327a252b4b75877d19455c3e3a7820b16ca5c361d695dc99471aac351865d0e22184430a93fb28221974a2e932306321ce43a38349039e328aa56c6110c26159c22a53d18e72197417a87310f5e1aac351871126465c1c18c86110c2a023c22d847b08ea4f449fd81cf2dd65044651c25d28be50fc0b28e49009e52b472d8e5901d218fc65154ad8c3207dc77b8ef501d252b2724ce490c3239da9e8c7390e8e184430a93d0ae1316dc2dc8cbcae0f49e417a94810c1e1ce4398865d0f561fdc678ccf11ac95bee308861527f533c63078acb2df52a0e454839885eb197435186ab19e21c3c3d28363290649e4b83874f0d7a0d4cb86895712aa2a84449970913e20eac4c98a830416397c311854705e95c363a7928911160eac57e5709ae1a197435186ab19e21c3c3fb83630e220d4c93c970f1e8e148cb84570faaee271415b8994ae1b197435186ab19e21c3c3fb871124f201ecb85c51d2e135bbc93457078cba1a8c3558cf10e1e49e430787f71aca16dc69455e788f250a2678c2b506a649e435183632aee33c406287f7157a16dc54155778e721d1c30789f5159a3cd41d583bd25bb3afc4454cf1a5ba1974678870b06c60ad41a9860f125e55dc60b8b4b1782579c4308ca0ac2f4a244419532aaef1e943fb836324f21ad43a395772c2e5c064548396ac2f1d3c35e8af11daa1f247688e31129e17bc8a08c132c2e326aabbd2790e9e1af41b183530d6a1d1c1cd83bb0f92256440688a92aee0e62678c6ab0d461c3467880ff1e8d49e632e8f438e721aac351873115ba2b6cb80870d0e1e3d0c3d58cf101fe49e2b80c7f72e014c8e308861527f64c8aa1fd43f1c4d5c160d981a723855c0e0e7834cae0335ac56d8add2dde357c2d48d2eadff0e8c72856fd9ae2082c5a856fb8b5a5bbc6ac5269adf616b493456fb9aa616e466656bf8d661a8cb5f4d5d9ad216b46ae56ef8c2a184cb7756f98d461cc43e556f79ba6151c74a56f58d461cc40db87d2ade7082c7314ea59cca3a941448d9cade31ce43a287470e7e1cc40e781cb24295abe30886132d5d5bbe0cf9206a82b1ce43a381d128295bb62e08d58a917522c7188e2d07d238aab75c60f0c2a5462b74c7390e621eaab73c60f0c2a5adab72c6b30c1e1a8c30984792dc7132c21542099c6a364470c80e102be0822a43c111290d5b7e7578e9307de38caa61c6eb089e530aaebc6a90d621c3a9eac0fb2471341623f8d04a3cb411c84b82891eb524e689083d323ca0b5c3c38f3503220e64aeb87330f3e24e2890c191224143ee2f685eb21f54486020801d008e44841e991e504c60b5c9ea815107260e6412086a90d725b7c1db96e1899a45f2b6fc1df00fa00640f280d5089e4a342fa8570adbb0c041b656978d0a1a1c04847f38eb61fccb4b56db8a1a13ca879cf8509c243cab6cd0fd21ee13647c4504980b2015429a9048a40301ec03b859294431b9c02c80530922480250eca210b6e2872b6bc6732699536e02294daadab11d44b485670062114290cc27524315b4e3b683c7148d5b4602a80590af148ae91580c8ad671d4cb59559b812a566a994c4b509ba4ca2b67c15d26595b361f683e7216d54d61918232a34b0164a9a480fa34a468234bc3c327750ac6a5b880f2a650aae1588697055522661aa88988fbb1b6c3ee56cb874e09dc1e7869d8dbe22b234ac6d704ee1b1c74743818b9e14c434a869d0702257c34b87dead9311cc22a56c78e3e1f2236cc76f0db157263af87c30d661284ae455cf8f86573c2d256c58a5a1dac39056c38ed21f7a7e8c53b0a7a1a9c7e856c1a776449c96f52878a5e4a1ab5fc0bd099924c630386bd1262222ab5ec95715424b0a98fc277074e0f0c456c8ad2d7a1c7c98f56bda3561c6445656bb874e4452482c90312ca241490f96928fbb0f2c4c2822d0fba0ab2b5cc75f2452462c131830ead6f09ac10e56b585ba09fc1cc56b386aa509a8ffc6df23fe475c45e93b58e324ed2499c275056e24ca8cfc2891b011b6636c919ead63027c01a56798dbe0f243ef557d8f8655f2b25c277073e0de2391c7290e461c741d0950d878653ccb25950d0f9155363af804500860c4aa19c511286549fe0c8925e98df33bc6374fd1894212547e846558cda49fcaa68654a173483cb364fa39f46152485c4c398b82171c61c51f3892259e2787c04f1e1d0e3e1c791f2a3af4a248eb91fead5f11dc2294bd78c0e2f5ab56c1fd05055aae366851f092a) (ReplayFast.packedGroup 6 0x1430a827104863a1415d86030f461e9c30786132a525052301c2b90e121a144ad87a30f4e09c439c8731008649dc30142bb85721c244ad87a30f4e0aec07d860285771844002868504e245d415d8c459a5a08b462242bb8f461e9c30786132a52357215cc68512b6176c3d187a70c22001430a827104861aac30786a30c261c4cb2e8f970a4e109cb578c4d22ea0ae415d8dd1045a49a26e8c60f0c261a143d1895b0d56597421382710d461c4c2938611000a185412187a71f2e5abc62691751aba34b215dc60f0c261a143d1895b0d56597421382710d461c4c2938611000a185412187a71f2e5abc626917528290ae6a2c8e7f1cd239dc73c8dd108ce01440b185471742161c15c82bb11f53136002861100aa284c56c89c5286e08b454b8e7f1be2155c73c4bab800a1ad43a386150c26270c5bb89c5077e2e148d7839892b731344ad89c517422eec4e190290f461e9c72991e31755313681487a30f4e001462d8a131422311472991e31899256e81487a30f4e1844002861504e2090c32e83db12b63a141168ad915aa34b47298d4923c715f47934e538f461e9c35191e3284250dc0b787092d2e394c3a651e38e721d140e7857292b7001435a861124fe256a814d02923c61e8c00286b522f24e1477851e3a0521e8c00286b516ee45e45c283bf1de140a6309860f2a521e8c3d38611000a185413882430cba1ce4398836d205205d44ad94371d0a4eac8f194159aba2e829d5c7a70f46184c3079529000a49a66ae8c44a3c718441168d2d1a920f142be8eee92b7304c6b48bbb12b6316a7a1d2c32c6e4eea002c0051d4b1cc43f886a30f9532865a5839f1941265672d8d830962395a430cd91096a3bda302ce2b050e38c2292c80511150bd673a92b6800b001456e860505ea1aac35185250f46478c07b94228a4b3d0c002c60505ea00144308ea5132a01ec02085252e153a961b1836502ea1aac3518ea50e2203e4a6c81329d4b0d8c0208353056a03dcabb8f4686cf1ad43a393f3072e3af2002c0050c0a0bd4307836506ce41cc4cad2f30d561a8c38887a30e250016302804105ea001435586a310c2379477f92f30e1e1c443d287f701f23c942a38a851a4a3d1c28e970890c318140208861132a0bd41b183ba932b0bd430286850f46265407b8ea4932b0bd430280410d561a8c3898ebd01f23a347a38995056e27128cfcd8d1d8e12c47684ebd87420eb45894de79b36398c76e828d16a20e845894d5da85a379a302c00505ea1814a4183631ab93a9617a8363000a1ce435586b30e8a1a8c30887a723c61c2402a805300b227d456c89c5145e13d42ba94b714ce2a5cac288b2932b0bd41b180050d4626541dd8b5123c62bc476e4d5d9aba0eec5a88af11d4935761dd8d5d075a3a9676e87a31dc5181617a80050d6a1d1c75e93ab00fa01d4a4196e711520e5c3028ea505ea0d8ca4180050c1e1e8c8cf8e6305123a82302c6b30e8a1a8c07f85a5099618143d187a50fee51549348d6a8c0b079c35586a30e1a1e9c30294311ad633542dd8d24a7575b9c17a9239000a183ca41836306ce4eac4e189c517822d94b4b96f2a7570bd41b38365000a183c15b93ab1d421a1491853ab85ea0d8c00286a311120adc4fa8ea123c70d9c3d193aaa337360471582891c4d3af635a8ebd2335408e30a861300fa578275ec6b51d7a06acaa04ebd85ea001472187a31c892b5e3a386b5072e26544c988a885eb183c00282f515ae3af4a4587470e6252048f18313204602b48cf80412dde500c5a887f72829467e1cd919f2dbe35c44448bc6adbf44a43a989572bba2a849618bc0a33f305c60e8b650e9e5772811c2f50e8e1cc4002948115ae3af48f1831329160eecb739023233e38ac1f283d32dbd5b9e4c98860a3c7522c35986a3008606e4b7796e716a250545a185b323c62c82b73d4030d661a8c811919f1d42361c38284cb1d3212d46709413a29632f28cfc3ef233e389a75ecad7000a504c75e8e430e0e391275ed6e707d63aec3838ebca8274c8c17a94810e721d1c39894130776553418981af025e06e48e191952bef07641a454138d6a5504a4087390e8e0e1c454834900fa57da56bc6110c2a2b5c9fd9412adcf3b743838ee29abb183c5a88d5d1839504e56b93230e721d1c0e78348994703ec1604ad7800a0bd4a098ca30c221854a128ad69947328c750541385ea504aa12c2650481504e3a38731036a0c4cb8b4ad78e721d1c56b5407899645f293cc0fd2755408e7448e4d051236226aecca52dfa5bfa651c7310e8e0c3c75d8e631dba0b941438afc85eb0bd435586a32dce5bac38842f593e6408c17a49f38e721cc43d787050f590bd600289f30e721cc417a87ab0e16504a4f9ce4305eb1c243829402800b1ce435987450c221cc432e927905ea1eac3fb9707194600144f9859f1ab9408e022847f29021ce43a380fd02f6024412f8ad7ae060d224f9c7310cba1ce43d789f308fe1ce43a3860f22da0d241a694ad039e50924f9c60f0c2a088410387390cba1cc43d7847f0f561c2c3a786bd0fee1d1c4f983110736222c4ab8aa10c4600fc23487390e8e183c3088615043a45b4124834d295a408c56b86691ad224b40f581e900e1408e81183ef1d2e18fc73450239cd618fc75949f383ce0c24a4540058e72197417a87310f5e))) (q (ReplayFast.packedGroup 6 0xa8c56a802300ee3d044fa81331ba92b561518ad513e22bf41cf82bb17b52b561d4839d13260aec58945259be2382431f8dfc85470a6c4e2874705361ad415183970a4a0e845c245258e621a8c3e9829b178d0a8e39886a305461f4c5e342b9a83a38a2151c0bb0e8e55341d088a917090a6e00286110c2a091c14d83db1ce608b415c82a31d860e7c5a742a38c221854002824705360f6c739822d01763abc1aa8c1b05460ee46b942a38c22001430a824705360f6c739860f045a35bca9882b885370a6c15196eb0a4a08b4308860f1ade1d1c35a839701760ecc60d8b4f0b330d541058e4c8a4b1d1c35a82a3072e0e6c14d82b50c22185400282470176183c7358355076e0ecc57e8c1b182e307413a86db055a149444342a38c221854002824701760a8c7358e73070e072c73783eb1c510a8e00286111ba208b456a88a885370a6c308822d01761ad41518e8906aa49fc60d42a38c2208b415b8b4e8537184430a8005048e39cc734917907360e1c3088615000a091c7088d75017639ac39c87450e8e183c39883ef056e3a1471481d11b563a04ae7829b05462d2c5a187f10b3224c45a85179817639ac1f48e6e86cf37e41918e6e857331c41168b8481770ae405d83670e721cc43be87a886cf1fdc1b34ebd8d561acc2784d2d811a023c1b64abba92237921b3c3670176001455d808d011e0db4369c60f0c261b4c215436785720014622861106ce35cc05d8abb08e21df497b8d6b0e721d14697857d0ade352a650cf971e09319675e8e36957750a405d436781761df415c91470176183c9e9836692b7256c237846d1e21256e97d8f2486cf2aec69682b504da1c2c8bc8ca11ca602ec1a9800506ce256c1b6436798ca1d1c398839b06ce0c528bcc60f0176184c21590298d661a8c2654c658c22183c6b7800518ca1ad496e83bd077e45e46384d2d81760ae435586a32bce1c4255dc0bb000a311415c92f71a5a2aecaf38f96957711840288005188a0ae472982b301761aac35987470c1e1a8c309873109fa1c441369429011a0db421584a309962aec8ab8ebc9577059c2f780e9157649127cbcf190c7e39ea75ece290c7e390a6a4c4a3085534b665080bb008e50a423c8f050bd25bbc678d26b1a49328605d8ad980f650a2093c1271e5d256e0469428857b1854307821c81770af405d82ff281502ee15e82b9000a1aac30786a301762b344ad8e7f04da1c3c3f887f719e235c24adc95b0f4a183c05d8d2915b22af62a185491bc5249e234846f1df502ee4ad8611017600146228e49057a328473f8abd132a18fc23187390e8a1e9469687f71d7a35a477d857d0fe23524493857505c605bc1b64e7f82ea5b72493c6111ae61d3c0028c65188a392415c82b306a634b43d286691d7a24944938e5710de219c0fb8231284e34e2650c0bb000a31147248abd132a18fc30882b90d461aac136870f1a5a1fdc6b487f10b6e35ca622c6110c2a4ff256ccddd0a8a3bea55ec95b0fee256c3f8805915b245f4b778abd2e122b6a56cc6b30d46184430984c508e6143c22949959dea186472c495b85721a8c355870f2dd61c3407f826d000a1ce4938860f228e05f46269230857b0ae439c873115b21ea405d87f112b6515c4ca8e7f12b6515c4ca87f101760ae400286110c2a0b8c1b482430566311469783ad057931167638e511cde11a430c94a12cca19aa4cacad91f2e26542a18ed4932b3e5c4ad87f1188a2b6405d89950e160af465091af05160a347254ca18d6a1d1c30781ad072e328430c85431cbd265635986a3132a40a48d7c60f1b060af430c83ad1ae1265635986a3015a132415e828d132a0eb46704f9792b61fc46228e571d8e3e5c38591af1b220a3415e51af8d661a8c814c1ad098a408e903917c9f2f3b1c72b8e95050e0af24adc7f115b202ec3a3860f0e62394c18a8e7f12b63e5c75e8e571bba0bacadc8c1c9d7b186475e4f979ae20eac60b4ebd9cbe151c6e74e7f8c1e34bc6948bf9075651847634e538c1e185498c4de79b22365c2a38d7a988b1fdc56c82b9228d2b663d2817d01760ae400287390d561a8c30886150c261cc4386870f0f9a49c413680ff0486536418280c5006a469456c81279d0a18fc78640bb85723cbc3d282b91dfe001430886151e4a049c12180bb1d0602346f396dd1889379e15c8f2f000a049c05d808d0fee0db4041807b1ca61d1c3078615043a456c09791b32dde2a5eb5f917c857b2a5c5a8412785720014308826904da098c7318ea11d06049c76e8287160e2d3c1168aee824f0ae41318e83009e09b475082691cc6092477f8f2508ce00fc3078de71bca151c6948b2f04160af414481271b3606c47124de784c63a0c027826d1d4209a4731824908ce0c048c681b5037238247218d9b02ba039c1448953896e254a05dce530572001473f81752dba0db476e80430c2a183c10e80bb01222a5c56e40bb808601d415d812f204602ec6f34e7f85721854308800504863a0c7928eff188b37942a38c451741394e15c87f11e5d37465098ad9045a27126aed42b1b9931367978f010c32399256bd43f1c852a5e1cd83ad15ae3af24adced51d8e151c6ec4603adee3a7215dc6b50e8e5c0215cc7a30f4e0ae438482bb0e721aac35987450c220154029805915b213d42ba8a6724162a5a15dc7a30c22) (q (ReplayFast.packedGroup 6 0x1e9477d85450bd6161a15fc2e5106e04642a28ca284130afc10486b30e8a1a8c39881ab035213343e9859f22fa17e47804e65835638d24fac9f504110afe1728e751c320afc6c88ead1d2a399493b4ead81c63ab4a344e659c320afc6c8820905ca39d4a358ead1ba33a544fac70b1e010afe70c810516260824172883713ea38d40af812305c6502c72b8dd1057e094c12b8df19d2a1c2477f4dd184121844309845b00d237443d38eff1de2118c9228ef5108e114c41784d109d64bf46db4dd181f2010477d8927179e118477f816f1dea09c48ae4b13809e2c4c6228e7693eb27d474a8df11ba20414172883702460b8c175940b1cad37c60bc820901f20104172886702c6055c77d8dfb08fe458c3ce8e7704d2395c0db8ec7050e51ca4fac20900820414172883704da27d4091816302ae3bec6fd847f0f3927d630a860f2a32395c1758dd0857f0afc9798e94857f00ec71a815f01ce23e442c8efd03da179493c4209823a00ec3a287470c2a184c7268e77009e49a49388e95049a37c471a815f07ce3ba415f829f1b6e014c9508209008202744fa803484134a846f88e4d1cee49c474a824d009e399401d8d911d5a0822950d2711d2a393473b803b009e49a41268df11c6a057c1f38ee9057e0a7c0eb8db6a4f33bec3d28f00857f399447c882d057e0fb47568ec71b221acc35184c503624c2c70c94951b6d37c69388e9505ca49a441b8e750d661a8c93c8d9103523864b7a84c5240e4a546f8917ca4f302b4756886101713ab6307861505123ab2938c2e510ce393473b92f31b2249e471a96eb24e2395a93cd2f91b6e4bcc6c8809505ca393473b9269009e399477b8e750076057cb758e570b02092c47c8859105a032428081eca4ef4f5471a4c1b820a306a938d2711d8e0a34a3952719b220b949348e75035638644309502a4d33bdc06f80e51b6e35d46c84e4d84c646f2172c84305ca393462242e585ca37ec42189371ce63bf2922cdfb0c22184c22d8bcf0f4e3bfc2318ef508aa48be2a68936979f116c39c87470e7e18443988efb08c250dc5e74e659cca3bda8f1c0d92d193996235945d0f4e3bea172cf011cee0b9474a824d009e00ec3d18eff1de2399440880e701ba45e671a81cd1b6d39960b18ca38f4a3bea172cf0104da05bc1728e77009e00ec3d191791dfe0db43d282511df6058c4088e650e8e183c30a873101d2039471a8d912a32455a172ce7710e20c64651833505ca3bfc12891e3045e07dca418e56a3c73ba439c86ab0fd20f2400251af81d207b2756d3191cad3a2672b96eb1d29328e18c8843194539ce2a686110c2615542ac8efb192e3bd2726c3370632328ea3c8dfa9627013c0268e77066e37ea172c7a31e010a6e14d82e506320c8c6fd81cf039a3ba45898db685cb5bac1728eff1cae07dc12783530e72184430987311946023c3d78e4d06ba2284420886f046618fc77a8455295a153409e8dfa85cb1c1c780429b9ce60b940b2815b1c6a37ec02a8109039a0a6a172c2e51d1246bc12796eb009e395ca2f81f7245d3a268d7824f009e183c30a8323063a37ec7748ead03b2075471a8db71c3254640b28e89292a517c95051af9e021c1c385945c9d13036c0ec8db69ce73a2471a83532dd639cc1918dfb1bba395c0fb873102c25164127804f0e720b947809179100221bc11887071dfe18fc77a91af08ea1eba8d7c6110c261154a56854d1df63bf42f2951ea2f33bc43838efe9de3116c49384631d5f52b477a4e89add63ab4739cddd02c2093c72b81f705d208bc737c86f11420d72726c2e32636395c1748e889be33bec2fb8f0085cb093c7268e5703ee37c474a8e6f05ca38d44378ead045d0b964508e6f1c6a39cc6db80d91b220b946e84ead86460c746fd81cf1dd10b967378e351c9a395c032824f05ca0f741ae8ee90646073c6fd4e8985ca37740da8ec69ce739bc71a88a11c9a395c032824f03a23ba418e83dd06ba3b1c17481b51bb939be0748f011ccb1c2c77b4e4dadd63a546f8c0e701c60fa471a8d911ba306dc7634d758d661a8c262930a9837057c0914bdb812a184430994cb29de3bdc26884e10c923bd25e7d21d1de92eae0808e19020a041c6ee8dfb00862d9e02a91c2969f0a3469c4b4b878e2d9a589c6110c2a0a9c1238e76960f230c8e04ad581b6039c6d64a83a912524c756429b80865c1205dcdf30212374a002c00501760f1405d83bd175500160028b77000a284450980bb077a1ad43a38a83270902ee351873116961f2c002829b169e2c1c5a58ad50176500c50987390e621eb40bd8b12969f2d2c002829b1422284c351873107361f345a78c66960f2d2c7718b4b000a183c14d8c612dd63bc47328b0707b52d2e002829b0fe2319c3fb8c5b000a28445098b4a960f0ecc5834b4f87420aec6134b4b8b5a5bbc62a4b138d561a8c93c8712960f2c1c1058bce8487184430a826104850ae615c8e2c95fb55344f84ad581765ba22ccd6bd11150a8e02186150c260294085803485370a6c1518ad507662bbc3078bc101761854110859916c92b5614d8ea5178e183c5e0874f170a56b457749f583b2046a1b3c6110c2a099412142a385463b0c1b3800507b50d9e15180bb1d5a0d9c4fa835513e20aea4fac7470d6a0e5c75683672a9a22a21b3c05500ae0d9a151c0bb0c1e) (ReplayFast.packedGroup 6 0x183c3518613099636042138095096a02cc23d88271c7a23ac2f48504833f1acc35580c309fa13d402386a30e6206c43e9819f14c60634732419f857e37b40d68dcd0d661aac06184fd09ea037c30a86131c8a0a8c0cf8b670b6216cc2d681192baa1412151c6b30d56030c27a861100ae0a8c52f87a118c92d9e0d88e3114b222a4b4f46d38d6610bc35580c309fa13d43a2817f0b4a2d9c36985ad164716dc67246d396ce17a43a286b302fe169421786ab018613f427a860f0c2a2f3c67c8cfd0da62c8c5f5822104161df472f4bcf96ce17a4359842f0d56030c27e84f50d4616a45d584cb19d6026430786a30c2a1cc436987cb0fa65bd411081b91c7a389c6e694c7105a20e48ce87a51c592eae307861308552d9e30786131a92117c06f850511c6491ca7d48ef8d7a1d3c6f448a58c1e4f4a430c54519c51d36307861308f24f42259c3cf0009129e4778f3087973c5426c8f0886e750041b985510aaa37f21b9cf070ab2380a15fc05502223992151ce391c7a030c35586b300aa01647788ded09ea48cc71b420989ba13847824007800e377415f8e190412069c71a42099dfa0afc70c82a31b6e001c6ee80db035e06b47638d91041202545ed8311a66202c215fc2bf19460c448bc82a31b6e3bf42cb83cb0e8a1acc0bf85a50132001c6ee86ab0d46184477b84c509ee532c26e93511056329c67d86d7109e07840dc84b3094e06241de8ec706e63a3a1e5cd91054605fc5d58db701323bf42cb8bdb27ba061a151cefd07963bdc15180e910c10a8e3a68dfb1ce6014c0038ddd0546386465185db29fa21868bc8e348e9b0f2c77b8053000e377415f8ca30bb6010c08491b31dfa024c04e8d9110c20394059882711d6535c77a847529590f2e15f8ca3062317cc78042bf9946176c77d91791c6a059c92292691c320afc6fd8bcf020e41e4172c139109623fc2c242bf800e377415f804300aa04248d9809d1b6e45e471a80db24d2386465185db1df6059c0f68855248e4bf426892451dfa1d3427082e4857f49a48bc8e35000e37740218d9101c249c46fd810916ce49140038ddd22f249a40e087451c6a364407092711bf646341808eb1057e1acc70c85a50d6a497c17181091946176c77d816703da2164452804300a646cc77e903f03b20c442cb874d1dd20d7464383cb174549c69348e19248a45e471a8efb1946176c83c94fca4d33bec8bc8e3502ce328c2ed80071bba0d9c0d781ad1b6e3b1c6c880db04120254a235245a2f217f4651517983e6328a83cc54d0aae0b9277fc0e129f93bc639c874500aa01642ba4eaf820e04e2756cb1f16322c6a4fac6b30d461cc44fa4e95a612359c69585a91ab527d60d981b5099a27d273bc0532559395e23f85929be304248d94ca39dfa328c70c85970d661d142cf80071bba183c35186150e6237c4a9087d3044206d472b8e350bc239da6f8c6b30d4637c4744c4cd0e8a167c8be4e779a9a30141058b3a9be33bf46518e190b2e1acc3a2859f000e377435a87470d461cc40d981b91c6a3b1c1cb87d30bc2323c1d08d509947001c6ee8ca3035a3642651c0071bba1acc3a2859f0d461cc405684cd035e27d63e9917c92e317844eb436780a60a8a188c54d0aa20b9677a829b8c22184cb644209851a0a2c7444007800e0824758825904aa3a22003c29b04123ac40b080071bf6040c188812324d20b92188c2091d62183c30a82e312e10b96081804d1dee08247588161007618443098835107621048fa845b28ba117c77a84550a9a04ec18c832306ce39da003c29b1dee08247588161007601541728311107627d40038db70096204473a8df11cae0ba414c81231c3204046518e658c2a184c02096b09be30a6c77b89f500760b941048eb102c2001c6db804b102239d4188883b00aa185430980451ba20b8c0918101020a00d470c809f194736444308580800f0c4441d805504123ac40b0860f0c2a001c72b8045290e3864082812305c60882003c3111076328c74a829b1dee27d4172805504123ac40b0803b05d20a640918e19000e0044a4388110082219c6c882890419328e1048eb12dd6395c14c81d31c3127d606f80e922f10c4614d926905363bdc17282091d62058401d91f5009e39dc188808f23790c4601d829b1dee0b941048eb102c247d40288ef5000e18443098455295a153477d8efd0bc6529a172c45b08d6117c7578efa853708247588161023a1d1c39883111c32041414d82e30626048cb7588351d2a491c1728db70c1e41e48b68e7685cb082408e87470e620a6c18996eb1d2a3ac41f783e31c6a0744774429b84123ac414d82e51c690a6e1048eb102c2184430a89f505364fec73b49f59ba2395c1888e19020a0824758816113ea048c41d88231d2a328c6c882891625328e74a82091d6206dc6514dd18c1e18541104ca387d23b1a589c09701c602c24fac2091d62183c30a897185d2088472b431184123ac44fa8e3506220b9c0d58ec68623082408e86b30e8e1a8c30a86130e622c4c6c883111cae0c4c6518ec7051a25c44b7819f099a2bdc57a85af15e50c463078615044208243a3811d0e620c44651c9f51cc92c4e4fa81a91c6927d61048eb105cb0fbc6e842bf84ba09646f842099e0227d474a82091c6a039c0af8b1300761e8c77f825b057e37ec77891f511f6)))) (q (q (ReplayFast.packedGroup 6 0x35426884eb02863a0473c83f90ab2083615e813882871d143a381350236040405d806501ae0834a1e813706e60c8c0a1826d1d721564759420d817601a403388491086211c436884f11b233a46768f091cb23b2c2cb81f703120e7c1ce820c99db001c1fc8439298215643848f2a99d3001c71194df1c35338e1fc843895ab569c09b42bd908e236421c40bb81ce2b5415e80e91d3202ec0298041013a46cc0808065000e338c2a48dd327e6384c67484d109d63a7c74b85e10b2e1564974813899d30af456a80d728a1338e0738ad5057a02ec09a8053008202748d986b30e8a1d1c351873119c63a4c0eb8e130236169474f8597037204bc3e98e8d17e20eac68d4ce3a91e338c0dc8dd299c704d43a28747023a580a05dc053008202748d987390e8a1d1c39880bb1be60afc70995cf1d3e338c0518835109a165c0c4814b03b230ec1df8e9299c7014c020809d236602ec2a480069873092412d82571871321e22f91f4833f118c8fa4007800e1df40cf4c398c1e185410e8e4a97db09243078615043a0aca5edcf4910212eae452842728712b6612d825304b2398ca2b8eba92b70034117474d84e247e2285cd8328ae3622215c0551be1067e003860f0c2654a400395e7033d0af607380e11b0d0a8e0b381591c05067e0cf80072862256c61c82bd0546218456c842b1b7e36a45f68167007a095c03888eb1b76183c309850a8857067c00380470c1e1a8c30a86130e9a059ca3881591c06042402a80352ca610aa3a6cad9033e001c61c82bd054621844ad9431008e2eac3a682b304ae015c3fd8e0e8e9b001c61c82bd0e9a012c0cf94310cc51d3601e874d17b606b47074ad9833e0a8c430800718720af44ad94311b863c94731804b02ce00f40f6885915b223e2452c051009e39e2151c007114a167c15180069873023ca144bed80a222946dc4bdb807a00e46c14bab8096067c003861103da215442d924725fa13448c28ad923ea00f472d94fb1cb12b6612491bd05652186074947e8e9b00ec01e8dce8b3f1aac35984f124f9067e0038bdb0b3e067a151d5e70545167ea14859f03665b922cfc0472852328cb724209813a02940e1419f97b608240cf800717da2eac6d087390e8a167c2fc85f71b7622946df96db1b8215bc4308db88b3f2fb42cf860f27a62b6402387390d561acc3a286b50e8e1cfc39887fb1b4a1d340db96f1242a470c6da8399029a052c6e087e909f6165c00288df1e622fac1e68c3919d91d366d28db91756011c35586b30e8a1ad43a38db3072e070c3a680bd1b7613d48d9811b039e36d46e083710b2e135c63b459f8d661d142cf4bedabce2fb25edc209033e001c30786131b4e54a4af38e4317b6389c12b803d00a6011c30886151c7211b4643877d1c7a33a47158ce301d633ec43493891bda04248d9809d23363524131946e9a9338a469c8d3b85c6463267dc0eb11ce1df471e860f0c2617a4285cd490a1533a63be87390e621ebc64380530c2618540238e3919d203946c0809d006a04246f6877d1c7a17a4b7d80f10e721d14308826d22ea11c471b8c650aea155c2fe8d3a99d32f6c71396fb1c52321c3be8e3d06ce390c71c846d04ae00f402980470d6a1d1c30a861319d2360404e8035020204246f6815d273a0c9418c83231c6638b41368e7f072e1fb41ed4ce99c52013c7068e431c7211b47138257007a183c309809719d2204473a8dc7085533a670680971c521df471e816902ba38b46f68bab09464634171830126ae0a347184c879c8638e42368dcd19d236040728c8719f605840b18e2d2d1238f267dcbdb1c4e5bec714804f1c86095c01e80470c1e184c4088e7519f638346a4950299f75bec71480530c2a184c0529487006a37b4080939d064a075c7194ce980a6184c30a8047013a00d43a2874724fa33a467cc7fb023533a635586b30c220534ad14ce38e721cc42bd87ae97b7394c5ed4ca784e245d2651c6150c26014c04e8ca28413001c3be8208994700d41e5c7450e8e07340e4811a8413001cb029146833f067c003942908f21844268918504120f2a512c6c1074e28925f5c4d10b963cc2369cd9309c236620cfc0070c1e067c36993d31c6d1b4e00395e70da51fee0c694628da7001c30786132a521b4c4528f0b05462eac25181a91c3611b406f87fb0a0d1b4e30793d31e09067e003819f0da6579c5f58bed83660a8a5f5d6052bce3c6423186b3085e1aac06184f50c2237845f58eeb17da05e464380fb1946328473d82a71725328e0239163048611ec18c83371e2237fc2a282a4990f1aac351871097db3bac359842f0d56030c27a8eb517da0f8c74c4bed9d6a378402387390e8e184439896eb1cb60c4c1748bed13a63e5c13087af08f6350a5f5cde10d661aac06184f50e8e184430a873117d64fec6508c871d6a5bac72d831305d22fb2643c61114be3784023892f08f63c442a28ce897d73c6402580c31d32519c12d877d1e2215145e781cf1bfd2f6e3be87390e621eba5e7c1572bd120c643b883096cf165c2ac932c8da7579c71c4427866e31120cfc42f09fa117c06f804b000e1a8c369819f054606a40d98dcb1756594ca1480470c1e1854309807b011e11f423d8035043a389471081011c1e058c2a28257102d0a8e359860f0d46184cb71419f9c1a067c06f84fd0d66) (q (ReplayFast.packedGroup 6 0x3746d0810308b236fa259c0410c2a184c73b445980d2001c2a385828797001c2058e9d1ba6180c08194a51a2616b468640bb8176038c1e584b3286e0a6c2858e971be63a742ab800708161acc35184cd08b11b4e2a382a48a1712cc1e587090e16451a259c3cb0176038c06c80e500b638e46dd8e992df639ec7888dff0e721aac3a286b50e8e0744775835103920c9478a85730fd20e642aa8c21078600121e5c0bb01c6036407284b31b763a641e5850b04da473a285c7390e8e1cc4285873f0c2211d490e854d0176039425983cb01c63a64b7d8e7b1bfe3ad419180e500b638e406c8dbb00ca1ce40e881c9027a3baca5c8e1d108600140838097109e0f0c0c2450b879612cc75e43cb896602ec07280e31d3203646dd96fb1cf6014c02d8e391bfe0f2c06b87390d561d143a386110e62142c041848308ea328436981d10ff63bac1a895cf064a1e9478a85790fc233bc62846d3817603940718e992df639ec6ff800708161acc35184c90c1e184475a93230646317461a84151881142eb7d8e7b00a605ec6ff80070c1e184430984530a1648d40488eb52646099c13783231cb63c64650861918b9142e00c80d489670f2c05d80e301b211fc259850b1b5a050c0bd86d28a1702ec06c83cb096627d40a187091b8611fc02c829b0c22184c2298dc11b462a7c9918daf048636ac191850b0a9a01943fd93451b49142e003860f008a142c5034a9f8a9a05ec03280d7000e1aac307826d246a45d40228da1225a36a496a861905c6493454f836d0b8a44140024bbd800e102c30c8e4928220c8c6f749f582f611fc369c7390e8a15e42c9450b8c3236a2259c0bb01c6036402d8da71c56050c02d87092df631947218e371bda001c20587390e8a183c3088e3f0af215646a096eb287d0f2e05d80e301b2039402d800708161acc35186110796142c25985f5053637b47158e371c7e1c24b7d8559096e31942668cc08967039402d84b28a1712cc39c87450bea369c0a18578896738e42fb8f1c87971ce43a285730176038c00383cb09661b4c28580070c223a7438496fb06e64bdc25b8cc08da7001c20585178d661a8c266450b86e61162259c3cb01760394003840b0d661a8c2648dff1e0a3c442ab8f11000e116625b854319610f2e05d80e500b60a6c0f98e388177016c6c081f301750d9ea1b829a817702ec6c98d7d00b6360439c86ab0d661d14308861308b215cc1b3847508a60f2c6bc84f701ba361c3858d9c8797016402d8d810e721aac35a87470c2a184c0e881c90796034c6c783990fd200d4781800488b3366439c86ab0d661d1c39f86110c261cc414d8459243a365427b808f08ea07448de8d971b1e3614a3a85550bc60c94623436780b63604003840b0e721d143a38731034e573c4fa40bb9afa1ce43a2842f017635ec0818d990af20d9c2ac800707f210bc02d8d810e721aac3a287470e6208343698d7903a207243f495cf17d600121b3c5591af6040c00383f900b63604205820d09ae36542fa8de7268102ee6be8ce9000e0fe46be80bb1b2a037c6bc83671afe041c6cc84d7041902ee02d8d810086001c1fc8d7d00ca01a405d8d7901ba361c3848d9b034e35fc08381391086211c42588c911b223fc21e863f1b0a015c121826123864c8c28b83531b2e142c2c286192b8616d420d40bb80b6360400383f9085e35f439c87450e8e1cc41b38d7f020e08342688d990af2573c003840b0d661a8c26694d50b2e365c2a18d0c80b701a400380e101b602ec02d945b1af21c24b7d8d9b1b0a050c6c983f90c7e12cc6be8bbd1afe041c676843d09f250f2676c1431b2633a62ac8d98993b11fc9d64bbd800e050c6c983f906ce35ec6cc855926da24da259c0e100b602eca2d87091b36036c6bc96fb1b0a050c6c9863f177a014ca4384b2977b001c3078611008a2b0430c8d828967016c07080bb01b635e4b7d8d8528b61c246cd81431b2618fc00396eb1b0618640ec87390d561ad43a3860f0c22363c1cc8c710fd212cc5de459f84de010439c87450c22184c2cf951d22ba05dc2b948618aaa04e202dc05b10c2001c2058d7480b7036c02d80bb0e163712436c06900ce243c333438180ae090c91a9322841b0194034820c828713ac0a1405b80b6014c020809d031a46ca15ec76d05920e0202dc09d01ae016c06a41438c22184c324405b81761c2402d870b1e5d016e30a80bb0c1e54640a184d109d6016cb7d80070e721aac35a87470c2238447078deb1c3653040fb81d90c7e236c3f483991c2e31c443b8005079e4e5202dc6150176183ca8c8709013a014c02091b30202050c26884eb057a1d1c39887390e8a573cb7d886d03b2016a436c0070c1e18446f785250c32165c6aa405b8176027402980412366134427587470e621ce43a295cf03ce1aac35a87e903be0e64002814b00b61c2c786405b80a6010404e91b3020202ecb7d86150c1e546402d886d0e163a12436c00707f2184431f94c118e223544368e55079e0f345b9486d800e00fc307861103ee18643fe81831aa90af63a387310e721d14ae780bb2df6016c003803f0d6a183c3088e811cc2388c7028f091e5607dc1fc86190c7e53046aa88d503b21ff41cc81831939050e05d809d00a601048d987450e8e04d408d81b90c2a183ca8c81012df6019403480d7000e) (ReplayFast.packedGroup 6 0x22b61d388ac92471d7c519863914e61d3c4d383ad056e0f2449192dd14360d4c168954c89df1b1411f89a713aa1b7c13a8753075e0adc1e488ad247e247450d89ff0ed64484534423f847e1d44277899907921b7c040801d2316011c51d8881140e282435e876911de5a941d5903313ed13be277835912f2255c4a787d922823c0c4bf899d132e4eec4b6497f9e061b7c4bf8279074248424bfc0471476288c4e5953312e513be020804706b225e44a7910d09de25fc4d194d10b7626824bfd1b1224226aa4bcc5bb008e28ec3a887c7251225e406287f712fe0eac44585b7155925fe2db89dc89df1b7c3ea91210792587c8ee876b09de16ec51b423f847e1d44040801d0632462c44089b70dae1db41e3960712d908fe4bf8751008e471c4af88050b76261c51d823f132a273a11fc495047d26563af8043008a290445b888b142a0e6c89d4987a38e258444d86df07a2020400e831923161db44ca86bd130e26be11696d2932b1d441d5891c92f31b344bc4987808e28ec4408ac092ff1db43a883c70b6226bc36f960712fd25ee1a992dc92eb1fc43b14639808a011c3688638916f1db41d0952c911b48f48ee4815ada61fa611288808fc3011c51d8ac68ec301345e746358d9218d239fc04d24051bee30392568d9f12c42c0464f876a4102301c9f1059e2bf22e6c5c721e9167e21b91968b07288c22c8a288aeb025406c83112d19142e96183a3102913be54a8041008e53442778a55150e172cb558a8a89df13bc2e785cd14c913be54a85d114a913b63c3875f059e55f222cc7610d9d0f2e45b93ba8703160426c8ecc8483023c04684190c2e4f84099405f84821b34120888d0d920e041e58fd3009e3ee412086c922da3ed402f8f39096225ec52182890c323ef437e8fd48797013c7dc82410d9245b47da805f1e72223423987030df659a47de8fd51f9e0a2430c898680bf13b47e3888d00963d8493e84eb1fa6134412086a9009e3ee498584a300be3ecc0e881c91f963ec41ca919506e23ef41e5897480bf017402f845889db22340258f6124fa13ac7e984d100ba017c98581b709463ecc22cc5ed10bd0f2e120804b1ec2013c7dc828705163ed479c916d0da24c2a1c0cfcf062b11c4b34424180963d8412080f301e2021c0278fb9111a0c54122864f0c9a1c4218ac04b1ec209040778fb301e23ef40278fb9062a0ccc1b3c3ef1f850c560258f61048203bc7d980f11f7a0f9c7e54241911a012c7b08e07009e3ee405384eb04821934277871100963d8402791951f710906446804f1f72381c0258f61014e3814276820109de13ac120826104ca1c4215cc08f088a0902053c0d5005a00ac05380a922e65694229422189d6088406a864f092e029c35d422181e611cc27594a308a5050e99b82988177016c00387450e8e183c30a87310176050c6f681b3035206dc6e4811b1bf215242598da301ba08846f98e092a3237bc8ab861928c908860a180df01ba37fc3848df2828702ec02d80d7000e102c35987450c1e1a8c30a8731062a06cc0d681b90fa616940a19519044238e426280df095a369c259812f057233642cf8ad6857338c41d58be10b622f72110c05b01760c540d981430e1639120a1c0bb062a06b402d81b30e8e1ad40dc83970e8a1acc2d286a30e621f4c003860f0c2a38ac06e80eb1b4e38e42598143025e0ae42a18e3d04421a8c39887d31c4e18149d485f31c890ae671882b91c4e181457a8b2d074a2c2215cc7390e8e183c3089457230650bc1a682b918ca310218ac0bb0082016c0038367035206c46e68549062a38ac06e8da700a61fea18ac05b1c623734003840b0e8e183c30a87312a32116471383150a16369a1b3c3670176016c003840b0e8a1d1c3078615023612cc1e58da701be037471c8e2b08fe54643848ad701ae02ec020838100b63734003860f0a9229dc152923505710f2e3a2874702360d9c05d804100ca035c359860f0c2a1cc40bd81b72dea16941e580dd0c0617d423f85930a9a15d4a8c87090702455c003840b0c223a548be84a32d7e46cc02c8abb00b2001c0818549272e276476582eb1cb115d60038e131ba6041c2a4933e87971d1c35a81b7072e1d1435985a5000e05ec259860f0c2a36842a483cb2a3236b4a3385f508fe164c2a693408797001c2598549036e36ccb7a80410e8e1854309873122ae36a417589d917a62fc45fb8035074e16cc05e8b1486cf1d1c05d836708b215d42c181b70e621854307951922ae5bd400386030e120f2c7928de31cbe3b5430c82eb2869180e3a286b30b4a001c20586a3098a07cc8be43cb8c2a183ca8c8007286e0a6c38483cb1b9e512c6f2854317fd0f2e003840b0c1e151c1e58f0b1d9639644ca94648797040c1e5458380b601940038e3d1b9a369c2a3810301be049471c8835286e0a6c42094b11c6d15d630a860f2a32001c205873100b61d1c0d481b11c7a37347138da71c620c542a3850b85d6037c5fa8e390e122b5a22cc0bb00821d143a3805319f212ca1b3c05b06ce38ac71e8dcd01ba03ac0818da71c72050c71b83cb8aae11621b3c0bb0d661d143a381a92dea169408d84b30796142c6df855706cd142e2a680df01ba3a6474e829b0aae3a5a1e5c0690a160d9c06e943707950d9e6d68db906ce519a285c74500d21ce421785750796))) (q (ReplayFast.packedGroup 6 0x649584ac980324782563c0192425247e00c891e958300647a34abb8032350a497c019125d253600c894c955b00648dc4a9f8032471254ac01923692a4600c91b2929700644a54a8b8032458a543c01922b900d600c8034812300640484a7797120adc58b4a69845a29a2539cf4f051240e2534c6d923464b7a532c01908fe4882530c15b026d295625f94c48cab1b8c32a4a4d8ef25a1a4dec0511379020e235808294871eec94340b584a602d24b8c0e112e124c63db8930948300f47874a378bb631ba3eec77d0fb928ce248943294130e8c504412382ae048a516c10528f528a622e8ce2808f11d4023440f8496103a021c7750085289606d9494881314dc204441f8d9a107a1b0c75f06c1288e3af929894371d7c9d9430f8ebe0c3a02fc04d00bd28563af935a94231cbc39887330e5a0c1a506c75f22ad28263ab9442940f1eecad549ff8d92542a4fbc3c72a7927d6240935e93e300fc93749ed87fa4b9a4f4c2512719201e3b6880693c30064241826f1a852776a6585e72b31048e081812293ab1004a9449cf9386272e326921c93871d7ca5749bd81d2321a4dbc1570206156448d944c8107178c04149b3a0160f948504691900a449416393af0d220de24d5c76b2a19269e3ad91ac8f071e0c32d49a3934616b456449a394de16dc55449a180ea0084060499d8d421a9c27a49998a92040c0ab9396932f17a480b4995957e264e55585a915090c4e3af8312931f026406d8835106e491c426885725fa061c2e181ec9317059c2f581ec89c71b742e58531091e156c2f484e2803b1b3449188810c2215747c893df003a5a3c8b493ea930f19dc7b5497f85162c4a4bec019190125ee2ac94fc816b0a2405a800d041d25be23d93d32a260ff4a69856722261a0c36891bf2655251e01c8bda923720bc46c80c9001e10e2470c253053a103a44fc3f908ba106a414c26302ea0bec1b647f384d20c0c9f093868fcb00e406c88008fc305dc099875f270e11ec3d387930ce2100418347dd82ee11ec2c9879f0f261e9c9a58307270e14dc33846fd88064faa34ec77b0f5d19d614693568cc30384a81463988ca11b487446039a520ac45d0450b8eae0e8c13b850b12360f8c7a144ef89de40441f1900089df0fbcb3d44a9807a4b4222cc15d02710f5600c8091246a09bc3d54359803203fc7dd92350f550316364867b26b1020e0b185550b0a498449b4081854e4e9c00680cc80ff006402a928080fb037c26c80ca808f159c4b4803108a9011601684972ca65064266401d8d9a1b8c28e86750e19006e4b496d509d604440f040199242011c00d89c3008a128c4c982b7003a006456540458036270c023875f00fe01f40408083149a18e4918801d056e264a00ec01b1386011451683c1003a0e8402382e3018a25ec30140c5803a011400d8a2d138654c4508404599ae011a021c7ef0fc90076023875f008601145308459145200741cf898e803b0d6422c8a29018a2834040801d231626f4277888115a10d6622c8829137903161ac80478cc211641ea89ed0f6e265c00d89f1008e28ec3f6867313c203144f4874f0d9a1bf436d89cf12de09d415b83ad2bba24c425490868cc30f543308997003627c43f688e112de0adc84c466180360f544f88997008a011c32e866113c21fb4470896f056e54aa330c045008e18d21eac4590036011c51d866115b626f456394e90eae263c158953304160ea4514887f07aa224c98b8a0c8cc3011c51d801b00fe01f404080831242270c91889930ea6585a327d07f1e960a34817445992e60ee422c44ef84f21f7222cc4590fd61e0427745838eae4ad2277c4590fd61dd43ad808100fe0db43d687f3010647ac2c944598036116456589930b0613bc105889f13e1160e00d899308b22b2c4e183b9076e27c41588a2c89df006c4e18993056e2384022902d073e0ea4516864f13e10a3e365968a8083490c0f64037858e4c8200dc01b09de160c1e4869d04ea1b7c15b86612c3e258c8c882ad0fc256cc90c88e10086010401b8045008e25cc3f8839b205e3e6c8438f4b1d46251c12a828f01b202540b09117095202cc410883910d223e4095841329411f8611289ed11020d64568822d141919862c1801b0eda19845488a0c8cc31da43b685830d961fc49e589e906b228222c1c69d09de0adc1e486df0036160c3b486610d96116447080450fe24f2c817820b1581198656887e1110254cc112887b0cc2137a2c1c4ef0d3a0ea41e4801b2c3e258c4af87d9224a54cc49a85830fc225e61db89728d3b1a7400d898f12e71b2c4b6c75b0fa51a7600d898f077225bc365839b09de0f243f893cb131647044af9125126a0edc4b944ef803626f4277869d113f1b2c9b8469d803626f41dc84ef932e13bc1d4896c89df006c4de84591366011c27789a70fe242ec20a9149134113be00d89bd076e265c00d89bd08b226cc4b6820b0d821d5c4ce82c7134e3c0c34b96c5228226ac3ad87f10ef2227a11fc3a5003d01ce1d0801f879e1a7200dc047147608fc4d3823f12fa006c11f897914e60eb413a86df09de08fc3dc888b1262255c55095dd0952447c4ea401b89de128c11f801919ae269c4be8a73144a286a00cc0730036006400f964c92f31d4c4ea49238dc65b5a277c4ef047e25f234ec2790d3913be11f892309dd) (q (ReplayFast.packedGroup 6 0x1adc35687c518ee13dc15cc1d101de469c5458576827f3c5c15c8eed0396387c2cb82b91dda176c78b8351039e380467a854d16460c640e58e1f020e04fc421884f03a236f404c818686a31adc35681d109ed0ae659187c10e861cdc35b86ad0d4a1cbc1de8c2709e213dc07781cd06960d440bc82631516338c54382b908e2110c7898f1b03f63be489c92ed1cba18646a24c279e2e176c67a8b230e6e1d0c1de8f350f861f043a091a702a215dc0bc85790ae6098c23a8ce3157603bc74d8dbd05422e5e5cb8bb296473c5c5918cff039a07447768f170f861f043df8e5f184e0efc63385ad18a9309e78b8e5f1c021f0c3e087410f8a309c6e58325063e597c73e929d1d6d397e3e187c50b8a308e72f8c2307a22dfa72fc3cd079e2dba72dcc95077e315267fcf170d6e1ab427b8b239646170c2e587c10f8631543e28c95077e0f6c7764b239e2e176c3e187bf19fe1ecc2e28b2299ff1f0c3e087bf1a1616b467f434386864f8a72cc4d929f620cc5144e559ffe3fcc1f490089ca71d7c17e874a9c934154126906e9c730cd4b1f4e35a6f6227a719c17119c5389612e95bc9c474a8c01a400d85420c9400649b788be135c4db4e1d854e15d2702c4e11c09386e70d84b5095a3d5270dd0ed096e3d6270cd6d909ba135c7c14a738a921d82327c64f1e8a29ca1d3c3a704ee1b14b6383788c631d743184e138a564a3a66bc7ed19ad17ee2ff85fb1c2305e407e897c915b09dc4564e0f8b561602705c6c52d95382695391c69c0f1dac2e487da9a0b014c6824e0581b226da701c45f29b937fe0fe821a85cb041c23582e49bfb097401d816126ed37ee26c94fb106610ea6f9c0f908f254420ffc62d03fe27543a54df188ca56442824def91ba209a6f5c62d22d9379e07484b512e2215442b88411cea4d0ca1e4de3820650f26f0c17b0b2526ae163839d0ea626aa6eed013096e3cfa5fec7d516622ff26e9c41d21b12ff65fe8b3a96732e942e78bac96632ce42e285c916612ce65a185c11671373e3b687690ed631226e5cc8d0b8232526e3c0f10121370e31693c4868f015402b834699df015c132809097fb173c59946a18d4e1a84029805909f52fee5fe85c50b922fea5fecc050b9e2ff2601cc13181a17046014b49851a186458e460397f22cbc3018c84946f1de4b0087a886531db4194441d99de1072253d0cf21c2186481d441d894e28dc6a943b58ebe0b441da841c967b1d4c1d29476963b5a545a48b1d16792cae8b68db4963b5a545a48b2b0b7655cc58e4dc185a60872107c20f266e046259ecb3d0b622caa6dfc75f06c61eaa6ddc279079e0df26dcc2c7073a0de2676c49f19d936de042836c9b6b0b3c1b183128a170b1c285419d85be06741c94daf840e0d4c1874dad8eb20b1cb6246698c7e19a449288d310de10ec00a8232933b267438946fb858e1bea6d5c5c90b8a34d26d4c66d2c61369e2e485cf1aa10dee1e191ab224e0dea6d2c2ff0435043e2d2810f0265368e04b81849b4303ec9e64d9b820651ea6ccc0d928d1364e01c80e323e936460ae84610aae161220bc5eb02ce105a172c15d05c932061e390272d351a461d28690974f1de46404b35820e061a3b3c60f0eba1d2a155c76b0ed224e415596111a8d0aae3b4876b12720f4c6c98d9105ae1d9c38c8b352512255c4ac9191101a06445d391d7056e079c15581e09b270eb459a4d918ed61da449c83c9174d2b56167830e801b09349c0882d018e002c0068ad49b1f05dca874861820e21826c4c4dd0195361606c959923c5360e1e792d291e7099c18744e39af623cc912843709c535f63bb866f0eba1eaa6bdc5ad1af5332623984eb199135ee6bd96950b8a25946be4d7b9b0635ecb4a89650b8a4b2c5d44d7bad2a17144b28d7b215e2f0c6c1c5c512ca4b026bfc57b0ab535f6b2c91dc9af71b5cb614d7984be568266cc6cb0fe24f2a188d4f1012a0c4233bc1310625196e09e913729e115be05080c0893b08ec33b93c8889f09bc1308e0a82931e14375865b2986113c962823d04ca15bc564849d251a13ec24080f3029202422b7d2c52986099411e844f0f0a1bac32d8cd90ade597c0a78171153e341427d4b978b8617145cb4d75809e56342074d498c9645526a1c49127de03c44ae84f48557030c1f882ab06a60894afb834c92331eec48c4d418f16279a567c67b0e1929e6134836c94d30f1c8e049e7a2f655224dac3d114d126264c49695159d1f8e17987e3052d262653c8989075a26d44f389890d8a00e401e92eb12ae1f6414b827304ee49fc63849b593121b1401c803d075e44a44ab87d9052e09d44da4bd187560e845e847fba8e60bac435883b0245006600c87fa885700642154d0580323412454c01911510aee00c82ba99f70064b774ca38032328a67cc0192d2d33b600c95c899d30064a8b4ce3803246921c7c019071d336600c92d899af00648f74631803218c2660c0192d2124ee00c893a99430064959444d80321132210c0190841321e00c964e99030064ac742db80320b6a637c0192a71317600c962e98830064ae64c218032567a5ffc01927cd2fae00c912e97b70064aa7451b8032146a5e9c0192a752f3e00c8e668f3b00643ce41958032065216ac01905a92bf600c9234869f00641a74adb80324a4a568c0191f75169e00c85a69597) (ReplayFast.packedGroup 6 0x1b342c6858b0e261abc2628ac303e2417a84dc6cd2c2541de83b8b978b6e2e5a83cc3c12cd941de9358d6aa0eb0da4048506b99f2148c05f8492889311246d2478faafa1e3c3cb965aa0b70ef4612815122ed41563b4932099030d5464050518a6a1de40c99119209233b41dd504fa24e360a7acd49f1eb130ce35e8b1c958719ec83a8cf889970c8c6194127824e2b0a249c493099541062c0933123c53ae60298eb88927124cabc503ba07640642f090fca077177c2f6901ea0671de42c68358a05b1de407f847f00a613ac7b583d497232e3c5c85027a0a20a741508f709bf7117c6fd501781321f82809c3f908ba10f2800d2371bc53ffe2f381ec9ff7234c21e4ff390aa215c4208e75268604e262ec107287906660cc8c5c86972dbc2e28b7685b70b6c1a549dd99f645f23f0c0e913b9011605e80448efb1df43f0438188be0e027e7c15f1f9d3c8e94e8f229fdf1eecaed4d8981be3622430c16710c11f9602587e49fd7092c99a4fd5879247fa09dc15702753f4e12593609b4b1b9c8f9449984d23692204c49908110d6623f8358928f03844a3438181ca0e027e7c0e12b3524ce1e28932832b1ae40ca4ae58b6e2b9270ece1d21053f0e263917c9f8344b48be423984720d327decf3f17362e7c2d68b989eb31d7434187aa9e931de47a487ab0d0627547ac4fbb89e6159c0f24fb984320eea7dad55527a614dc2bc4fb3934629c455c85b115393e5e94595130af13dae39695fe9e773eb479d90ac9eb34f4c2bc4f558d064f0a7a4c7790e66444c2bc4f47a1063efc18f906e984f0754277c4ef184d3d1635986ab09ed0e2e3e2838b11521d2a5cbc5a91abd2e3e5cb85cb0b8a2e3a7a1c5e10cc52cd604c8b349e7f3cfc2d485b717613cfe5d685b117713cf62f691ae9e770ba48234f319b56357a797c6b9040a2a7a796c46d0ccd2ff65fe8b31168d0d9e1b38fbc9d373a6c83690a507ce3ffa699cd3326065bb46b24dffa7f24a0c1a44ddd9bfe3772795c1e10686077219ec1e103ba0cf41ed4f23a452091c169830e9e3f323c2d98c989e3737041114f198372300a78bc78118c93c5624185929c33386487996d89e2706c46014f1181be03ac7ba4f0f81c202ca784c0e301ca423a782c1f31bc1380e26b8e029e0711fc2634dff896a12b479e42fd85fa09ac9ae462f9bfe18bc35d4a7394e637b2780c17d0b253a4e06d80e11e653a3e31c86631d263a3a77ec4010a7d3bee92494fa9def3bdc84c4ef9877606fa77bd04d0c7e422a6bac1f71ae9397e127905a9a0f0d5468347cf8b562d023adc75b0f9d300e6018e5e9deb03dc1ea4eed8bda198a775c75f06021eaa4d0c0f713420f52774cf9b0a92421a76cc3252b293b36a9590989d8f47dc0c34ebdad1645f275cc0f107a9027e04f80c09b6b36d41679638892f1df475b43fb898e00b424b83fa9d6f1a8c35984c49cff0f8c7f54dc19b8245aa711d3f1033a388a6e0cdc1061938de3a387451cfd319608496509893184471f8e2d1c6e37b47148c650ab20c8c6244e938c723a4c33143ff88f60ffa75ac47b080219c2759c1710f7d39f61378dc68f8339f43e04eb184ce4d748c193149d3f11d422b4e9b9d360f8c1f7900e9d3742041f28ff285f32bc41ce8c9f05f22c425f0cbe717c216b45f14e999f82426c192904e9d2f138483e4e9388d2118c8734e8d9d1a428c1f0909c9d1f43c422e90ea9d1b0f941f590b29d0b2b5c8cd8b1c9b0f001c6c38e8d1d422d247254e818d525aa273fc11b15212a9e3098aa69cfb39f484e83ed20d51f067f787c11ff518e607481ed10b2216c47c89bd0c71247e1dd891e9cfb0fac1f790769cf7038425b8946979718fc5e54ccf895a333a73cc867042139de02b8261012139cea7892fd1e75399e04a94ca9b9703a46e54e6588ca106a6e3c0531b8d0c1618280c09cc3015c0484e5f9fea397683f83eb20dd390684b85551f7d38ee133826d0619387e3af83690f5d36fe3bd8dbe9c03014c07680909b97036c7c24dbd8bda436a67accf5205d3516133826d0625237e23c88de99ff0c7caca4cf5a942413263bc5ed211d309e8378ff507ca420a46fc0f911bd300e15a919307da0fa48004bfb897e5332591c05908e20242543c16f066e054a09dc1030275289e15085748257057c8bf812a91bf0c14267419f80a2067a3e0c3e920091efe08881528e871b34af746a58eba44e2328c0e129c115de5fd8c0286a3159c0b88592857321049178592827f04fc15c85e10bbe38ea15cc13f1c8217b478b413f827e177c15c813f0bb615dc1a885e91e4515de3e186b70d4a1efc328435182f6543a15cc2b9027e1f0c35b86a50f7e176c2bb81b7280d0ae615c87c106a20e6c3a186ad0d4a1c443d188de86a30d443a087372da203ec513808f0581289e07d839b0e8624bc0488267061e4c3a46fd16b261d1f062ed81b30d4a1adc26587c30f7e45f22bbc5df1db10ae615c813e86a31d0439b816d02f615ca15cc5df1e5904fe2ed8f17164604fc2e485c506a2054415c43519e2e1f0c3e086b70d5a1f1420e88df09ee2e8c0e88a2685733c5c09f85cb0b8a2c8c0f387410e6e1adc35685db0af215cc0bd847506a20ae427b8f1f0aee0f0c77645778f7e1f0c3d986ad0d4a0ef45c783a10f421b7c13c932524090ae623a817b0e860ae21a8c7c30e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc3e44411867a069408d83b312720ad41cd84110826301434f8c4f215e48fc36e8cf6882716c429781a508220cf408d83b3071243bc49c82b507363164608876d078e0d5491f83f10d2624f445f441182360cf41c48d530712046c2d88d6a87ab487c208433dad2a06941ea87a10e161c0419e8409077645f4b2991fb1b4a10849e9440980a60164279433d834a24842c5858d07aa1c0438587a11f6645f4b2983bb0842124c07b81b1036e06e40488d4524fa0cf211ec23d00690f560d2858d0ef2162c7d9917d07761d7c8198ef50d9a4df42a0870c8237046c1db84a68237129cb1384a702360e2637291d08237129c49c87790b1a06941d9924103221f141c480fb036e06d408d96b5288203141ea95ed27d2579467c840908261eac3858fbb01a62b248e5803488275ad4399873507320a04b2a803487ab129c1d981a50322046cb5a9441018a162c1c481b707aa1c2c380849322f90f5625381a502360e241d981912d6a5104062858b0b1a03ec73b88810ef224e40f39241056a0e6c9f483d50e6a0e649a781e50ace104c7de8e9507922c1a209c6430b6e152a08dc1a507121de40db81cf1b4203147da811b0e163f0a08dc389039e1de40d2858d094e36840628fb501f6162c1608079070639dc1c2820503a20ef444087c5036a06dc0f38191056a0f543998f6b02361bf420986e7153e13da209c4c7018a0e6c2d38413160e386c65c44138826172c4994389894e06443bc81a50f8a1e3c3cb86f50e022234b5a81e12c8a492c0698765159232841c4874a911b06443e2858d0ef2162c1c183850e961aec2b1853903ba014c6e391952496099c797478f894e0ecc3e287790f1e279caa48031034a00bc8c689390b1616340c89181110222342298f6a92670ecc20986dd23ba4ea42d489630b6e2ec43ec8d572a66302a446c1dd205a40ea3c7c4a7032206942c687790b161e3c0f08eb91cfa1cd41cc934f23e255c23c7c4a703221f140d28385037a03dc44681a5094e162c0c881bd0f8a1e3c81d488d8dce29d494b87030add1e3e07b85290dee4dba321cd7318ce2d4460e86431ae1129e2539695034a0ad41cd90510b4e1e3c1dd888d126616b45938ac39c162e62499c5ad18f922363bc8d1b165a416c6418b9f0b8a1b7c90b9643111a258c621835323220b3c26f82251ce11e3e2db83bb034a41442d382b50ef20e6c82d878f0b523ef49d486df04f2590c9928c5307ea0b3c1b185e11ce2477411296a712c51e3e82885a91925169e5cb854a8ac301e403a82c0834b0694253c7ed23d508869758b1a83d7081c0628d62834b1de40f587c5044214d40d291c92092169c3c7422183d6158425383b7044224cc5618ce6926724cc6728ac386ee45f2499d17d0b5a0ddc675422192720e6c36e82211a46541468a8c3d0ba21db444b83b311db1d4c5f942219272172c1108d1b18765a6c4af880507664ea48948bf08443172c36e89390b5a310c1e3969b12c646448be82210b5a3a5459692a91f79129e0f583b711da129a482c3c7238e47045db48eda2fa07ac1108561127223b41d9839b120a1a7e6a88b3b189e353c3a8869e920b16c429787b918b2359c60883c70eb20b141aa95591e7d23b611086dd1272172c2d485b718a62d046ad83c72d36258c8c892a9176115860f585611a4a34742d683b71a5d15860f583b70ac207ac49c90ef172e35ac6a98d0318b642bc1bb8d691776335424586c312662d1a3c1c6e72ac613c22b0c1eb076e23b21c5c67b20490886366877912461b8c3c18f91044215843cb838a870f078c1c381dc91db45f40f5819121de24e41108b971ad6354c6b48c5b168e123c36289331775088636687c50ef2220449186e30ce63e442b385610e221e5c3a5852304420e0c0f241ebad2a07ac82888ed0736241463f8d232a0a2a9600f8b9a920b45f41bb890519ca16b467549058b9624142d68c7d0786476c4af9125100a0e9c59349058dba172c3bc839b1906346c1e1921712be449448293a904ee18741bc8c4305861c941b18e71044a20247de490599062fdca5b8b9e91db34942a5cd1d0b5a34ba0f5d05103d6129e253917d06ee34042d88cf6894f45f41bb84138b5216dc67e43779de61e8484d41eba0ee07ac8be858d0b160e6c3668377153a323c2a084a708263532253cd510d7a007c5d643778d9a16342c5839b0a5e17442478fb30b6232641e18541120a166c1bb8413818a3ee4209437782fe32642e8852f0b1a162c6b1875506ee359c49186e3094e159c3888ce91a0a07721bbc5d123b6257c4b1876906ee3fbc3608b448a831b3433d906a83d745f42c6858b0d9a07ac062867b1f723ecc209c0910a4602fc1b3d37d0e2107ae36690770b9615ec56187a10f4a16a42db8c930786476c4b0895f12ca23b4892880b03d61c44aab86e30816152a0f5d12511da41dc2db8c930786355c7d990ef0b1a162c2bd84fd0a4617c404881eb03d209242538e950ed2152c3aa8607154a15342a08413127e0b241668c530e7e05441b3454b9aae1d54649877907363cfc82a94b7130a1ca41618c0b18a6152c738811d1655129e4408923093a45b49e983db094d41566498d5b20aa2ec2561c6cd0b961b741cd8f910b522b0c2db8e951e7e324c3b48279006e46646058dbf18a52b0e2c68ac30a463ecc67c4ac38f4e) (ReplayFast.packedGroup 6 0xb6a6bdc24f04b241326b4ce9301b23d9a334c2510cd1353e14080aa9a9b09a410d467f84d63c6a33ec67f0cfa02426a2c4792515340e04b80991e6533f635386af0e213396928916929352a0663c8a8118f216d452443678d9a0d9a650c50f0dce53aca0f42398e761d2411c4c8f8ef62caa644c47d19dd31e62db85b91469311e1f683eb20d930ce83d8f7b053e41625fac6a90d621c425ebc1050552564a1efc3df200639fc7fb4bd5ad9a41fc1f09082972f036459a93dd25f92e2e18f8a6096333e8c2a185451f411f3e298848f27b51cde58c87cf1d591cbe39787370f5d1e263ca87890e952cae3af93bc911b5c24b3a8d2e8fa703e404f47658ea21d3c3a98bf48b8333ac2e08b9e8427084c18747218d8a30ca050c6bb01425ab22e0cd13188626d469542bd95da2c147048b4c821f043c15d8b8b0b82043c39886a30fa60014003888d1daa0af42a18d230eca31fa2e0c10f0576043c39886a30fa62e2c5838b2b000e102c3908b9703d6170475b870b210a0fb471f4b97821e1cc435187d322fa2e2e67d810e96573b542f58e30960f3c9c2f58e4491fb1dac3b68c468faf2cec59485af16351f063e085e90f821f5c2f688fd1ff91bee3de86fa953f0b3c1b192bb0ef658e247ec3e91fe1043e4b9810e83d72cb41cf8c82821f07ac56d810e8e4f1b1498f410f821e07ac54f87271912326c3b58c99161a1b140c9958b18f231fc2e986dd0ea2225a393ca9f021e07ac39388fd168e064c0e080ad1a4a1d44b868bba91fb0f0c0c995732b1623f42dd8af99716382c58d48fd9652541467386dd11591c9e69e8d6b0e4e59046804727968a09dc1e187c30dba5b0496f8c1112c6257c89287270c3a0de4aae8c590586334c24a92bd11fa57123b2c7651a1d2abe8928805074d2a7e0879304932f0dac83a495d86d60da417649458e661cec3d4464399f21ea2087c10f09c7190c271410f83d6043c32a4903972e2be2176c5230a3a0242087c7c3032607040df84bb01f20bb42d284950e0a14749d8917502ea0da408748fd8f461bbc37c867b061e1aec0fe96b685db1bcc17647d7960e17ac2f690be8eab4634afd47238326168a37fc25b23e90f7e37f83df07ba3fa237fcff907d23fb2372d0fb203a17a480c44e389c6265c80d46558eaa1c8a321c5dd0bc2177c80a44e38bd617b487c42ed8dfe0a5607c856e83d745f432181eb0d9a10740c891d309221d0c6d2916712ba0ff488994d30caa10a20f5c2950dca07ac86584e31a62354c59d876b05da1b143a89619112d138e37290cb03d616c414a86e5153e343c176c4a3201243140b3894521821c2c382907b21920f9c12d846f236e161c4af88fd100a243c445866a83d707ac8be42918f1e0bb20f5c2950dca35ac6a890ef1a7a14c42e78b4509c6340424791b112c6257c3ec91bb0b3605fc0e080ad17720adc5eb81eb05211e3e10380c48dcb1b941d693a88dcb0a548be8d3d1ad61dac6d38d510a6243bcb058b4509c6340424787d712c6257c8dd859b02fe07040df80bd025e04c42a08bb917d62f5c6b144e39a7a1dac37384910a1e1d0c4818bb8852b190c271878f155e45f42db85ad0f8a29d4af68273015a343468e86e5164e3ef43b586c5079257e4b108294955f107457c478f89c6170457c44e389c60eb42db85ad164d138e3c785c10e46138c2e08d1b0afa406c2f683ed21f21c2c8484903879259e436f880912c608948c88881243225748d44723a03e17ac88044e38b5234bc8be86430b8216a42718bf707524ea2271c4e3077a5742271c2d10ed614c42d48d7b0fb6240c4b191910e4633ac24784e30b3634ac0bf88810ce64e64ae296b88e472cb47de86df2432030c7ca45c19b5617046a546438e46190c5578edf19252abe3218aaf16562e5e2ee85e1200d2cae3218aaf15f12c1e80385e920092be680485eb218917062e08f30955f0e7c9d4478f9a6a16a468947558bba178480e47238c861c862d685b718fa16dc2d68d1d0b6e16b468685c90e41190e15e86428d1b036cacc92fc857b22343468d3d193235ac1e18d51057a04c40978d2322fa18cc2a08beb2b8a358c62c875505925b12346ccf112661e3c69887231a2a45f43a8868d189e57141b085418d0a1502390c3c30e411e3e2d88d0f0786173c390d1b712be449440283a72751190e446864312663262321c6431a7a30446a88d6b0ed614c416383c30e421d6469146438f1e16c454f86430b9e343a321cd0f07861dac321478f8f1e301254fc5b11a4924ce64785b118fd2236afa8c99191e16c444642bda58e06fc62c817f057922361d08c7e8f1f34c44d58d528ecb26ac5f947138d4e1abc38947018de6555a37ec007096e12b46ca46f59e3e31b2372d3a9056e3ef234fd0f7220618fc83246438fb6257c89288050c861a7c34883a715f11a7e60893bb1689190e5ea8c988b4f120c23f87108a97369498584fb8dce13ea253c48308fe1c52229c47b1e051086003846908ba3c2a209ca71155e105451f411bad2a046a208c7a72805069625883808237046c359911103490cf675c8d050e25069608d858b28521de40d2874322f906963a296d12852184430984530af2053454b8a9082375a5408d962720a1046e19e83b7067a046c0d282b5073624e41c483b308223494a828d2317e630f43a983c706aa)) (q (ReplayFast.packedGroup 6 0x6bc81142a38d461aac15187108933001c205803f1d1d0a8e00287a7054510463fb83ed87da1a8c355870e87db104400242bf8ba6173c52c411b8b12046a151c7a128050a6e08d8f00800b0a6c00289f328350a6e14d80051c5a27cc003840b0c1e3adc151429b800a27cc716800708163adc24c414dadf62292002ce2d0c1e0014a2b814d053606bc0d684b3228e0afc3b0870b07da361a259c0050536001c20586b30d4606b42668e2d0c1e1e8c58382a38826006214dc4b30382001c20584b3029a0014a2b860f06024634a1b82a305362eac6d984c90f461c2c7428605156a17ac61c8e211cf6365a302c14d000a0c04264800728ae4634a1b829b17561e8c3858db3054602ec01f86051c963a7475082571bb51816002830109921e8c8c6814d286e0a6c5d58db315b22c62264c00708161acc35184b3099a481c7168ebc896705340029457000e102c30781b909921e8c38584b31c4e2b5c3028b1c8967184430a800503721ad43a38397099238b40a686a312da1e8c4d3836327fa04bc259945705660b8c3b0870b240e001c2058a91156a249c54b842a924f001c205892700b6514c01f82a310220fb44338e4b1cd24624a504a91800e183c1f68e4b1d3a3a8430c85431a3d269e716800528ae1e8c3b086a312da2bc23b0c0070c1e38c476a8e511dba150c2f5948c89931a8c00281b912da053407c920702ea38b439c87310f523ecc4be414d800a38b4003840b0c1e1a8c0a681af1d6e506c4b68a90829b38b4003840b0d661a8c0a684c90933481c17cd69522f90afe003860f1b0105360028e2d000e102c3518eb7240e06e44d34005829a38b45f681c509321e8c731800509321c2c7168005029a12645f682bf286e0a6c6d987a30ec20644351896d05f12fb6b4a81b1000e102c35986a31d112ad62f58f24893305347168b07156a2c1c0a68e2d038a183c39c87310f521a8cb458615057e1264b5b874722b2582a55ac6a32d16001c20586b30c1e06c42668a918826277224ccdd9156a040c6fc414d837e053458387a3000a001c20586150e162a4471e8dcd1c1a390c7158467252a311441d8499122a2b5c3354a91829a17842f58f20829b001470b8e2d1aba06f475280f9240e016c003840b0c2245f474a8fb32d7e38dc548816f084e25f45f68ecb029a0a6a765c007007e2eac6d992f71bb7150c8c34d5d9aba001a002ce2d000e102c75b941b000a376c37e8abd1969376e003860f082633ec35181b1134f25b48be4005a40e001c2058eb71c5a1a8c0de917d2df21fac4d3930b1bb6077419a80049bb72e046ed4e63800e102c351861504d24aba716c7f70bfd2a36003860f147229ac20a8a8c9c530c04b244ded81f203026d9cf07000d3636003840b233e3b446c68db307023b2a578caf1261a4c4258cc0bb054638a23b0c0bb000e102c76e8dd91ca237e458c82570ec1357671e8dcd2892383217cc74722b2183c578931103d60be41f68d5c956b001c76a8ab51bb10a8e1518dec9c53001c01f866323ea38f447d8e2c800b38a40024e2d8a86499a714c3db1696376a70bd47128f93576003840b1ab9376e0038eef1bb6512470b4d819c4e38c46c08b491c8517ee2fc87a90bf61eb26f6ce3d02ba37b2622d44f04b6094c62294831cc5377606f87b489971a8c3598007081613143078e2d1bda2b5c6ee84cb1c5137d66fa8e2d02b637b26fac15902ca37d23dac4d90f69392686d85ef21bd35ee6bd8e489ee756ec3e54f0788ba119c78341a19c46068401a4f6f9ede3dca7dbc251033d003606e800c870f03541c34e999f6e3a647e2832320ad396672c908ea04b409c841904d054e3dd272cd08b1eea421c72c8fda910b1aa44424e5f84ba397a7dbce99063e0c747db501f8c9a50925c8cb91171e2eb42e88bba9edf0a747b74f79a0ae41c414f8f78a03b00d456492228e5b4f4c8898b23230a527c76f45738e5a1ccc2b9500989ba4bf266dc46b0a0a336c804501b8b1a162c04846a58cde1a9280cc3c70eda49549e74f6f85423dba5a5c3c3169540562f782e4a01311ac2c2500787ae53a27b9d3f71ee536de0438db6a00b19ec89a476f87920f1c5a9438f89364c7437391e71fee1d141c786ba8b3f443c7dc43d58ede167a1e7c3cf07aa59b27fec6190ccd1ed622f87b4959f1b245674ff780a6016427d49018a6224027f8d1cd0e193fbe1e495f9231e137a48cc6090db624627f6c2252aa5112e1e483c716dd08f63c295cb299e112c11e4fe9878a1b6c9544fc38d8a3eee15b827505253ee61e491fc9f47309492d4d738ebe3e8a33cd25920a635ca222c6eb088a19e49a64fb583c61efc0f04fa3932e1eb27d0c16f27452d2e1e48b4a92d714b44b54f3fa4a616124b5c7bd058e1d644b54f31a2ce115a797c6eb2aa136ee1e78dba9e4f0d5439548c3856e0f24b0f81e711853c7e1de91e69e37431c7e4855521953c2e44587c90d8a2c72781c1350abd23b63a888ec981f1d4c3a78c0e9dbf1ddc3ae93be9203123c4804ead9c12131273fc355058a0f14aac4935879e413c49a4e55936642da623cc471ca936eeafc91271b7539c620e90ca9c8b1254a4d4e3f84fe0b7410249f793ee0d549bc4e098d4e1abc38644f78d5a1adc27b4dab8e7a1eaa6cac7330e761eaa623cc47213e0fbc83d4347a1560fbc84642db868e) (q (ReplayFast.packedGroup 6 0x143784731800a3e82388c0051ca51c3e0028c8e8dfb00143c44295800a0a52369c00516551aee00293ec81430014050462f800a18ba35ac005274507fe00281fe8adf00142b746b3800a279a355c0051a810cc6002833089db001427646a3800a55f2334c0051499186600291608c2b00149254613800a29d2308c00529650c1e00283068c1f00149a54605800a4faa2fdc0052811161e00293668a4b00148bd4517800a1aea288c0050e9514063bc8d72899b0fe421e44cb88d6161c936811889931aa4358870c89672454a8d449f805a00cc24f894a8933587c9e78b7483434fc40d04497859e0d32215c6dd0dae2e4a213c7530e9e2f92210c2571ff90f3e36f83ce882f1b7c7f74413a20e3cc2208d5ed19c9102e650871487db176c39b438f878a4aa20ccc74903310e063e2838e86e702b46b4431181b20c4219ec3a1223905362c5814c865f1ccc75a42bb865e20a2020c16700810ace2888d42854711dc4e7424188b60902121c6c5115905362b98a36824f150c20b40bb807a35d2055c4630cd1016e7fd8800803332dc4778cb8800f03fc23f8afc800b02ac003801900f6001439c87452da23782003c019000a02ec00381a92dea481c7d94007800e102c05d805b00321acc35184cd0fe20fb205dc05b00323bc402c8055000a001c20585f91d6e02ea02dc019000a001c20587390d6a1d1c35187310f5a5a2c02d83ed0a2e06dc0d981a9024d016e00c8ef100b2015402d851f0175016e00285db00320164029805b03660cf202dc00708163adc00c805b146a12b478e4127872e1d1c00c80790c2a183c10e915900ee0154003915b15e20c6476a8dd90da637e205dc3731519006600c8cfb000a02ec2fa81270d4625b4003840b0d6605340d996e0829b006412187a1024e0534351896d0e8e45ac15d80070c1e37446ea8af1082650d46ec4243824e0aec0a68005003205ec05d80fd08fe0244351896d0e721d1c39887ab04d6090a0a6c005003202ec07e847f024e1a8c4b687a5132e053200cc0bb13e60acc05d870b054602ec002817901fa25f409386a312da398c00c8cfb0576001c20587470c1e45f428b96bf0366328c5068e3700b62bc421381cf08263b0c7b78b9c856702ec00287390e621ea470887ac854702ec00287390e6217ea0a6c2bb0299090e187814c824f0014093817b0236090c2fa8e568487049c00287390e62090c15187ab0bee06dc81484c88547090c09386ab0d461e943864243824e046c00284831e09049e002800708161acc35180bb024e451c2fc81b719f613343f8917c824f001405d8e1113e502eeb4a80ab000e102c75b89dc815707cc002405b957a001a002c74700b602ac09382b300b602ac093800505461e841218057070201642108007007e012402a80bb1bea204441b96490821104e0038e510c323b72208d48100b2015c02a87470c1e1844b7583131baa27244f289eb177a149475d8edd1b363792121c2a301561c2c02d86a312da33ec121800708163adc8be4381870209741288e6a87033aec1278e828487001415187a1024e02ac02d860f0c2a16243f783812a320aec3088613192e1d1c187918d2646090c62483db15050e0600c81be8547016c055860f0c2a049c3a382a32a320c3a19ec00708163c747868d9d1c360e046e242a385460014011954901564c6c39c8731024e1eac38482a300a63d1402d8007081637544e9833d13be104475b89d0882302ac39c8731024e1eac38485011e390cf615180ab0e721cc409387ab0e1200140298f4513a618444f580590b12482c4ed42a381561ce439881270f561c2402d82a3000e102c75b86a30e621f344ee42b3add60c3a151c0ab0e721cc409387ab04de1c24002848300b61a8c3e686ab0e8e184430985db0b12164464b833d2dd63bd41878d8d05762bc2093c0ab000a1ce439887a502fa1e9c13682a328ae0acc07f8e4d06b2338c09343ed800e183c5408412824f001c205860f0c22313409342b3800a1e9435187a70d561c32151c6a30156001c20586b305464fbc91c42a38156016c5ed414d95e23b8a055c00507da016c3d2948a80b7001c20584110e22104402d96950965016e3088613000a046c64b84970f420a8c38587a5082206e4b7585db035e02acb7d82b3029a37d4991805b099505368c68c6503b24dca02dc05b029a1262055c6b30d6a02ac21581dc892f125c351968b0966104224bc005082205dc15187390e62180438483591dd65922208c2a3000a046c39c87310822125c38486050e161eaa302c47f0a3e3c02208c0050236104490084c9ad2a2772208c7f7000a046c26486110c26001408d8c9705460534b7580070e721aac35187310bb6163c20884210e1a1eac07f8e4d04da01fc15980bb0c0a29cc6e646058176001c01f866302be05646e44411800a0a8c20881bd0b221ce4398858f1d721a8cb4586110c26046c64b87a70e123d14b7587470626001c3088605151a1bf451a8a31148a152421b8dde8c0b22a41dd44118b1e164439c873113410a8e002811b08220a8c23f93ad0c0a0014151847f0822046c900859302e21fc438789dc8e2306e428b46058c0a001408d8411193a0a8a302c005054611fc208811b2402164c0b886050e1f001c205851703625afc71b4605800a046c20884c9a4021a8cb4589dc8967) (ReplayFast.packedGroup 6 0x36c2a6927b2116138406583c90bb100460f98ff5062a3efc2ed8a91212e165c008868d1eea07648418589152e07b442a884d121206241e185d68b13176c0f98ff5151a424c008868d0b123dd254bcff50a1a2a0a008c4d1151a424c00885898b120c547df8a8d21262a440b88a9702a62a960148fd8952f0c547df8a8d21262a4407981d908fe015456081f309dd00462688a8d2126425c2cb817f03e63fd418a8fbf0bb63dd40f080992c52138442a908b109a21bc2b38e9f2daa061c31d831906820cd4008904d1af608ca548c1f30c012a360f9857b0bfd12062408cee9507038406d8f4b14ef4c2c7ba4a7583b22f52539c15f202d0c560f9831494e3544c8434a4d834e3e6a4eec1a91e950ce60d38fda862b3fd40ac804d0bb6425c2ff860106720c547ba80f313ba421c01f8a4d1f3605dc0d681af1a0a3d2c12480e112e212dc331885708d2117473a909921164adca6d864e949b040c8a680e11499277618a8f7514e6277453890011f350296052936294e715342ac908b07fa54ba538c971149b3d2c0d881d717a9277618a8f75014a05640bb81ad1a0a3d2c124803901c225c442d9363211615640cf8ff313ba426218ac15901b6279442a8857248e39d428a83151e9529168439513211514560ac89e510aa210406d81ad1f36278c49b8ee90ab23e6484543399fb6041c7fa90970b2e0ce47a58971012e3b1a19cc13506721434afd43399fea3f6c84b8597067203e40ac8515018200b404994e516ce422a19cd09702b2176c2a68c5d06724cb44258f75012622ec2ea84d11fb128e67848097110712d43e8d3270165080e2cb80972d9d063684985eb02ce06340d68f9b0a8a1f447ba80db2932080c005908f0fc2425a3e8c1d3212e3efc2aa88288407424c0c8818d035a3e6c2a281b120fe063c2f581e702560b8c2ff91650fa258320c6d0930bd6059c0f38f4b01c207b442a8857248e39d40c690970bfe080c7ba8315812a53c42c0832d09a21384251908721160c54b1991848cd34944845420390b2494c0e98fbf1b2215548458ff3094633220c6d09302ce17ac07081ed10ae39d4847846b10c601047ba81d31c81006e0be847f0036035c07080db146a2a2c7a58f7504d241340d681b103a6075c8178f9b20fe3efc84182eb1db1006e23f818d0322079c7548a391f7e07540e99083212e3dd42f08a4510aa491c101904d29920a9c04a80cb1e96138407c908b00fe006c12483191105080e5438337040619a2522c1ed02be2f540d78f9a947305f40c68133146f05647cd90970bc2278c0f68ee910aa21046f1854d0ab227b484542b98572215251ac0e901b6423c6828f74941b3e6c0d68f4a940f3aa407c84bf08f227ce2b786c9297d279e788900893cb1784b1449dd894609bc4ee9087096e4c2c7a549dd89463d524edc2e72b291cae3b588092ade1caa4e9c9211342452a4e8c1f30b1238b24e7c5bb14dd27265288a850b5e2aaa4d0c1f31341269e07b93cc93431fdcb2b496d823632424b5c4b52889256e03481ec927748b42d048ed8132040c42a8857248e21044268837292a24dc0c2812302321dcc4b54883a48e21bc4ad80c68fd7041c19281368fbf3dc41918f628f7b0b2c16695228a9f0c0c3f9854f15e11dd6081854902491c6e36286e911060a4a243c05521510ed6243823f847e348c59483b511da2e6c36f83c92c0e1dd43b58d0e847f1ef45cd83b5047e31fcb088c3d07a21b7c3b687df12c2226c5f989af12d90ed63de8b9b0dbe08fc63f95050322154c93f8761187a09cc594876d0fbe258c3ec919124321fac68a871b12760ed4691493b856e16cc1d695868fd708fc63f83b3032229c4556471b847e31fc0c88b9b0aa630f43b687bd16521d8436f87df12c649fc1399505140e1c6c1da96071a451ef63de8d150b9e17446878ce7047e31fc49c8c3d03222e6c36f91c712c646443ba8d23076e4e6493a8d21071e2ca23bacb9b047e31fc49c8c3d238e257c402819114e23104a8287748f7b2e6c36f823f18fe5414538893b17fe2b6c6918c3d0ec20e6c1d9876d11da24723bacbf311da4dd211fc23f090f2484692423f847e54141d08aa4851f0864062423f847e2fcc4ba8d22847f08fc1478774847f54142438d250fe2348c11f8b9a890f121c3bac2c72a0a348c1d293af129e450483c8b9a890f0e7416387bd2a0a1dd43f58d37227a2e6c6738cb520f209e424388b32afe25b666c8d2092b331940de494b8a6a33b488c423dab96016411e42ab85565a5466147c78ef61fdc51d8767228a1004ab5468986aa0eac3a9923f07e21a249eb88be85570aac3e3894a855724846628959185a154c1558bde92b3248466283c70eda2e2458b86df2c0e1d4465842ab962e44a44a7910d12ae46443ec9543171229dc13986b10792587c36f953305560ab47f68cbe929731ac5c48cc30742252c65f86bd003e2484662494b998631ac5c4894b198a382c58b494b9472335a493c2cf257a36fc7238f14915b256440689570fb20a4c6d783f08e974e143a548a9a04e420a374c6c50f911156374950108a91d2e5a5874a914b037c26c891a9053057408195248f9b56547d6478987560eb457b4761878e0f245b6474b96ee0efc5c24747973257ac686474582be198a39cc3b314451cde1e1839d1b591bc60528fd8800b)))) (q (q (ReplayFast.packedGroup 6 0x104e7ba8099013e3efc0ad87e68817027c7df815b0946422c1a981d10392425c7a38fdb0ab2041c09e88431096213c45d8127211e0c547a5843f210e52d40d98f9a862b3f6c04b8314824f049c096422fa706046c6014127a116135c84b409f8492022c043808f20de2a2c13482710b123fd4117840b013e049c2098ef7211e03a4817803d209a013c0088ea918ee198c0ac816702be3efc8498f9b02121f745088ecd2aae18dc32b8d608827423c0748271081609a4817803d010e023c0458a8b209a013c12480111d5231dc331815902ce057c7df90931f3604243ee8a11210e3b3431b8cce824f41bc138822f081609a4817803d010e023c0458a8b209a013c2c48ff5013e423c0748249024e198c2f39096824f021c03c808f02b2059c0af8fbf21263e6c0848ac112d1027e8378271045e102c2c48ff504d240bc01e8087011e022c545904d009e0924008843f210e3b3404f940f094613044c3927d1eea036c335864908260fdc2a68419024e232484988110ace05647df466ba132422c77b83f90cca4e3c20c409fa0de08bc21f8589013e3fd2329c1ad1fb5027e268826904e23b34205808721320924779809f15064c2c7ed8f7525fa20b446b866a887f00446f986e7140d102e84c801108da11a4231908f210e422c6f983fd081508be117909685371344294422fa0de16247fa8f4b01c209a4817803d010e023c0458a8b209a013c138909904921bb4849822f08d2118c843908b07fa09c4134808f0f3e19c2117c24920de09c4043808f01162a2c826804f04d240bc01e85891fea3d2c070822f1e863fd40088ea900da05640b3815f1f7e424c7cd81d5066a076408487dd212e3f6c63289691eea421c2a6908b1dee194c2708def087d08be2c48ff51e960384134902f007a021c047808b151641340fb804f04e2426412480111d52420c41e8f75045e0a6c7df81d3212e3f6c3769093128e21240af8f9b0fba421c7668653104221a469d94a0928f11b42348463211e421c84584eb07fa159ca724849907a3dd4070904d009e004440089470cc621bc25185e7078a08cc8478cc91ded1bb60b3846f0bca198a14dc087011e022c545827104d240bc82685891fea3d2c84180e121320564192829b212652ac423813d0c77155484b429b811e004414d8bd4845f420c2c48ff51e960384134902f007a021c047808b151641340fb804f04e2426412480111d5218ec7df8159064a08bc437887710022124237846928f2424c84387dd1f3518ee1248087011e022c545827104d240bc82681f7007a16247fa8f4b210620f47ba80111d52074c7ed863b02ce057c8498f9b0fba04248438653104221cc1178231063225a477b46539e96025c070832c8c770924043808f01162a2c1388269205e41340fb803d0b123fd4841883d1eea074c7ed909701c24264008863b10b220840f686610bca179c2519093211e59f466484d10dda194c8458ef713d217245e2463b809e21cc47c9377045e08c4237908b063218ec0239092907b0384826804f2132025415394c9105a21cc9d3823106320c9431d8ef71f7e011c84981671a111626043808f01162a2c82682690b1207240d481cb03563dd47a5864f1c3916263c280811f7e021c047808b151641347ed883d036a06dc7cd8f4b02ae025c84b85890b2e3dd40c381d110a2420c42287ea907b3f6c0408fbf04d240bc043808f01162a2c826907f107a3e6c175959502460c9441a9083109a074484b8f750b2e2cd241ed07f1fb600443c28269205e00f4043808f01162a2c82681f7009e09c484c807903663d2c3278097107a2a1c578836f1b4659dc42983f71046388c6cc81d11ee92a1e1718d39275221942ca9508907b41fc931914916924f1a3f3cb67212d1e160408fbf020e040c5268fda8b8f3e6c22d847f08f211cc84990872d0a422c0b183f909c2154421c934711a9153e3bc87ad222620f21eec2e720fd0c567ed80cda67a425a040c1cf039a3dd418a8f9b02da01548418081038e3f6c84b81050132162483f8371030a21444298839105e28b483780cd09ba423c70891d92bae0e543a540cd81324bf40668065054e564c82682e329ed020618c9083062a3e6c00881c702a23f6c84b87e7020a02642c4907f06e20f742a7818520de019c4288853066e21cc417904d01020a9c8e98b810b8e2df22c4cfdb0132041400881f1036e3d2c06c93290b2e423c0c3885110a620e44178823252a39cc2c0909309a2128cb3e454f86e20f740c2906f10a60cdc41794c920990c560e79083062a41bc0da83dd20fd0c560e79083034e3f6c84b831502a21dfcb1585970897112cadf4315839a3dd408481cf2106069c0b68153150e413415381b3036a3d2c83f91d30aea153c327401180220c54849816703e63fd218ac011062a3efc75481f31fea05940af906f1f3604242c4801103e63fd40b2906f062a3efc0af8f9b021238e48c6830117a916262b4801b8ac60c1a008c3151f7e176c7548a8d212605c40f98ff500223f6c84b860103a63dd406d962910aa215c923883703aa420c2c487bf152e1344270908b1d3e53943c284050da6006c2774a97819653c406482a71e96002c82681ad03620cdc7cd907f28f641ba2c4c3151f7e00447ed81d5210607cc7fa8a8d2126425c2ed81d31eea58a442a8909248e) (q (ReplayFast.packedGroup 6 0x40bc8c18d7d22a90c56191808a813f02047fa8a25248e215404f906f02ca08be4f29096813f02047fa80db0132289404f904d045e40bc4168873049607dc1188771062a0c64923885510d20044754837105c633d44c590930fba1e9c766437182ea000c1b643159056213c416883901023fd47538ea31f36057c08280a32b260a640c281870a5e0e7449e83bf2ad108be0408ff5144a20ac427882d10720264103822f1f36057c08280a32b2606141ce82c70eb20d541df83f111220bba117c0811fea08bc18183091cb908be18c918d1f7e0c8c837817514f1027e826809f01023fd4512882d108a022c7df8873081e40bc0af81651f3641bc181918c824f16a4051409fa12e02047fa8a25248e21544f2408b82b24bfa040d09701023efc001808b212605ec04f8fdb045e3dd402980ef1a0a338c048908f211611ec2ac9087028223144858126845f022c84980811f7e000c11785592116016423a8ce8845f030c04f808b212608bc23f847b08ea3962117c00319d2027c0408fbf1fb6041c04590930022016484584e1062a211c205906f045e3c0218ac82f11b253c4a7d8a291e96423c21f9086845f020402c8f6b013e3f6c008818b0b2e296454e86a10f96268a04fca4d03923dd404f908f09ba3c44045909302f602047df80030022055c08189b72116016423a8ce3280a3d2ca78882d108a04e42a69142813f072c84181c91eea022c849817b01023efc00180fd08fe338c7308091211641342ac82a7064a26b4457899a8117027c7ed81a703de022a04fc0811f7e15540838459062a210a045c1cb210607247ba80811f7e15542bd80031f36040c041908f01fa171c0488e61090e413415389ac8007000c0408370800721240458f9b013e000c8498169045e3f6c0e581d503ae3fd47df90971eea15542f280db067349cc6f1408b800608bc7ed808b053706347fa408b845e0ce2001c22f1fb6027c0018f4b035206c41a98c028007000c04f829b0ace3efc1b8815b01150dc67df822f1fb6027c1a981cb034e06ac7a38f9b13b641fa045c0030536425c2b38fbf045e3f6c04f835301163fd4070894703ae3dd404a87e1211e300c0d78a36853700449c1422f8006027c047829b082608bc7fa80811f7e056c1ee81b31e96025c208854d06e24cb2117c413013e0d4c00881e7045d130608d938287bb00447cd93830a9a046c1ee967088270a6c251809f06a6424c0b484131f7e020431b8f4b0982215c41b84fe8c6f02047fa94450a07179484b44c181023fd4324898a8827027c849829b09460d4c2098ff5098239d441b86611e9613fe94a8f191f35130604f84131fea210c43090968827041c0b48315108618ec09c4315906e213c20983151e95104e0d992951f350a6e001809f010e023c008829b1fea05942098f4b212e1304664908f0bce51142588a7089833fd404b80111eea1f84847852909a217843464413813e0a6c7fa816502fe000c04790970bc2165c20984c109a21a3453b44c180222a6454d8cc70492023ca078cf7211e140c27f86628827562c49d429b813e02043c28fbf05363dd40e890831716210c41b884f062a3d2c0db81b320fe28b47cd43158f0a05fc18a429b813e02642098f4b212e02047df8087011e00449948597211e0a6c5cb441381023efc0ad81b7036641fc7cd82e717ae0dc62cb90968007422c2608fdb00063fd404f80811f7e041c20586371e96210c42790970b2e104c0e89083036e06241b8907e8c6f027c84580031fea13047ed80811f7e056c84b8589812e2d9a205c0811f7e056c09c820d8ab2425a001c0031e96038401c84c1013e05947ed820d21160924045808700f2023c008840b1eea196c847852909a24bf483e882d210e4ddc84c867d2785102e0018f4b09823f6c04b809f02ca422c20587e71f7d102e04f81e706a6102a001c1e7013e0d4c0018fbf0c6e027c0b284c11fb6422c06d865b211e10fc2c490868cb73bec79e4589813e0594124883d0cad000e04f816509823f6c106908b0006162432d4003813e05942608fdb041a422c0288249011e00442ca958b281e423c63b845f01d23cf43318855109a000a2c4c13500a20924043808f24c652fc541930b210e3dd401f845d0cae16248fa85ab10a62cd232dc01122f91306845809f06a619ac7df815b0cb613047898f4a8983027c1a9908b041a19ac7df815b0cb63fd40c9818d0982022c00880e1096a423c51b81af12e645f232dcfbf035207240e58f4b1eea3d1c84b84e10ab2196a4a3c1e71093027c1a984ee8cd7027c1a98081184d0836845809f06a60834040866b184e3f6a335c0811fea027c0b284a306a60924324866b107b178484b466b81023fd4a2281ed1e96216c4748657210e10fc84794d7212d195e028803f08ba198a324c0811fea036c31bcf7508170764277420d8946422c04f8fbf02b6102c7fa84c11fb6041c84b85e10ab22d9ca22897b001e3d2c10684d12bf516267df82490022036c2c48c5d290a59cca7e884309a231dc2d48e7513e219848438df31e9516267df80110a9a155c9c1909289833efc84b8ff5031a027c0ad83530ab213047ba81d709dd1306045808f0022036c4f282b91fe62832205c09f1f7e056c845835308163dd42608fdb03963d1c84b855909c204f4423882f29e22772260c40b2116) (ReplayFast.packedGroup 6 0x503a066c11b2285029e18193f88117013c8854081895a217a009d39f25f90046425884111fe21544ad8584800702047fa8003002206347ed401181163dd4076908f01023fd40668f4b014e39d4001909300263efc00886610946332484585570a063bfa076c003212611ac0408ff50bde03347a580e100263efc84b85550081033607680cc830b134493e40cd830a212c47f8003212602047fa80131f7e05640668fdb202a423c21f908708ce17ac2c240cd800603320c2c0131f7e02040c28ff4814f004c7df80811fea210c05380ed030b24dc62e86531f3503b60098fbf000618ec84940a781023fd47a580e110ae000c84980131f7e056428181ec8007000c040883d1fe9000e0098fbf01163dd400180111d5203b48478d0502ee05f47cd906f030a51e4191904d014e24dc106908a814f03cc66484eb0d9a029a0c2c0131f7e3e6c081906f01023fd44218841106e2154a3d907f030a03847a5843f03623f6c77480a2830b004c7df808113ae3fd2076c0811fea004c7df815901d203b47cd833900263efc0768f9b01023fd4074808b1eea06140eb908307ca41bc0be909702b200442ac908b03da11d415c4185a12e004c7df80ed1f3602047fa80e900223f6c31494a912f653f4845854d08ea3c041aa906e81db425c0458f7501023fd40768fdb03ae078a076c17701023fd40098fbf02b200440768f4b1dfe51142a684b11b1e421a076c0131f7e022c7ba80811fea000c0768e0119c611ec84590870ab20504093c4f918b9004e0458f7501023fd40019097024e3e6c0b58185146a341484785e7002603b47008ce308b611ec241908b210e135c1fc84ad1be2141442f8ecd11ce0594465906f06060902009c08b1eea425c0e98fdb010207640938f9b030a3fd40b580031a0a423c2f38597146a420c0088ea91e9625ac25a8a3900da0594330801320de208440e88270fba232c42688eb120e421c0c485050b7e0f8420c837509b6134c498418581163dd484b81d31fb602047fa909302ce17940c2829b211e11ac15d8f4b288a010425184b10aa2291215dd0930536423c235818501163dd484b80811fea17940938f9b00a60044020854d1e2e06e4087429b830a022c7ba909701023fd42f281271f3605ac029800301e6024422d8473211608be2a88040830b022c7ba909701023fd42f281271f3605ac02980030022035c0748091211e11e484385430769049e84b80811fea004408e812701d203848478f4b087e061484996850bca0ed20c2c0811fea000c0b88a34824f049c0458f7501023fd40af909703b2000c0f684ef0bca179c0b790931a0a423a093c08b1eea074c7ed8857106e049c0458f7503a63f6c0408ff5106e028c08e801102e2061408d859308f63ba20c2c0811fea022c53a8f7481170a6c0458fdb01023fd406d818503aa3efc84b822f035e06c47cd8f4b0bc2278c7e78ee909a2138408d8668845f41fc0408ff501163f6c0c281d51f7e056484b829b01b600444f2885510ae210441b822f0a2a06b48478f9b136e366c6f1908b20de153423a8f00845f02047fa808b1fb6061484b81d51f7e05644f288571cea2154923829b01b63d2c0e28095265253c419680b30576423c2709087094611fc84585651f2d06160458fdb01023fd40c281e3835e2f520c2cf9b045e215c73a8855248e022c7ed81e31f7e425c8418193032202047fa80db00222f540d88f4b0bc202548f180b30782061425187630de908be0408ff502be08ba0f1c081018604d40f1431790c6207c79e42bb802206b46c78f4b210e0254196429b81163f6c066c0810535027e30d85d88117020415d83dd011602047fa8ea90212027c0b38165212641bc1a1801b1c71027e045918d013202047fa90970fc2423c0b5805502fe000c008876313ca178442b868d1cea1344270908b08e6024449d80f922fa19447a5408b81023fd47cd815f020a022c4c790968117022c7df8f9b020a02047fa815f013e036c00180112b260b8c06692fd030a491c18b8855212e300c0f68a730bca423c84985c702e208ae08d8592819b02047fa8f9b02be022c7df80db002203340f6909714e613842f2908f2116424c2398350830b0204001908309de0a9c0b7904d066e0db2093d2952125033604c8f9b020a215442680cc81173e6c08280811fea057c01d817f013e026406d804b01863a8c09a81db077a049c42a885710b6491c420884d106e032462e808b030a1b843b988ed059208ac13c8a2d1139049e7cd810501023fd40af809901b607b41b8882d10a203240c281870816210c41b81268817027c13c86e102fe030c040813503b60ef40828ff502be00ec04c80db0096317404587730592341c60d883b0456468444e888707d629b2115c54d09a2089c11591f5002e116c21883f708a2422a1b8c0811fea3e6c0af801110722114051959318ba022c2be82e306aa153418c909320de05f46968592813f020404f82bb82fe030c0ee409f813e02047fa8a25248e2154754837107ba425c207906f0576104c84981670815104e0848a1127720d0c288440fa48e21540408ff502ca2792205c5e52c510f76040817f018607821b8c09f01023fd4512882d10723e6c0af959305c60dc4277816f29f10dc60408ff5144a3e6c0af882d1072564c171809f00060d0418b906f0532))) (q (ReplayFast.packedGroup 6 0x3eac01d815700ee1ed4125821b207901de02c90d508be014c05c80df00ee0fe447385b90a110fe602a8fcd02ae00ec02b9061011619ec872409b81be141c47188e5248e39d497e85811fce06b47a940779e8240f402b9061049600f402c90d500a602e402a8fcd009201dcb248faa80ef037c0ab88f10b721ed2011c48706e20dd403b805900ae0124011802700a6015403d80b909a61b2cb1a94e924c604cc7a084291f2610247e690db20c243547d5903d21a2037c22f810302ae07dc12583f9102e01c440887b50ffa23742528415095e026c21d961d1599102626994e9092e0f2420489a489a710245314497938a0f141e08a132c2228ba21fc9b10b6e26a21a8c05700aa0d421b9c27512310dc61ba805900a60dcc2798e191242299c21f8a5b0b8a17241b8443f9242299c4e88a570b9e0f7452c4373924210fc1b98a67090f0dd402980591c3110fe1ba837300a60164b33849b14423ca44e44373877a0dd402c805700a6248c2798e1921ee419487e843f14be18fc4b1869f154219ec52e848714c61d3c35e861f06e612b44d08a3086e7014c02c84f306e6296a243d13d14621afc52944518dce15844ce443fa412476c52f44138b760ed2207c2d71e690dd649087f106ea1fdc2ca8fb28817248c56943758fe20dd455483dd157255cc540437586ea102c1da83dd14dd102e537957318f10dd62db8375153a16ecab98a3e86eb1fc41ba805900a601541ee8aab03e607740bf8191143e102c97a8a888817174c19e43dd80a601540f9966e8717016402a92f486eb014c02c84f306ea1fdc52d437580a601642798a6306e716dc529437194ae412452c435186c6125a19cc5350f861de43b343058ebe0b5428842bb80560b544cb821285730eb4584429b97a22f9a146c9ef07422732120c9c30a210836364838a83c7392480841d7a1721f220d8c2b704ea1c6a0d7c5b1076904ee31689d50e21006e084815327c6006a05cc0591f0602e47be813b036e3ccc0d58f6500aa3d8c0da8f5f02ae0d4209dc0b91efa04ec7bb8f67036206bc7148f5e835f01547b18103007605640eb8319054a565409b82e3035e211a0ebc03b02763ddc02c8f8300ae3dc402a8f6300ee01e41b682e3024659c441d85571f6e3e1c3d38f8a817308341d0820d075a078c05c8f6703ae06cc7af81a900b23e0c02a8f6300ee01d403c807b060a25dc251925f13320b047c088df1109083605c8f6703ae06cc7af80551ec6078c3b181a900b23e0c03b807500f201ec18284a313323e0446f820d1456497c1608884841b0e7c0f187631321078e05c8f6703ae06cc7af80571ee201547b1802500f2078c3fd829a83c702e47b381d703663d7c1cd813b1eee01dc03a802500f201ec6a683051eda452417583ad13dd075e0eb96491e6602e47b381d703c63e0425b81a71eca340c09d8f7700ae3dc417183030cea3db20f1c0b91ece075c0d38f651a063ccc09d8f7700ae3dc4013807b03c60b8c1818f6d084a0a34251935683c759240ebcf33073604ec7bb80591f06015c7b880551ec601dc0128f5f03ae3db40f1820d1e824ae48a78f8b0c7e29e4abd89eb07562b4a106c02700f610a47af80551ec60b8c091883b122a015c7b881d71eda01647c186170c5a3e2c128863f08c619920f1c0551ec6015c7b88f3303ae3db40128079147608720ebc28d0ff5063671a81248173009403c80b9053602e402a8f6302b201647c180571ee201dc03c803d0496075c7c081e32c923d7c0c6883b11be26f47c241e380ae3dc405c80551ec63ccc14687fb0481075e02b8f71049601547b1815900b23e0c170845d03ae3ccc749828d12a5075e0eb8f5f017259220ebc0551ec601647c1807700ea01e403d83050946266205cc0591f0601547b1807700ea01e403d80b91ebe075c7498dcb11be0c1425189991f01075e17180551ec602e47af81231076233401d815902763ddc02c8f8300ae3dc40138fb71f16078c7b693551f02083430b81d7113d083601280790439078e17180551ec602e47af8123107621ac01d815900b23e0c02b8f7100ee01e4170824b03ee2d3c10889bd23ea3ccc30b8f8508ba41cc7c040b985c601547b1815902763ddc02c8f8300ae3dc4013807b06063db40d881e31e660a345a78a4110d211744108f8122de02e20f1c1b100ae3dc409d8f7706063db4125803d05c601547b1815900b23e0c01382e1035a1d8c7b281e3094608347c294e71f0211744f88657148223e42d4839f10a20622106c45f1dd9078e02a8f6302b201647c1802700f6109454086571f0106c60738561000506be02a8f6302ae04ec7bb80591f06015c7b880251f6e3e2c0d787a704963e1c7b68547067106be02b8f7100b23e0c02a8f6302ae3edc7c5813b1eee0b848fa8461036104ee02b80551ec61f7c10682b9035e04ec7af41af85763ccc01c80591f06009c1b88f6706e606bc231845d1f163e049aa80c52a5106be106805700aa3dc47b1815b03c6041c1f58f65035e3df21b8cf3300aa3d8c0ad80591f06069c7b283518b123e2215dc1b303720aec7b3434387d2000a19cd2b91f010aee1f58f7c85730b8c01280792c923d7c174829b84363db2120d6491ebd083602c8f8300aa3d8c2ac8f8882774b5c09d41e3849e0c8c39f41d78a8e06c63d38f86831b0bac09140ed8dce) (q (ReplayFast.packedGroup 6 0x258c8c8821918d21f141d6838f00321f1c615451599721b6c3b483c9197646ac4af8805043231a428a8bdd067a45f228accbb095744a458a43b98ebe0b4403d927e876f0edc4908cbc876f2c541dc8b87076e31a44408225095624e415544ab8ed6105a1dcc881044a30ac3b68b15082e2e1a1dbccd90771086610c83b7196d0ee65c38cbb00e61af410c8cb6876f1af40398b8684331d7410c8cb90eee27fa10cc3c30dae470410c8cbb0e4e2c5210cc95f224a25d45ee94b7170d010e341821926b1007e4908d1d003e346c5938043158631f200fc04318fa248468e83c3003e0ee45f88b272776487c4b391c119b2346200fc01f12e6346a00fc04318fa2c9c1d086c51242007c68e4043876e25cc0214415910a13e4aeb4043964e346c20a89a119661fdc4e88b271a1a1b145cc8275076e0adc1d68ee1008634741e4876b0e8e445c4b184ab2ae9105668d85152bc60eb45cc82b705a21b1413a83b71a3a0f247ea88ad03ce222c68b8191147610540df8d8f021d14565f885151a360ebc3a981b117311456103820b018a345a1dbcb99200e347436f839b076e0ecc68d8bf1164e0adc91f85151875146e38f8719073e4f0228ad129129e44348a0869718fa24e43a3401f803e2e6209ec15924e604f2283c6fd08ee1e54326856b24391416163839d079d0c1629295de800b001418242bb800a0aea281c0051295127e002849e834300140d04007800a001a280c0050a0113fe0028d7289f3001470844db800a406a269c005203912be0029646894b00144ae4497800a190a243c005132d043e002810e85db00141764451800a15020ccc005033111360028ef4887f00143184415800a2e9a207c0050e99102e0028a6488130014a024407800a27821acc00506b10fe6002897c87d3001465343dd800a33e21dfc00519d10e2e0028fd0870300146604375800a11321b8c005190d0d460028c6e869f0014620433d800a3082194c00517d50bc6002851a85ab00145e942bf800a2f3a0cac00503290ab600282d4851b001457e4243800a0d3a11fc00515a1083e00291f8817300145654091800a2b2203dc005158d01e60028ac080ef001455d4075800a24ba02cc0051299015e0028a9480ab00148ba4035800a00d2029c005012101263668619080e145a013c3c1077e2daa011cdbd2021001600280b903e6014c02a81dc804337b40de4005ad2a0014010802300ae2b4c024876913de2704b0f895f224a52dc515877b00f5008e02b80210092283c1e3800513de2b4c8e089611136009cb694021800a012403b805700460dbc01080790ea62cf416380751415008e00280210092001403b80590046015c05c84fd0ea60eac1078a0b0dae1da411f89fd0b9616b444b8a030d1e062c34d8a00847f008c28785b913f5083e024876d078e1a2411f820f279e5a6c36a86dd0b8a090c52f8aa318e21a841c0420f86aa0b141d5875312c2257c449889b100a4c5c17892c9148e44a42db888b041d08fe1e3868906aa0b143b683ab0ea61b5c8e088ef2c0e40644b0889311364c5c1788a470b6e083e12981f7041d016602c89df140a248c55889b1120a2c3c4d740778ef601dc50e807b87a6103a03bc057000a02e4024802100ee2ac44d585ad151e250455140778092001401082c70ea60dbc03c80758ed2543202bc059124500864ef85b713b1001603b8075000a2d2c0244005804201d4011807b0dee1abc35680490faa008c02c805700a6001437186f307b6435483090e5115218fc4dc407b804201d4024823f145627e44cf91c712be01ec4bb423f851a1db4164823f087e270211fc27926420e8411f428d941e28144cd85ad00e6280c361861913f5090e02c8057255508fe5a5805900ae28ac4e08a0f05921db48e3932112c625848c8889b004a4aac01340258dbe0ab41f48328804301d40108025050501ee02491252d76090a03ac0b924be3ecc03a802300f608fc9f28528847f016402991e881735a5405c823f03363eca11fc23f0172090e50e8a2a847f5a5402483c3017205fc1468243130624ac11f4243809205fc14683c300b2015c2d682bf04861b5436b92ab03262a8a15fc19313010a361e1805913224a4490f89672382102a05cd69500b2015405c828d25ea2a4a146c28d0b620e2c535428d80b2015497a83dd151102e60c883dd00921dac0bf802303e6551c1de80b90a1a0a342e785310fb6257c8dd859b0916292419e8a16851b2aa44e78a3c81730afc14683c3067a2aa405c8a62851b287c3e78a188173240496f404980921fdc05c802300ea01ec55f828d0a5229447fb85ab09362aaa146c0b9157e55cc4c940b98fda0126490804880f30a3403c839d1455026e82e8323214101e61d5828c80935a5402440778ef60d42024cadd150a01241ee85b1155501264908995157e008c024850f14a216d45424049804601d403d85290d9a125455f81931ee62a142db8adc804f2704569822d141d008e1ba8371090e008ca74805900a6114453383c91349008e243837106ea0164013805300f602e486d90d508be008c7d5809b094612b421290d080470124171837106ea436c02c90d508be014c05c80df00aa3f340118487024620ec47485090b72141a024c37106ea436c02c90d500a602e406f805720c201547e68023090e012401280792c92) (ReplayFast.packedGroup 6 0x3a406f85d11c5d090606b8145090108760308ed308c2014403383371d5601743068607043a3b146f58ad51c9e463401e8dd710220ba473c421d80c23b4c2308051063201743058607007e525c03888a711a2106c2a3835d1a76375a033c3371d56095472782411aee09647458deb1d8a1ccc0338345067e018476987ad0a0e3b240fd8265129208740b586810c16181c11f8e7d00a63b3c6d880fb01ee13647178d8b0bde12c46f8406180c209842e38e6d066e3aac95f824104ba09543998edb1c9e460c0fd8deb0c4e1a9474845c784c2093c128837f9d561e9c76d426180c2375c01d817106320174306860904c239b4027823310de21541bf8e2f02a2171c6d880db1002116c2c985db00ba58a22e3c37f00c2074c0df437f8632183430482611cda08cc438804f00c2375c01d860b038e385408285d90ff9098619b83411d563b041bf8e2f038e38540b8860b0c120f8c74580fb04c2338c20581cd1d923b3c6fd8db080db1524036453f84c201da1d1c5671d92014402e816908c654521bfc3411d820cdc19dc3e51d550a8e07480e71d9e3a2c130840a848335dc127825d04aa39b476d8e4f067e0d1412041a5a6a638520b4c60b0c1215342b38ec908c610f20b1c24d04a23a2c2038eda80db05c43058607083639942348ecf1db603f41ee4061a31a058c0308eab06320174306860905c601b47368e6f046501b60308ad502c601b47178ed7021235dc1a281fb0da60b540d985630a7e362c0e68405080236c47648e971d89058e0308eab02e235dc1248259049e097412a8e8b1cda3b6c727840b067e0d148c6813b09061c447678ec500a6371c2b180f7228636c41518d8b0bb60694764406da31a018475583190c1a1824036886f046639b41a0815587ca3b02036c06115aa3aac0b8805d10aa0fbc745826708163b3c76b806b81d23ffa030c335066e4dcc8c6405d8c1a1824035805d1c5e057c0b281591bae3aac6fb806106320cdc8c68e6d26720dfa030c05d1c5e05646fb815f1bae059475581671da605546bb801a80bb01740e38df702ae069c6eb405d86760194036860b1c2a0174755816902c2056c7698dd71bee319476b81cd0a9a159c6d88ec900271384009405d9c2a0e8c6eb81571bee058c769810500c20174306860b0b8e24943fc85d9813217460e68db08b8f1e9c76d806d00d60ebe30486070ccd0e8e19d806500c201740aa8d770c1a182c0d98d8b012e0e8c1d78df702ba041c76987f9103a0cb40598ec5096a1f742fa8ece875f06cc6c581cf039a3b046d8924114f23a2c7278289144d0e8e0d98d8b012e0cec032806100ba01ac306860b025e0dfc43288690ff2208408383a31bee1de4632437f8c1a181c1d7433b80ca01ac306860906320dfc769816302ba05a46eb8df71d56069c084833706763854736823310e239d41d143af85c60c0c1d743a39aee06cc6c5809701660cb425184b51d8a3b3c6a2830686ff0dfc6fb815b1d56055c6eb831900c20174306860b074639b413183bf034e06cc23d847f1c2a362c7628ecf020e025cae395068747055c6eb806100ba01ac306860b0c1208cc4388873105a0e8c6d881c91c2a041c3fe850b812e10360d98d8a8747055c6eb83a301320f060d38e14875f084472743a380ca018402e860d0c1653243fe8ec1020e072c70a437f86320194035860d0c12071c0e781cd1c2a3b046d8809906fe39b4119883129910dfe0e68db11dae054419b8eab02c2375c0d981f31b163784994847f1d9d0d6e1038fc2864f16dc00c4121824234a2190c35b03d20fca179cf1f23550ac69788210852f151408c4235812e039444141a1833a068208fc11f1342075a0fcc50f0dce1b347f88ef283af04842d885a903635a546b541218c2e04840d88c8517f21d5c35e83a5058e2e841e081d683632fe44bc8d2f165e0ebc105875703622e8200bc01728d904862ec8d2e823f142c2e887570c2e181c3dd86190c0614bc30d8a4f14962c8463a86c104160b1c1d182770c3e07e489896a1052e096c08f85c70166048441082f3141221cc44a888f03022a848a0881b0c464eec20687ff10320c9c14e823483f30e8c163820b0d821d5c43f89111126188c2a482f2823f09dc1d182c704161b04297875711f22004410886f0c62047c31b829710fe21ec48888930df64504177837f2776060c19082b1046a188c0fc840d0ff108d631e82348c6f171c059463184ee0e8c163820b0d821d5c50487e3030602ca30fc65f19be16c466c8ce08b8f0e8c04b85c68c37185c30c85af0c05186630c861b12f2338230dc5b1197918662d789790c35142e28580190c32186e2d98d2e8c33142c30b85d992f2180a285c5d90b5e17442ca850b13a63382285c6cb0fea57c4590850b18e917662d785a919a917465f485af17f1171e13b82c714120dfc4598aa10a92447a2dfc1e503be03bc06a459b8eda3c9a0cbc281032e0e521c6c38d00f515862d585af0769146628c848689ff13fc04684968a831504b4a8b828a832dec2d885bb16fe55cc5bc45159862172c61444ab8b8a174465443b7a1b217b4807438f8a4a04ca10cc1930a05006649083b719722e1c36d8cbd0ed20f24b4a8cbb2356257c402801909562f7200cccbd2d2a32ec10c8c6905a22c541db8b87197a5a5428a8cb90db61da41e48cbb2356))))) (q (q (q (ReplayFast.packedGroup 6 0x75475981d31dae25a4760854d1b623b241509313106601f20b7c1691c5e019c745816f013209820b7c10502d238bc01d847b02e20004767806100ba1834305816f1b623b5c03588550ff201440278ec91cda5b544b780d11cc105be0008ecf14e63b5a0b4c0011d9e019c74580610c1a182c30481c7039e073470a8ec11dae36c46fd82a1009602647648d8912d220ac08081090ffa00ec6eb400180ce3a2c030847900023b4c0b78e2f0f3a071c1248e15039e07347608db10542037404c80c7105a23144348873046239b4131825f04ca3aac7278edb042205a46328dd682df05bc2f08ed682df019c74580e700023b4c0b8806100ba35dc306860702de375c0848c6527c6158c00d918d1d560b8c388825903da2174727416f82de3b2402880671d16039c0008ed302e2018402e803b03da2154469886f1dae07ec0a987bf034a00c470a94e7012e362a0fdc1710c1618242a68169087a110476d806f09c208c46d88e6d04ca34120b7c0011da605c42b389ec800311e414e816f0001016e305860908c2016a0b7c03b0072375c6c5816b01f2014a000c0011db611bc0338e8b04b60a740b78e2f01ce11e41748ec907fa3b5c2f281fb028e014c0798db100961bb20fdc05d2a5e36c40258662800305bc71780671d1601846bb82a7000239b41008ec9049a0ba412c82531d56393c0fd8a151a9207fa126cd770c1200ec01e8989049a375c727864b006604ec95c42e980a2039c02e860b0c122004469843d0aa23b5a126c03d0072393c5fd8d8a84030ff427484bd040100061268000854f019c745816f1c5e039c030805d1aee01bc2308ec907fa13a425e8ed70bca0804736823110de565a100c7910c9a08042018516846318343048230853b019c745816f1c5e0a9c76d8271051108c6118829d053e3b040ec8db0854f092423780011cda098c144c3ef1d550006073805d000209866d881d9046f0f9c7604001809e1834304829f046221bc4398801105a0004063423381321fe20b7c4790f3a03f40e38e15049205b40338e8b0c1a18240e781cd1d8236c406e82a1292a20b443988d7046239b41318c891d56090476d406780ce05563858ee0828711bc259824080cf05bc0a180670a9a38bc7678ed30bde11ac0748ed3008238ba033c1551b62012c0308c651bae00ec0b78e2f1d9e050c76985ef08d603a40338eab00ba4e4402e91ed11f23b6c12a824f1c9e083e6f58e6c82ab05bc71780671d5607640aa41a58c1a182c0a981010ff2565a0a1c16f1c5e019c7558ecf00c235dc0b8847b02863b6c1378e7d041e36c407b8d8b034a161c0a941a58c1615342b38ed71d92399c4199312828705c4074806100ba1834305825d08da050c727826700a6371c07b8db11b16012c01c8625012a0e8c3fc810102a5050e12e8061007a0e8c7598c651c2a375c0a1821082df019c75580610c12181c0b78ed308f6101c03b853f1db6397c1338e6d1c9e069463281cf039a375c7608db105d20a9c9b441a5807a18243038169074621b446d416f81f605b40338eab1d9e0174235816f1cee014c736824904de099c0278edb1c9e090401e892d00e2037c2e8416f8c1611f42388edb1d92090449288d327163b5a033cecf0c1618240b7826d00ce01fc591847b1d92069471781c71c2a37ec2e841a584da01fc22d8ed31d9e17bc074822f1dad019e76780fb01e203dc7178db11b16025402e87e11dad018602e80611da6019c736850702de0cd476081a51d8a08cc1248251049a3b6c745820f047e03ec07880f71d9e38bc6d88d8b0bde0a9c6c24233846e375c01d81a51d8a141c0338e6d009e0184769831900ba1834304823310ee0a2413483451d16103c767846b04c2204a207c47901fe01fa1a2c507051209a418c860d0c12019c736823310de08dc6eb803b034a3b1419a8ec1009e0184769805d27423b3c23c879d07ce38ba144c3190c1a18240338e6d046621c443381a51d8a141c0b780611da6181c7278fd3068a11ac2378ecf1db608fc1388e8b11be0a246c540b590ce39d43038f992a26362c25180b4868b0c64306860900ce39b411986070a0e08dc43c892d10ee375c01d81a51d8a05bc027805d1026035c207824b8cce3b6a11bc50700ce39b418c860d0c12181c084918d270e0b8c727824b2675069628380671cda06946eb8109068a092c9c38e4e834b018476984670a0e0cd476080671cda0c6402e860d0c12151c10e88cf11a221dc41f8237054e36c40e981a48a0f019c73680611da60c6430686091d56093c11988711192141c6eb85c71d8a1766233821c8b8f3aac0338e6d049e0c643068609046621c443385071bae084472792bf00c23b4c43c892d0482370c76d42118c1a181c17482108a0f01847698eab0632183430480671cda093c1198879125a090476d8d77068a3b148c6847795aa1dec09d43458632183430480671cda08cc43888c900c23b4c3058607067f119c2a1841a84831824303825d08de199a033c3371d560cfc0308ed306320174304860700ce3b6c12e846f0cce24b4455835d05c646346eb82e91292393a10ec60b0c0e151c20d406782a2019c19b8eab068a0cfc18c805d1aee1834303821d0a221b4c4e1918d1c9e375c174821110ce228c1ae421d868a0cfc6bb8733048208747648477139509061208ecf04c3) (q (ReplayFast.packedGroup 6 0x540c3238ec882ab00046fb8107014d02be05781b31bad02be0308ec500fa3b4c23d8409298a0184762807d1da611ec20480831c2a130c0578ecf000237dc02e8ed70b2e24dcb39884b1b6222ec0c2812c815f0184762847b000237dc2a68de10bee3b5c2ac8ec907fa4f4c88994d31eb1020e0308ec5000237dc041854d1dae156476493d32a26494436881a92acd020e0008df7034e375c081803b009a1834305893710861ff40d48d8b012a07246d8407d80fa38bc76780831bae00046fb80af020e0f02057cecf00fa38bc0418dd7028202bc0d3850b1c2905060008df70aaa3b5a057c0011bee0134306860b08b2210c3fe80390819029e06f80611d8a00046fb804d00ba183430587fd013e210c26884d902723b242a692508107020c76b409f8c1a182c91540838002020c6fb407d9d9e03a42f7807d1bae151400094e31bed01f676785ef01d211ac0308ec5000237dc02e81ed10aa234c0388ec92a26128c42f84d124a21534a7e8ff3014e3852038c60b0c12155c21e406180e23b4c303860b00c20cfa038c0610c16181c0388dd72876027c767847f015e38bc0bd80fd00a609240388dd708d2117403e8edb1d9221c427c94db10ce03c675582111c9d02be0578eab0f4a3b8204fc0711bae018430586070a923992038c061007e182c303806d1db611a420c809f1c5e03c47558071000237dc026805d0c12181c0038e8b04b6039c9c940f1813e38bc057c60b0c0e01840368edb08d210641f78e8b095a055476740a38ef2164a04fc6070c1601840368edb08d210640d984b71b1501c62568ece80db1e847704061919e231c4688877248e20fc030845b00de119c232846908ba3b4c7678edb1d9201b474580711bae027c07980f91b62362c8f194f1053e134473693490066407a038c84100e1027e0008df70c1a18240bb83e919de3aaca9a8e6c80e300046fb947902460d543d38eaa80db01842348edb08ca3b3c2338ed311a220fc0008df700ba08fc0bb87751bad01860308e2f118e21040008df700da3b4c0a08dd702ee01c407380e9054602bc7458ecf1cda385400383151d5501c601f88d100da3b4c0008df7009a0174038809f02323a2a04fc0011bee013402e88d1007e01c4124806d1da605046eb8177118e234c2058ecf013e36c40788ce30145027e0368ed30282375c0bb88cb1042231c469803f02c63b2404f80f70d9e362a0b1c60b0c12136421d414191a220fc0008df700ba1dd208cc25904b60dfa057c0e1014f06b46c5406d80c238bc46488f700ba150c2f5926680c3231c01f806100da3b4c2a3804b1bad01b6467887700fa2344463803f000237dc026805d0c1a182c03680d701f603bc07a80711d1636c46c5816304b2094c04a8e6d1d56393c3fc80a70206375a036c06d1d9e05ec467887700fa231c469803f000237dc04f80a39d92050476b409f91a2233c0008df7009a0174304860708ea338c124807101be03ac6d88e8b1cfa21b476d406d82f6233c43b807d118e234c48780011bee182430380fd08fe17d40298de10492153433390131db63b2427c8cef00d901f60008df70c12119c232846908ba3b4c7678edb1d9205ec07e848109f201b6a6d80679cda3aac7f58e4e80c3234441f80011bee018408c8dd680c3231c01f804b800237dc026860d0c1606cc0d38d8b1c2a025c08387f880030174305860700c200047628ed70096375c0848c650a9a019c76489691da6119c036841b119223dc2ee857e80db012c6eb810900c2019c76489691da600042a18ec480cf019c030804b1bae07346d88c650a9a3b5c0e38e1500023b14305845d00260364206404b80ce071c70a80011d8a00fc306860b020a07346d8804b01321fe446385d900da3b4a033ced700ce1784717406780c2027c70a81d51d823b5c0338dd718ca05a42a6807d1d91019e04f8e1503a636c40008ec500ce3b4c2338e2f00ba087446488572c51027e0008ec500ce3b4c2338e2f013e375c2a3821d26f6028a04fc0011d8a019c769846700c201743048c650a9a02bc6d881d91d82027c0b4c06118ca38bc6bb918d0ebe17ec17d833a815f0184632854d1dae000476280671da6119c717803f00ba35dc306860b0c0e012c06d918d05c61d7c0098ec90ada15ac2fd871105f6393c75582550561027e2c28ec911ea234c266406782e2018403387bf1c2a38bc6328dd702a6040401880011d8a017404f8ec92daa11d4268868d1b620764760819d08aa1d2a04fc05d0c0e15240c640679c5e0004762803f1aee182c30486070a9a158c2b485671dae3b24028845d099a235446d88d31192243c42a841900fa385477080670f42375c76d918d08421c44727407d80023b1422e8609099a23144858e2f03a607546d88ec109c2027a033c4a300ba183430581050ffa58a40f680af1b624c2c6c5400180ce3a2c00081c703aa01f2000c0011dad01f611b8e2e800338540008ecf00fa3b4c23585e302d23b240b781cd1b62137432395b482df38540008ecf00fa3b4c2f1846b00ce3a2c075806100ba38bc0b781d91b6229cc26e80991bae0324632882d0a9a3cfa0b7c2371d1505a60008ecf00fa3b4c2f1846b00ba182c9c5855111a623d42c2407d80ce3a2c0308d7702e205a4717807d1c2a05bc6eb801b051101f60008ecf00ce3a2c030860b0222) (ReplayFast.packedGroup 6 0x1e047be809f1f4e363c85d80a51e9e41f4a7a84d109c2430c73890bd08fe24ea052c07d038e05b40a981cd013e06cc7d3409f9efa3f7c08280a501ea027c3c08fdf1ce2127ca7290bd01ea02648659573267a59f442990c3105e53ea052c11d0385027e9c183808107432c26884e12daa42f203ec115038e3f7c86581cd039e052c0ce8f7d216e16842cb8c2326a200e4861407788ea1e9c3c98731066e0cc4202932a80e30f8c001403d84d200f2037c5e508c208ba036c5e1219501a67e4900b214205941aa813680cf07440e490b71fbe0c943f5887511c100f681c826320ba07dc0278271219a023c03a8003007a069c0d98fdf1e9e193c04b8b1310422074434892926ca3f4c17190bb0c2e46347e481070ff20fdc21440638a9a432c0d38fdf0366041c0c5875b1e9e165c8be8097030e4cb425194ba80c353c47be405d88c2119c85e83fd2175016e08d803880ab099c03b404b8d6215ba01cc47f0bea3782004c4bf08f203e407689f2800300046fb804b1bae040c0048ed30282116442180011bee012c6eb883700120a5c76940098096002402a81c4801300246d880611d9201546c580011bee01740e48e150b123b5a004c60b0c1a00046fb804b1bae040c01c804d00aa362c04a87fd108620ac3fc80611d92002402e805b126e51e48f1843106321f941138e6d2452393c08c82551d16001c755405b800237dc0258dd7020600e4026805500b6362a030c0551b1600046fb804b1bae040c01c80611d8a0134306860b07fa018ca72854d00ce36c404a923a80cf01a40308ec507fa01546c580091dae018ca72854d265e128c033406980aa362c00480611d8a018c6bb80e301b24cbc7458db109724d3c30240678096375c0008df700ba24dc7f9884312e239d4717950303923852031c0011bee012c6eb81030072002402684d109d636c402dc0d9012a027a02ac0611d8a0024a73802d001201842678ec480970184762800908f201540bb804b1b1612fc07c94c500a5012e02d806900c23b1401c80011bee018c76d84631d92544c2518ed700ce207473a804b10ae25c47174067801202cc2c080971b62029470a406380da015202dc05b00aa00e40008df7009a0174031886f00ce3a2c0718813121e01bc0368eda80df016c1d7406780aa05dc0308ec5001211e40008df70c12001c07f840b1cee099c033406380b6015401c80011bee013402e86090c0e249440080e101c638bc74584070495016e0308ec500aa05dc004824908163a2c12c825b04a63aac76d8e4f0c5a1fca02aced300b601546c5405b828200240308ec5000237dc7cc81b3035a3b247178e1508c2049c03840558012018476280ad00aa393c031826900b5018e05680551c9e018c0308ec5000237dc6bb860d0c123aac037807d1db64d54316803308020ff417e821f142a3b24288847708c201c46a488db1cda21dca9a407d828200e402e8143048217ac492804b1c5d01be01c80611d8a00046fb804d0c1a182c018810102164d5470a8edb012e200c120406380120184762824900b63aac12e824f041e3b6a02dc175270e042ca9381c080ab0184762800908f2015412982551d163aac07f84ae80ab016c2f58e2f034e015470a405b8282017402d8edb08de050c755951b00720184762800908f200046fb804d00ba47d46c980d7095e3a2a02dc0390012018476280011bee0134306860b0c12018c755805b1c5e03f40b981a7191238547368107012e56347f5405b828200e400480611d8a00046fb804d00ba35dc070805b027a3b2418c8323040239b2031c14100720184762800908f200046fb804d00ba05d427c83e9047e38bc06b8e8b00b607b476480b510ad01560a08039000237dc026860d0c16041c04b95808073018476280090076375c01c8d8b00c603e425f8609131211e452a842d00aa3b7a031c0f908f205dc52a805280130184762805d1aee18243038ecf00fa3b4c0418e2f001200ec01e80631312375c72787771e7a216446b8f2d1db61e6c09d86b280133b3c0418e2f01d201f476980611d8a00046fb805d0c163b5c2f380091bae040c0f6885510ae216c469884110ce23a4701943d1d92153403740099d9e020c7178ed70bce00246c580a701d20184762807d1da600046fb804d00ba35dc08581ed1bce21642a68d8f0efa180475587a11c4a3b6a004cecf010638bc05380611d8a00242f6807d1da606b46eb80011bee040c074805d1e7a215442b885b1082219c474943d0a9a05a4764806f87fa4944a8984d10946217cadb806f1db64d543d380f08013029c6d880af1bae00046fb8103010638bc6d88ecf00c23b1403e8ed308f6017479e885511a62104a1e854d02aa0024764415588be058a004c00924a102be0418e2f1d9e01740d683171b15029e76780011bee385408380af1b62026405340af810638bc0008df71c2a3b3c07480611d8a0174349869902aa025c6c580af109e17b4a7e8f3d2952153442a890902d23b249288ed709a2165c2eb9199031105a676780831c5e017479e885511a6182c304845f030a10ea0aac0011bee041c026860d0c161ff4057c857010638bc767805d1e79020e0308ec500fa3b4c23d8ecf000237dc026805d0c1a182c0bd80831c2a041c0578d8b0072039404b87fd0ff220740aa8db101de014c124881108be))) (q (ReplayFast.packedGroup 6 0x27b485d401b8022004c2a690cb001e3f242ac90bd007e402c0ac807d03da216c026801b0cc6003c7e4804d1dce0054866825d0952428481c860f270d00fe0bb803f217627b4300401b82ee0054866846908da42ec4f690c2802b0c640078fc90f4e457c04d4013801e3f24805815900fa07b442b8e7510aa21040088ee729fa04f4a1e8fdf0632040400581ad1e9e0cb47f990bb094657943be90a11afa0c8c82e9153180500460078f1b218e402c865800f1f92056403780112186116462e800b1fbe06b47a7897101c2215c7f980411cea128c25b846f00ba02c485d90cd299a1c24327400f801e004c2ff804700360ed2007c0470036003c00a8013201605c40278c651d66054c7d38fdf0202057c34694991efa03a407381d9218641fc85b80071365013e023801b009e163c1da404f808e003c009900b1dce018419b87a700f21e7c1b1905d219a035c03b918d009e094485e8fa708c600ec3a240618ef6011c00d8013201642840b283ef20fe01843af875d231a0ed47d3807d0256526414281051d6207547ef406182e2004c80590cb06b23ae422690c31efa3d3c04a87e0808f004c036900a8037004c80590cb0bc2003c009900b00d6431c0b8804722864e0c2c98e3308b611ec23f8483217a42ec86190cd00a200fc074808302a6006c017863904b6094483f918120b9011e03590c702e2003c00a8013201601f40308475008e1dec04587a726661e6c04f90a12176430c0b283ef08ca217c83f84b1089a3d3a045c06b218e004c805807d00c2011c6df918d1f4e057c0f68855248e052c04583fd0127152485d408b801e0054a728c97047a024c06980c91ef9011e0b8800f0026402c7738c651d66054cb6a80471f4e3f7c0188029022604542c386eb0eee3cbc3148767274a00148c1828480c3004c805807d00d6431c00a90bd0116430c22f8061003607b442d88e90a11018685e845f0026402c03e81710b1e1dec04187a70f3642840b283ef03da41fc42a8e7d089a491c0308f4e8107004c8058dbf231a3e9c0af81ed01062162045c013201601f403590c7013e4334231808b02be006c7d38dbf2319027e0b88013015a402a045c06b218e003c009900b03da21640458c651d66027a045c1710026402c0568083a19a36fc8c68fa7007637f404590a1066e417203ec0e9014a430a035c57b001e01ac2a28fa680d7319495e918c801f3b9c035800f217a15b42b5807d010658248c681090ebe0c1c3d64083a196004c805806b218e179405383b480c30054030407d801e42f42b5856d2196004c805806b218e17942a680151dce01f42518083218612fc0e081c502220c1c2a7408382ce03a466d407d80fa003e009900b00d6431c0b390cb0bca153400a84610b0a23d447b88d31cea28a421c90bb07ee003c04190c308f2109480584a3097e3c3c7a740838a9a005403590c708c2004c8058167219617942c288fb11d203a4284406b8026402c86580830bc201aa056c7a7047e40c2041c151003501ae2b380150026402c03590c3015a3f7c3468f7d0106038404c8f4f09ce152a041c06b0106430a056c06b2186004c80581d31efa036c041406b8a9a159c85e845f002a004c80590cb00d6217c42a84a311a63a1ca7f90bb07ee55aa053c0a700261802053c0130bfe004c80580a50bb6020e0b88567217a15340a88083003705c4009900b1dce05940af90a100363e9a052c0e101b602647a78f7d0a1a4c2a041c0150026402c86581ed10aa216c92389090baa165c7ef81d503a642dc7be891b0196118c15090cd047e41fa00ad0cb002a02940418567217a13847be81d3013d020e00985ff0105029604185db0026402c00a8fa702be134486580a503aa074c85b8f7d01b6137427090c3217a494423984572c5242ec42a92470bfe3acc8a6800b038a532407c905d047638ca052c015013f004c0df4083802a004c0df808309a207540c991d91ce1020e009900b219617840a881470026402c00a8fa702be00ec26890cb076a027c2b38083217a3df426b90c3013203cc68281ed04920f7442d819f2199027e7d38545218d026607080db1e9e49f47be406f81d211ac020401582d60424009900b21963b9c8c6875f002a431c95e8c650ef21eb43d483070ad642f426b806f2186035c1fc4015a31a05ac268801321963b9c00a90bd09ae13848618f7d03b2341472a835f003500562b394e52daa10143874013838e3f7c86585970026431c2ee8015031607cc0a881cf189e42dc3bf8d5307a22eb201ec1b31e9d00560e38fdf0026431c86581cd1efa026400a803c80fb544c85e403d9fbe3e9c08292950b2e0aa200ac1cf038e004c86390cb1e2e31948e990b70bba07cc5c0401383e6029423f879d01fa027c0e38fdf00fa15a42b3854d02da432c0e681cf1efa42dc04180131f4e062c2cb803d216e42f48508071080e39dc9fa90cd20ba0c7431f8c5080273df404c80fd08fe42f408e801500060a8406e80c7002620b42318839219a13e413590a1053240e200ad0bd04da101c71d8e7700aa4fd485090cd20ba0a1418e8bca802700ec7be8099049201440648013105a005447c8161214209c41368263219a3dbc4f4905c814b071c7ef807d0ace42f42a690cb2186117c26b81cd1efa2294486812c813f054403ec16d2196071c03e8153039a) (q (ReplayFast.packedGroup 6 0xb4c10940af992a170c63d40adad2a317c056806518ad02b62db8c3e814f1bbc37c8516814b021c05282d1110a06441cb40a585a2024c0c882c101ee070204fc2d101264b8204dc7cd1fad021e043836b0262288a045c75f257a1c1434e40878116026c1b486872762021c899809b06d2022c3af86871922023c16880971102024c043909b08ae1ec43f6806512e610749d48e951f7a0adc844904b0c7e4252043c09b06d2022c34393b100ca023c04389730a524c748be409b857e0bb44b9955b22f9026623792ee812f098c12f830e8117025c23f82d10322026404580f903e206ea04cc177069e164a04bc7c50bea147c93f819103821aa43588294812709b4479408b890e45aa041c177021d020613392e080fb03fc9e640779f560bac81e407182f229e2037c191038101b60ba956c80d71b3423d84831d5901a61db85df0bc24032033c6070eae0b1444c40658fee019c0f980650d0e0164300406580ce01a403687f70e2a149c0f996611242163c2c889d100de575c38a855d00d61bc40de806509de01c4552813280e349fc1ed406f93424c2c3e98ded03ba00a4ae0406d80ce1fdc034871500b2575c0f996951b7e0d94aa183bb180501a63fb806703e65984490858f0b225a542ae89a113a201a429380070e061bdc73b805d052a1854035877b1b7e0d241a683d3231a247a035cfb507b606444ac81dc80d31fdc54840678fee4542032c793090e1e7c3594063810a021c8be80bf08a20bb4366937d0e1901861dd8af10001017639a8daa809f1d7c27f404d8eda5892025c36f1f45011e354804a80830f1c344403f8ef2163404681472bf900f6317822280371e5c35540159ae2047c6af40138d9a1312008c5c52d45003e3bc811b0f59002e0de83010381000600090c700163e9c0088545001e3f2400593411f4d0046000800f1e3500060078fc900163e9c08181571dca000400685db0022402c03e8013293207b442a8857108220dc49b9479024614b43ac82c506ae4f64850888f0f4e0bbc12b90cc80270034008900b00fa176c0078fc900163e9c0818157007601340f6866310aa004c42090c3126e15348658559229a42f485d95130a1a4942009c00d0022402c03e85db001e3f240058fa702ae117c23690bd219a07b442a8841126e51e42a68014802307cc006c00f1f92432c01e8fdf00220034861800b1f4e040c0ab8013201604949a082a5106a20ec2ac9247108242f423a801b21422e2c19190b720ba074429f89e71ef900f60058fa7001e3f2400690c30022432c009900b03923df406f89b7217a11d40e590b70206055c09282a510760c7c00d90a08027040c07485e7293100460058fa7002211ec0494011801a430c0078fc900163e9c0818157002237842a68139108e006c00996708037003c7e4800b1f4e055c01d804d00ea1e9c00190cd01d611b437f401385c6003c7e4800b1f4e055c01d804d21420a1402a800301d609648fa810d08da42ec6e190cc80230034861800f1f92002c7d3810302ae402c79e885510ae210441b8937024615347808068801b004400581bf00223f7c0078fc900163e9c0ab800d216e07447be90cb0b2e59cc2a68038801b11fc07e817b00a6003c7e4800b1f4e055c009800700f22a2c2438a790006417481c800d00ce3df2009c00f1f92002c7d390a119fe0a1413380708023004c0d48f4f0eb600442a6800f1f92002c7d3810302ae006c2518139108639d42c081c91ef9006e7e094d4802700442a6800b1f4e003c7e4900b2682004c00d8f4f097e024a00dc00f1f92002c7d3810302ae04e442088550035004e008854d001e3f240058fa70206055c09c884110aa402c3ad847f00263d3c00dc9712195004e7e0940e802325cc865800f1f92004c85e85590021004e01c800b1f4e003c7e4900b038a178400994e301b60102009c00b1f4e15247cc90ba8023432c0058fa7001e3f2401c900b0bc24d0469e81930b6234c2005c00b0022003c7e48107007e004c01e90ba8027004c861801b0016003c7e48047218e3c6c22c40478bea363a01ec00b03663d3c04b803f001e3f240838047103a213401e4047801e3f24196806501c604dc09c907f1e36004c861800b001e3f2423f80070a7e026a01fc843109e003c7e48107001606cc7a78097007b061c2cb90ca8027003c7e480131fbe041c00590cb0b2e06cc11a8f4e8037002c0d38fdf003642ec2a6800f1f9206cc7a784b72196025c08385972979006e2a6800b001e3f2400d81a71fbe041c01e85db0bea430c865803f0aca42f426b812d12162434462884511d24c4c09c83f700ca55ac25194d6807f002c00d81a71fbe11ec01e90cb0b2e003c7e485f52186041c7cb81b309463d3c04b80e50fa100f6005800f00c63f2200dc00b007a003c86590c70a9a002c7e481a704063f7a009c1a7001500460d38fde8017402c86585e1001e402c865800b00223b9c3ad80130a9a0534b15917d094618cc00d80d701d2036c01f90c300833df42758098807f136c3bc8f6b0af21acc29b82bb0121006e0078fc902b207b4a7e8ff31fbe06b47a7401382ee003c7e481590b26363c22d847508fe42ec85e90c309ae0202005d00b00fa00440bb800f1f92432c0ac81ed10aa215c4208e75002615342ac90bd003652a409b8fdf001606b43008f4f065a) (ReplayFast.packedGroup 6 0x7a40a74301a2860c02066c92117f9011e3e29543019a011a19bc75d0cf60d92140c3b3000104be3a883b4815f0cdc2d985b9180901be08983c5078e2bba01ac035015e0eb41914035815e0eac1d6803515ee16c457a403583e60e841cd819123be49fc0379399069e06fc35486b10502319409781dd006a49f4985917107fa4eda057c3a10736556a008c011015d0f4623990da874303641d083ad0b622c2c2dd9573033d0f2e2db83c18b5a007a1ddc3c7127209321d2c02d20410e8e2cf962c810b0234042858d0a010e2e348895f074a4c049079122870f17142e4825e83d336e41f9827b03d2005a1c2c885239a13221bfc3b301490dc694483ad056e3afa1b5c7510031067e0cf8065003216dc63643658f5e002c3d442158d0608549ac42dbaca60dc2149c2930fee354c10885b7003d0a4e16d8c9505263154164810104222d0cb1d801e85272d0cae98293181a084416d8c950742000c6df867b1ab21d3c4458957003e2a8416d8c9504ee08441d0865d0e121afcac18ccc85b70b6c149855318190b6e2258293181a0ecc5d982d116860adc10883ad0d8a49fc13988ad25d6007a149cb4305b6255c3ec829316850b6e894821085272ecc10886c507560adca9982751ab21e3c149414f858a56a2018c0310052053c16d42f1924210720fac2f103ea450a178c1f305e1047608e824886af0bbc0d842f1860237842418d8f036600e40d38cfd0b460bc2183c35719aa104c0d84301a7060b0217fcbfd075215da178c039098e0be2121c7c50322040c0ee411f8f5a13e43d440c18a261462005c00b023e03043c687990f4a1e8c3f6824303260b5401585a327ca06f425d955f19f9090e3e183010a4a0c1c29a810e8017047c060836906d61e9416a85fd00560bc46f681930015047e08f86b90e45047e39187ed01821e3429087c305aa00ac002859d07160dac1b4939b092a126c357879906c61a8c3d282430bf203f429489f5023e0c041818f230409047e35780fd0a5227d4239811f0976070a08fd27f06a60e6c17f8205044a047c60f836506fe0e144ab921b0b7633441558cd5195210dc322437f809609221b2c5b705d20d5a08fc1e7023e00641da85b90282588c12c411f83ce0fcc45f88bd224a2014886838506fe0d9410e811f0c3a092a1c2c7511e15090e9ea87a319f9049e0928b0d075a0922092c3a102390306060812707461d24121838507a60e1c0bc812505a90e1e06081270746090c1e98db7032614d429e8e392b160e1c2d143b7876e44a45728aea876f2d5c2db8b5c875f044c10e817302d226d40b7438789420e1a1d1c1270f86030435d838323cd0a6eb4a829a80c75a540314015ad2a00521bfd6950cf10dceb4a849886cb5a5445a404bad2a012a15ed69505790d7eb4a85c086b35a541f64357ad2a22321a8d69515e10d16b4a960c867f5a547de433bad2a3be219bd69517c10cd6b4a8da686635a5474a432dad2a5a02194d6952cb10c96b4a960a86475a549d4431fad2a4c1a18ed69520c50c5eb4a9052862b5a548224305ad2a410a17ed6950f650beeb4a90ee85df5a547b442e9ad2a309216cd6951ac50aeeb4a89ba85735a544df42b3ad2a29fa158d69518c50aa6b4a8c52854f5a5462542a3ad2a2ec2150d69517850a7eb4a8b62853b5a545d44299ad2a33ca14bd69517dd0a56b4a8d5085135a5455b4285ad2a2aca138d69519150996b4a8bd884c35a54649425fad2a34d212ed6951ab50966b4a8d2e84af5a545cf4255ad2a3162129d69518210946b4a8d66849b5a545ba424bad2a319a124d69519310906b4a8d3c847f5a54669423dad2a340211dd695177108deb4a8b94846b5a545e34231ad2a351a117d6951a95089eb4a8ca484475a54685421fad2a338210ed69516a1084eb4a898c84235a546af420fad2a0eea101d69517990806b4a8c1c83ff5a5460041fbad2a302a0fcd69515f507deb4a8c1883db5a5465641ebad2a2e320ecd69519950706b4a8c36834b5a545f3419fad2a31ca0c6d69519b90626b4a8b1e830f5a545764185ad2a2d020b9d695166d05beb4a8b2482db5a545a2416bad2a2c420b4d6951699058eb4a8d5682c35a545df415fad2a30520acd695193d0556b4a8ac482975a546b64147ad2a310a0a1d6951a4d0506b4a8d2a827b5a54689413bad2a2fda09cd695165904deb4a8c82825b5a54675412bad2a29ea093d6950776030208fcc711936323408f8c7a81c7038c932412594f253dc102412385be00d208fc57d0b9903063cc878d0f860c140c981c3037e03d42d193e509420302041c17301050476b4a95f282335a54ab2411781b216dc2d4969527520e7c64941158bfe102c300411396025a5458285bb15fe16c4ab98b0281b35a5406c4061ad2a0182088d1130f5d043636686e71de60acc0fc410b891212343de40cb8c0e032a084c11f182d032e3b980ca820b1b1c1b940cb8eae1c5a064c3df0192032c1f283ef20e1040e0b886b48203308c72d40f98af617a427181d121b103ce164822d0db6203a078c5b9064d03b60c8834e81d70f3488a9127122503a61e183c90a8103961e183ca81bf1d2416c811706a103763bc850281b706fc3aa81c081b307ac1d082b881af3dbc7bc40cb86a60e6c1f583de81930f7c7fc83e107ce419a063ca1b065102d606984d28167)))) (q (q (ReplayFast.packedGroup 6 0x1bc07086c5032244a44aa889b01ba0ef41e385ad12a22dba070cb5d16e2585489f912880df01945758041004600d456f8113190217140ad8ae880830194020811915be0104575804100de008c2d68ae880df008c0c8900702b6562c3a9803515c6044c03785b923b61db41628ae11c2603820adc5cb0b922b8c8958ae68233401c5774041804600d4803804116ca2ddc076c753225225544499317040e0314076404180461b1401a804116ba01363b78b5302322d844409229018a2d7c785804d0b5a253c5aa8b5b221a44ac0cc969a8233056c08c40418082008c3628191200e44a44aa894f1136443406e83bd2c2a0f9c1e396b502e622045b986d70ed24824179834a82e748a48c0918b018a098c056820b205503760118753023203745b88815176d037601185ad01ba2dbc40a8bae8083401c1f783e502e6008c1db894f221a05d419f9573225605e4020969b16ba06662e48b5882f32dc45b685b516d105d60ba80412d362d742e58b5482eb2dc4b318b6a82e72d941aa8b7681db2f041058b64813349fc1bf81f10709008e0c380232ba20f4c12683d7046a0ef401182d101da0a740c883b324fe021c9cc96b90d621ae444082a101320ecc043876b14d2258491392e50cba13243fb823b0b92068c12b4099885e13c419640238046401c11a402380ca08ec01180ed053a0a7c1d48065047617243b5819105760ae48f395af2b160ef4126823706521f6c1628355190248fc4b189612436224c44d92270b065b4c0b08225018a220410382a1065a4c5c4a180990e3a156a076c9390712093411a80ed053e0eec2a689d10476095c0b982a30a6a4a3c2da81ea82e70d541d482c50eda16a42e2969b12c2224c44d8583065605849a0829082b71d445ab414d87320e440d5865482470b7409141218f1207ea031c06500c503fe1ce80fe823b24cc1244119806a37a204ac1f3012902be057811880d711fc035408b86c6022a08ac03511dd00c63c3803081bf037c0cc403b8b921caa012c3c90049005e01d801681ff0f1c4fb40498e820122028c0511bb903de368821705b503863db896112be24fc402868b0f910376ab980f081af064c06e400380060002063c2cf0ef61c3c1b1852b1e060d32058c66f250a554c92893f90c6902960638dc0812b064c0f0408d8ed60a9a03fcc65037501de168830e80db0f2c011c2a30b52095a001c00300ee40441f590a704da01b4171817f056a00d40c9807f035a05d41818f53207a54fc070808d1efe0254188857501621b844108825103a209c43488b9248e241c5a783b125b64684257888701fe46ec89290db0046442425a94cb09aa1ca4b4e408da022074c871811501ae3f344b8829510ae158417a407f9f56000c03b901107d6429c136839b038a03dc046828d00fe437c7e688290aaa438a046c06d2ba2000c03b901107d6429c1368035011a045406b811c80ef01b4001839b0352069c7a98fab1c7607240e383bf21c63dfc7e6845b1c0a4ca41e890d480db01b40d3807680db40441f590a700da01de1a88fab00060e6c9f880a500ee429c1f582e7202206a40018035288254fc0fc40778736000c05293f1006a09b410d807703f24bcca9f40a594464f540524003800605347a9828b02420e6c5ea9011001a437c0bc81f121c6056c0e681c91f9a3f9c2aa815d12fe493c757415b9efe0c442ba84dd09c2409486d90d508e62a2a0a6c12107362f54808800d21be00d40d981a91f563f9c2a29295107e241c87185dd0b2e16f2090c343214d042617d8293002a048429781d702121d946308bc11cfe35ba065c531019504660d281fb0b56094a07ec29d045e03f40ff82d1054e1db436f837312c646440c883b3273205ccb5c8fe9110208c207ec2a70b3605ca04dcf3b0135035e32a840b207501d60ad81571f3900360f98075007200343d2877f00ea13e408d854d08fe03f403c848702f6014c3c9879f04d22a2c003855d082a596c1c780d7023214dcaa28aa6823319c40d081e881eb00d411f40e38786056203ac7a70f4a1c5407d936b051901c61ac87d6801b01c43d2800d0236450c03887a5001a046c0db87a70f2601d40e8817b03ce038c9c183bd06a6014c671836d08fe11ec2298e1906660f6470d8659195e588c65540e38f4a0da42438ce308fe11ec2298e191c3632a400c85b703d901d603a817b0f4e1114962859280eb01c40e887a50f3e1e4c006811b00ea13041c04075811203f417b84f309ee4872038c7a500e201d4490836307b502e608c826080eb49fc9ea841480e31e94038817b00ea490400140758736477c1a8407183e205ec0e7807503ea0d441cd83d307ae556c03894f705fe3eb47eb9065208e0a1c3fd4075839e05ec3c9879f03961e9c1cd854d029a136c13483510f8a0f5caad9399071a02e41c7874905be01d42bc954b0536134c81f80bd05f101d603a81d105c2000c7d691031f12038c0e7807900e20baa071c25b007603f407a81cf21fa3d6c7eb846d012a0a2c0ab80e285d73eb47eb904705d659c214dc325006a0c1400a41e986a20f6c3a58fc51f3e42c42a4934082cf4614197857881af11fc03a805b0ace158c0e381cd039e169427d83950e960d4406b8b912169013e3af804f0f5611fc24340e785360e740cf409982ce039c12d809880ef01dc000414f86aa) (q (ReplayFast.packedGroup 6 0x446088816c802f09ec13e8016825b0b8c124834505fa0b1c1e7823a824316bc00c410d8b520612083c387053a14140ff40f98b520a8a07ac50504ad03be07a80e881bf01042a0407387960084ab981c9003100de5c794b70021006601b80191242087a00cc0371242006403985b719a901ce49080370042504a01bc07301be257c402806501de556c1cd8037003203c4110409982e6026206fc07301f20f4c1de8041020e471c8e080df186a0aac85789d10a2903e607c807300821b7c0c883c9279e58b4b0f91c10ed625441558939186a30bc4e890af095503e601b807303224a9401a804112c6257c3ec880501f21d4c2138af306b6031207cc07312a203e2083c0732582010207cc037006a1ba4032807081eb0f24020407380ca067c1e1807301ea0aac07c8037033e041c1c5832717c5041e01b832701ea0aac0cf8037021a33448e0895f0d22041c5f1410d80e60524255962b198d041e03980f989da0be207ac19f006e03d42e48af881eb00dc00c819f0ed61f6c4af8aaf0b6e2c6a039c19f006e01cc089836b116d01ce0cf8073079a00dc164963b003101ce01b86c5033e01cc5b440df8b92173c6188021185d00de0c48065047e00dc0e080df033e0e7cb2180eb0dae03e206fc0f500ca08fc01b81c101be5a6c2e2833d03b1037e4b1919103d600dc0e0876d1fd2037c20b40f98dba17240c681ed215e0aaa07ac1a503d600dc0e083c70eda57e44b0889b148e26bc06fc22501bd039e1d483a2806f03d40d28065047e00dc15580e7033e0b5c1e9818903d61dec01d40e7806e0aac07a81a50e6e006201bc0f5034a019411f8939033e00dc3b4818d215e07ac0f685cb0a0900de49c819f01ea039c0d2803703d503d603282cf047e1dec1b1818901de13b419e82ab033e00642e4876b07861f6c4b0922723aa04d41a68225101207aa077c06505f1037e440818c816700d401680b3075205e40c440b3827616bc0d2402d806a00b409040a9806a044c1d48202813b1d7c10b8d10812b1eb405387ae80f719ec33f4075894e164a02cc24b0b920a9a015c9230ce61ddc2178d7f06c900860f9962b0042590416a802b00b23f64b374021804201663fb86008043590416a8021005600bc2f981711fb2054c06f819326fe02542d18e390682365435c820504d60162010d64105aa17fc0158fd9012a07542d186b90b421d249f282d5005e38e43f7802b00ea0d040a282050042463418480b3057d01d61ed8c6505aa00ac0cd959d0041010e096857d053100c636693cb021900b61d481848053077c0f280ef00523f2c016854d031600c42ed877900f60be40f7804321ba41a407c88290a723ea409983dd1c3e0bb2021c5db0236045c85a4031805a062c0148031008601ec08d811d024a42d2018c1df03e600c4016c0291f963f940ef81f300ea027401c90dd076a0c6c0da90b5005a00d48698557048102760f98fcb21b202a486e809d05ca06cc0da85571ea242d486984b501ea131caf69250815307d47d483b51bc2152423d90ce80eb077c0f980291f963f94054800d03ea3ea403a803921b2378423a847b21a618ac86740a983be07cc01481e501de437407c90e301524f942d0958b001658f49d840a983ca00a47e58fe5020e437407c802d21a6155c05485b7016b16a412f402d83ca54bc275802d0b7d02a60ae94b108c2155c966409da1ba05740d58fa88053077c0f98028808707cc0ef4029837600a4018c1df03ca062c2b880ef05f21b340f783dd038e1cb40e9402983be079407781bb09b6162c08d800d02f601ec0e6818b05f200a40188033005e02cc09980b50386130c10a9554805303bc016802901a602a404e83fb04125274aa486cd00865552018c1df023600343bc80310b7d02d61da8345026642c42a48f9e806342bc26980311436091c1a28e991fba165c627407b8ef2077c0f280ef2d6a01ec08d8197033a02d406a407b8ae64b8c03d839883a71b340e941cd83be079407781bb0316177c17c86cd03de0f740e381cd03a728ec02285be839b07940c582f903be03bc0f783dd038e1b340e681d305da03540148045051e04cc10781c283a71b34b2985be839b06dc6f981172165071e84d8da52bda1d0c22489a70886444c33841bb9242077c0f281bb27ca562c18382ef038e0aac0e4c5b90825071e2e485d3076a16ec65441bb83ce07240dd81c70b5a171411741c983ce07240e98fae839310740f3855503ae13ac0e490d71fc6177c2cb82951aa607345d641d78ab23f840e9c5970526172419a8b39039b3f5459d41c988ea37820e3cd3f04822e947ea8b3283770a4c5d18d3104be3f5459841ab8636132a0d0c20f06a242d20ccc1470276095cb6989af044a55840a041798b5e04e20bac7d91f7503f617d80fd02da095414a80cb05b105ce1d9808682b7040c0ed4119827206142d781888223590c12a40ed8b5204e2070c26101bb16a409b406f84ee1b04b0e406d87fa534c08840418046401c020806d006a01bc57586c517760b443af927f076657442a982730d6209fc04396b9077a2dc44408bb7120a04544b18bb50fb24012037c7f7050101b6036833d008101361da85b1175901060c8804107a601944a8833e8083008c01a900700822d945bb80ed023101060208065004600d403786c501c2013401180650082) (ReplayFast.packedGroup 6 0x4f5438a82ed04d2031425286cd1f2255cc084801d07960c1200ec089009a19540f784510f624f5420a8715094a07c40528945003a026483481cf029900764908089003a013432a81ef03e2029422887b12ae61c5420a968305da129436a8269018a04246e78099032201041cb839b036e47944908080814b1cd439e8496813324841ed874b0341022617c804d032658ac9bf85a30e661cec35386af0112503481d87131c1209bc1df4089809a5a6408f8654809b022402683b50b7655cc00c4089924206c411d83c9009a0224124809904a247044b3880d12c646443b4816d056e105c7f4822504aa0cf416b877b064a0fc41a983d30691026649081b107921b7c440822502da09d415b841709be1db43b5888704aa090443e833d05ae0c94129833922620b62044c921036208ec1e4836f024e09e436f932502da0adc1f88fb902ca46640888285051201343e180890e4a0b3416395f91b76105c129896312c205fc112824f09da4644913888106ba090404c82cb018e486412888a1086a08ca04cc9212b160d5a044c921009a06c411d836f024e1b7c0b6851b076a0f24b62962b04810136490809906de2e04044804d036208ec0528251015e0954012c22d05921b7c13c91c12332258c4b0919111360092057c921036209443b4823b04f20dbc5c091c112be44940a28363059e5764112841702d9003e0a8875f06c636fc007867b153d029649082950ce606c485782fd110208944038255088e12741df823d0dbe0dbca76812d12c6094c8c8875f06c646844b682b5188d0136490804d19e1026608e809902da06bc59d4099924202243bc83b9064a24e406f82b7013206c412982550dbe48fa04cc92101121de41dc83251272037c04c8c132d66316a04cc6c5056e09d436f80ef013203141038fbb0e364ed443d409982a6303c3b6871b015a082c5e44089811202641914089924202241b7812517020294026c04d1c160c8a052c29504820cd411d876b0a62360c36f8279126a258c4b0895f04a646449139125241a0de412a82c30ef60d8c0b68809243208940618881069a094409a81050abe006421b8f950479026604480df0dbe03bc0528099052a34c4362876b025e2472052c0890736049c19280350aa606441688241066a09549cc876b2d722024440822d04a1026606f82b704ea022404c81af04820cd412482530ed600a4b3c880912c608943ec9191110244c412882d91fd2031433d875d04aa1a74aa1827f1a990266490808901be0ed42d8811d048200a41d9876b1186043a044c92119e206c203ec66d1b524944185407b8b5204ea038c27704f2061a02bd64100ae01d417c4059a39e3e5202bc7f703e6598200ac5db00e2450c00a80790f4a01aa00ac5db00f601c49c1805700b201d4a7485db083a1dec6ff8351018a40dc85a83cb0646005407183c30416099202cd4e900b101c62ed807b00fa01c403d808392420f6a03ec7a500d63c0203dd55b005101c62ed8057124201c403e849106a2176c20e807b216901f62ed805712420124041817b037e000e1a8874b000501ee08085a9183d000e80185ed0192000c3858e8c80e3176c4908059892a0124041817b032606fa02bca1b270600148b5830d05a6015c024817b038a02f403d80a480934e0c2c982ed08f6004a002d3830d9a04c46c784510b260bb4aab8e81098a382420f965300921adc3c58004808f4944208851d098d00f61078351120500be17c86cd092619ec1b3402980520194017803105f100e60f8800d01f900be3d087970f1600bcae8806500521f149c1914306021acc84d803d03de00e46718782807b1e5c3c581910f8a06fc0de930b008e056a017c0290dce1f140c88065005e1e8403880750032016451d80c527060ffc01e407586020dda02cc19100ca00bc3d0807100820f4c8038059019501c692f83b30602021c5fa4059894601041e98065200e0162017c0290062006403e8099200e00bc02083d300ca01661de805900e216ac016407180ea01c408980ad041602ba038c019015e01c40208355041602242d5816281131d4c1b840758032010403a807101121f6446080af06aa4a6a044c6c71f7501d608986c702ea01d42d5829280eb258c9604059819a0bfc2bb8d3304161d5ca99887f11264c5c2dc805880530194180802907a6477caa182d71c8e08ac35486b10b4d00a6803841d0f8a01d40a48089011e1a1423d84a708ea11fc51d878b0f2e248c67e8bf50206091493f810901de05743a49035024600a462383831d3500a693f8041032200a41ca81d11a9e30cc05e80b280530e0c014415d8f8a01040c88511072e0e941cd80d50486079c1d18322829301d420e81910f8a450c2c98de102e2417c6238e9b03ba1e2c3cb838301aa0e9428840fd87ba017203ac7a502fa01d2040c3af163a1c843a788970b5a0a4a03ec67b018a1b2403e402f80ca052404c80fd0d920834062867b0f260574017807d8dce271c03e8ace805f1e4c0c8841d02e651040408da1005e3caa0b9c71529aa417a0aeca3b08f600c420e83011bc2417a07ec06501320104065c0fd181e1c8419280cb11fa0572065c2fb0526359462d8d3f168e032c609415dac2a586a07ec0fd04a5054e3908c0f123905261e9954305ae0c048a18e4707ba575a0a2c2531b720922099c6bf0031))) (q (ReplayFast.packedGroup 6 0x18400d802f0045000688090af0236000403080a90322008c9cc824720ca08b40fb83a902d100c60188035009e0132023c01b07a6011a027c25f0b5204f2023c10704e1011607a813a807f07ec28282a280631534001803f0062006201fc035009a006c2d5800f03f600fc1308737003d00fe01a804d003617242a680292201003e3af8035001e02143bc803f00c6125a01fc035007e003c1bf811b0002045c026400f801e00fc1bf803500360134001838700ae4af402280c10106078a022d05f0f62013438486e4801f00fc1bf83bd0096003c493403f800600d401f91f105f100fe0f881ef07b900d6b208002805f166c0c240218042006c3fb804d0b5a028a010c0210fee01343d186870cf61e843838705005e0f2c0c2803504c21ce41d980772a6e069c3e040358ce6097436b867b02c61b0432e839f2c86146c92e82a9122e0b3c3108207007e04cc00f402f8cf600bcb5b80350ce61fdc02685ad00421e8c0408027007e0b0c16780ed063a171406e839f078609dc07583790562051c05688b10ed214bc967403f8cee1142017c7f700421e8c34287070e0a0b4c01f8313061e06e4017403f806a1fdc02685ad004219ec8b6803f077a4dcc025403f83fa008416980330fee01342d686850cf61c1437c803f0dfa1adc21484c5004f009c026403f8fee013401a86730cf61d0405384850b5200e609b8141027201bc0a1403580421fdc3d186850d0e19ec383870505a21ce41d9830f2a6e06b401740218fee01343d186730cf61c1c38286ef0cba00842e285ad063a00d436b87692412258c8c8921b0c8213942178039007e01142e2920912c62a8496181550752486c272864112ce20348c886d701de058490c83210452039c0828051068d01162d68225057a0b5c1e99314807f17149048963243613949ff8967101a257c8928aa112c21da436b8351008a4b0c01f893502d501160ac80e5163900fe4498757258605ac10983c3058e0dec37d8a4329e6060c0c085330c42053c05d403983f2057c36080ef053e445c90c8485091e030c27a8296806b16b40fb85ad02d2052c44482a0805b16a40a04021804200d439080ef005a30246aa8599167d00b63b486d7006a247408a8c06804307ec0b1818511120a8a00dc06b003600b4010804c805b00b401bc5b5003100b6ab9801a804f16ac00c401d859e0d8caec8151153e2b541b08a1b012e28ec21182171af2014c1ba83bf031e033c0ee401b8036013401689a10241006e2d4802c802f1db404640118b2a0c7c297813c801b009440387e904b9001e892800d03e601341e580110946073c0e58007002e0372003c1cf077a07cc02681e70b52001c027816b0746037a003c20f1ef6079c00d800703663d3403890411b7207e41d1801c8037187401c80ff03f1005e892804d002e06cc0db8fa51f8e16a400d82a4802f44942d484a303ce005c0da813900d63d347bd83a32081005e17180171f623e3c94f9594802f0b8c2518181004e017c79b8f3902ae59c4152854d241a1874023801702de10cc7ab40278302060c17180271eba3d8409495951076187441180b6804f0b8c70790411042261441c8845010604a41b18f9d14c23e32008c1e7014609841e1969312ce20341fa8185056e0a8a006c1f3009a00fc01a80f103e601340089125001a06cc0db81a9004e07941de8055008a4b1c04c80372b120f2c2cb81fa80ab449400d402783e60bc40268011224a0544013804500371874191400d83e60bc40268011224a003400d815100aa0262022c805224a01141d3811280ab44944c283cb008b0c1402e401b83e6013400881e502fe562404c400d83e607c40f781cf0396015417680bd0a3a0bb43bc80032cd6003402d81c3003615e48c284032939006e3668741015e006c048828f008901563bc81ef03e20f742638367016646142b8858b00aa059a063c39f006a043406c403f860a028c2e1803e817b127404140b3888e113c1df409ba3ba4b0421540278136013400885c3004d012e174804b009d02262ed82f1011217a486e40af8472020a052c0030e0a002c9d8937e806f248401b40a392420a4a04dc92102010046490801080972484025409992422e42044c9211ba5020649082fa80d7248412c405d9242092a027c921044d00fe49082228073248410e402d9242084200ec9210401001e1a8820f1f8e0a947d2400392420224ab9801d007e000c0f7817d02e2163420e802920be24841ed967e8007022400e806b08a2028c11580030e2a575c291804f00c2064406d8039072d000e00e804d00060034003903a80072484044801d00d61b349e5803f22a6164c2a6822b01461144ab9804d0f5601743af875d2236042400183bf00c2064471f8393032a073c7a4949b03660004175804d0b8a00b2001c92101b606441ed8002807f022400e806b009a020481d852300f200fc384805d0132164c73b95d8813324843bd804d010240ec01f86f7087e022400e806b0a4601e4384805d1b7e0c64ab9817102ee16341a6841d2306026a01fc92101120074035804d010240ec29180792ae61b347c88099007e107482f409981120074035804d010240ec29180790456300a040c089003a01ac6f08939001e018200ec089009a19540f781f108a21ec49ea87150a3a01e44908089009a19540f784510f62) (q (ReplayFast.packedGroup 5 0x12003c225045a22040fb4005800a0be4004801b01d20014005804d0022004c00380690112378400a81b708a5004e0028022800f002c0048017000200140108009010657148a1800b009a004409f877b0da60e9406a830119fa038403882f100360ca48ee895f224a1b34063800706fa05fc26281dd0c223bf2008c0050016002436680010042148c28e801300221e2c3cb87a50b2605c40bb960f0106008c00b82cf1b6a0d3404e807d1d21005e00282f100360134070833f0a0a04ec2d481fa8023002400d80e9002e002c000870b0021005e005851d0a460024041808b002600f4026401380021c2c27e800505e2008400d804d03ce0efc6f080e90022020c0e7877b011601e424e95b1069a026c112896312ca486c40585f107960cc402186d9008d004600282f121020cfc15b83228017000400280750042426c0048f9501a6034491c82c10e5e023c13386130506031401984290e8500260008005004200a4004909b0d9a1b9c6d28f951466473c91c808f00da57ba004c005000200a4010800905a20eccae2808724fe2fd404f8093058203ec05f819100fe0772004c04d001216dc00d8329000a00a402680ef021a03e400282f1003600048ee8961244e258c8c88021009a137c1128881062e003c7f480b50afa068c87f83d501550026002801b009a00243bd82d7078204e409e825702760f4c01d4009800a007c00d87b9009a1d8400486e3110202c41128023002201ec0a18147002e019a004c01f0b5a0d7a002c0130032567400080130032125400587c3251e1d2429e802b009205ec0bb8193067606f4002802d0cee002407b402b892a000400587c30e661cec29d93b1066e025438295291d01004e0e48031027a00d419e80350ebe006c02685c90ed6128c018800100161f0c2ca80450e1e04e4295802f056604dc09583c3002625844af9227224a00acb259291021600e2022c01b009a17243b580310096004c4b189612322226c0258137028e0b2412b83cf01e6201c3f48140806b00d400d804d0b9200c40228136806b006c0188035008200de09c813b0b36051a01ac041003601343bd82d707a604e401d813a8063064c02693e5006d004e703804c800b4a3c19e84950002002c3a4853b0a7a00c4016874300260014052403193aa55549d8402f8cf628ec29d956b276100b636687c3001612541898e450e02028200dc01b000701cc0264001800600040c9958b00030004011c3cb00990006000803505f10006000857b0d9a013400191f10a1e367c34383bf0dc9003e016825c8003003c018800112720182000c0310006003c01a804d003600042e281fb0552) (ReplayFast.packedGroup 4 0xca0024011800500061de400d893907720104000820303f21db400384168003013400d8005000600240208779077224e400081850b5200da000c04d0002006c0028003001201043bc83b9127200842cd82a90b8a58b44b0889b0b520662001c0050006035c01180030ebe0014000800b215e00342768363059e00844b6830f1af25762006c00b00060014000800d225a008484d800f023601642248f950126034c156400f80020014896802121361de470f8058801b0014001800b01ae006402590af0036046400685af091604dc34a8140801b0984154825d017229f2005c003000a1de410c80030016003c00c804d0b6a0032007c001000a0084ae2811b00390036002800300020084ae2811b003e0074013400b80360bf4026804b01c2002c0a38257004a201c3f4800e80170134025801b01c20bf42d482a9001a0a8a001c01b00160f0c001804d002a01ec00a80090006004c005804d00360bf4008401580360024001801305fa00fc00540138016000400480210006001400d90af002607ec1a8825d282e0a8a009c005215e006c18a804d0b8a47744b19191002604ec14f85af0032426c1578f948027013400d85c5002316a407a400b809a000c0708009ac56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41303 : (runProg 6 (evenMask 217) (s41303,get4 s41303 0) p41303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h106 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41303 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z7443 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4336,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5388,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6212,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u68 Z166 68),Z3531,(R Z7657 u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z4584 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z5546 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2706 124),(R Z6438 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z387,Z3735,(R (R Z7847 u64 64) u111 111),Z387⟩,⟨Z1326,(R (R Z5092 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2032,Z5736,Z2032,Z2032⟩,⟨(R u120 Z2900 120),(R Z6626 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z618,(R Z4160 u86 86),Z618,Z618⟩,⟨Z1473,(R Z5228 u87 87),Z1473,Z1473⟩,⟨(R Z2265 u60 60),Z5970,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u121 Z3038 121),(R Z7015 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3375,Z7490,(R u65 Z24 65)⟩,⟨(R Z915 u86 86),Z4396,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1744,Z5422,Z1744,Z1744⟩,⟨Z2582,Z6274,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z207 65),Z3581,(R Z7696 u64 64),(R u65 Z207 65)⟩,⟨Z1137,Z4628,Z1137,Z1137⟩,⟨(R u117 Z1917 117),Z5576,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z6486,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z456,Z3789,Z456,Z456⟩,⟨Z1348,(R Z5137 u86 86),Z1348,Z1348⟩,⟨Z2071,(R Z5769 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2920 57),(R Z6678 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4206 u87 87),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1504 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6030,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u124 Z3095 124),Z7129,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z7544,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),Z4490,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1791,(R Z5468 u106 106),Z1791,Z1791⟩,⟨Z2634,(R Z6340 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R Z277 u86 86),Z3617,(R Z7756 u111 111),(R Z277 u86 86)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z4674,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z1966,Z5675,Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z6533,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z520 79),Z3839,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1384,(R Z5170 u86 86),Z1384,Z1384⟩,⟨(R u46 Z2141 46),Z5802,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2940 121),Z6798,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4248 u87 87),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1555 32),(R Z5302 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2402,(R Z6090 u111 111),Z2402,Z2402⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7238,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3477,(R Z7604 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1002 68),Z4546,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5498,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R Z6390 u111 111),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z345 4),Z3686,(R Z7794 u111 111),(R u4 Z345 4)⟩,⟨Z1282,(R (R Z5061 u86 86) u87 87),Z1282,Z1282⟩,⟨Z1995,Z5707,Z1995,Z1995⟩,⟨(R u53 Z2822 53),(R Z6565 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3883,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1423,(R Z5203 u87 87),Z1423,Z1423⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R u121 Z2977 121),(R Z6914 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4290,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u32 Z1609 32),Z5355,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u46 Z2458 46),Z6146,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3258 u111 111),Z7363,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3335,(R Z7450 u111 111),(R u1 Z11 1)⟩,⟨Z879,Z4350,Z879,Z879⟩,⟨Z1706,Z5392,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6226,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3539,(R Z7670 u111 111),(R u68 Z170 68)⟩,⟨Z1088,Z4592,Z1088,Z1088⟩,⟨(R u53 Z1877 53),Z5552,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2721 53),Z6450,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3750,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z5105 u86 86) u106 106),Z1331,Z1331⟩,⟨(R Z2055 u56 56),Z5745,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2904 120),(R Z6642 u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4169 u86 86),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1478,(R Z5249 u87 87),Z1478,Z1478⟩,⟨(R u124 Z2274 124),Z5986,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3083 124),(R (R Z7035 u64 64) u111 111),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7500 u64 64),(R u65 Z28 65)⟩,⟨Z924,Z4414,Z924,Z924⟩,⟨(R Z1762 u106 106),Z5443,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,Z6298,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z214 65),Z3586,(R Z7711 u64 64),(R u65 Z214 65)⟩,⟨Z1148,Z4644,Z1148,Z1148⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨(R u117 Z2741 117),(R Z6492 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3795,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1363,(R (R Z5150 u86 86) u106 106),Z1363,Z1363⟩,⟨Z2078,(R Z5778 u106 106),Z2078,Z2078⟩,⟨(R u57 Z2928 57),(R Z6688 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4216 u87 87) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1511 32),(R Z5283 u87 87),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2349 46),Z6046,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3099 124),(R Z7142 u111 111),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z88,Z3428,Z7568,Z88⟩,⟨Z970,Z4508,Z970,Z970⟩,⟨Z1802,Z5476,Z1802,Z1802⟩,⟨Z2647,Z6350,Z2647,Z2647⟩⟩,⟨⟨(R Z303 u15 15),Z3633,(R Z7766 u111 111),(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),Z4688,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1973,Z5681,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6541,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z529,Z3861,Z529,Z529⟩,⟨Z1389,(R Z5181 u86 86),Z1389,Z1389⟩,⟨(R u46 Z2154 46),Z5810,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2944 121),Z6819,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4256,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1562 32),Z5320,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2407,Z6102,Z2407,Z2407⟩,⟨(R Z3180 u64 64),(R Z7256 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3491,Z7634,(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z4554 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z5522 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6402,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3692,Z7801,(R u4 Z352 4)⟩,⟨Z1302,(R (R Z5065 u86 86) u87 87),Z1302,Z1302⟩,⟨Z2009,(R Z5712 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z6570,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3935 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),(R Z5210 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2225,Z5846,Z2225,Z2225⟩,⟨(R u57 Z3010 57),Z6946,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4294,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1617 32),Z5362,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u46 Z2465 46),(R Z6168 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3263 u111 111),Z7423,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R Z7460 u64 64),(R u1 Z15 1)⟩,⟨Z888,Z4366,Z888,Z888⟩,⟨Z1724,Z5401,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6242,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3564,(R Z7679 u111 111),(R u68 Z174 68)⟩,⟨Z1097,Z4614,Z1097,Z1097⟩,⟨(R u117 Z1900 117),Z5561,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),Z6456,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3757,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R Z5113 u86 86),Z1337,Z1337⟩,⟨Z2060,(R Z5755 u106 106),Z2060,Z2060⟩,⟨(R u120 Z2908 120),Z6654,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4184 u86 86),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1495,(R Z5261 u87 87),Z1495,Z1495⟩,⟨(R u124 Z2287 124),Z5998,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3087 124),Z7082,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z7515,(R u65 Z32 65)⟩,⟨Z940,Z4472,Z940,Z940⟩,⟨Z1770,Z5447,Z1770,Z1770⟩,⟨Z2607,Z6310,Z2607,Z2607⟩⟩,⟨⟨(R Z249 u14 14),Z3593,Z7733,(R Z249 u14 14)⟩,⟨Z1154,Z4656,Z1154,Z1154⟩,⟨Z1937,(R Z5663 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z6502,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3801,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1370,(R Z5157 u86 86),Z1370,Z1370⟩,⟨(R u57 Z2095 57),Z5789,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R Z6712 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4228 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1525 u14 14),(R Z5290 u87 87),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u46 Z2354 46),Z6061,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3103 124),(R Z7185 u111 111),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3445,Z7580,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),Z4512,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5483,Z1813,Z1813⟩,⟨Z2659,Z6362,Z2659,Z2659⟩⟩,⟨⟨(R u79 Z316 79),Z3641,(R Z7775 u64 64),(R u79 Z316 79)⟩,⟨(R u121 Z1268 121),Z4702,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1977,Z5688,Z1977,Z1977⟩,⟨(R u117 Z2785 117),Z6546,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3874,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1393,(R Z5192 u86 86),Z1393,Z1393⟩,⟨Z2194,Z5821,Z2194,Z2194⟩,⟨(R u57 Z2952 57),(R Z6853 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4268,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1571,Z5328,Z1571,Z1571⟩,⟨Z2415,Z6118,Z2415,Z2415⟩,⟨(R Z3208 u110 110),(R Z7275 u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3500,Z7643,(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z4564 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5527,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2696,Z6412,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z366 68),Z3721,Z7821,(R u68 Z366 68)⟩,⟨Z1311,(R Z5074 u86 86),Z1311,Z1311⟩,⟨(R Z2024 u111 111),Z5719,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2891 120),(R Z6598 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4128 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,(R Z5215 u87 87),Z1450,Z1450⟩,⟨(R Z2237 u111 111),Z5862,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3014 57),(R Z6970 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4310,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5374 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2479 u64 64),Z6182,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7429,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7478 u64 64),(R u65 Z20 65)⟩,⟨Z905,Z4380,Z905,Z905⟩,⟨Z1735,Z5410,Z1735,Z1735⟩,⟨Z2576,Z6262,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z186 1),Z3574,(R Z7687 u64 64),(R u1 Z186 1)⟩,⟨Z1102,Z4621,Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z5570,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z6470,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3778,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5130 u86 86),Z1341,Z1341⟩,⟨(R u120 Z2066 120),(R Z5763 u106 106),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2914 57),Z6666,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4194 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,(R (R Z5269 u87 87) u106 106),Z1499,Z1499⟩,⟨Z2310,(R Z6018 u111 111),Z2310,Z2310⟩,⟨(R u124 Z3091 124),Z7108,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,(R Z7530 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,Z4480,Z945,Z945⟩,⟨Z1787,Z5456,Z1787,Z1787⟩,⟨Z2611,Z6326,Z2611,Z2611⟩⟩,⟨⟨(R Z254 u14 14),Z3603,Z7743,(R Z254 u14 14)⟩,⟨(R u32 Z1187 32),Z4668,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1951,(R Z5667 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2751 117),(R Z6522 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3830,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1376,(R Z5164 u86 86),Z1376,Z1376⟩,⟨(R u121 Z2125 121),Z5796,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z6761 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4236 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1545 78),(R Z5296 u87 87),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2362 46),Z6074,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7224 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,(R Z7594 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z4524,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨Z2663,Z6374,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z3647,(R Z7784 u111 111),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),Z4708,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1984,Z5696,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R Z6560 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3879,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1405 32),(R Z5199 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2207,Z5827,Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R Z6873 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4276 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1598 79),Z5338,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2426 u15 15),Z6130,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3233 u64 64),Z7333,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3506,Z7647,(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z4569 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5535,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2700 124),Z6422,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3727,(R Z7834 u111 111),(R u68 Z373 68)⟩,⟨Z1316,(R Z5081 u86 86),Z1316,Z1316⟩,⟨(R Z2028 u111 111),Z5726,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u120 Z2896 120),Z6608,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4142 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,(R Z5223 u87 87),Z1469,Z1469⟩,⟨(R Z2241 u111 111),Z5954,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6992,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z833,Z4316,Z833,Z833⟩,⟨(R u1 Z1663 1),(R Z5381 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,Z6194,Z2500,Z2500⟩,⟨Z3317,Z7435,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7444,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4340,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5389,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u111 111),Z6214,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u68 Z167 68),Z3534,(R Z7659 u64 64),(R u68 Z167 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4586 u106 106),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u68 Z1864 68),(R Z5549 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2707 124),Z6442,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3739,(R (R Z7852 u64 64) u111 111),(R u1 Z389 1)⟩,⟨Z1328,(R Z5094 u86 86),Z1328,Z1328⟩,⟨Z2034,Z5737,Z2034,Z2034⟩,⟨(R u120 Z2901 120),(R Z6628 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z619,(R Z4164 u86 86),Z619,Z619⟩,⟨Z1474,(R Z5233 u87 87),Z1474,Z1474⟩,⟨(R Z2266 u60 60),Z5974,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3039 121),(R Z7021 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,Z7492,(R u65 Z25 65)⟩,⟨(R Z916 u86 86),Z4398,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1750,Z5423,Z1750,Z1750⟩,⟨Z2585,(R Z6282 u111 111),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z208 65),Z3582,Z7699,(R u65 Z208 65)⟩,⟨Z1139,Z4632,Z1139,Z1139⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z6489 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3792,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1349,(R Z5140 u86 86),Z1349,Z1349⟩,⟨(R u120 Z2072 120),(R Z5772 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2921 57),(R Z6680 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4210 u87 87),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1505,(R Z5277 u87 87),Z1505,Z1505⟩,⟨(R (R Z2345 u110 110) u111 111),Z6034,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u124 Z3096 124),Z7132,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R Z7545 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,Z4491,Z967,Z967⟩,⟨Z1796,(R Z5471 u106 106),Z1796,Z1796⟩,⟨Z2635,Z6342,Z2635,Z2635⟩⟩,⟨⟨Z281,Z3619,(R Z7758 u64 64),Z281⟩,⟨Z1235,Z4676,Z1235,Z1235⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨(R u53 Z2761 53),Z6534,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z523,Z3840,Z523,Z523⟩,⟨Z1386,(R Z5171 u86 86),Z1386,Z1386⟩,⟨(R u46 Z2147 46),Z5805,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2941 121),Z6800,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4250 u87 87),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1557 32),(R Z5305 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2403,Z6094,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7245 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3481,(R Z7611 u64 64),(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),Z4548,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5501,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2688 u56 56) u60 60),Z6394,(R (R Z2688 u56 56) u60 60),(R (R Z2688 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z346 4),Z3689,(R (R Z7795 u64 64) u111 111),(R u4 Z346 4)⟩,⟨Z1288,(R (R Z5062 u86 86) u87 87),Z1288,Z1288⟩,⟨Z1998,(R Z5708 u106 106),Z1998,Z1998⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6566 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),Z3884,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1424 124),(R Z5206 u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2219,Z5841,Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R Z6916 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4291,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u32 Z1611 32),Z5356,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2459,Z6150,Z2459,Z2459⟩,⟨Z3259,Z7365,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R Z7452 u64 64),(R u1 Z12 1)⟩,⟨Z882,Z4352,Z882,Z882⟩,⟨Z1712,Z5395,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6232 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3540,(R Z7672 u64 64),(R u68 Z171 68)⟩,⟨Z1090,Z4594,Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z5557,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),Z6453,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3753,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1334,(R Z5107 u86 86),Z1334,Z1334⟩,⟨(R Z2056 u56 56),Z5752,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2905 120),Z6646,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4170 u86 86),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1479,(R Z5251 u87 87),Z1479,Z1479⟩,⟨(R u124 Z2276 124),Z5989,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3084 124),(R Z7036 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z7501,(R u65 Z29 65)⟩,⟨Z928,Z4416,Z928,Z928⟩,⟨(R Z1763 u106 106),(R Z5444 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2601,Z6302,Z2601,Z2601⟩⟩,⟨⟨Z225,Z3587,(R Z7720 u111 111),Z225⟩,⟨Z1150,Z4648,Z1150,Z1150⟩,⟨(R u46 Z1933 46),Z5658,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2742 117),Z6493,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3797,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1364,(R (R Z5151 u86 86) u106 106),Z1364,Z1364⟩,⟨Z2083,(R Z5781 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z6702 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4218 u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1513 32),(R Z5284 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2350 46),Z6050,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3100 124),(R Z7144 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,(R Z7575 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z4509,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z5479,Z1803,Z1803⟩,⟨Z2648,Z6354,Z2648,Z2648⟩⟩,⟨⟨(R Z306 u15 15),Z3635,(R (R Z7767 u64 64) u111 111),(R Z306 u15 15)⟩,⟨(R u57 Z1253 57),Z4690,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z1974 u110 110),Z5685,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6542,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u79 Z531 79),Z3866,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1390,(R Z5182 u86 86),Z1390,Z1390⟩,⟨Z2160,Z5816,Z2160,Z2160⟩,⟨(R u121 Z2945 121),(R Z6828 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4258,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1564,Z5322,Z1564,Z1564⟩,⟨Z2409,Z6106,Z2409,Z2409⟩,⟨(R Z3205 u110 110),(R Z7262 u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3493,Z7637,(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z4556 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5523,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6406,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3696,Z7806,(R u4 Z353 4)⟩,⟨Z1305,(R (R Z5066 u86 86) u87 87),Z1305,Z1305⟩,⟨Z2010,(R Z5715 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z6578,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3967,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1436 124),(R Z5211 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z6947,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4296,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1618 32),Z5365,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u46 Z2467 46),Z6170,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u124 Z3291 124),Z7424,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7462,(R u1 Z16 1)⟩,⟨Z892,Z4368,Z892,Z892⟩,⟨Z1726,Z5402,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6246,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z175,Z3566,(R Z7681 u64 64),Z175⟩,⟨Z1098,Z4616,Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z5564,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),Z6458,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3762,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5114 u86 86),Z1338,Z1338⟩,⟨(R u120 Z2062 120),(R Z5759 u106 106),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2909 120),Z6656,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4186 u86 86),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1496,(R Z5263 u87 87),Z1496,Z1496⟩,⟨(R Z2290 u106 106),Z6002,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3088 124),Z7087,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,Z7520,(R u65 Z33 65)⟩,⟨Z941,(R Z4474 u106 106),Z941,Z941⟩,⟨Z1776,Z5448,Z1776,Z1776⟩,⟨Z2608,Z6314,Z2608,Z2608⟩⟩,⟨⟨(R Z250 u14 14),Z3594,Z7735,(R Z250 u14 14)⟩,⟨Z1155,Z4665,Z1155,Z1155⟩,⟨(R u46 Z1938 46),(R Z5664 u106 106),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 Z2747 117),Z6506,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3803,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1372,(R Z5158 u86 86),Z1372,Z1372⟩,⟨(R u57 Z2100 57),Z5790,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2933 121),(R Z6730 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4230 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1532 78),(R Z5291 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u46 Z2356 46),Z6062,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3104 124),(R Z7199 u111 111),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3446,Z7586,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4516 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,⟨Z2660,Z6364,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z322 79),Z3642,(R Z7779 u111 111),(R u79 Z322 79)⟩,⟨(R u121 Z1270 121),Z4704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1979,Z5691,Z1979,Z1979⟩,⟨(R u117 Z2787 117),Z6549,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z543,Z3875,Z543,Z543⟩,⟨Z1394,(R Z5193 u87 87),Z1394,Z1394⟩,⟨Z2195,Z5822,Z2195,Z2195⟩,⟨(R u57 Z2953 57),(R Z6855 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4272,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1591 79),(R Z5330 u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2418,Z6122,Z2418,Z2418⟩,⟨(R Z3209 u110 110),(R Z7280 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3501,Z7644,(R u68 Z159 68)⟩,⟨Z1023,(R Z4566 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5530,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6414,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3722,(R Z7822 u64 64),(R u68 Z367 68)⟩,⟨Z1313,(R Z5076 u86 86),Z1313,Z1313⟩,⟨(R Z2025 u111 111),Z5723,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2893 120),(R Z6600 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4134 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1455,(R Z5217 u87 87),Z1455,Z1455⟩,⟨(R Z2238 u111 111),Z5868,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3015 57),Z6972,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4311,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5375 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2497,Z6186,Z2497,Z2497⟩,⟨(R u124 Z3302 124),(R Z7431 u111 111),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7480 u111 111),(R u65 Z21 65)⟩,⟨(R Z911 u86 86),(R Z4382 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1736,Z5411,Z1736,Z1736⟩,⟨Z2579,Z6266,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z187 1),Z3575,Z7688,(R u1 Z187 1)⟩,⟨Z1132,Z4623,Z1132,Z1132⟩,⟨(R u117 Z1911 117),Z5571,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2734 53),Z6472,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z436,Z3780,Z436,Z436⟩,⟨Z1343,(R Z5131 u86 86),Z1343,Z1343⟩,⟨Z2067,(R Z5766 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2916 57),Z6668,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4196 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1500,(R (R Z5270 u87 87) u106 106),Z1500,Z1500⟩,⟨Z2321,Z6022,Z2321,Z2321⟩,⟨(R u124 Z3092 124),(R Z7117 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R Z7536 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,Z4482,Z952,Z952⟩,⟨Z1788,(R Z5465 u106 106),Z1788,Z1788⟩,⟨Z2613,Z6328,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z256 78),Z3613,(R Z7747 u64 64),(R u78 Z256 78)⟩,⟨(R u32 Z1190 32),Z4669,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1954,(R Z5670 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z6526,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z517,Z3833,Z517,Z517⟩,⟨Z1377,(R Z5165 u86 86),Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z5797,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z6767,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4245 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5297 u87 87),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u46 Z2365 46),Z6078,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7228,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3472,Z7595,(R u4 Z144 4)⟩,⟨(R u4 Z989 4),Z4528,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5493,Z1818,Z1818⟩,⟨Z2665,Z6378,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3649,(R Z7786 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),Z4730,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1985,Z5697,Z1985,Z1985⟩,⟨(R u53 Z2819 53),Z6561,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3880,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1406 32),(R Z5200 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2210,Z5830,Z2210,Z2210⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6882 u64 64) u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4280,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5339,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨(R Z3234 u64 64),(R Z7342 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3527,(R Z7649 u111 111),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z4581 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),Z5541,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6426,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3729,(R Z7836 u64 64),(R u68 Z377 68)⟩,⟨Z1317,(R Z5086 u86 86),Z1317,Z1317⟩,⟨(R Z2029 u111 111),Z5727,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2897 120),Z6610,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4143 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,(R (R Z5225 u87 87) u106 106),Z1470,Z1470⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6998 u111 111),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4324,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z5382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6202,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3318,Z7438,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,Z7447,(R u1 Z7 1)⟩,⟨Z859,Z4344,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5390,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u110 110),(R Z6222 u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u68 Z168 68),Z3536,(R Z7664 u111 111),(R u68 Z168 68)⟩,⟨Z1079,(R Z4588 u106 106),Z1079,Z1079⟩,⟨Z1871,(R Z5550 u106 106),Z1871,Z1871⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z6446 u64 64),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3741,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5100 u86 86),Z1329,Z1329⟩,⟨Z2052,Z5741,Z2052,Z2052⟩,⟨(R u120 Z2902 120),Z6630,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4166 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1475,(R Z5234 u87 87),Z1475,Z1475⟩,⟨(R Z2267 u60 60),Z5978,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3040 121),(R Z7026 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,Z7493,(R u65 Z26 65)⟩,⟨Z917,Z4402,Z917,Z917⟩,⟨(R Z1760 u106 106),Z5429,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2598,Z6286,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z212 65),Z3583,(R Z7702 u111 111),(R u65 Z212 65)⟩,⟨Z1141,Z4641,Z1141,Z1141⟩,⟨Z1925,Z5586,Z1925,Z1925⟩,⟨(R u117 Z2739 117),(R Z6490 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3793,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,(R Z5146 u86 86),Z1358,Z1358⟩,⟨(R u120 Z2073 120),(R Z5773 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2922 57),Z6682,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4212 u87 87),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1507,(R Z5278 u87 87),Z1507,Z1507⟩,⟨(R Z2346 u110 110),Z6038,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3097 124),(R Z7134 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,Z7559,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u87 87),Z4496,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1797,(R Z5472 u106 106),Z1797,Z1797⟩,⟨Z2639,(R Z6346 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z291,Z3620,(R Z7760 u111 111),Z291⟩,⟨(R u57 Z1239 57),Z4685,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1971 u110 110),Z5679,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2762 53),Z6537,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3841,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1387,(R Z5176 u86 86),Z1387,Z1387⟩,⟨(R u46 Z2149 46),Z5806,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2942 121),(R Z6805 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4252 u87 87),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1558 32),(R Z5306 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2404,(R Z6098 u64 64),Z2404,Z2404⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7248,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3488,(R (R Z7631 u64 64) u111 111),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),Z4550,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5502,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2689 u56 56),(R Z6398 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z347 4),Z3690,(R Z7796 u64 64),(R u4 Z347 4)⟩,⟨Z1299,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1299,Z1299⟩,⟨Z2004,(R Z5709 u106 106),Z2004,Z2004⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6567 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z3885,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1429 124),(R Z5207 u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2223,Z5842,Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R Z6931 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4292,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u32 Z1612 32),Z5357,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2461,Z6162,Z2461,Z2461⟩,⟨(R Z3260 u111 111),(R Z7367 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3339,Z7455,(R u1 Z13 1)⟩,⟨Z885,Z4362,Z885,Z885⟩,⟨Z1720,Z5396,Z1720,Z1720⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6234,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3550,(R Z7675 u111 111),(R u68 Z172 68)⟩,⟨Z1093,Z4600,Z1093,Z1093⟩,⟨(R u53 Z1881 53),Z5558,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2723 53),Z6454,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3754,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R Z5108 u86 86),Z1335,Z1335⟩,⟨Z2058,(R Z5753 u106 106),Z2058,Z2058⟩,⟨(R u120 Z2906 120),(R Z6650 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4181 u86 86),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1484,(R Z5256 u87 87),Z1484,Z1484⟩,⟨(R u124 Z2278 124),Z5990,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3085 124),(R Z7050 u111 111),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z7502,(R u65 Z30 65)⟩,⟨Z935,Z4418,Z935,Z935⟩,⟨(R Z1764 u106 106),Z5445,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,Z6306,Z2602,Z2602⟩⟩,⟨⟨Z228,Z3589,(R (R Z7731 u64 64) u111 111),Z228⟩,⟨Z1151,Z4650,Z1151,Z1151⟩,⟨(R u46 Z1935 46),Z5661,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2743 117),Z6494,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3799,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1368,(R (R Z5155 u86 86) u106 106),Z1368,Z1368⟩,⟨(R u57 Z2086 57),(R Z5782 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R (R Z6708 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4220 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1515 32),(R Z5285 u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2351 46),Z6054,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3101 124),(R (R Z7171 u64 64) u111 111),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R Z7577 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z4510,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z5480,Z1805,Z1805⟩,⟨Z2649,Z6358,Z2649,Z2649⟩⟩,⟨⟨(R Z307 u15 15),Z3637,(R Z7768 u64 64),(R Z307 u15 15)⟩,⟨(R u57 Z1254 57),Z4692,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z1975 u110 110),Z5686,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6544,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u79 Z532 79),Z3868,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1391,(R Z5185 u86 86),Z1391,Z1391⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨Z2946,(R Z6845 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z736 79),Z4260,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1566,Z5325,Z1566,Z1566⟩,⟨Z2412,Z6110,Z2412,Z2412⟩,⟨Z3206,(R Z7264 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3495,(R Z7640 u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R Z4558 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5525,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2693 120),Z6409,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3710,(R Z7807 u64 64),(R u68 Z361 68)⟩,⟨Z1309,(R (R Z5071 u86 86) u87 87),Z1309,Z1309⟩,⟨Z2016,Z5717,Z2016,Z2016⟩,⟨(R u117 Z2846 117),Z6580,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4122 u86 86) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1441 u96 96),(R (R Z5212 u87 87) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2235,Z5855,Z2235,Z2235⟩,⟨(R u57 Z3012 57),(R Z6958 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4306,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1620 32),Z5368,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 Z2469 46),Z6174,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7425,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,Z7474,(R u1 Z17 1)⟩,⟨Z894,Z4374,Z894,Z894⟩,⟨Z1729,Z5406,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6253,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3568,(R Z7685 u111 111),(R u1 Z176 1)⟩,⟨Z1100,Z4618,Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z5565,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),Z6462,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3763,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z5128 u86 86) u106 106),Z1339,Z1339⟩,⟨(R u120 Z2064 120),(R Z5761 u106 106),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2910 120),(R Z6662 u111 111),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4188 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1497,(R Z5266 u87 87),Z1497,Z1497⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨(R u124 Z3089 124),Z7088,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R Z7521 u64 64),(R u65 Z34 65)⟩,⟨Z942,(R Z4476 u106 106),Z942,Z942⟩,⟨Z1779,Z5449,Z1779,Z1779⟩,⟨Z2609,Z6318,Z2609,Z2609⟩⟩,⟨⟨Z251,Z3595,(R Z7738 u111 111),Z251⟩,⟨Z1182,Z4666,Z1182,Z1182⟩,⟨(R u46 Z1939 46),(R Z5665 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2748 117),Z6510,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,Z3806,Z493,Z493⟩,⟨Z1373,(R Z5160 u86 86),Z1373,Z1373⟩,⟨(R u121 Z2121 121),Z5794,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),Z6734,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4233 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1533,(R Z5292 u87 87),Z1533,Z1533⟩,⟨(R u46 Z2359 46),Z6066,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3105,(R Z7212 u111 111),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3469,(R Z7587 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),Z4518,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5487,Z1815,Z1815⟩,⟨Z2661,Z6366,Z2661,Z2661⟩⟩,⟨⟨(R Z330 u87 87),Z3644,(R Z7781 u64 64),(R Z330 u87 87)⟩,⟨(R u121 Z1271 121),Z4706,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1981,Z5692,Z1981,Z1981⟩,⟨Z2806,Z6550,Z2806,Z2806⟩⟩,⟨⟨Z546,Z3876,Z546,Z546⟩,⟨(R u32 Z1395 32),(R Z5197 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2196,Z5823,Z2196,Z2196⟩,⟨(R u57 Z2954 57),(R Z6862 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4274 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1592,Z5333,Z1592,Z1592⟩,⟨(R Z2423 u15 15),Z6126,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3211,(R Z7290 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3503,Z7645,(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z4567 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5531,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2698 120),Z6416,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3725,(R Z7824 u111 111),(R u68 Z371 68)⟩,⟨Z1314,(R (R Z5078 u86 86) u106 106),Z1314,Z1314⟩,⟨Z2026,Z5724,Z2026,Z2026⟩,⟨(R u120 Z2894 120),Z6602,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4135 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1461,(R Z5220 u87 87),Z1461,Z1461⟩,⟨Z2239,Z5903,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6981 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4312,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5376 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2498,Z6190,Z2498,Z2498⟩,⟨(R u120 Z3304 120),(R Z7433 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7482 u64 64),(R u65 Z22 65)⟩,⟨(R Z913 u86 86),(R Z4384 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1738,Z5417,Z1738,Z1738⟩,⟨Z2580,Z6270,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z202 65),Z3577,Z7691,(R u65 Z202 65)⟩,⟨Z1134,Z4624,Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z5572,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z6474,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z440,Z3786,Z440,Z440⟩,⟨Z1346,(R Z5132 u86 86),Z1346,Z1346⟩,⟨(R u120 Z2068 120),(R Z5767 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2917 57),(R Z6670 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4198 u87 87),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1501 32),(R (R Z5271 u87 87) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2339,(R Z6026 u64 64),Z2339,Z2339⟩,⟨(R u124 Z3093 124),(R Z7125 u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,(R Z7538 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,Z4484,Z958,Z958⟩,⟨Z1789,(R Z5466 u106 106),Z1789,Z1789⟩,⟨Z2622,Z6330,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z263 78),Z3614,(R Z7753 u64 64),(R u78 Z263 78)⟩,⟨(R u32 Z1196 32),Z4670,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1962,(R Z5671 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2758 53),(R Z6530 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3835,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1379,(R Z5166 u86 86),Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z5800,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z6785,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4246 u87 87),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1553,(R Z5298 u87 87),Z1553,Z1553⟩,⟨(R u46 (R Z2371 u14 14) 46),Z6080,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7235 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3473,(R Z7596 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),Z4532,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5494,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z6380,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3651,(R Z7788 u111 111),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z4732,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1986,Z5700,Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6562,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u60 60),(R Z5201 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2212,Z5831,Z2212,Z2212⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6898 u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4286,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u32 Z1607 32),(R Z5353 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u46 Z2455 46),Z6138,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R Z3235 u64 64),Z7353,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3528,Z7650,(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R Z4582 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R Z5543 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2704 120),Z6428,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3730,(R (R Z7841 u64 64) u111 111),(R u68 Z378 68)⟩,⟨Z1322,(R Z5087 u86 86),Z1322,Z1322⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R u120 Z2898 120),(R Z6618 u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4150 u86 86) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,(R Z5226 u87 87),Z1471,Z1471⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R Z7000 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4328,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5383,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6206,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3319,Z7439,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,Z7448,(R u1 Z9 1)⟩,⟨Z864,Z4346,Z864,Z864⟩,⟨(R u65 Z1703 65),Z5391,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6224 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3538,(R Z7666 u64 64),(R u68 Z169 68)⟩,⟨Z1087,Z4590,Z1087,Z1087⟩,⟨(R u53 Z1874 53),Z5551,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z6448 u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3749,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R Z5101 u86 86),Z1330,Z1330⟩,⟨(R Z2053 u56 56),Z5742,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2903 120),Z6634,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4167 u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1476,(R (R Z5248 u87 87) u106 106),Z1476,Z1476⟩,⟨(R Z2268 u60 60),Z5982,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3041 121),(R Z7030 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,Z7494,(R u65 Z27 65)⟩,⟨Z922,Z4404,Z922,Z922⟩,⟨Z1761,Z5430,Z1761,Z1761⟩,⟨Z2599,Z6294,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z213 65),Z3585,(R Z7704 u64 64),(R u65 Z213 65)⟩,⟨Z1146,Z4642,Z1146,Z1146⟩,⟨(R u46 Z1926 46),Z5655,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2740 117),(R Z6491 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z464,Z3794,Z464,Z464⟩,⟨Z1359,(R (R Z5149 u86 86) u106 106),Z1359,Z1359⟩,⟨(R u120 Z2076 120),(R Z5777 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2927 57),(R Z6686 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4214 u87 87) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1509,(R Z5280 u87 87),Z1509,Z1509⟩,⟨(R Z2347 u111 111),Z6042,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3098 124),(R Z7136 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R (R Z7565 u64 64) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u87 87),Z4506,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1799,Z5474,Z1799,Z1799⟩,⟨Z2645,(R Z6348 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R Z302 u15 15),Z3632,(R Z7762 u64 64),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),Z4686,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1972 u110 110),Z5680,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2763 53),Z6538,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3854,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1388,(R Z5177 u86 86),Z1388,Z1388⟩,⟨Z2151,Z5809,Z2151,Z2151⟩,⟨(R u121 Z2943 121),Z6808,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4254,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1560 32),(R Z5312 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2406,(R Z6100 u64 64),Z2406,Z2406⟩,⟨Z3158,(R Z7254 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3489,Z7633,(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),Z4552,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5508,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2690 u60 60),(R Z6400 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3691,Z7797,(R u4 Z351 4)⟩,⟨Z1300,(R (R Z5064 u86 86) u87 87),Z1300,Z1300⟩,⟨Z2007,(R Z5710 u106 106),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6568 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z3886,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1430 124),(R Z5208 u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2224,Z5845,Z2224,Z2224⟩,⟨Z2999,(R Z6945 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z758,Z4293,Z758,Z758⟩,⟨(R u32 Z1614 32),Z5361,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2463,(R Z6166 u64 64),Z2463,Z2463⟩,⟨(R Z3261 u111 111),(R Z7369 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3341,(R Z7458 u111 111),(R u1 Z14 1)⟩,⟨Z887,Z4364,Z887,Z887⟩,⟨Z1723,Z5397,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6238,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3563,(R Z7677 u64 64),(R u68 Z173 68)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨(R u53 Z1885 53),Z5559,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z6455,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3756,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R Z5109 u86 86),Z1336,Z1336⟩,⟨(R u120 Z2059 120),(R Z5754 u106 106),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2907 120),(R Z6652 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4182 u86 86),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1487,(R Z5260 u87 87),Z1487,Z1487⟩,⟨(R u124 Z2285 124),Z5994,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3086 124),(R Z7065 u111 111),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,(R Z7511 u64 64),(R u65 Z31 65)⟩,⟨Z938,Z4420,Z938,Z938⟩,⟨Z1765,Z5446,Z1765,Z1765⟩,⟨Z2605,Z6309,Z2605,Z2605⟩⟩,⟨⟨Z232,Z3591,(R Z7732 u64 64),Z232⟩,⟨Z1153,Z4652,Z1153,Z1153⟩,⟨Z1936,Z5662,Z1936,Z1936⟩,⟨(R u117 Z2744 117),Z6498,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3800,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1369,(R (R Z5156 u86 86) u106 106),Z1369,Z1369⟩,⟨(R u57 Z2089 57),(R Z5788 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z6710 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4222 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1518,(R Z5287 u87 87),Z1518,Z1518⟩,⟨(R u46 Z2353 46),Z6058,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3102 124),Z7179,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,Z7578,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z4511,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5481,Z1808,Z1808⟩,⟨Z2658,Z6361,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z309 79),Z3639,(R Z7773 u111 111),(R u79 Z309 79)⟩,⟨(R u121 Z1265 121),Z4701,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1976 u110 110),Z5687,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2784 117),Z6545,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z535,Z3873,Z535,Z535⟩,⟨Z1392,(R Z5186 u86 86),Z1392,Z1392⟩,⟨Z2190,Z5818,Z2190,Z2190⟩,⟨(R u57 Z2951 57),(R Z6847 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4266,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1568,Z5326,Z1568,Z1568⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨(R Z3207 u110 110),(R Z7269 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,(R Z7642 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z4560 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5526,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2694 124),Z6410,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3719,(R Z7809 u111 111),(R u68 Z365 68)⟩,⟨Z1310,(R (R Z5072 u86 86) u87 87),Z1310,Z1310⟩,⟨Z2022,Z5718,Z2022,Z2022⟩,⟨(R u120 Z2890 120),Z6582,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4126 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5214 u87 87),Z1447,Z1447⟩,⟨(R Z2236 u111 111),Z5856,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3013 57),Z6961,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4308,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u32 Z1623 32),Z5371,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2472,Z6178,Z2472,Z2472⟩,⟨(R u124 Z3296 124),Z7428,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R Z7476 u111 111),(R u1 Z18 1)⟩,⟨Z899,Z4376,Z899,Z899⟩,⟨Z1734,Z5407,Z1734,Z1734⟩,⟨Z2560,Z6258,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z180 1),Z3570,(R (R Z7686 u64 64) u111 111),(R u1 Z180 1)⟩,⟨Z1101,Z4620,Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z5567,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6466,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3775,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z5129 u86 86),Z1340,Z1340⟩,⟨Z2065,(R Z5762 u106 106),Z2065,Z2065⟩,⟨(R u120 Z2911 120),(R Z6664 u111 111),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4190 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1498,(R Z5267 u87 87),Z1498,Z1498⟩,⟨(R u46 Z2299 46),Z6010,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 Z3090 124),Z7093,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨Z35,Z3413,(R Z7528 u111 111),Z35⟩,⟨Z943,Z4478,Z943,Z943⟩,⟨Z1782,Z5452,Z1782,Z1782⟩,⟨Z2610,Z6322,Z2610,Z2610⟩⟩,⟨⟨(R Z253 u14 14),Z3596,(R Z7740 u64 64),(R Z253 u14 14)⟩,⟨(R u32 Z1184 32),Z4667,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u46 Z1942 46),(R Z5666 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2749 117),Z6512,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3823,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R Z5163 u86 86),Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z5795,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R Z6745 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4234 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),(R Z5293 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2360 46),Z6070,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7217,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3470,Z7588,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),Z4520,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5488,Z1816,Z1816⟩,⟨Z2662,Z6370,Z2662,Z2662⟩⟩,⟨⟨Z334,Z3645,Z7782,Z334⟩,⟨(R u121 Z1274 121),Z4707,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1982,Z5693,Z1982,Z1982⟩,⟨(R u53 Z2817 53),(R Z6557 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3877,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,(R (R Z5198 u87 87) u106 106),Z1396,Z1396⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,⟨(R u57 Z2955 57),(R Z6866 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4275 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1595 79),Z5334,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2425 u15 15),Z6129,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R Z3232 u64 64),(R (R Z7291 u64 64) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3505,Z7646,(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R Z4568 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5534,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2699 120),Z6418,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3726,(R (R Z7831 u64 64) u111 111),(R u68 Z372 68)⟩,⟨Z1315,(R Z5080 u86 86),Z1315,Z1315⟩,⟨(R Z2027 u111 111),Z5725,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u120 Z2895 120),Z6606,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4136 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1464,(R Z5221 u87 87),Z1464,Z1464⟩,⟨(R Z2240 u111 111),Z5914,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6991 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4314,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5380 u106 106),Z1659,Z1659⟩,⟨Z2499,Z6193,Z2499,Z2499⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7434,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R Z7487 u64 64) u111 111),(R u65 Z23 65)⟩,⟨Z914,Z4392,Z914,Z914⟩,⟨Z1739,(R Z5421 u106 106),Z1739,Z1739⟩,⟨Z2581,Z6272,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z206 65),Z3579,(R Z7694 u111 111),(R u65 Z206 65)⟩,⟨Z1135,Z4626,Z1135,Z1135⟩,⟨(R u117 Z1914 117),Z5575,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z6482 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z450,Z3787,Z450,Z450⟩,⟨Z1347,(R Z5136 u86 86),Z1347,Z1347⟩,⟨(R u120 Z2070 120),(R Z5768 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2918 57),(R Z6672 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4200 u87 87),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1502 32),(R (R Z5275 u87 87) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6028 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u124 Z3094 124),Z7128,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z7539,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u87 87),Z4488,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1790,(R Z5467 u106 106),Z1790,Z1790⟩,⟨Z2623,(R Z6338 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z269 78),Z3615,Z7754,(R u78 Z269 78)⟩,⟨(R Z1205 u56 56),Z4672,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1963,Z5674,Z1963,Z1963⟩,⟨(R u53 Z2759 53),(R Z6532 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3837,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1381,(R Z5167 u86 86),Z1381,Z1381⟩,⟨(R Z2131 u106 106),Z5801,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z6787,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4247 u87 87),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1554 32),(R Z5301 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6082,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3475,Z7597,(R u4 Z147 4)⟩,⟨(R u68 Z999 68),Z4536,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5497,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,Z6382,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z341 4),Z3684,(R Z7790 u64 64),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R (R Z5057 u86 86) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1990,Z5701,Z1990,Z1990⟩,⟨(R u53 Z2821 53),Z6564,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3882,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1422,(R Z5202 u87 87),Z1422,Z1422⟩,⟨Z2215,Z5837,Z2215,Z2215⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6900 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4288,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u32 Z1608 32),Z5354,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u46 Z2456 46),Z6142,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3237,(R Z7361 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3530,(R Z7651 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z4583 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z5544 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2705 120),Z6430,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3732,(R Z7846 u111 111),(R u68 Z379 68)⟩,⟨Z1325,(R Z5090 u86 86),Z1325,Z1325⟩,⟨Z2031,Z5731,Z2031,Z2031⟩,⟨(R u120 Z2899 120),Z6622,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z599,(R Z4158 u86 86),Z599,Z599⟩,⟨Z1472,(R Z5227 u87 87),Z1472,Z1472⟩,⟨Z2264,Z5966,Z2264,Z2264⟩,⟨(R u121 Z3037 121),(R Z7008 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4330 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5384,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6210,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3321,(R Z7441 u111 111),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41303 ok41303)
