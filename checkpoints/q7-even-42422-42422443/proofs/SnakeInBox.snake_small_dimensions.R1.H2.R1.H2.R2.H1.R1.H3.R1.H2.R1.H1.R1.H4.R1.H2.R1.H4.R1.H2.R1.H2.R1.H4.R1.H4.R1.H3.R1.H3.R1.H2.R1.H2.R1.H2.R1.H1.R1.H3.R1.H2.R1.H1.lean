import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31455 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 9298167914032467279916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151012419) (lf 1022431476434206768) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108474179749) (lf 6125057710773940551712) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3408225) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 1135009369001230394) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 8191075021639542636556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 118759067680816) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 1135001673158066220) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520901284) (lf 126458870415456) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 119311441649815) (lf 7010609502809062080526) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 127558247841886) (lf 974947) (lf 974947))) (node (node (lf 12684894349) (lf 16912523388) (lf 12684894349) (lf 12684894349)) (node (lf 12685107373) (lf 1022435872199081998) (lf 12685107373) (lf 12685107373)) (node (lf 6510338135) (lf 7969714098252183502870) (lf 6510338135) (lf 6510338135)) (lf 14020088513050675347516))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 1135007169977630774) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1022425980218163268) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 7969849211738563002400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 9298140910026889052236) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 118756651761676) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501005) (lf 127555697705016) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782161559) (lf 102263641718842) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 139654083887216) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 999877188910809102) (lf 66526963769431) (lf 66526963769431)) (lf 1859795)) (node (node (lf 6375858209) (lf 1080983766396960858) (lf 6375858209) (lf 6375858209)) (node (lf 8523341879) (lf 1022408384944848918) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862871) (lf 7010609507207108591638) (lf 140202833862871) (lf 140202833862871)) (lf 1148555360443678942))) (node (node (node (lf 122887) (lf 3408207) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 112162668904506) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 15235481688) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 118757993938976) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686289) (lf 981902372551442510) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353737) (lf 675618015605342222) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 118760007204926) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 1105998) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 9372081016405773746266) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 7231916391796985692180) (lf 123159866572952) (lf 123159866572952)) (lf 8523800679)) (node (node (lf 270353) (lf 1135039056553410672) (lf 270353) (lf 270353)) (node (lf 1441185969646010416) (lf 1022425977399590938) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332555800609) (lf 972859989058846742) (lf 53332555800609) (lf 53332555800609)) (lf 3293449))) (node (node (node (lf 598057) (lf 3277145) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 125356808634426) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 78074720927756) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 8560118003799113007142) (lf 893027) (lf 893027))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7231844330904412749838) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 13288308806) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6107127819) (lf 15033475168) (lf 6107127819) (lf 6107127819)) (node (lf 105016045559963) (lf 1022421578413490188) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 7231817313704694988822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 13872496543863466033208)) (node (node (lf 55528357437477) (lf 1035922479140945964) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505183301) (lf 15235022880) (lf 55530505183301) (lf 55530505183301)) (node (lf 827491) (lf 828747000005984282) (lf 827491) (lf 827491)) (lf 3162391)))) (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 100616656707747) (lf 7527109351664846848054) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821732469624815622) (lf 15235153968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 91270202834976) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 2885787659) (lf 3424613) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 112158239735884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139599) (lf 96766418878476) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056395) (lf 8560136028093227171896) (lf 2056395) (lf 2056395))) (node (node (lf 7748434236364146507923) (lf 918834388602028086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675520786580) (lf 139653010145376) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 118211661586583) (lf 104463134605326) (lf 118211661586583) (lf 118211661586583)) (lf 811059)) (node (node (lf 103364831690892) (lf 17046741118) (lf 103364831690892) (lf 103364831690892)) (node (lf 2072765) (lf 15234875406) (lf 2072765) (lf 2072765)) (node (lf 52232909938767) (lf 87970996813846) (lf 52232909938767) (lf 52232909938767)) (lf 139105000128748))) (node (node (node (lf 1597603) (lf 3391811) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 125356540198966) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 1022439174492110918) (lf 7047028805) (lf 7047028805)) (node (lf 8781695141208057757862) (lf 882793494069411872) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953479747289230) (lf 1026932873280389196) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192783) (lf 5682263785514463297550) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 108864268189756) (lf 16980517101) (lf 16980517101))) (node (node (lf 7896026202252887867526) (lf 12483354682) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 8265123247394833252438) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 127552879132686) (lf 66526963769369) (lf 66526963769369)) (lf 2007157)) (node (node (lf 4228079631) (lf 1144034161180262490) (lf 4228079631) (lf 4228079631)) (node (lf 17114325175) (lf 1022425977131155478) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621479638) (lf 8560145016600784257046) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9408965512754617893054))) (node (node (node (lf 1171591) (lf 3178833) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 9298077849736501100602) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1044959923018727518) (lf 5302231115) (lf 5302231115)) (node (lf 128108608659625) (lf 122056528871456) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 1080961228892078224) (lf 1144031961552699470) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823225868432) (lf 5903651735997144842254) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114734831) (lf 8560181070686570725444) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 126452897726542) (lf 12416393367) (lf 12416393367)) (node (lf 8120639529) (lf 1135032458745413732) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961290) (lf 7969840197942238478356) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 7986667575)) (node (node (lf 15100813457) (lf 100067101294636) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 1022407286104293408) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 10067083286) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244301))) (node (node (node (lf 1384583) (lf 3391835) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 138550948364346) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625468997) (lf 81373255860236) (lf 59929625468997) (lf 59929625468997)) (node (lf 909387) (lf 108862791794726) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 819749699241558060) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 131955757547606) (lf 12416606373) (lf 12416606373)) (node (lf 52232775721031) (lf 8560009904213916385294) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057660081) (lf 8191327260602071187536) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627467) (lf 15301910628) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 15234859020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057741) (lf 693636812161368086) (lf 68725987057741) (lf 68725987057741)) (lf 1040507)) (node (node (lf 11611185315) (lf 119858310889516) (lf 11611185315) (lf 11611185315)) (node (lf 11953940561512800755716) (lf 15235055652) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892579) (lf 8560145018799807512602) (lf 1892579) (lf 1892579)) (lf 3408159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 837769594302578742) (lf 15503646887) (lf 15503646887)) (node (lf 963880284776317062) (lf 1022435875017654328) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273252903) (lf 7969822190140798730272) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 3408231) (lf 10403029131) (lf 10403029131)) (node (lf 12819243175) (lf 123158993305676) (lf 12819243175) (lf 12819243175)) (node (lf 52232104501263) (lf 101164465455116) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 882806688208945208) (lf 1941613) (lf 1941613))) (node (node (lf 1253525) (lf 963870384875814966) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123407855654) (lf 138553766936676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 7674737325460087685134) (lf 135804116066455) (lf 135804116066455)) (lf 2056437)) (node (node (lf 2214813711) (lf 1008923973335646294) (lf 2214813711) (lf 2214813711)) (node (lf 516155) (lf 1022413882368851988) (lf 516155) (lf 516155)) (node (lf 6376087631) (lf 7010555464011580047382) (lf 6376087631) (lf 6376087631)) (lf 2089087))) (node (node (node (lf 172037) (lf 3260741) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 138550679928886) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1022435876628267088) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 8191246169420499304480) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758472331) (lf 3391859) (lf 13758472331) (lf 13758472331)) (node (lf 1450033) (lf 14630469710) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 6493929531958414721038) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 12617220156) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 1135009369739460666) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322647) (lf 9298167937122211463254) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987383320) (lf 7969669061156398088212) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 16980549861)) (node (node (lf 6375530511) (lf 1035953267547095140) (lf 6375530511) (lf 6375530511)) (node (lf 4228358177) (lf 1022439171270885398) (lf 4228358177) (lf 4228358177)) (node (lf 1843297) (lf 107762206408726) (lf 1843297) (lf 1843297)) (lf 3416479))) (node (node (node (lf 139271) (lf 3342673) (lf 139271) (lf 139271)) (node (lf 1532075) (lf 1008908577555464250) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 15571116136) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388457) (lf 103365099356196) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 1135030259721961550) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 7969687072256372719630) (lf 1728595) (lf 1728595)) (node (lf 2089199) (lf 118760409858116) (lf 2089199) (lf 2089199))) (node (node (lf 14563877013) (lf 138547525812302) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 1022395190134030348) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825607806998102042) (lf 108861583835156) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16577781975)) (node (node (lf 2886000675) (lf 8855274919476792344620) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1022421579755667488) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 7010483408616565243930) (lf 123710025179297) (lf 123710025179297)) (lf 3162383))) (node (node (node (lf 1384581) (lf 3539291) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 9298122885732774887482) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 7969669056758351577100) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 122056931524646) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 11543814188) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685090981) (lf 123159932829786) (lf 12685090981) (lf 12685090981)) (node (lf 103367511432038939215151174) (lf 7674593210272011567118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 122059750096976) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797013) (lf 15436128358) (lf 10805797013) (lf 10805797013)) (node (lf 4094124077) (lf 1022405085873045518) (lf 4094124077) (lf 4094124077)) (node (lf 1567320846489067596) (lf 6051252714582900473878) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 2089211)) (node (node (lf 15369314469) (lf 131952938975276) (lf 15369314469) (lf 15369314469)) (node (lf 918844288368394372) (lf 1022425978204897318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 108861986488346) (lf 57731139018789) (lf 57731139018789)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3244349) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 112162400469046) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 12617277500) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777095) (lf 8191201133424225517600) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3260777) (lf 11476787339) (lf 11476787339)) (node (lf 16040583345) (lf 13691191372) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 107761535320076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 114361557975096) (lf 7584194605) (lf 7584194605))) (node (node (lf 3691175955) (lf 1035927978913873974) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957927) (lf 138553901154406) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 114358739402766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023651)) (node (node (lf 4228128791) (lf 1135024762163740679) (lf 4228128791) (lf 4228128791)) (node (lf 1040447) (lf 1022435872601735188) (lf 1040447) (lf 1040447)) (node (lf 8523604055) (lf 7969822184643240591382) (lf 8523604055) (lf 8523604055)) (lf 14093884496544365527102))) (node (node (node (lf 1220741) (lf 3260743) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 9298167919530025418806) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 15235416144) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 8191291205416773091360) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703081) (lf 16107044942) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556937) (lf 7231799294908138962958) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906480301) (lf 8191246185913173721150) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 981896878013235276) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 9372026971011221946454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 6789122476433113088020) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8523817079)) (node (node (lf 10551960982613844475918) (lf 1135032459483644004) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4094107697) (lf 1022407285701640218) (lf 4094107697) (lf 4094107697)) (node (lf 53332690018385) (lf 108861718052886) (lf 53332690018385) (lf 53332690018385)) (lf 3178761))) (node (node (node (lf 204817) (lf 3539287) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 1135009369000886330) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 6493893502061884063756) (lf 14698504331) (lf 14698504331)) (node (lf 1049465172316979368) (lf 127554355527716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 126451891093582) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 6493974567954688507918) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 114362497499206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7969822190145161576596) (lf 14630469637) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665754) (lf 1022407284762116108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868874) (lf 5903651740395191353366) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 66528305946681)) (node (node (lf 12013854883) (lf 11543363628) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1022435873407041568) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 8191075029336124031002) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195157))) (node (node (node (lf 1646737) (lf 3277149) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 9298167921729048674362) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 6493974566855176880140) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 104465416306736) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 981879285827190828) (lf 1812127763) (lf 1812127763)) (node (lf 16443187365) (lf 14630715482) (lf 16443187365) (lf 16443187365)) (node (lf 119311441748119) (lf 8191147080333092323342) (lf 119311441748119) (lf 119311441748119)) (node (lf 974965) (lf 122060286967896) (lf 974965) (lf 974965))) (node (node (lf 12684845205) (lf 1089656) (lf 12684845205) (lf 12684845205)) (node (lf 1423205656064114732) (lf 1022420479036063758) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 69825498701915) (lf 6936696430122569564182) (lf 69825498701915) (lf 69825498701915)) (lf 68727329366109)) (node (node (lf 56628540153895) (lf 9298122878036193493036) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878649892996) (lf 15235072038) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 999883785980575770) (lf 130307766132933) (lf 130307766132933)) (lf 3309863))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 1035922480349102124) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 56630687948871) (lf 1022435874480783408) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705543946405) (lf 8560027928508030550048) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 1144016568390189114) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 87970325725196) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958059) (lf 11811913776) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 1144008872412823596) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520901268) (lf 131956428636256) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 135804250415255) (lf 8191201123528620867598) (lf 135804250415255) (lf 135804250415255)) (lf 974931)) (node (node (lf 12684796045) (lf 16912449543) (lf 12684796045) (lf 12684796045)) (node (lf 16980091067) (lf 124804099964942) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701903) (lf 720658409925640214) (lf 69825498701903) (lf 69825498701903)) (lf 14020088513050675216444))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 117659958689846) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 15235317828) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 8191210140623480274976) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 16040583311) (lf 9298167931624653324364) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434573) (lf 9395994636) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389500973) (lf 7969849227131725791292) (lf 8389500973) (lf 8389500973))) (node (node (lf 118209782145171) (lf 12482723845) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 16912449656) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 9530212366) (lf 66526426882121) (lf 66526426882121)) (lf 1859763)) (node (node (lf 1812127759) (lf 119855828107354) (lf 1812127759) (lf 1812127759)) (node (lf 12819325111) (lf 1022413882503069718) (lf 12819325111) (lf 12819325111)) (node (lf 140202699612375) (lf 8191201127926667378710) (lf 140202699612375) (lf 140202699612375)) (lf 1148555360443678910))) (node (node (node (lf 188423) (lf 3440975) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 8265060181606887161914) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 127558583386204) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 999887084515459104) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956875) (lf 3539321) (lf 9731956875) (lf 9731956875)) (node (lf 16174686381) (lf 1008923970718318670) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 8191029986742780477454) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 12751437886) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 117656804573262) (lf 5973155865) (lf 5973155865)) (node (lf 8120639543) (lf 9298240000213807661152) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 96766955749396) (lf 1794139) (lf 1794139)) (lf 8523800663)) (node (node (lf 6509830161) (lf 138547525812344) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969646010400) (lf 1022435873004388378) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332555735073) (lf 8191327228716233981974) (lf 53332555735073) (lf 53332555735073)) (lf 3326217))) (node (node (node (lf 79791760605869320014184452) (lf 3293529) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 126456320278586) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 5903624713299868942348) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007725) (lf 101166210285606) (lf 1007725) (lf 1007725))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 123159664394326) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 7674566188674247294990) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507191877809) (lf 122059079008326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6107389979) (lf 15033171975) (lf 6107389979) (lf 6107389979)) (node (lf 105015911276699) (lf 1022425976460066828) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555817037) (lf 7305604289999667413014) (lf 53332555817037) (lf 53332555817037)) (lf 13872496543862660726840)) (node (node (lf 10773096719422698307588) (lf 94566053691436) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11953832472922519257092) (lf 1022408385884373028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 101165404979226) (lf 843875) (lf 843875)) (lf 3211543)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 837769591484006454) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 11812167728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 7674638256163890004000) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5033271307) (lf 3457381) (lf 5033271307) (lf 5033271307)) (node (lf 11879669927) (lf 1135019264605536332) (lf 11879669927) (lf 11879669927)) (node (lf 52232238784583) (lf 7231952416195958210572) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 103366441533496) (lf 2056363) (lf 2056363))) (node (node (lf 1243006692703223812) (lf 100064618463286) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 7674728318260832927758) (lf 135804653068487) (lf 135804653068487)) (lf 679987)) (node (node (lf 103364428988556) (lf 17046683655) (lf 103364428988556) (lf 103364428988556)) (node (lf 16980091053) (lf 16845488142) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451415) (lf 7305658333195195957270) (lf 69825364451415) (lf 69825364451415)) (lf 1139548161054703804))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 126456051843126) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1044959921408114758) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 8191237162221244547104) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176731369614) (lf 8855473095452583051340) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412305) (lf 81373390077966) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177933) (lf 114361826410556) (lf 16175177933) (lf 16175177933))) (node (node (lf 963870386017198214) (lf 963872583899070522) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 100617327796375) (lf 8855419057754612645974) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438467608) (lf 5682272796012252938260) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8389599349)) (node (node (lf 6375563279) (lf 1035951068658057312) (lf 6375563279) (lf 6375563279)) (node (lf 139650796044470) (lf 1022431474689376278) (lf 139650796044470) (lf 139650796044470)) (node (lf 139653010940122) (lf 104463671476246) (lf 139653010940122) (lf 139653010940122)) (lf 3162371))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 9371864826031473524794) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 14898978910) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 127554087092256) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 1008926169741606990) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653840) (lf 7010456380421731205134) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1974511) (lf 108864805060676) (lf 1974511) (lf 1974511))) (node (node (lf 14563877015) (lf 131950321729614) (lf 14563877015) (lf 14563877015)) (node (lf 8120639513) (lf 9298240003512342544486) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 103364025614356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114783975)) (node (node (lf 123156108083344) (lf 102266124582956) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 1022408385615937568) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 8560289131788860375062) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260685))) (node (node (node (lf 1646727) (lf 3440987) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 139650460008506) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 5903633720499123699724) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 114360350015526) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 837764097751072812) (lf 11879587985) (lf 11879587985)) (node (lf 12416606357) (lf 14362280022) (lf 12416606357) (lf 12416606357)) (node (lf 52232775720983) (lf 87970459942926) (lf 52232775720983) (lf 52232775720983)) (node (lf 132506789224625) (lf 118761215164496) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111115) (lf 15301640199) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 1022398488803180558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567305453124927564) (lf 8191048005539336503318) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 1007707)) (node (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1022413883576811558) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859779) (lf 104463939911706) (lf 1859779) (lf 1859779)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 9297996782744185028662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 15235219512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798918) (lf 8191183119025716002848) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3424615) (lf 11476770955) (lf 11476770955)) (node (lf 11879637135) (lf 125358016593996) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 103363488743436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 107764488110136) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 981884783385329718) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 139653278580836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 108861181181966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007267)) (node (node (lf 4228128795) (lf 1035945571099918422) (lf 4228128795) (lf 4228128795)) (node (lf 8523341883) (lf 1022418280415428628) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 8191147084731138834454) (lf 8523604059) (lf 8523604059)) (lf 14093884496544902529118))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 139650191573046) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 124808529150032) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 108862389141536) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11611021453) (lf 3424627) (lf 11611021453) (lf 11611021453)) (node (lf 3288703017) (lf 15033172046) (lf 3288703017) (lf 3288703017)) (node (lf 101553901283135817486237712) (lf 6789077437138304417806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906676909) (lf 122058407919676) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 112159246368844) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 9371954913417183887446) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 82473304375316) (lf 123709622509769) (lf 123709622509769)) (lf 2072821)) (node (node (lf 6375858199) (lf 1035953267681312868) (lf 6375858199) (lf 6375858199)) (node (lf 4228325425) (lf 1044959918186889238) (lf 4228325425) (lf 4228325425)) (node (lf 53332690051161) (lf 7969885235038023893014) (lf 53332690051161) (lf 53332690051161)) (lf 3514795))) (node (node (node (lf 204807) (lf 3408215) (lf 204807) (lf 204807)) (node (lf 1400971) (lf 1026922976333381690) (lf 1400971) (lf 1400971)) (node (lf 14698520779) (lf 16846225512) (lf 14698520779) (lf 14698520779)) (node (lf 1080992019110461640) (lf 104464611000356) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 1144037459110920270) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 693632414114856974) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 13154091076) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 139647037456462) (lf 12416458905) (lf 12416458905)) (node (lf 101717040758936) (lf 1022398488668962828) (lf 101717040758936) (lf 101717040758936)) (node (lf 122610245066955) (lf 114359142055956) (lf 122610245066955) (lf 122610245066955)) (lf 16577781943)) (node (node (lf 3422871587) (lf 837764096744439852) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1022424878290599968) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 7231844337501482516506) (lf 123710025113761) (lf 123710025113761)) (lf 3211535))) (node (node (node (lf 1646725) (lf 3178845) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 981886981401952314) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 8191029985643268849676) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133264657432618) (lf 8560118009296671146032) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 11543085063) (lf 1204243) (lf 1204243)) (node (lf 12685090965) (lf 125358956118106) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038939215151126) (lf 7969741115451901263886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919390896) (lf 127557308317776) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805797005) (lf 15436144742) (lf 10805797005) (lf 10805797005)) (node (lf 8389107771) (lf 1022407284896333838) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 6125039690877872898070) (lf 1826911) (lf 1826911)) (lf 2056411)) (node (node (lf 15369347237) (lf 11543707692) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 1022431475763118118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 114359544709146) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 9298077847537477845046) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 16845865020) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 103364830920736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 16040468623) (lf 138552156323916) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644899552838074382) (lf 108861046964236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 118759604551736) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838921751) (lf 1080963975053443126) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 139653412798566) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 8191327224318187470862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023635)) (node (node (lf 6375612439) (lf 1135024762902249558) (lf 6375612439) (lf 6375612439)) (node (lf 4228341815) (lf 1044959918052671508) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 8191183113528157863958) (lf 8523604047) (lf 8523604047)) (lf 115457101795695841518534718))) (node (node (node (lf 1351813) (lf 3293511) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 1026920778652483638) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 124809066020952) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 114359947362336) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 983118) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579145) (lf 7305586271203111387150) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 108864402407486) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 1035940073541779532) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 9372081014206750490710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687640) (lf 7969714097152671875092) (lf 123159866687640) (lf 123159866687640)) (lf 8121147495)) (node (node (lf 10551960982613441822734) (lf 1080990363332509798) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4094107681) (lf 1022413882771505178) (lf 4094107681) (lf 4094107681)) (node (lf 53332690018337) (lf 936831192039817238) (lf 53332690018337) (lf 53332690018337)) (lf 3211529))) (node (node (node (lf 335889) (lf 3178841) (lf 335889) (lf 335889)) (node (lf 33538124898341) (lf 117660227125306) (lf 33538124898341) (lf 33538124898341)) (node (lf 981896882577490058) (lf 7674485122781442850828) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1080992019110232232) (lf 6789194543922755797030) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 1135033558256894030) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 6789122473134578204686) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 972886377337913414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1022408384273760268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868826) (lf 6493947550754970746902) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 66527500640313)) (node (node (lf 8338730055520019054755) (lf 963864884029276204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 124805307924512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062240) (lf 87971265249306) (lf 123709958062240) (lf 123709958062240)) (lf 3227925))) (node (node (node (lf 1384601) (lf 3342685) (lf 1384601) (lf 1384601)) (node (lf 130303739076749) (lf 9371981919621785370682) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 7231844329804901122060) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 107763951239216) (lf 1941707) (lf 1941707))) (node (node (lf 10134659219) (lf 1035922481355735084) (lf 10134659219) (lf 10134659219)) (node (lf 16443187349) (lf 138553095848026) (lf 16443187349) (lf 16443187349)) (node (lf 122610110881991) (lf 96766553096206) (lf 122610110881991) (lf 122610110881991)) (node (lf 958563) (lf 127557845188696) (lf 958563) (lf 958563))) (node (node (lf 12684845197) (lf 983047) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 1022425976594284558) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 7010483406417541988374) (lf 6510338139) (lf 6510338139)) (lf 68727329235005)) (node (node (lf 56628540137507) (lf 981879284820557868) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 16845684774) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 10335518746) (lf 130307766132901) (lf 130307766132901)) (lf 3326247))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 1135001672419835948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 124806381666352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 90170691190816) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 13690847308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 90169349013516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859787) (lf 122057602613296) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 837769595174993974) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476094877844) (lf 15033368672) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 122609976631495) (lf 103363622961166) (lf 122609976631495) (lf 122609976631495)) (lf 974899)) (node (node (lf 87971266199692) (lf 16912539772) (lf 87971266199692) (lf 87971266199692)) (node (lf 1548461) (lf 1022439170734014478) (lf 1548461) (lf 1548461)) (node (lf 6510338127) (lf 8191075027137100775446) (lf 6510338127) (lf 6510338127)) (lf 14020088513050138345532))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 119858981978166) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 1022431477910601798) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 104464342564896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780697633505422) (lf 8486529206778466173004) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523155985) (lf 122055186694156) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315497005) (lf 104466221613116) (lf 7315497005) (lf 7315497005))) (node (node (lf 819738705199775878) (lf 12483338298) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669479) (lf 17046683768) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 8560289127390813863950) (lf 66526426882073) (lf 66526426882073)) (lf 1728691)) (node (node (lf 4228079639) (lf 1135026961187028999) (lf 4228079639) (lf 4228079639)) (node (lf 140200551866551) (lf 1022418280549646358) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621479638) (lf 103364159832086) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1148555360443547838))) (node (node (node (lf 319495) (lf 3457359) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 8855355991966666555450) (lf 3959775243) (lf 3959775243)) (node (lf 8560262142083443769540) (lf 1859676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 10738171936) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 79174434898054) (lf 3187075) (lf 79174434898054) (lf 79174434898054)) (node (lf 16174686377) (lf 117655797940302) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898653896) (lf 8559964868217642598414) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8523735119) (lf 122058542137406) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893333) (lf 119855827861582) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136297) (lf 9298194966416557129828) (lf 66524279136297) (lf 66524279136297)) (node (lf 52233044189211) (lf 7231952420594004721684) (lf 52233044189211) (lf 52233044189211)) (lf 8523800631)) (node (node (lf 794657) (lf 139647037456504) (lf 794657) (lf 794657)) (node (lf 1441185969645944864) (lf 1044959918455324698) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332287299617) (lf 118757322850326) (lf 53332287299617) (lf 53332287299617)) (lf 3178765))) (node (node (node (lf 1187975) (lf 3342681) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 131953878499386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 6051198665889813790732) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 103365233573926) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 100064618266629) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 720654011879129102) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 127556637229126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627475) (lf 15033491552) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1022431474018287628) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057755) (lf 7674539171474529533974) (lf 68725987057755) (lf 68725987057755)) (lf 13872496542763149099064)) (node (node (lf 10773348921001831055364) (lf 1135001672419491884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 1022425978070679588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 846761398515499034) (lf 811075) (lf 811075)) (lf 3227927)))) (node (node (node (node (lf 548875) (lf 3359035) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 102266795671606) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 16845766704) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 8191147090228696973344) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812062219) (lf 3539301) (lf 1812062219) (lf 1812062219)) (node (lf 12819243179) (lf 117661435084876) (lf 12819243179) (lf 12819243179)) (node (lf 44535523106831) (lf 7674674273965792755724) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 104465953177656) (lf 1663147) (lf 1663147))) (node (node (lf 151734215417860) (lf 12214902838) (lf 151734215417860) (lf 151734215417860)) (node (lf 31339772698647) (lf 131956697071716) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 8191237152325639897102) (lf 122609976533143) (lf 122609976533143)) (lf 111830139851395718072385586)) (node (node (lf 103364831641740) (lf 17046757502) (lf 103364831641740) (lf 103364831641740)) (node (lf 1564735) (lf 1022401787740766228) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 91269531746326) (lf 6376087639) (lf 6376087639)) (lf 139105000128700))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 131953610063926) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 15235334214) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 107762877497376) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176731336846) (lf 1035940072535146572) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192781) (lf 5682272792713718054926) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 8191327249606954909756) (lf 16175177901) (lf 16175177901))) (node (node (lf 963870385950048390) (lf 1080966174210916410) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 9298140915524447191126) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495359512) (lf 5903633724897170210836) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8121131109)) (node (node (lf 6375858203) (lf 1135030259721961479) (lf 6375858203) (lf 6375858203)) (node (lf 4228358201) (lf 1022435872735952918) (lf 4228358201) (lf 4228358201)) (node (lf 139653010940118) (lf 7674728322658879438870) (lf 139653010940118) (lf 139653010940118)) (lf 3195139))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 12482887738) (lf 11611234443) (lf 11611234443)) (node (lf 5302214723) (lf 15235530846) (lf 5302214723) (lf 5302214723)) (node (lf 132506789404841) (lf 91270471270436) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 1135026961187029070) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898621072) (lf 7231817309306648477710) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114718439) (lf 8191291225207982391364) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 131950455947342) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 1135033558257041510) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357895706) (lf 104463537258516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114783959)) (node (node (lf 1335331) (lf 7896044227642150830124) (lf 1335331) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 1022413883174158368) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 12986944728738332016672) (lf 122055857782806) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293453))) (node (node (node (lf 1187973) (lf 3473755) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 8265105217603160948794) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7231799293808627335180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811083) (lf 118758396592166) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 94567060324396) (lf 14027071633) (lf 14027071633)) (node (lf 12685041829) (lf 138552827412566) (lf 12685041829) (lf 12685041829)) (node (lf 48934106488855) (lf 90169483231246) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587536) (lf 999913472794525776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14698373275) (lf 15301927012) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 1022399588314824718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846489067610) (lf 8559982887014198624278) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 1007675)) (node (node (lf 15369281699) (lf 125355869110316) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 1022418281623388198) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 7969885237237047148570) (lf 1859747) (lf 1859747)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 9371783759039157452854) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1022425979681292348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 101165807632416) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 16040468647) (lf 126457528238156) (lf 16040468647) (lf 16040468647)) (node (lf 100948774286038799349235726) (lf 104463000387596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389533805) (lf 108863999754296) (lf 8389533805) (lf 8389533805))) (node (node (lf 3691192343) (lf 1008906381149601846) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 131956831289446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 936826793993306126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007251)) (node (node (lf 6375612443) (lf 1080981567373705302) (lf 6375612443) (lf 6375612443)) (node (lf 516151) (lf 1022425976996937748) (lf 516151) (lf 516151)) (node (lf 69825364418639) (lf 96767089967126) (lf 69825364418639) (lf 69825364418639)) (lf 14093884496544902529086))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 963870383869182006) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1022439175163199568) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 7969930276531855818784) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758505101) (lf 3252619) (lf 13758505101) (lf 13758505101)) (node (lf 3288702993) (lf 15301640270) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461298454544) (lf 6936651389728249266190) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484301) (lf 127555966140476) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410071) (lf 13691297868) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 9371972927815693402198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 5903651739295679725588) (lf 123709622509721) (lf 123709622509721)) (lf 2007269)) (node (node (lf 6375858191) (lf 125352379449351) (lf 6375858191) (lf 6375858191)) (node (lf 4228325409) (lf 15234940950) (lf 4228325409) (lf 4228325409)) (node (lf 53332690051153) (lf 891795195766030358) (lf 53332690051153) (lf 53332690051153)) (lf 3547567))) (node (node (node (lf 335879) (lf 3424599) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 1080966172667134010) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 5534662810227242549260) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461608) (lf 108862657576996) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 125352379449422) (lf 1499315) (lf 1499315)) (node (lf 6107586627) (lf 8191048001141289992206) (lf 6107586627) (lf 6107586627)) (node (lf 62129454063665) (lf 122058944790596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942553) (lf 14362386518) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 1022399588180606988) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 122055723565076) (lf 122610245066907) (lf 122610245066907)) (lf 16577650871)) (node (node (lf 11208532131) (lf 9297996777246626889772) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1022425977802244128) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 7674566195271317061658) (lf 123709622460577) (lf 123709622460577)) (lf 3244303))) (node (node (node (lf 1253521) (lf 3195229) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 9298140900131284402234) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 82472767504396) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 101166881374256) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 16443220153) (lf 126458467762266) (lf 16443220153) (lf 16443220153)) (node (lf 103367511432038389123694614) (lf 91268994875406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367650955440) (lf 999917870841036888) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12684894363) (lf 16107217008) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860077) (lf 1022413881966198798) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 6493974572352735019030) (lf 53332690034775) (lf 53332690034775)) (lf 2056379)) (node (node (lf 8412490009117514285188) (lf 138550008840236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1022435873809694758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 8191327230915257237530) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 12214452278) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1022431477373730878) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 7305766425083811184672) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 12819194023) (lf 139651667968076) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 8191291194421656813580) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 12348784696) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546404981246148614) (lf 1080963975187660854) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 16107110512) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 8560262105793049591822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023603)) (node (node (lf 4228128783) (lf 1144031962157006934) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705591) (lf 1022401787874983958) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 8560117995003019984918) (lf 123710025195735) (lf 123710025195735)) (lf 140204310257855))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 1035927977907241014) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1022439175700070488) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227497) (lf 972865486616985632) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 11216124826914660876304) (lf 16912449614) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353741) (lf 7674521152677973508110) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 114361960628286) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 1135019265344110668) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 9371954915616207143002) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374549144) (lf 87970862596116) (lf 119311374549144) (lf 119311374549144)) (lf 8121147479)) (node (node (lf 1318945) (lf 126452897874022) (lf 1318945) (lf 1318945)) (node (lf 4094042145) (lf 1022418280818081818) (lf 4094042145) (lf 4094042145)) (node (lf 53332689952801) (lf 8191291199919214952470) (lf 53332689952801) (lf 53332689952801)) (lf 3227913))) (node (node (node (lf 598033) (lf 3211609) (lf 598033) (lf 598033)) (node (lf 33538393350181) (lf 119859250413626) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 7969633027961332547596) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 8560081975002093977638) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 138546787582030) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 6936696425724523053070) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 118760544075846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3959644179) (lf 14630469639) (lf 3959644179) (lf 3959644179)) (node (lf 94905178115550791936065562) (lf 1022413881831981068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331803290) (lf 6936669408524805292054) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 13872496543863466164312)) (node (node (lf 1351717) (lf 1008900880974069804) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1022439171941974048) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 7010555466210603302938) (lf 123709957996704) (lf 123709957996704)) (lf 3277077))) (node (node (node (lf 1646745) (lf 3318163) (lf 1646745) (lf 1646745)) (node (lf 130304812884109) (lf 9298239979323086733370) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697860) (lf 7674566187574735667212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941675) (lf 108863462883376) (lf 1941675) (lf 1941675))) (node (node (lf 10403094675) (lf 1080958477629521964) (lf 10403094675) (lf 10403094675)) (node (lf 16443023509) (lf 139652607492186) (lf 16443023509) (lf 16443023509)) (node (lf 135804653084887) (lf 8191183109130111352846) (lf 135804653084887) (lf 135804653084887)) (node (lf 958547) (lf 14898937948) (lf 958547) (lf 958547))) (node (node (lf 10805747853) (lf 1106040) (lf 10805747853) (lf 10805747853)) (node (lf 1548475) (lf 936826794463068174) (lf 1548475) (lf 1548475)) (node (lf 53332690001999) (lf 7231844335302459260950) (lf 53332690001999) (lf 53332690001999)) (lf 68726792364093)) (node (node (lf 10846928731713944436742) (lf 9298140892434703007788) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 56630151028807) (lf 1022418282294476848) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644037) (lf 122056126218266) (lf 134705812644037) (lf 134705812644037)) (lf 3375405))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 1144008871808794668) (lf 11342766243) (lf 11342766243)) (node (lf 98531217785703672605851654) (lf 11811971120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 8560036935707285307424) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812045835) (lf 3391845) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 1035940071326990412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 7674638245168773726220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859755) (lf 127555160834096) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 837769595309211702) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675118133396) (lf 138553498501216) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 122609976631447) (lf 8191210130727875624974) (lf 122609976631447) (lf 122609976631447)) (lf 811091)) (node (node (lf 103364831690900) (lf 17046683653) (lf 103364831690900) (lf 103364831690900)) (node (lf 16980091053) (lf 1044959917650018318) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 8560009908611962896406) (lf 8523620447) (lf 8523620447)) (lf 114852565098911132447113276))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 123157516910646) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 1022435875957178438) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 7674728328156437577760) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731369638) (lf 8855464088253328293964) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434569) (lf 127552744914956) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177957) (lf 107764756545596) (lf 16175177957) (lf 16175177957))) (node (node (lf 963853893275631750) (lf 12482723847) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669463) (lf 139654889193596) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 122055320911886) (lf 66526963769417) (lf 66526963769417)) (lf 9224480056518695862450)) (node (node (lf 6375563287) (lf 1135026961925505114) (lf 6375563287) (lf 6375563287)) (node (lf 17114325179) (lf 1022420479572934678) (lf 17114325179) (lf 17114325179)) (node (lf 123160269373654) (lf 8191210135125922136086) (lf 123160269373654) (lf 123160269373654)) (lf 1148555359906676926))) (node (node (node (lf 581639) (lf 3490127) (lf 581639) (lf 581639)) (node (lf 1417387) (lf 918836586618650682) (lf 1417387) (lf 1417387)) (node (lf 1663051) (lf 2056284) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 8560289137286418513952) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 1135024762163740750) (lf 16174686353) (lf 16174686353)) (node (lf 1008921229187940496) (lf 82472901722126) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175194343) (lf 127556100358206) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 123154362794062) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136281) (lf 9298240002412830916708) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278171) (lf 7231970434992514236436) (lf 51133398278171) (lf 51133398278171)) (lf 7986798679)) (node (node (lf 15100813465) (lf 1144052852877934716) (lf 15100813465) (lf 15100813465)) (node (lf 1441185969377509408) (lf 15234973722) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 12986944728738600517712) (lf 999881586957320214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149))) (node (node (node (lf 1253511) (lf 3359067) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 12483231802) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 7231790286609372577804) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 104464745218086) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 138547525812229) (lf 11879456909) (lf 11879456909)) (node (lf 12685090995) (lf 126458199326806) (lf 12685090995) (lf 12685090995)) (node (lf 48934106587159) (lf 8191075022739054264334) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057856689) (lf 972891874896052304) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111123) (lf 15301640197) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1044959917515800588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 7969687076654419230742) (lf 68725718605901) (lf 68725718605901)) (lf 1024123)) (node (node (lf 11342749859) (lf 117659287601196) (lf 11342749859) (lf 11342749859)) (node (lf 11953940559313576148996) (lf 1044959919126413348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 103364428267546) (lf 1876195) (lf 1876195)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 7896044233139708969014) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 1022431476971077688) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 96767761055776) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3359079) (lf 9597722763) (lf 9597722763)) (node (lf 11879669903) (lf 119860458373196) (lf 11879669903) (lf 11879669903)) (node (lf 52232238784527) (lf 828739303424589836) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 7674728341350577111096) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220755) (lf 12214919222) (lf 1220755) (lf 1220755)) (node (lf 34638307581975) (lf 15301804132) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 107761669537806) (lf 135804653068439) (lf 135804653068439)) (lf 2023669)) (node (node (lf 2214813719) (lf 981902375571374166) (lf 2214813719) (lf 2214813719)) (node (lf 4228341815) (lf 1022405086275698708) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451407) (lf 6789194535126662774806) (lf 69825364451407) (lf 69825364451407)) (lf 139105000063164))) (node (node (node (lf 106501) (lf 3227973) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 12214796342) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 16845946950) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 891800693324169248) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11610988683) (lf 3359091) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176328683662) (lf 14362001486) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418129) (lf 5903633721598635327502) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484325) (lf 118759872987196) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253401) (lf 102263642062906) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 9371927891819419615318) (lf 135802505322663) (lf 135802505322663)) (node (lf 103972048137830297584074776) (lf 6789077440436839301140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8389566565)) (node (node (lf 4228046863) (lf 1135030260460388448) (lf 4228046863) (lf 4228046863)) (node (lf 4228358193) (lf 124804636835862) (lf 4228358193) (lf 4228358193)) (node (lf 139652943790294) (lf 8191237156723686408214) (lf 139652943790294) (lf 139652943790294)) (lf 3293443))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 1400995) (lf 981886979388588090) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 16846143582) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 96768029491236) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 3691405347) (lf 1144034160575987790) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609772716176) (lf 7674539167076483022862) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958119) (lf 114362363281476) (lf 1958119) (lf 1958119))) (node (node (lf 12416393365) (lf 9060679758) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 1135039055815180400) (lf 12416639145) (lf 12416639145)) (node (lf 104576584816600607743361050) (lf 107762072190996) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17114783927)) (node (node (lf 2617548835) (lf 8264979109117012951084) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1022418281220735008) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 127553416003606) (lf 123710025179345) (lf 123710025179345)) (lf 3326221))) (node (node (node (lf 1253509) (lf 3490139) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 963872582892437562) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 7305586270103599759372) (lf 114912724082885) (lf 114912724082885)) (node (lf 811051) (lf 11140825126) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 11543085061) (lf 14027202705) (lf 14027202705)) (node (lf 12685041813) (lf 139652339056726) (lf 12685041813) (lf 12685041813)) (node (lf 52232641372183) (lf 7305658328797149446158) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919587504) (lf 13959397456) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 981886983751221386) (lf 15435874309) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 1022401787338113038) (lf 1548349) (lf 1548349)) (node (lf 1567320846287716428) (lf 84672461881366) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 2072827)) (node (node (lf 11611218085) (lf 126455380754476) (lf 11611218085) (lf 11611218085)) (node (lf 125907840344261) (lf 1022424878693253158) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 8191246166121964421146) (lf 1876069) (lf 1876069)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 918834384776822838) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789254) (lf 124807186972732) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563297027211302) (lf 7010609512704666730528) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3506535) (lf 10403045515) (lf 10403045515)) (node (lf 12819243151) (lf 131955086458956) (lf 12819243151) (lf 12819243151)) (node (lf 100949364581849158054887438) (lf 8191237151226128269324) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194637) (lf 936849883737489464) (lf 7584194637) (lf 7584194637))) (node (node (lf 5838675991) (lf 1026920779524898870) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091763) (lf 15436021862) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 8191291195521168441358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007219)) (node (node (lf 2214780943) (lf 117656804851798) (lf 2214780943) (lf 2214780943)) (node (lf 8523341879) (lf 1022431474555158548) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 7674674279463350894614) (lf 6376054863) (lf 6376054863)) (lf 14093884496544902398014))) (node (node (node (lf 1155205) (lf 3227975) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 981884782378696758) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 1044959922079203408) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 936836689597956128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758734477) (lf 3375481) (lf 13758734477) (lf 13758734477)) (node (lf 7583703085) (lf 15435874382) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 7010438366023221690382) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484269) (lf 107764890763326) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 13691314252) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 9371981935014948159574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 84672327663636) (lf 123159866687688) (lf 123159866687688)) (lf 2023543)) (node (node (lf 10551960982613844508694) (lf 125353386246244) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4228259873) (lf 1022405086678351898) (lf 4228259873) (lf 4228259873)) (node (lf 53332690051105) (lf 8191246163922941165590) (lf 53332690051105) (lf 53332690051105)) (lf 3383707))) (node (node (node (lf 598023) (lf 3490135) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 102262635085882) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 5903597691702104670220) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 114360215797796) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 1135032458745249870) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 84671925010446) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510992464) (lf 127556503011396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14564139161) (lf 14362402902) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1022401787203895308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 127553281785876) (lf 122610245001371) (lf 122610245001371)) (lf 66528440164409)) (node (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1022431475360464928) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 720660608948895770) (lf 123709958062288) (lf 123709958062288)) (lf 3178773))) (node (node (node (lf 1384593) (lf 3244381) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 8855446063959214129210) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 7969687071156861091852) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 103365904662576) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 963864887317676076) (lf 1812111379) (lf 1812111379)) (node (lf 12416491669) (lf 131956025983066) (lf 12416491669) (lf 12416491669)) (node (lf 122610110882003) (lf 7674638246268285353998) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085497268139327664) (lf 14496268376) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094669) (lf 16107233392) (lf 10403094669) (lf 10403094669)) (node (lf 8389107757) (lf 1022418280012775438) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034767) (lf 6789122477532624715798) (lf 53332690034767) (lf 53332690034767)) (lf 2072701)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1044959919260631078) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 118757591285786) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 100063611830326) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 16845881406) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 7674701306558673305632) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 3391851) (lf 13624369291) (lf 13624369291)) (node (lf 12819193999) (lf 8486466156383682871372) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 114358605185036) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693613) (lf 122058139484216) (lf 7315693613) (lf 7315693613))) (node (node (lf 100615582834835) (lf 1135007170716205110) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 118756785979406) (lf 1777753) (lf 1777753)) (lf 2056403)) (node (node (lf 6375612431) (lf 1035947770123173978) (lf 6375612431) (lf 6375612431)) (node (lf 8523341883) (lf 1022405086409916438) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862875) (lf 101165136543766) (lf 140202833862875) (lf 140202833862875)) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 918836583800078394) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 1044959922616074328) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 8191327234213792120864) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5301723147) (lf 3473785) (lf 5301723147) (lf 5301723147)) (node (lf 11879686313) (lf 17046683726) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556881) (lf 7969669057857863204878) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 8191327250706466537534) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 1089614) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 9372026973210245202010) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 6789140490831622602772) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121147447)) (node (node (lf 270361) (lf 1135033558995271782) (lf 270361) (lf 270361)) (node (lf 3825606689) (lf 1022420479841370138) (lf 3825606689) (lf 3825606689)) (node (lf 53332555800657) (lf 114359276273686) (lf 53332555800657) (lf 53332555800657)) (lf 3260681))) (node (node (node (lf 598041) (lf 3227993) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140427) (lf 8190993956846249820172) (lf 51132727140427) (lf 51132727140427)) (node (lf 909421) (lf 96768163708966) (lf 909421) (lf 909421))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 12282388643) (lf 1144052852273938510) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7010483402019495477262) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 999907975236386886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959644171) (lf 14630838362) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124557991190806554) (lf 1022420478901846028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020317460381850) (lf 7010456384819777716246) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 13872496543863466164280)) (node (node (lf 55528357404707) (lf 1026915279751987244) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505150531) (lf 1044959918857977888) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709555343520) (lf 96767358402586) (lf 123709555343520) (lf 123709555343520)) (lf 3326229))) (node (node (node (lf 1646761) (lf 3375457) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 9372026955618059157562) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 720652912367501324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958115) (lf 114361021104176) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 94567060668460) (lf 10403111059) (lf 10403111059)) (node (lf 846777896962130068) (lf 125359358771296) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 122610110881943) (lf 101164599672846) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 15570108508) (lf 958515) (lf 958515))) (node (node (lf 12684894357) (lf 16912449541) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 1022431474152505358) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701911) (lf 7674566193072293806102) (lf 69825498701911) (lf 69825498701911)) (lf 14020088513050675347548)) (node (node (lf 10847144904496058220550) (lf 8855446056262632734764) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 47834057990211) (lf 1022425978875985968) (lf 47834057990211) (lf 47834057990211)) (node (lf 134705812644005) (lf 127553684439066) (lf 134705812644005) (lf 134705812644005)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p31455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fde10b8bf6a07340e4031504f80c640e4056504d8d9609441d182aea0971b243d150498d8e189a449cf39103d210e44988bd1085411e0e28e48911722b444550458d82184a3dec8b50f7a018a810d02100c5409e031902703c5410e397869b0bc20c1418181dd06de17d43c09041911222f446747e1918a1f82617c153185d22c646688b10e191efe3df8062a07f21743ecc8c70fb140f62138530a077018c05290398f8e1eea81ac565206940de2778491128540d62b38a90a06740cc2ba85770af22b22819d03315a6162459950338b16163c5614b29959616545945031965e15f45674ac18afe160c560502f95f62c1c2b18a9aa037130c0404807917a201a459c8bd11661c3242fc8b510bd1f4646287d0965b40bc80d8b2ca05f162c2ca8acca05b212c3e3c8c70f8d314e0aa8c2f81d602025fdcc5317f61844617502b81da0202814c56515e5409e3f787ba8f7f1efc08588a30fb9409621085311efb018c7be8860a04340843de502390be408645a884c8fe322d43f8501f9e220f0280ec1570101406e2c78ac6a03309041ba835aa02f1b2c1555015826a050c279481786b6205c2a8501389b20f5c2085011843e078a807c0ed039601f426642e385ca0b8c7d54fbb8ee21b447dd4817902e209c4384f378ee21d2c36687a290cf3cdc43342438482090c0f1500d81d6072a7f2cfe50f45215645e8854908f2214423500b81de0202804c827102d225645688949f0f1db41ce8f8691af235c40687958ed21e543828356a00f3ce4464500586e63d0a801c76d071e3e1a7a1c76d0722058c7fe83590ce23d0a800c76d02c615ec2a64fff91b220347fec3911e251ede43381c50f6e21fc2e54ffb919a220230bc5e30c2d3fe63a086c10f253fde34287210abd3fd620186129fe703840624f0d887a0202785c7751e160dac78682e305ca3eba7f8cf7d00c53c2e3ba868d04aa095c7854fef89a613ca7f6c775074e1e9a7f5c61f0cb13fa63db87fc9fcf1aac3764fe58e3a0d9a7f1c6bd0f25228636586f28ce722843394fe18d921e827efc74d0f413f763b387430f2d3eb63ba872505c60b947d685609fb71dd40b6855d0ab61a34392836c8f631ec44654fd989461b6a7cac76b08961a847ca4fd784a21a3a7eac77504a20e9c36883670e3a1ea27e9c25107023f4635c80b705093f3e46c88668f331da43cc4fcd8d8a1e627e5c6c90f4d3f261e28fc7919623344104fc58e8a1e5a441c76711ae236c3db87b1119221a47e247b38f66220a7e2c54d0a96199437e877e8a7703fc09645378a6e01f429d4fc38eea0e9c3d4451b8eaa0cfa28ac51b0e3614527e0c7690efe3efe7c68fbd8ed21d0436087949f770e9c3d14fb987521e8a78bcf170f2521be3d9886e9f6f1a842b38fb58b1e1da47d9877f11921edc43388d71e553ece2c7844f0d8a1da437c86fd0f26132c2a44fb1919a21a27d7c4591f5b115c0154fab88aa114401544cb899621a27d4c09f07b2041c0154fa78d32235c3db88a51f4b0adc36c4fa39f1623727d0c5eb0bda00aa7cfc7430b2a1e4a7cec8d1107f22b441f4f9b8d6a1e3a7ccc8cb119a229a7cbcf0f11493e5646d87b110d2235c3db88c90ace1dfc37e85489f271af47c8c7690f293e3e15b86da9f1b3dfc46b4f8b917a224a44fc89f0ce5185e20186169f1302dc1434f87859a0d5a7c2c14b02491e4e3b487929f07136428e4f8190ce3dfe46c88c89efb228c3df4f7b85c21c9c081833886130f3c20942ff85fe1c5c1844f7989b2156a7bbc2d706cd3dd60928755024d3dce16a83389e0f1d4c7834f71886613227b7c4f709fa1c9a7b6c1070aaa138a7b5c039029e02027b4c61f086e142a310c5e90c421a3a7b3c1d503e93d8e0278f629ecb0dd44074f6387aa10427b0cf05082e381e218843308f9380e3ba824b0d1d0006006800107c538067008e07042e380a700c21d04463802285c04d0a153d7e026822f01013d7636883aa9eb7091c35c8f5988a61a3a285c21300521052282c50b0a0a1c9a7abc04f086e02027aace4b0daa38ea7a9c17102ea0c1a7a8c17d03020c1a3f7c8c70fdd3d361158f4c9e9f054c0e54f4d809a07541094f4b80c610143dc8835918a20d27a4c4b901013d1e3b38f450a9a0d6443386ff0f6e23243c34f458ece203440a87b70f662324437854b0a9a1bf433287869e871c2c2a74f418ed21d141d0879a9e7f110404048af91921edc40688af06ae19bc38646618cc2199c38683571e7b22cc45e88109e7701d429c4f3991b2203279bc8d910fd132e3d888da898b131403c84ca9e6b1284224846c9e133c242b04f338942172a798c2d7060d18162f386049e5f1d543934f2d8ee6114c2af4f2b8ed21b1422787930e061522412c8e3078a1ed63da88249e53058c1af4f279e1e21fa792c11b036d3c7e3b48f24901f1da478f87b711923c7440787b111b63c963cb87990df2197c3c04f1d86b21bfc78e4f2391b63c86466880e9e3f1da440688d706b21c143cb4f1d86b6199c3c04f1b8ed2219c43487b70f62232446d877f0cbe1e4a78cc62d0ebd3c5e33988db113f233444f4f158e561a843c04f138ed6058c1ad4f11903e3c3e46c88d69e1b157c392836a9e17157c784c4df09c200aa783c5e90d9e08443154f0587aa1062781c74f0f51195603a807b0591194e329807f0ca9) (ReplayFast.packedGroup 6 0x1e0c46585c8a1db09441b55021a04212ca875c86f11c21e5a874c69b0e5e1dfa873c24b1eed43960f48280a1c7114c2ac50e187a60fc286fc74b0d9a1e8286ec62d0c49436e35c80b70905436635183770f013c6e78d85490cca19a43bf8f8d0f25435e1cc8796a1ab14842e450d3904e2132868c65f0f25433e44585f2a19b0fec31250cb90de152a864cf8d0f01431e3678624a18b0f3c20845c78ad2421c25085c711a5430e3c0900706b14306366874b086a110c31250bf8d9a1d2c31586250462197285ec1c90bbd42ee0c78daaa17338ec719848d19d542de67f8d290eb6347a85ac0ff1ee942ce1f1883300c542c635787310f11221644288b6a15f390471984ed1b1142b61a08300a1571ec445c50a982920492853c72d0c621d7a852c24b06d5428e11e865a912f0df41b54847889e134c44888971f62211c42b85510936068c27a50a184a20d9a84fce4b1c821d6c70a509d83e60c0284dcf2b1e0142667c08786a12f08a410d88b4a12b04743f087aea127025c7f95091812e0312847c6d11f3542362b19042a1171b443d35089838a3912843c569210b1a843bf50839f021e0a840c72b20ff1a842b390451f021dfa83ec6b50f1541960c885ca8b8f1ecc2e3504f8d6a1e22822c4d30ace410e2258548a0331a043d0501199d606646634ff5838a172232bc23b0cad3f9622785489f8b03fc0924fb98b3a13642ac4f898a421d727b6c7350c093d8611d865a9cdb39b43088edc9e573a7c3ad8ef89e530f3c20a4f1d8f561eba784c02f209d30be3b39042902f1db440b46638ee63c22330c6630cc123663b38f1c919b1d1c7fa48c78ee23f92462c04f1ec122f62c78f2a91771db479448b58bc64192456c7711f7122ae2f19044914708e461742438066090a44ec76d2031226e019901091331ae47c4488f8ed23f12444c4f71ed90d6e3b6835a8be717842f946138bc6184a0f2c03303c9078e01981e287cb00d41f243e3806a0f8a1f3c03507cd02a601780a8815700bc05540a5805e0292053c02f014d02b601780ac823b010c08e40c1808203020ffc04503fd0806022820083fb01140fe4205808a0812086c03102190fa601a83e884070114101410b8062042a203c047080d10260238408880b011c202440b808e102a3cbc7690f2d18562f18614879b23341e64887919a221a442c8d9111d20c645188308fe7228c3f947cb91461f2a427c8a3113120e6451884e906f228c41c482f916a20ba3f2c8b50fc91f6e45a87da904f22d441b4809904e2022400c8271001215e44288568fd722143f54673915a19ca43ec8ad115521ee45e88ba90eb22f4444481d903a21ea419c81d1065219640e889c90a32074432483d903a2142416c81d107920a643e889a900721f440147f990fa1fe23fac87d0fe91eb646387ac8fef231c43a47c3918e20b23d5c8c50f551f0646287f6879b20a41e640638f86018a3ddc7c100c51ee63dd80628f5f1ee403140118f5e00423d6c7ad0021418e0ee85f6a0c3164c1cf816306b21c2c3b4835b0ce21c14335879b10d3236c46688690aa13f363b48fcc86af1db41ab435f8eda0d7a1acc76d06b10d763b6835c8eff1d9c3bf47878ece1e1a3c2c7670f093c563b38f148f371da43cd454d8ed615322a8c76b0aa115263b585488a971dac2a5454f8ed6153a2fac5e10be917de2f085f6a0bf013c830504b8092417a70fc5eb1c3d3e160258f84a0931dc48254ff380923fca809c5e920913fb602790129f971dc47e54fe18ee23f827efc6d11fd93e6e3b88fde9eeb012c7ba4309809e0c2229dc04b0a751dbe3b78f9a9f3f1b147cf4f798ee63de27bbc7751eed3d9e1158f669ed308c47b44213809a084a20ac04f0829106602784188827013c2094411809e104220bc04f082d3c160278f048f4b1dc43d247a38ee21e8a3d3c7710f4d1e863b887a08f531dc43d44f038ee23c0a0fac03b03e915763b9855c8ab71dcc2ad436d8eea0db22b0c7730ac115663b985588abf1dcc2af478d8ede1e320edc5ed03b50f6e2f583da8c5717a431541278096049a094c04b025104b6025812c8257012c09540c58092031205cc0370171049602581248c0f179c303460b8bce182a314c5e90c51189e2f486268c4b17a431243f3807a0fca1f8c03d07e10fde01e83f687eb00f41fa43f9807a0fe21b3c77506cd0da63ba836886d71dd41b546098bce1822306c5e70c191e3e3b7878e8f171dbc3c547898ede1e2282dc04920c541463b3905a9fef1ab48284c858ee63fda12ec26104ba321283dc1c51c4941e60e28e0e8f571eac00850778ba214e283ac19119f541ce69481911bfd41c6343825704aa1c9c837c4db09ba00aa836ce1b1d561714757506b9c363a2c1df8e76a0d3009c00f845aa0cf0f6422d801f09c541963608614a0c7038c82f506187aa104a82fc09b01894176024804d0551416e3b5876d14e941662cd8599158d3fee02785149fd3112425084989c3f10d421d83da9c3b387466f848d1c3d374e6708d7d0346374a6ebcdd71b06068c67248cb9ff6232a46bc76711ad20367f4880ca0af1cbc34d87818ece1e023ffc8ad0ffd3dfe78883c28f071d9c3c148d78f023dfc46b4845915a211282ac58b0f253efe3b38fbf0f01414e12083712005414601b803b0586091c1414f3d8d061bca386cf3d0e19)) (q (ReplayFast.packedGroup 6 0x1acc14252538892124a928c63b0eb9493e1b990c2a49b058c6b7524ba012238c7c852498b3a3de2923c3971f2149162ce90e2a4871d7444286129feb15ec7fa52419f2219ac1ab523f8ebe48f643d88a8a4770adc132523985ba0d9a7d2c6991f4948de32386c70dd948d63648f9aa46745e47c85231a1c20fc41e78512a45f167c3d0522d887a0fe2915c6bd07261c02914c4031f3e165446f9227908a124a912cf810a95488e1a1838f20a6224c1e052218ee21d3c90fc2d50e4d480e35e87390c76480c7c8521d87423c92856c8df11ba222c43d85f50ebe0774856521b8e3a0c02904d20911bd48660f986b30501221e44388a69183230446e52178c7617d4909875ea42b18ec2f95213910e22e2867d0cf117d452e445914aa4230554907c0ed0395483616d810f0605482e144828503d20934015520990fa1b62903cf0f0f25418e1ee9062a40b184477f51258d664492898c7752261480e7cb86d6a4030ca47c251ff93d627a42b289f4a3fb040c0808726a3871b3c15344878296470a23fc4870cf611fa8fdc41d0796042c8ec83e2a3f318440ff51f7905a1fea8fac7c103f917e601780d50f5d11d62fc847507e5186630c8412a3df19f43468482a33710f4355919aa3d31a9c32c51d58e6a183283cc4370c3e104a3f3c82d0fcd200e1e583e2857b1eec40182bc8577475415d90469e970f8c41987ce8577475484790df0da616c483c82bb038a3d2c71d8f550b7239048e8d1ef0cb53d2e84788ad23aa071415d86d31e9601d4071812b23d13d2e2d884cc857741e48ea82bb038a38ec7aa85b90886390215dc41b00fe01f483c82bb0572475421f843308721614456835323a20efc7208e331c5a47d40a18047079600d47a551d1a3a238528face4109d238ca8bdc07f22f547a68f48ceaa3e707147204e6d9cda3bea8f8c07f23df01ec29c51e98362362283cd1d5211e41e43d381c519d606ac0d88ddb1b1222b429d51e5801e07f23d3c6d1052e1e9a83cd1d520f147860aa81caa3ab47548f291e923c147b675583b91d3147ae2d891daa3d3423c2d88536a3cf1f2405351e5a11e16c48f2910d82aa44348eb51e5a3aa3bc477c85bf1df947868f085b90b6a3bda8f1c437082d478677585b31ddd477e33a8681090547764f9852113cd44f635c913ca3b701f40e551d990661f7a8ebc1550a7d47562d8900f8da6403a8e9c6d51e0147462dd8e9aa39f0c2c08d916f1b8947363a986cf0422189a8e5c67b0d1a0a0219ec6b70f1d0cd619e871d0669472611e9148a33717e41f940dd81ba466a3f2c7e50239471e0828726a38b03d408551b98c02197202fc05f00ba002c00791b8a387140409351c1864e0c6c39351bf8c3e196a8dec32b0e4d1f363fa87cca377106c2a051b9814a46de8b3810aa36b18041fa51b381ee042a8d8c50d082146be3ec810aa35b1f043f651ab810a03028d4c5fd07e9469e04780dd01891e567878f390f294696410881f1e423c3c3ca48138e461c6419d47018eda1c04339881311be1e52380c7010e12468e7c891a19e460d5a8cfc303060e08d40fa519d81d63d3a786c03d1e19466e04780b8a3332c042b28af4a32f136428b48c190f61d7a42bc857118146562698afa93f30dcc4fc519386ee27328c8c65f1f21463e82085f2a31b1c141ab518b819a032c705518981b2033c66c5187885630da8c2cbd71756065c5bf5183829e0c1a5facc2717ea184461f4829863e04aa322c7bb105219128c0c31f140b05241a949d3a30228141b989d2a3030ddc1b88a80a2ff41bc28b517d8e823ef47d188aaa2f701f41a94f2988623ca28bcc87b11b945de0e781e2a2eb09cc0fa517387ea11f24fcc37113f145c63ba82dd1e5d458e16e9162a0f70e5483d516f828e04aa3f1c10b0fb21f8a8b6c1a319bd45ae128913286db0e9c1288fbb0e3a0db28b4c72b0f05459e3e587dca2cb1adc4f851638746455a8afcff122bd458639c8796918f0e9c463515f90c214b252ac16314a945761cc9152a2b71a843c2515981fe049a8abc25106d9455638186690a91454e47088d30f321e5c32f86f90efd45460b1839111b1444e08d831294ab0dcc1c89112948b29542508a44a29f1d3c1d287a291b30dcc46c514d8e7244b28a1c87110de40244709142a29707742fa5149888619728a3c3a1111d4516338835ea2870e7c3cc87970cd61c141af48ad8e9e1b4445651418cce1e1a89fc247050944f6123868ea277058c1ae4fc38da23f0a89cc1f3060d44de1be913585ae43b2899c37d1eed0da61be8368a2630b5c8388f76a25f0d0c3b0509d8e6a4272896c77f1f1a1e5a895d07106d544a6047802a9e831b147a050998d424262893c145024944960f9860686d30b5c1b4512384820dd4801512190f61d8288fc72b163944761588fd2a23701fc03d8540a2331cac843511789a62ba27f7c11b0e923fba88ac2cd06b1444e7a28358a223052c09548c78da20944463510f82aa1504886c0790395442e3388550a2133e042a6510782a60d4a882c4ed1dbd133e03a84cea2070b5c18151018b360e647e650a58702429287fc147024943ce2c386c51f9a12848798fe8a1fb07cc359860ca1f705b478550f988a6436a87bc6b707170e2c3c54f2786e209041ad45c98f2e3c9c2e450f584960d9a879c19d0b9543c616b8726a1df) (ReplayFast.packedGroup 6 0x4ca63e392daa64f009c208532588ee02e28e3c107238d4c8e233931f810a4c7a990c07b00ee072a98fc0c9014d09b6136868ea63b073c0fe531b806a10947f85319886a020298bc32306a54c562e981caa6271b4c2625077886a055427d9076a6231f24053930f88ba0fc281cc08701aa40e497a530d81c60312144c443261909fe13f867d05111f9e08e87e708114c360aa90348c37186c365865aa35f14b48d7885ca617180432c5309940a14aa983c61f04254c162198410a607055c1a95301887a0fd297fc0df01894bf60ab92fb888614f297cc4370821101601383c9024e139420252f7879e10c41f84539887614e297ac0d508ca029a979c0d525e3119c05352ef81aa119c96dc087014d209e426884b104e1f1c96d841f08094bb611e8080a5d70554974c0df03954b9e8fe812686530ca41988726a5cb10d420852e381f6049a970c321062e1c9a96fc74f0f494b7621f85d50a7d4b6e00680a6a5b3005400c8080a5af004c00b808085f30be41748726a5ab107c24584b0a5a711ac05352d180ea01e42a049b5887e26d2967c3d107e54b3602383cb21650bee17582fb0e4d024e04980950d1d4b2e27f92c4a59310fc0a584ff0a7146d621e91b48f7f00c43df52c7806204f421587bea58b052c8ac5035806e039404047958e561e021c3c39304821e5219ec387067940be1e983f685370a6c8178af10ad22a3a14dd035205d0a3e147829b0d1d4b0e07b91fa8f9b03a42388095017102ae05587cd22ed46fe03d807d237d46e621e91b8a583052c27f8126a57f1fe410052bd81ee40fe09e810b207e14aa95dc5070206049a95cc0ff1f093cee03c8f3aa56f085c0e781e48c0f08f411a8606a56b133426386ab0909431621890c49e7f03bc79f52b3806a109c7f852b189da2eca957c0971f414ab602482ae96ff032c5bf52ab9e1e1e5a35bcb8f027a2f621c5c6b70e260e2a954c63516154a9e23280d501594a962f385e912fa25b43188972a52304ec0854b158bce17a458a92911616179c58a863516194a8e21f8540962b17a458a9290955b18bc5564b158c7618c458a4bf7a5322fdc5f34b99828204e45cc52a1807600dc143529f810e029294ec1510a814a6e06d80cd16fd460e8c18352a533088c10e8be2a04f073c8135297a2f23ef294ad2930f712d9606880d916c94a4e3ec810ca50310d494052038d26480a948c5e70bd22c74947cb0f0c5e2c5a946ca99152a18c45494bd38be22f4a945c7190e4217a42f584130a314a266288c410eb6304a943c4430cb14a1694285c50b8630ea942cc330b8230c2941c5e70bd60fd2940c5e90bd613ec20a5125861a2e7a7f5c43907e93df607484c6987b1f043d74ac38b362b0a594c79120662ca2604cbe118260efc6044bb1985230f42768bb09ed30b0c3774f2988821bac07784cc8e631cc43c5497b82d6059c0154837871e414c44983c48c471af439c8f9086571cd489240058086001466342fd9efa14aa02bc6750cfa0aaa029c83710c100160228cf5008e344c1958005064633fc3118d1f00ae10dc02940578e6a011467a80471a263fac029cf291a51001619580471a263da40028d0f0e6a46f2002c2fd19563da40238d1312f6140468f850d1a4e1394003800500a6015c08587dd0fbe20c442883e30a5611742d885bb0b7233ac68c89b581da131a17ecf69008e344c4bd85011a3e0cac0228cf505fa0bec39a8ced19fe46f468789b51a523fae1188fea936b1d6c2f889b4a37b0f3c1fa4f69808e344c4bd85011a3e143469384e5008a33d42068437086610c47a68d291a32343c67685b90be2001c02980570a560f9c502c83110c125ee0228cf5008e344c7b48d29140a347c8de807d00fe25ec3ad835319fd46f65028d1f008e344c0228cf51ed234a4096832b004e1cd41fa8d0f12f625ac3ad85f119fe0be46764f298eb625ea502c0471a26052c285462382961404285c4350a790cae2858ceb028e011467a80471a262e2c5c4832b140a188c8fe8124940b011467a80471a262e2c5c490ff004e009408082130a2201fc20a432b8a1633ac0a3804519ea011c6898b8b17120cb4199832b06463dec28881268a17011467a80471a262e2c5c48a050a22142c794832d064634241da8cfe9e53011c6898b89140a2e2c0228cf50c4647f409685118a1214443934a05808a33d4794832b237a281467f51bd877e0ed467d82911a113ca6116822f19f60efc67f450b808a33d40238d1317162e247948d0f0a163d347b48ced0c1634a42f8896a8a17142c196833306463dec093450b80fa01ec20a850b07ae0ccc8de527f845e084a93ecf75237a049293dc6b107da183293cc6b9050d485639692148dc71ba4371868e9f5b114c2ae42578e4a3eb212ac68d04aa095c331527789a61542890c397111e0d0c89088dca4eb0e9478152738e8a3e42903d207116d49c634d8631215949be354837f0f1d42668228567213149b686487928def0ed43b046f58dee19d437a526b8d5612f437648cd8bc62332934c1af19b9499e0a381268a9f3e042a752658efe3e047f25263a1b23e647d25261a1561d72832c4a9089e1afc34a85650efe234446488d3108a3f3c3d9849920ca153292fc5a30f5149762198416a4b705240954fad8ac211647d6525989b2144a82ac74320a9495e2aa8f0aa4ab))) (q (q (ReplayFast.packedGroup 6 0xa1a709c1771b470bdc13f4ce199c206c46be4cdd99ba35e40d88e189b070ef467e4d0381fe4caa672cce51b0606c47214cfd99fa368c0cf8cb499fb066c0cb8d0299b732cc7098d770362336a659ccfd1b36067c65950e7816e06327eccc8118ae06c46354cb186f6439a5a7c6bf1fb12d360cf8cb0969701dc03a835284af18d436c425584aa095c1b54b47969e2d1c3188b4a88f718ec5a6447388e611ec3475157874e455a90bc693242d221e349863b242a221c36c53fda6560494088830287a30f4434753fb8cea4fe6340847ca7ef0f441fb53f584720d4a9f9c43b07e94cf61d1933ca7e30f441f853ef80c620f425853ed809e103c01553eb80fe14f29f4c14b024d470e10891c2a7cf03bc16443d987b2138a9f2c2a71fe60aba9f1c02301894ab602692ac84cf1a6413353e188fe120c01e8faa904f119c41353df8046138a9eec35306094f6e39c874315d54f661cc85991fb949ce1cb9272a7af0e642c98796a7ab18ec349888b0ffe21f490a826708ca1b728a5c63b0e5a1a4c8b286230562237c8a58280a7a71b3c3a886270c5608f421b865ca7a31ab437953cf9ca6098c64a521b8e1e486a872c24921c94f3616a81e927754f2e1089389067e0cdc01393c98292049a9e3c2110ea6473419b862d06821d7a9e2d3c507260e3c51953c594d60e5c50653c384a23dda9e0c5a1211d4efe36582c30d5a1bbc140862d03ba4ec29dec7451e1e3ce47c8866b20054eee127820b03b53fb68e68f07086e3fb47b1855ea773415c4648f391e1e1cbc34d90c306b61c143358f90a76f1ce43a28a2ea76b18b49d9c2b10de94ec634d872f0be94ebe31d93769f5f1c9416d8faf0ac1464639c872b1042207c3d88f0f23221e029ccd3ad04920b640f481db07520a4410391cb2732156438a9182a75b4ea44bd855b0aba13849d5c45900554ea626f84570ab14dde39f9376a74f112c2b3910921d14e968c18300a74707a40ed53a185ae42929cfc4bd016e47bc23f906311313d2625f8f48a73b1a4c31d888b10fa485423186d6a737115c22c897b0056043c0c35399a7321c942ac53998aba156438a84df060207a44bd5391a7221e029cbd1650e720ee490453958d5a4e4e1258280a41318ec460c8c10c45459635e86930c4618ec904514f8d5245921d2d14f0d060e929c8d00720054e3e1b9878111923ce41c98745200619ac864538d848e1ab4347538b8b26058c3cc87970cd619a43818816a7133c1c97c91cca70f1e047c69146a48b136492253858d3a1a4c54b523fa47e1b629c1c80111a943268648f90a037130480d52a98c764aa2895c775225548e63449238a613109c984482781aa209a8d7c13d235d4b3620e92cc8157085c05551218e724482423c591108d41c63ba90709f0f1d147c3527b870a49ea502c42114094d0e34a9342870f0dc41c353318e724cc2914c6c52451474622191d0a0cb161483252738d7a49ca1f1c42f07c54d4e21c9352a057012c815461b8462186a9c0c1390215200e2108802a38b04dc8e2537f8442078a9bec587228d429e39d90a68bcb10ec29e43cd8bca0f329b4c0e726d14c2e11b930a88eb110423a4619886e18627b0c4411ec14dee1c4878ea5bb055496e52e3828a4b8a964c5cf259146e611b91b8a60f08c498349b58baa26d28bbc21722ed48563499214919b1b0c46652018202480291bc6a7246d46c621991b0a35310f48d451ab819246aa8bac23322e9462e067918aa313036c8c44829829220a284bc741212d3d062cd8f40916b1d0445a48ab8e8222aa444c3d3111100160208004a37b10c48de524b88764a0a87ec73521f9417e219905e861310c41844f6780763d9a7c3c39d24963e1a91cd1c7013e05ba67ec197033633f21d2c3a524714d3e16d934ea6f33eac171816506d54dde1a1875ea6e744f42398282a27f0b0c89f469f8d3e4dcc9bac33d160d4dce34f838512ca258434d86a115fe2a4493dc73503e6226493d824d049200ac16d810f060d4dc697b86248d3f27ac351869f160e42c457f51a38cbe199c8d1536f8ea618aa9b6c4430a81407611c901ca6d70fcc01180b8a6d308cc13982c8a6cf1104375823b0cb9281609b83cb09da0f9c502852ca6cb10fc29e530b887a4c2a029c0530a554d8e02181370f793db67b681f4a6c301fc03c86cb05914d7e00680c0a6bb038c848535b81ee04f4085535982861ef21f1c1430eb614c2003c035105e1ef400383e290f31f2c43c535788ba131a85fd0bf0ca54d5633a868305014d4e01e80e908ee020400e83f2a64b03a49924f3f84763cfa9a8c09f013a1a3a7b0c6eb1ec14d3e16c802aa69b00a40fa534b8d561a3a815c14720554c2698483e2a6931d3482450f18eea43c2911c37124454d1e8528e03268b05a40b28fa0a6870adc86c8b2f9f321b6a53dc4330825285650a8ac90b222cba50ac5970b1a2b3a156c7710da21e8438c868e854b0ab434182a48e6328547838a7a8d5f1abc39853418aba157c26c85aca43b166490e5339828e4ce409384e10ab14cfe468888b0bed4cf616e90a0a677037c8485339828e4cde95d91590abd4cd626c85a30ab148768a3921d0fd62382999c6ab04761bac786847ca6631cac936532f82624712996cf7525761c9a96ac50d024d209e96a848b104d4cae0a4831f024914be7f888610a5d) (ReplayFast.packedGroup 6 0x1b3c31342758bb64d942ee426984d209d4347553785ee0632a9ac237203518a63638628aa6712f42ee55318d8a1c32a97c0b108aa120aa95c6b11f5654ac015525584964952a96c7510a2d54ae1f6847caa4354843c455298d5a1bba891c3752246401c3c3550d8d8e5432a93c6810551521e096853b290d54969f6862a9ed708e47b555238a821462a90c7150ab1547e38790489f0f09047c3551d91ba1e6aa8dd1fd0259450679087b122820d5aa8cc14902515436353950caa2f1104263551582b63cb2a00c24724311c363b6824108925002336c6710cda1c3445d435f87360b340b1835eaa2718d43094fe38e723f8aa88c5e90ca63142a87c4d922e10cd67b38334aa1b191c377550b8d961dcc35594acaa131a0c14246058d4e1812a83c3ed07b54eae9d493ab0ab1541619b81f729f9540e0b584590ac1540610593e4a9ff1b142cd8792a9fb18c445a54fb8d5a0a12a46c187031a02440b74b43a91a0202551caa315a2128c5a154f982da4292a1dc2df287553de2d18385048e0b0c7fb905d273153d61c9880ea77f091c9df54f3a66a1a04a5a54f19d5e3ad43ad8e8aa5431a3422b8459254200aaa77c74d0e4d5306a608f5d29691ff61c387fca9db1aa43c454e38d8a5342352c6a529c50bb617687268cdf3c84337889ea9d7168c78154e989b2168c2b054e78d1a157aa72c03b00720c1aa71c6c508921c029b8c7330f19497e3a6925e85a71b1c32393710c09078e16982d10f561fb40f1514382c6164c8a1854aa71f0b5c0b690eca5570a64a5151a3a3464e3a7c7c6991f1d22de95588b6a89b3214a26855ea9c31d4c80954df82ea39026fbce411b8a063c6fb4ac38b322b0aa6ec4532681536e35e8695219153663b986cb1eb5535e2658fe4a483204446e9240a9ab5354565c59b0b262b2aa6acb3d0b222b4aa69cd05033e386a7ebc6cb1fad534635183772191533e21e92828153021406480a8a71b1b2c9c654cd88761502a65c1ab1a0953261b88a00a98f1dc43688fd6a98b05b41b454c388a64cd2a60c74d0b461e92a5fc7710da23d6aa5ece412977347c0cb8dc4874b0df41d254b98b4e3be2a52c241294952de85883f4a96b168c7cd54b38e9e1e8aa58ceb31a0a06c46d24de582c63792a57c385294d52b62298f2d190a513626f84e1289a1a3aa55c2d729530df4a4a54a7858650baa52c44f02c60e442c88816a9470e1416b824b268e22640f49378a94310e41fc48c386860e3c89788c30f6a0f0a8c1c6072305527e8d382a4a93b0e0c99e549b8562077413f549983ba525e1238898a92b0e9c850549385aa04441a88302a9231b34312548f88760fe2a46c03d00761832a45c1c5072a0f1aa44c1c5072a0f0a897c73f225d11360ad844ca90f13847965485897a43e284ec2d52139520e25e86ab2903114c241547f82da44da226c3911139004644a86c30ce61854226801103f951f609184dd021151ee32391cca8f3191c1955477872a3e0278ec75520e110062008f1ca8eb0e0499e540f86fa4cf27c0c34326ee0f0431682b10de122be7c090e88e93120ca0784848cc30dcc3b3838f059a1d2433088af0f013ebe7d786850e4d3ebe16c8faea13b0e1484e4709a69e1c9a337c66f0e120d5aa39c11303ee0cfa6c8c18f1b21225e16b8896a8e310b43de51138e92444aa37d00721b151b62248672a8d7068c69054698c5a4732a33c15b1e4d5196026804f0c55095e35d8256a88b0d0c39f82cd071e5112a31c78128c33d0c464545f86861cfc1669445a88e51141e142bd81ae0af2236c6a1089611b2a2ec16d274140b681684b0a8b70df487d4fdb8b3e0e9c7ed42cf8d6618220ffc313062a0b3c0228c3d03fd51660b69248a8af1ac430254558c6a1cec3af54538ae63c0aa28c15b07223c9a7fec2411ff9513e1c8835680231fe400853bb85be4eeaa26c253049e00aaa25c76d059a414c3a4870ca893116422b934f005607a418051ef870a02dc8f78fd0a88f0e3c88a5445831e0c4aa21c351022204840ac45e38bc61b0c339544189b21c9aa1fc39106b53d0e7e78f391e8502ce1c2873521fa0cac0f98e97213a181c21e827f01663daaa1ec18f078550ee170802aa8730e441e05437871a4f1aa1ac67106b550ce1088336991b1d4c108833a900318ec4004c8b991a118c645488d80fa01ec32e48018d3217d44468875100222a4132866b0db150c625186d6a85f091c7e8542d81ba0612a15c65527e950a60fb8341066d391e05b90e71c8d509e316832aa7470b649d154258d9a1d2c31354238b3e3c0aa10c20d0c4d0d7e3b6886b10e222cc804866f06bd49e621d83f0908f100c42388cc87a349ec1e850e7870a071c08890e69c8f1ae434191df24f24a840f78f4899d3391c67481b11b0d4e8e12493a2a83f19ec3468286a42f077490b4887910e0f7423f541d87a650329b9c24726e60f4241bc2b7106d4dce35c82470bce43f40f9937287a3179c35990fd07a25032a0dc163089e205aa0cc2b72445505e15b83c4a82b48e48e3868f04a605baa09d3df02dd50460b780fd03193c0e36883a91e05118623086daa81f12e41fa540da1fa0cac21e83f0a817009c0b75139832e0f1a74bc7352271323e74b8465191d3d663558f58a813412c15454078ea2404aa02c0e70171500e0bb8286a8031a9433953ff83d2)) (q (ReplayFast.packedGroup 6 0x2a6455a8b0d15f13f0e0ad855a961b2c7454c8abb09461afc4bc897d0e522c342b48b050b3e3f0ca4d52a981de1322586cb1d09461afc4bc897d0e521c3c3688b0d160a167c3d48fc3a68625ac4f94b0da10e234c3d98f32956b2c7415e87291576164435f84a326864e9c4f9815b02c64e8453349678b1a411215ec735161e1cd415e8967115a2c4a30ac8cf10f6234444a873b0e521c5c387861528521d7a4b3c7390e6a4aa4394871312ce29841c983731f862bcc58690c90d8a2ad2586c6950d421a8c5868a9329b227b288ac6cb1eb13f0e954873512ce2984585c3731e45259e39c82bd0e6a4aa439495a5267a2c2c1bd86c113da0e64a6842bd8e6a28a415e8af312ce2c4c1ce947f14c1259e39a8a290e1e4aa415e8af312da25a439486d10686259c57f859f0f523f0c530946f13da25ae1c2939892cf1cd49548729102252ac5304811a0060dcc4109488857b1cd44b6896925521ca415e8b13073a164c530914704a2236c7ca87b1152643644f691331fa61ae495542bd8e6a1cfc4b3896b25521ca438b95a7295629841cd82cd222a20448048f39100e21ec46a881f068644bc9bb946f06e655143ca83c3078204dc21782270d2a0af288ac39b06e64452ad3c15b02c6455c5304e478d72391aad2c3a3267a0bd4a19465d886e08dc32e55a391a64542877c1c506e643baa19c7170e1e50caad0c6e70d1d391e72394a2ab3f0ee436c559d816e1ae4ab2559b8d9248baab3c7150e1e167cab3922eab331aac7eb5597a3220f0a954c7350e662c423c9c6c50b1e1e4a947d2a9251d565658f8b230c762c42ac9c4d302c61542aa1c35f0aa1526e38a870f0b3e156434087a8969318d43178b488b9307141cc85c89e6707142c28f328dbb1a5431d93b129361b728a9c5631f2a454c3cb886f0e06550aac8c72f0efe232c2e5558f81d60b22ac6d167265d562e04b816eab13166c7e65587891a36faac2c4bd08fd4bb622092ecab07349c0cb8dcc969f0adc5a7558189523e3aabfc7390f2555f62b290e8a48f1d149235027842e409a867d0a70c62433aabdc3b71d1955e607382c8aadf0d0ca4455618b1a41fa820d3b1208243a2aa7c57321a9501e3559560983303d43df48b3aade22cc60c500386e6400a459c72b28de0dccabb8343071e0e74166876d0e7e27dca579521153a2c4c78a85e1280e233c57788071166139c189546fa8de414aa90c24705860e1490c540786e60d0c1c7872b073a0b3439f9057119e201c43d831126ee429c0fb862d280e2c6a60cd56f2a9e54841b9957706860e3c395839d059a1db439f8385183255e459086950f02233c403887b11660c4c3af84e70c5a0cac59a557986e655dc1a1838f0e560e74166876d0e7e415c467880710f622cc18993af09ce2ce2aa7d54f2add55de395912f1172400e79087b12006199c3c0554f8e560e74166873f16420e3c1a183730d2a1e04467880710f60c44a2a937703ee553c58d4f23873e3c8aa88c5e72a213f5e3ba8fd6aaeb53ac9c44f5b8ee63d6a7acc7731eb1428e22190a2a4e31cbc93850ad8e5a42b2ab7c39d2ade2c9aab9c0770cb955beab795718d524dea8a7c631229e429aab7c33d2a4122c635586ee8a8f0b343b68f211162151ca23556d82721efaa90c39d164250644fb47898b3e55ac3c495210e1e1a04917556b8b3e19d433d9569a45e1c6c2ac53738d960b0c9b94f9b8b423e6aab3c6810ab152463a59490aacb12f4241847f23be1144980926aaac71b2c9355561897a1bca999c6ab0dda4ccc379555f8b421d347ae5549897a54cc2eb81c72a914fe625e95330bae4fe462951238d46448aaaec59f21c53d763d08f5d0f49490603e9240aa731b24935553587124dc297bc075098d48f6349863b24a248f491a524180ea132291ac6bf09521b5a909c0b704fd460e356938d048e3fdc161905d0dde1bcca9a91caa283168491a4b4f8d2e2d3a3b1c7832282232440288211e7251121cec39d0ec6188c39f8f910d8a460c920921b1571468e21782fca307460c3b1839d0e7e3e443628abca29f484caa3476391b63c8482991a30ec64904357914f0e5a27b28a7d2f70ec649043c586af11ba236c7909053234621ec4f693af229d4bde3998762a4371aa43c751a3867a1d8e3b1918386e6468a3b1c8dd100e0e7439f82cd0ec655728a2cf211f6245123b1c2cd0e7e0e7446e880711b63c8443d92410686414c1898311022607dc1a1873f061626044c289f52a721ca43968b1103e60cac93d90fd0d6618b4a0692f70ec60f4c28f85190e3a460c90d5539a6ee18b41a1832b2a722c448538b18aabb0d0c189955b82362bb27b4c6ad0d963da2aacc9f5295e2c7aaabc57f21a955562509252aaa715e42b2912caaa3188c46e887b240616fc9285145a28a1542a36c6a128d9553e3169538aa9b1a04242554b8eda090434c8672a4a31cb492855498a7a4fe635584bd088610ec9fc926aa9af55042c794d6aa8f1cb434e85f4a71710bc3de4f23a0c23c8c9c5554586860c4a334d00911c6205443784d30b161e6c3348550a3471cfc39591a2aa8715e484653bd8c6a2332920c36f073a4ef4166873f068649044038313103e0f0c0c794472012238c0cd9160aa831b142c7879aaa7f05440c251a3859a0e748d1553d84ea055c2ed553b8cf61a0437755398ea2) (q (ReplayFast.packedGroup 6 0x1af48a588df0d724e7454d4f7d881a22bc39a873313ea3df458f95951fc63e9e35e8fa69efb1ccc2068f0b16321b1c1be8f7c9e1722bc39993b711ba21ec46f8895057a1ca43188f0b26ee28c27bec733081a49440ad88af276e236c7d888dd10f6201c46f8895073206dc58387390e521c5c38a870f1e164284518912106864ddc28f862d202607dc1488311062a22c438581132ab63df428b85510b3a2bea928c71721d93df64c289811536112c87d8afa926b1ccc20693b711be237446d8895100e21ec7d8893514623c2e45782bd0e661c5c387933d2b4a0e8c17a9505163124d63998399115e06dc5838739057a1ca438a870f275e44841a19377163e147c853862d1632404c0fb8311062a1c2c089955b0a2e167455e8fe515f5103692893b711b61ec41be87290e2e436420694f902da23d44788f0a881b0af439488af276e236c3d8905707324e5c86c88dd10f6237c445837d036e24d42068b03277e27aa49ac37d15ee27a49d0816502d21ab44af895b115e0af439487130e1e4cf43658fd705862894872834326ee00ac853862d07aa189457a440d857a1ca445793b711b61ec482b8399272e436446e887b11be222c1be869b0e261c3c2b3840d126a27c447a88f10d56094499e86cb1fae27249bc834326ee429c316942113dd24d61be824b11324e7c01d89771c8d103615e88af276e236c3d8872921b2415c1cc939711ba21ec1be89d7152e4e840b2816908191c362278a84881b1ab449b8935115e0af439487130e1e4cf43658fd705862864872834326ee00ac853862d07aa189454a41b7915e1ce415e85b1036e4ecc20685650ad20e643cb955111b61ec4399872928fe4364386440da76606dc399840d281e28c2206c733115e0af439c83992aa22c7c365879711c61ed446e887b038a16c4394870f22420d0c9bb85212912429ca45862d15da2c6415886251ed21bd4458840d13ea131c7be826101da320a9d9c1b7115e1ce439a87330e5249441cc81c50f2e3b0c46e88e111c60e8c43d87b30f6a28c42e5834326ee1274a45862d27665652928c8af0e720af4394869b073244b236ec7391fc645e492841b7915e06dc1ce914711b61ec43998a69223229041d082bd0e721ca434d955314ba415c1b788df10fa222c36e41b7915e0af439493b711be236c445887d0f6206dc88c90e920ae15941b783731482297436ec6dd21b2272a36ed4af21f202dc532849d0db91c3657b8a8f295e47fa0dbd3b711c21fac46e887b11be1ccc534839f0e6625fc4c18a31112a222c4578739057a178439487170e2a1c3ca7b8b190c6253f485386c122fa1d740fb83410286108419d8113038a06e40db815b02c62bec7968a9b157a1c34aa380bd204d53de399897f130628c445787390e521c5c30791cd1e0e0844316875f0eba07141a583410692149c2908c8d15da044c28681b91ce22af405e8c3d987a080a9dbc8af21af1ce486b52ab86e6415a7dac97b1e592b161c98796915f4aac15e93b7158a1a6c3948fb5270e53dc56288af057a4aac9db905711923c3c8808a56a9ef0df499e8a2e915f22bc9db858725560af49db8ac520ae232479c8f0f285151ce2c394298726518a7dad3b70b0e22ba562d2ab115e4edc2d882bd0d361ccc1bb8ac528fe50a48ff89fb1f6a278aa14d2ab115e4edc2d893a102b62be4a258579110650a2562d2ab156b0dcc53348af857a4aac34d8ab50e522b1445788df11b6222c3d8905721d243641b7944b2b3a4e7c4f948af915e299c9db8ac52853164c8808ff92852451c50f5429ab4a2b62562caf9115e51fc53348af915e2b14a148b24a8c71e643cb866b231950a695583731e462be2562cb0525560dcc15e8715276e0e4c9dc905702b62324787855b0ae616747ee8fcd15894ede59288afa76e22bc5825157a8e613d2457c8af15f24aac15e942906e6415c46987b311923ce455a86c90e2a1c4c8ab8f59047e5454a1f5157953215a47998abaa21353dc92f48afa8c622bc9db82bd25561c5c227944b160a299c2bb915721d2056c8845463a5564edca2582bd0d361ca41b99462915f4aac9db944b057a552c0b188af160a15ecad5c54b0e162952aa5d4ab14ad512e2b28b04a76f4edc39482bd156a1c3c8a085e12a962bac4f984d31f7622b4533944b145d56762b38a98aa972ad438786c9245e2be29dbc729156a4aac38786c9245e3f842b9873515f245049db959d15d6426454c53b786de0dcc4be897915d6299c83f8e471531476e25e85de962f01e48ed47e381ea04c43f14b0d8b1e3f3255acb0d156a2c7457c86bd2a9656ac53395ad276e1d04ad28b16ab5b299c15e873316461a6c4bc897d0e5243241b790faab57552c55a8b1d0d7a0af43998b2306e6415c4648f0f0f32166c55d554b87322ad2586cab5161a4aac15e869b160a15947da8aba9f6f17841ba954b11a2415a586cab5057a1ccc586839316462aec1b9858f1f9a3e3482b4b0d956a1ccc3948a67164625f44bc8abb22023edc46d8a990f62436458655a98d7a1e62586cb0d13e52ad655a8b2528531c3c7dd8a66956b50a415e92ab0d362ad459287290e2628bc368839b059a56a457c8f5b13e609041ba9390ab530af434d872902c6493aad3c5a321c550a64568b24908f1d1c42352ab8e662c8a586c37b1c8d2ad63998b23164a) (ReplayFast.packedGroup 6 0x2344464888b112a3f3c79c85f307be259c57e81bb157e29ac4668373072206e458d815b1fd9030e39a82bd036e26344c48121115e1ca49bb8fb514662344445954703ba0d2c3ae87650e760d0458d87170e1e4eec0618c8c869706dc41f8fb511a222bc09082bd1116551c3998b270d361ca42f983e1157e11241ef81dd11923f3c42293771466127c2d88735131a262438a870f0a3e0d2c853875f16361c0c24a8fc30a2d12562b9859d15fa159c7f2434b8a3e13940db898b130e22bc1a4834b05fa14ac05e885b106a125c2b9849509321b0c2044497836e26344c487150e1e144c28b83fb092e1b0c58d8fc3a776030a24fc1b7157e06dc272883f0b62262c4c38121115e1ca424f84a51f861d743af814306920bf27e1c449107e0af40db8733164e1a6c4c68989024222bc394873f14663ed446888c911163f3caa385f303ba118c8098afd0b3a4eec9d64fb5836e1ccc59388af0e521c5c8428f1521b2159c1b989f7218e2bf27c4c8c920ad20fe0db8b09107e128455f4f358e7a3e223d6c1df0f5920fe15e8729036e1ccc5938b09210e234441f85690d363ed479a8abe9f6b06dc3998b2702422c242b487351f6a3f0a863d4f914d53f0e7418eff0dd63bba7dac0a3115e048415e8729036e1ccc5938b09210e2344445954703ba0ac412f89f7070a09fa2fac6bf0be91cd60db8733164e22bc59082bd0d361ca438a8abf0d7e17d445387b1210a3c542b38afd03761cd2785c6ad227d2b1635584bd081f114c23e4121836e0af44578ac51e16103c7da81210ace112c87488c91f9e3f0c809c5910a9a056c0b1913714d53f0e0db8abe9f6b18c458d4f0b857a22bc31881b7163618b40db88af0e2a2bf40dd8a6b11664734519473586e629aa207c1b7081e1cd457e4acf8d1a11f239ac2bd115e06dc3168ac50e6a2b3c3188b1b0d8e1aac93586ed16122afc24e85650aee3f0c2e54acf857a22bc31d81b716411cd639a81b7038a2c2239ac2bd115e18ec0db8b21115e2b14567862d036e1cd4394870f0d561b1c25e8625237a11fc05b89f706ee43648e688cf11aa28cc43d87b528ed2b3e15e88af0c6206dc58d440f915e0af431881b716361c3c31690c7115e0af431d81b716421cd48de84530d5611f4387862d2026114c38886ab0c42075c02781b70e2a2b3c20789891f692b3e38a84bd08a616b42ac4ac5836e1ccc59348c38b222d021adc585159d04860db835b1539030e8e6864d1e0e10dc10886c70242048c0409525058e030c12982a886b7230c54886cd0e1e0d6c9178a8e86b72b144648f0b06b60e3479b4ac5a1ba290415e92ab22950d6e86e8a41057a452c34d87291e723f3c0b1835b0ce21544385924e86b7058c1b9835a9187452c86e82bd0e6616c4520916511860a6c54790e902c623247e78ac49187437452088af22960af434d8729242a2a3439e8521038a0dcc461879514321ec445c94690eb9485686e8a41057a452c34d86cd115e497c2d1838d038a0dcc3ca88d50f6a0f0c1a192039e0628628b2c5851509452e3998a9aa1bb06dc866d4ab153942861d394c49f87232c8744f7da8ba275a785c59115092b16386854c915718c445549358c62490a44dc397252e4dda3fac6bd0e72234446788c910fa21ec78786d90ebe0ecc31146dd872e538a2fac63b286106de0db85f50b26166c55845f58bea06dc2cd8941127e516c52645f58bea0e6415e81b70ae61c541b98fc327711a4e2c985f78b322b822fac1b70e66166c55e440d90fa567a140c2212761091677885d51c91090e52c839d1441078e5429119156506ee0b694e7112d06e6a1f8f2706b2199c12281e30be906de4578739057a06e40db83730d2506de12188af03720af434d840d036e1ce43b485e10e52297c4e581bb06de1b74532839922c244b446f888b108a4e7c5208a4d0d8a51b411f82c3057a1ca434d939f1482293422486ad115e1c3c14081dd276217dc316863108c6298c24986c721991b7634d8fe30d7a18ec46f88db111621f43d8921527621b5c36c90e907ba118c0ee849d056229048e586b908f9090e12188af03720af439c83750d27415c4648f0f1589090e0dc840d06ee06ee45782bd0d361ce4394871720ae49b49c388cf11921b04506887b1e1e298ca1b8796837310343998a6903721ccc15e88af073e27d439c85e10e2a1e5c46f88db1e420dc4120839f1e460d6c57d815b1e5a2af4a988a9a83731ccc2068a69073e22bc4bf89830e720af439a872904b206e458f95951fc61a4c36e91652412480c46f88db028610ac11280db11163c843dd85f50fea090c1dc889b05a20d5a0dcc733115e1034534839d14620e7c39c82bd0372084449a8b191f161b04a8e41b9848e1ccc457840d14d20e7451893cd05861c44389938d0d961ab41cf898513021ce439487170e1e0aa405d905b0de2458431688dd11c221ec3f5875f06820cec08981bb0372058c0de8afb070a4e6a49ac1f7042253f458c440d881a22bc7be8cb1071a06dc39c8797126a0dec39989851302391c583493591b63ec446f888b1efa1ccc20682bd115e24d4125837b19620e348508b1f0d5a4e840ad89810e262a6c34e8f0b16321b1c701816d088e2bec2a8816509a62bb416186ad27421c4438986c726a20dec15e87290e1e4e5487281dd27da43742fa50a19fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc14183e103c606e41a580c3115e1c3c3d285a30a6e17d45168ae90722148417a45f581861c3c3d285a3050622bc1a583e1057a1ca438b871329b217d429091dd155e288c86c93cb15ce185631886c30c2917d62f983910e26030ca6c81b90e1e1e942d1853708a617cc1a583e105ea17cc141834b057a1c544e4951507bd0bd638b870f06e607147518e2105ea4ce419c45f3850622bc1f081e30242030c15e87290e2e1c3c5328a5d149a283436483a924be296c29081b72796298a2a3c69b0ad21284ac8449786e655da141c3e1057a0d2c34d8121115e1ca42a38497050629722a3c2bd06961a6c09088af0e520a0c526449781861b44457834b03c60484394849714ca0d0c2a3910913960ddc86c8fc72911151e0908585061622bc1a581b90e5214dc52d85210236171c52094871b89125e457834b057a1a6c3948283859a0dcc1c7900321862014410828287c306e41a58121115e0af452f8af106e6415c46788c911aa201c79c87b507c21136a228a2687c322bc1a581b90e1e030c55982bd0242297c1b9905711a2225438b83a929d64f2c5718b010c622332141c3910e7e0b341a1849683c70af41a5869b0242030c45787290c7611340f1854714ba0a0c1f0454783c611341a588af057a18ec34d81210aca43a4468887d07c348d452641e3869622bc22682bd0c761a6c0f1856521d2234443e923511923ce47e780c30da21c4c388857b02c640049d38671088e2a1424f913d06ea27620f1c44d069622bc15e863b0d361ca42a381e3156227a491a88a9114e21d43d883852762421c0ee9497151d078e22680c30da20d2c45782bd0c761a6c38981e31eb627641f08f992469078e2f9844d01860d2c45782bd0c7606e434d872903c64aac468887d246a4ebc28b41e3917e22e443e87b1246a078a2f9c44d069622bc15e863b0372030c39487130e7a148479a923d1172276455887b1297e078a2a5c8b90f624aaa2a3c44d069622bc15e863b0d36030c394824106ea415c9c888d1119e21f443d92351e6a145e5588a1d29d62aba24fc16322761c2c2a5444d824206e452f834b057a4aac0dc851715e2127c0908a5f069622bc15e863b11a221f4559869b0d7e113c36c86d71f6e0ac42264517893e06e41a588af057a18ec06187290e2652fc55989eb0d7e498a24fc1210372297c1a588af057a2a4424f8ab30d7e4e7446892aa893f06e4548834b115e0af434d90e911a221f42fa8ab2889b12748f789ea87c30d2c95582bc850718ec45488a710f61ec479a908714b6530c52041b9857a0d2c34d8121018622bc39487150e1e0f840dc844d1252249452e955d0b3e566c5208a6509461afc14193430f2a272c1b79399293511360dc88af06960af434d80c30e1e0dcc3ca88cf119223544038f390f6a0a0c368844d0b3e566c78187a9145a0e34a2f4497a87a5512226caf722820e4457088ad0e7a2894166811b2a890a0e467887b11a221f4457834b07c20af434d80c30e521c542fa93af050655742cf9202850722bc1a588d110fa0af431d869b07c21afc36c82b1119e21ec39493af1f4a06e40618a2513d20ea4123861523862bd20dcc8af06960f8415e869b0242030c39481b906e61e544648fcf06e6113c1c881630b22113486141b98da216441418a652282296c456873d21022834520834324d6501c31682c30ebe06e44e54283924a24a431d86bf24c6272c14190e90ace125c52042838c761afc93189cb048e1b4434d88d1119e222c43e887b276217d436c93af03ba29041588a0d0d720a0c1d491a70555125e12386b9070a02dc8739497050a07bc1588f49110d0f8624b80c30e1e0f84558959b15710f8615e834b0d3622bc1f083730f2a233c43d849701861ca49d78ab12846287224bc34b01861ca424b84d307c219844568a1c892f048452682bd06961a6c061872902c62abc1b983910b423c0c86182cd14390f860908a4c87bf0dd444e900720ad0d2e1ef8733018622bc15e87290e2a1c3c1a5955d0b3e566c54d93851e062c7c51893af117e21f42fa8abc86971ccc06183df024222bc3948abd06961cfc1858afb089e29a40b185912abe2bb48ca954287bf1ccc55e83df0e662c1c0908a69130a260406188af057a1ca43878f0314621e941a183e1092a25ac4fa449586e2414c4499488889b1c2c2a843df8e66048453480c3115e0af439483df157a0d2c1f0cb07038a0e4457d844f07c2400443588711f9e21ec804887f275e414c799955915350f861a18afb05360f8441088b907864ebc1b8955887c30d0c39f85e11e42151c829836f13ea556490b949687bf22bc3998b070186168c29b8aed038a148472091cf069722b451841b78e7a100c3618934824352ac061c1b701862a7415e8733164e048438a834b070a0f841ef88d087c30e144c6898921d2415c1b98a6b0376391c57e856516110f7e445949927610d2e0db89f7036e1ccc593834b14d60dd439488af02420f7c22683e115f9113615e81b70e662c9c82b8fff11910f860db82bd0e662c9c1a58a6b06ea415c4648f3901862a7438a844d1e590d2e39488af036e0484399834b164d0f7e1208a6b06970df499e8a3326ee06e685590d88187030c45c87b11f69030e45781210e5206dc0618aef0e7a1d7c15e8733164e1a6c4c589870e2a4ddc7da83491466) (ReplayFast.packedGroup 6 0x56c2af80c1224e15945585127818216fc2da85b10d0a127433b929709062af4390868502b6157c05d8fe7224d4a5e2f385eb07ed449e89f8bd917ba212627f85a68183179c2f59127083e033c04684b110921f44060527f8d361cbc7df4c358bce46f2594c30d12212b065608b2895432a8461a848d18512ec65d8927f09d213ac5d4527f984e13bc5d6526d828e4562931c04b01fe0d2a550c48f09223092524caa102c6292292fc7190e42012c0278518a4871a1433b8713248546668cc8b18a48705f40bf8485248544a60249128a4a3298c537840314ad3e8607d8fa0a49f03ec96052438f160a6a20ac5e90bd610521a5c5ed0bd600dc1a5523d810a029291ac4670159485e06380c4a42b03543dc5213808a08743dc52118e461c4c1388302a407098c8bb51c384360c340fe51a1904a3ef28c6c0cb01ae2dd278dc2311e35461e318862f163944fe89f9165831e06445b6422d8bd217b41168212a29705548065125a24a2f3a89fcb9f03462dc25d0cba1176618445d45125a24a2f2a5f9cbf3184944c68988bd4a27744ec217842d186144ee8c38c3e97e730dc3088bf2a2632f2c3088bdea24f11741fb51098d361cbc99f90e8984317a42f6927e97cb30842f88be4946729ac51988b3164943be6288c230be22fa2802c6870e464012875c67726f5437622190c2981319fc33b86ef0de63024863c23d1e35430e11d85e09f333e64941508d973a2dbc0cb8bb6a063110c2f045f3889e17ca5bccb7116ee0eec5bc50278cfe19dc3774bef8baa48425f1cbe30be22fba809c5690f09401e21c9282a00b4d141b54fff8e321c8c19c829110252f4e5e98bc8990b17b42f58c849fcf19dc38981810f1532164bd8c849f871c8c38983049f6f1c64391829705260cda138c5e70bda09c47dac23303e93ebe60983bb17c13e6634285e70cee17ac21c8f5b89060fda004c00927013cd607f92ae9e5f10fc2664f1b88821782751c67d0d061bba717c0111c4353948984e178b421e92702c43f203615026d0ce051906097c7074d018d461e52573ce451dde16f477e496b9c8a3bdc2e28eee9297170c2e08eea926b15ec2a6492786e61e12491d43b1e5d235e3878715107d2306a7684c8917f3bb4690848d1dbd22e66918dc9032e391245acd1909223b62457cef11dc61234693489d8e9a136441f48939f621ec484686fd0e65221e362957e90ff1b343a5946490f3019c035853c8feb065c717848d1c6d103639586950d7a1ce43fa840d075a0ebc91f440d8fea1cac34a86bd0e72188c460840d11bd1fd634a872b0fea1e5243ac0a710f215aa41fc04b009e14723eac94d129600aa3d6c4e909da37321dbc3bd076e3a923d4c0fb224d1e6e02793188ecb05248ac47579e8a50d47a3473580c61ef441687d526be101a334c7430cd11cce2b390848e53165c08d8db68e2f167c9d647099f7a3e8c45a44158866105236bc62d1199197637f878089571d1c255462780221dcc34284590e11185e008877309b2168c3a68faf29d1185638d85550f4117d664287730ab6157c22b84590b5a50ec3a787268be716442a645e18bd2179c32c458b84820dd41c988d70b161bfc8d0458b9f221be446b45478d2a1e02294c5670f0d0f56315862707aa4be2293c23703e9145e228959889af340470b81971b4113560088307060608d488344cb9b4a065c68244ab8d86185a1f0c4d30b161d0c78d434b812200aa1a4d0eb0a990bd63b99440857b0e7c2cd879a8507132c88041e3802200ec01c830483bf40cc81841b9802201c401d803900de4f720dbc62b0cba189a059c6b30165058667f8d9f032e3852090c045204d030e3648fe6802300440f181b9057a0d2c34d812101861ca4389871102c2297c581816306e60e4486183df20ae1c2c16689eb1192289c9c68fcf1e06111c2b9855082c300440f182bd069604842b290e911923f3c79c81b706960af445780110aca43a446a87b511a61ecc4648fcf119e21ec468888b0d36048439487170af6077c49389231fea0714ac885270a521274526844f24ca3ccc255854d0e06135426b8a4102c20a0ca5789cb05ea0e5450693c70c2a298a17ac377078a0f0c159875b0f721eb49d8428382420d2c06188af0e520e3435586c9075252bc50689cb06ee3e020efc57b0aca058cad541b7a00a2992008c2bd06960f842f980112556234c3d9828303721ccc0ef81b715622a3c14d8f3283bf287450c858503bd06de0088283115e0d2c1f080c311a61ecc0db8a85038a15a4781954f0a2d06de46987b3036d077e0e28546836f0044457834b07c2030c15e87290e2e1c3c1d494eb2796077c5468a950a4206da0efc5691e6500462f988af06960f840f181b901860af4399872905ea2bdc55886c90b0a0dcc0e2839120ae234446788c911a62354445887b1e721ecc3da83c3078a0ac42fa875b0eae4ec40ee801113d20e149094011857a22bc1a583e10be60dcc82b88d111164ec40e2839111aa1ed41e1834906820a0c5128ab112b2257434d87670186178412083df03be05740af83a92866004457a45f5872207141b986ab21de173424e91ef0de247fc3168241231a1d7217ac2f50be60d2c1f081b901861c54ad385371e5a0dcc0e294df1d5d0bd614183e1018622bc38a852105ea569c51142f585ea0ea406142f588a6)) (q (ReplayFast.packedGroup 6 0x1c8439181731fce157c08480370072031c5c084ed07f5031e27280cf019a3004601841509da2ffa01cc05d018e0fec06780cd18022b5401c43fb96ea2dec5ab929a818f1c8400780a300ba1c641fd8519007203345b580f51702036c0294037806e17b42f5912880a7016402e80bb0bce47ec572903f235e2bb457085630d3a1cb43bf8f9d08d900e66018b91180a03d481f8aed0aca2b82007cb6901a6120454f8ad5082a003c5ff8ba3180613b405d83dd0d0a19dc2428b5b1809003e0298b690192023c0638039001e0c2c1168f4f173e2dc44248bca801f00e40298b690192023c063800f05263d3c5b8400f80722a7c32b848115aa1054029808f00b2017402d80c7017628d47a78bd9179644c45ea83cb09da10243f3883b001e4afa51ac03900a6023c0638f4f173d00e654f865709022b5420a805316d2032404780c70bd23ffc1168ab7146a00e45d68bb3174a2e845a84a3596b22f3a01ccfff045a195c56a841500724a242f385e9147628f451a8ba914a52d662f48bd917be44c45a8c75b147900e69088fff045a195c56a84150bd24a2451e8a3517ea13b45d8803916f52ade7ff822d224a2adc8064ad58e321c845a88518956f053456a4a9f80a62da406980d5011e031c391871317ae30047a781cb029a2ada240c0c700a6478424042ab82aa0aaa240c08f17c1014e5b480d30192035404780bb07ba1a1433b85e900a612045ac85d5082a173c5cf8b71179a2f545ed8bdd0cae0a4c277846b2262121454f4b5981aa30e2240cc390e321c842e78b9d0a39014e5b480d50e321c840298519173a30e2029cb6901a6032404780bb16b212045b18b6500a62e7c2e98bb116b62eba5b2c0bb0bd22f645c08c030ba6195c1498bb118762fd42358a9e96c702ec1ee8b618d0a19dc24240538b62034c064808f00b2017405d8b6116e22f345ea865705260f2c276913100a610225b0c0bb0ba62ec45ad8c4489032d645b480d501760f74342867709022eac6128c3109da02ec6198b5b88d62a325acc5e90bd610625abc41516a310cc94542ab818e072a01cc049007202ec1ee87190d0a1c842e992b5190a10fc5bc408f81a2032c0478b6516a20aac5aa935d031e2d5a155c0d1011e0aac5b2865716ce032c5a8829316b62e745b1861116b2012479a8b6096b302ec2f385e9007626c42f88b5896c303440478b57011e034415580cb16a20a5c0c98b60811f032c0478b88975302ec1ee8be50c222f8a047c08f1fe60aaa5cec5e90bd629ea32bc4410cad0aae8c691a705552e5e6268bb525962f1a004c7c70fb200240534b8596f64a045c24b95a2ce4b6a5c6c41f1fe12dfe2118ff08177308c92580ba96f314642d34b77a6521ee25b9c0f70f7d2d7636982c895b708f4786434ba07e4af4079834b17892b660258fa093bf10ac25890230a5502ee61185e70bd64c04611900701750aae06b80d116b902ee05d81bd0bbe0aaa1a6d13707550aae155834101764a141a68b048a5f011c0228bf0869b179c2f4869f16022bfc39690ce8557308c4ef852f05560d324efc07f250514be34285e70bda17ac0fa90db07ed0d3656d80bb15b2277c89d9285037a308c1a68b8717022ddc5b982290eb600cc5bf852f16f205e45b74b7f808e30d45bd452f8a5e13949719164869b02ec1a689df8282202e09f8c10869b2b6c05d8ad92276308c34285e70cee17ac405834d02ee3d6a405c19101750d360208bc5177a277c5dc822900663fc4405834d0616065c3d48b9c95b7308c34285e70bda4a5c86d928300fe07d47e14ad981b22dfa155c2ab18452b5e580863115fd294e61f92b11855278604780970315277e5e18bc50eb62ef2424c30f052e2f42184cbd117920a4c5e581cf01e62e3c5cf830f23ea1f5c08540bb81760c2461147498cfe179c33b85e90ca6430c379430997120aae8d38f988177308c34287230bce19dc2f685eb0e2602ec184928307ee01fc21c88490e920aac86d818103ea0c1a424cb8d18451bc661b848d185518be2e891e0861317a41848bd5091a308205dcc230bce02ec31791bd17a918be61190071846179c2f5930105561bc434287210d0e1c8c2f385e9186a30ac5ca9127252e11740b980b703023f9c2af8bc1182a0dac424862f15b6298c1ba89e090932b5c4ef837514a518be018842d019e01043178633204204c409e8ba9184e06ac61485d110911bc62f391bd184903063e5931e8177308c0608c21200e02ec155c17d224d02eea679007186e108c1fd867f01761a1c3788c1d15b20aac157822d064606bc5d542ab817619fc34382aa95b330746078ad50766300256ac7230e262ade90883048de32e5c378829117e617a455b46f1986e010405d867f0cee1bc4600929b044e2b549258c31027a30643df8bab01e64caa56ad24b181e30dc2f385e918621d6c56c918715a930660988c18a557051c0e546578bce17a432b519f88424d62610d00717ad195e375865684470c8c61040c181822f6c1118c228f0f0dd43c34223893a088c8934b8d962e4a0a111c6850e46179c2f68713030205f494b90db233d0306342849d083e033c0208c230cee03045f0912702e605f45c692972a5e436c941803d0bce17b42f5806b00fe10f421d802b03ea2f145e180f3177204f411187bea24f1a142f386770bd63d6a060c6850e42) (ReplayFast.packedGroup 6 0x348a234c19119810f7e0c78dc887431d44a3241d192be15944c2406f80ce013c025806b0e1e1c54a914059931a01640e8893680b301bc02c8453268205b487c815b0b9226144b688f507be24a2102c0f5026247ea0e8c9651282160c362806f0ed2013c026801d009201ac22e84a108920fcc1d088bf1fd2345c6888cf116fa342c42088450b5a11a41e5841d113e237c27281d11e823fe420491f7040922fe250804b117e25a40e28d7e917f12841d0856908ba160c362806700ca065c0d78fcd11be238442287b32aaa173428f84ed130a22fc4ad846b0396389a45fc065002e22fc05c495b80ce01940e58c7c917f013c02590f712ae1c3c38a85188743012402583a08feb31fc71b84651c51172602c801d00d6114c35a917287bf0e7c1ef43a19b7634540338065009e1fd2037c95b07421a844b2856908ba17240338065009e0124025806f094236ec68a87f583961fd2037c921117e23b41ba806f0f0922fe00e940c874325044b285830b92256c02c806700ca25e42f384d907f60e8449b8f2d02b643e445f43a187420e7c48348bf9252160c7b288f48b93259402c899d0b9224cc2c189a900ce01944b045c985ae25944ad85e700b2013c02585690d4222fc2c389b10b5a250c76f8dc70e8613b42e449b180220fec17a890b0e6e0e84896872b129d22fe4ad89650ad201642c188bf135316b426c81ba92b70164a3f895a933b0164229816d2681256e4b290b112a2160c2f3805912620e7c4ad4989880636da4adc95100ce01940278049039607144ad8e1d0b5a0fec1d54981859241724bcc5ad12c322fc4b081cb12b512961bf86ae8933112425280bd093125d663684671b5901662d5898d00b225924b8c19d0332330a4b4c06700ca072a4b0c0490096258202cc06700ca072c02c89410092012c45f895b12c3170c68b81971b79256e02780491c72339c2468e3092ab16fc71c48bf809e012445f430580220c1249fc4ff2221249606f8f4e9237052495d91c1024a04ac28791fc922f109c003490da0b6031426684c701321b2c9a5490580264bb2478c02f16ed0f9e1e5841d07cd219601780c90f5d21260a885e490870544a66483b82aa17442a0461380f201dc32d44938c26210c24947e78e562be2304c26301551206212842d1d910ece018802f18c50c261208371289d0b3e1678e2507663852167c3bf2af50ad625684a314a107fe0098f4921b5078e01184552a5e3fac24241b9806a119421290b280e739dc64482631c9d01c60088f3080df2324036cf391e1e51ca02dc397056e407c9394053a03e1e6201ec6bd0db100ee35e8fa4805b010c60c4013802625e441d802d12f200ec467887b03c6120201dc309059e1a8c4bc872b0f020dbc02d402d859e004c18489790e561ce4037806d00e201cc86c88cf119221ec787802d00a63f8c7fc803b0c5a078c3af403b807600f48e689bb13621a9c304402d80260c244bc82cf0e56436446a87b5119e21ec40383770d461ce401681b910920d0c1cb9377225e1f9c7df83c3085e050411382b50c8607fc432804300c5212601d803d122e246c35391d48373004c1848979059e1cac86c88c91e1e1af4939838703722412167c9790612004c01d803d11e23fdc4ba840d0c5a18ec167896886132604184801312f220ee486839d03722492240c72d00261ce43af90a70c5a120219cc33905220cea41bc043212906e616b81b88fcf0e5c1a183c08ce31a543c2449fa00219c424f47638356068c6c2469d99ce069c657446d859a0e541b9872b0ec504a66e8916d1af500561b88836802726242368129115a1b440378015002601c40398979121a04940b794b50a7a255408d869d0fce2582094c46d124a04a44b0806f00e61504368806d0d3a2554a5a895b02c6072c0e28dda8d3b22b448689790a421a72094c8ad121a01bc00a93c10252255408d883b249a256a41dd3c112aa22b4486811b00de0054094897900e21f9e2cf893f06a6165c1a18d9a8d3b01bc038835306863a6a240d1cd12e1078e1a082d503c511b6a55898887f71d5400882d505e9014e02980810ae63c0c4c4859b127d0c261c4805b80220b54a7240538ae63c0c02d89530ae63c0c02d805282130134024868d0d020aba02dc05b018f16642cd894280b7013c02585730eaa147426c80598b26166c4a24053809e012c2b985910b2e26a44ce87551f0500e60088f0d21fa0b24353864f168500de98f848d2059003e04787210e46179c2f68713001e00e45cf817d02e6042401b8b6d019a016c5d14039811e003c01c817d02ee2edc89f810f006d00e6007808f007205cc0bd8053179a03348d38b7080a7003c39185e70bda1c4c8ba83068073003c04787210e46042401b80c70e421c8c0848039001e179c2f6871300a6033402c805ba2ea3d4202cc1a31775014e39086850abe02ec7f3803700b2179c2f68b6b17062dbc07a805322ea2dd494d85d5053611748fd81a71709014e39187131ea100e600787230bce17b4389803922ea014c02d8f51011e031e89f8bb680b717b42f391750e261c8c0bd830680a717b400785e722ea023c02c805b0e421c8c01b810902e60a5c18440398e421c4c00780a3011e1c8c33b8039179a2f645c780cd01b603d45b88bd7173a00dc56a8bd50212059c276817b0f16014a01cc00f0d0a))) (q (q (ReplayFast.packedGroup 6 0x1347a94f65915a444265dc04119753d7e07a811c9eb7373c0cb8d289eaf098491e4f13810a3c4a6e5c19f032e372a7a9cbc9005607541834c73832e31ca7a8c13d02623602698c133028234c27a5d2d726493d262f686770e463db41824b7f808e2dfa7a0cb51024914e60aa853886b715ec1ad4f3f88c64b0a79ac425207139862128e609ce7021c730c3cb143d397613994049cb7397472d82270432398272dce5d1cb608747394e5d843608a41128e5c9cc7398c10c8e749e630c7ca8c4dd98d1e155ca0a4dd1a3b20f9a5c7c507171d1cd6020848d083e1cd25f9c22928e10b7616e8bf29abf14845ba4347868e0c4c09b87609997357c6e881971995330e66181a9032606946574cc3825206440c78cb68ec71a743b1818f032a330a34ecdd90ec61a726ecccc91ab206c46ec4c6f98de123462a4f13ab1a0292769c13b0f7d328e2358b5b0236286264ccf131da6328c2318c989da711942338ed29e3b33ec6ef81a31b293c4e7678c9f08d63bba76fccfb091a39f2764c8af091e122c6894e5598c2123464d425f84420894727425d884a000a039c07304ba097a726d1ed1cfd12561a18494901b09041b89053101a26a232ec37504821a8c32e83569c8f058c7e78f3922163c4a71cc0110bd21d4c90f4e318bb6175c717c15301da2412359c5e70d661a3a176c01105d938a634686830b3e55a2000c463084a0354258884d109620bc3e3800125a5104606f93e30821389e07786eb0882132214ac1d5052a013421e86011ece09a45d592ce9c3b13b407a91ae9c2f40541e18133028213ca3b1c1910ec507660ec82129c27044c6eb818f032e334a53bce2708d631f2522c0e1010108c602682310101290e26989e68be3098c2f889ec856b0ad45228a76856b0ad452184a9147d38166ef8df30daa37fa6b5c1b31add335633e867525592cf63a28310959316142c08ac89587161c56141dfa066077a560cd6b032e33520efcac103be2cf26dec29f20b61a3a3bcc6650dfa1de42a44dbb8b0e56a26dbc2d903e936b629d8daa9a2f22047994927a8c2249a68acdbf22de38ea1bfc01106fe1e3245dc3991175189e22b86269197172c46587849a23489c436470189f614da230c6bd04820adc1c98371070e1ff438088a508c1342e3678251074608448b193e5012e0aba267c07d099d34067b38c851e9933c611b823d06093216323860487a70f4c1fa4c7f847208d413f4c6d8d521b243764c6381ea4a42629c02f01a63fc2626c0d525b530ee1cb8f7f228d287e97a84651e9515e602681d517a90e0e1c18579219522ee2bc83830f2e1e644379154850308a4140488f85aa0c023bfc1510a71197e119830087070e0c2bc88e122c2197c3cc86c515b9197e2bc88e122c2234c2b2865e870715e44709161102a0e0c4478fcd143e1e6433587970e0a22ea1c1c8e10af23f348b0881506de518c1c18a568df31c2c1ac465f9f9a1e5c3cc86f90cbe1dfc56e4a1f94ae4cf450f47fd84821af415b87fd04cd30d633a87a08a9f112c39985670a9d30ce0e38158986304441824c2f812602e20f9c37b2742092c16b8e970d6607cca01461d8c3a3d32614c0b7283e436a612ce591caa18447264c238d824152610d2410bb1130e26190bc973f0df45cf4c1d919a3e8c7cf472988061ca256cd1770fe61f74997401380262b6260cc013200930560098c849823004c70246178026185a38bc0130e2d189e00986268f37004c3cd49238026248a2fac0130be9303e0098e46980b004c9fc4c03802654aa12ac01304a93006009943a97ff004c9d54bf5802651325f9c0131e392fc6009950a97cb004ca564be38026528a5eec01328912f5e0098f4887a3004c1e84bd580264eb25e8c01320352f36009902a9797004c93d4bc980264d3a5e3c01320392f0e00993469783004c87d497b802625ea5dec0131e7d2eee009920a9773004c92b4bb7802644aa5dac01322fd2ec6009906e975f004c8384bad80263ea2451c01311450b8e00982e29757004c7d546638026198a5d4c0131ebd2e960098f568057004c0154081802602025d1c9a71336254442389be84bf324c12f8e509743027c22d4b9f802640145ab4b918ee253ba5c7c7210e361c7c38a951a971b137c26c8418970b004c21f900a970740440d7819d1b1122fe02388be801303440044b81808e467a5bec2d71c5d0486019812083bf16c40ef4b798af2454a5bbc73f2a891e1e351878687ab1a041ea42bd8d8a0af2423c6c3108d2dd62c68fee92db1cb44b64b7180223d4a5b7c3771a012db610b931c96d71d3470b45178bd6145a5b2c2e128f92d8e008949296b300448814b57802243c25a8c01124192d0e008922086030044180430780220c1a181c011060522762d1889c8e231c4438987150e1e0bea572c01124e12b5600890ac956f00449fe4a9f8d565592400c72d1001294627291ce947b00446174a3b80223d4251ac76728d926ee33d92a0936353aca6042d38d4e0b4a4d4c699247526761c28e1292f31cb49cb496d8e7248224b0c72d275d256e3429238837300d496640078026110c11d8c528007119400387c9014e000c00681b886470c8c85448bf81b22e3244fc89f1c4a39240da8cea913f227c762819d1a4d227e0d0819f1a11210670d83b51d150cfe19f833702064f222e4cdc90346) (ReplayFast.packedGroup 6 0x256c6328603042600cc0978cbb18ae1b4c6438feb02c2375416482591c023d6c1148bf31e1221347cc4e01990638047844213915a084a7ccce550961392e7ad8e4a9adb110c85f479f8a6e17444ba905d0b3e351c97286d31aae4b2c82a879d0f3e362c6cb927921220c6483584430cb63e6497e860f0c5604bc1488c5702c237545c183bf1ad941ae4ba85370da6355c6cb90911b1617440c692cb070a0b247f550558a6e41544ba505d8a6e17444ba818d06c241567f190399b2e4242819cd95033239e27f1c5d11fc625d2665c79d19953fae69f8f5b17061b546ea4fe3a59618f25cbcfeb17122e5c0cb8be09f87032c0688c609f3b0c346dc4db19a1e065c6d84dd78aaa504a62cc0d501b6033c62c4dd59f8638ea4bac9750a6e17442e78dd725c6054429e843b1baa11fa7aac0e7016e0b226f1c5e508fd375e4ba85370ba2173c6f191a71b161b4c05b9579016a3754960814b25b2110c6eb4e93a49611ca6f1c5370ba206126d4c4530b4d3246098813b1b3d0ae66d482b9077e32447498f351bc536a66d48e5e9ea344fc8464d658d720a126a0cdcf1b2a1b546df4ce38daa3b1a667c6752a99330e6618f9c92eb1b4c4ba8d570a6e17440c3818902a24b8c29e8443234e375c45693f51a8132f66718cbd0322359265ecccf031e32f277fc37514c5382e1dd8e9c9be71e7c3474d919a3237cc0d18dbe8b9317246fd4d4182c23f8c1dd84ca9a6b34d47054d259a7e38140c78f51105e1b546e749758da625d46c58d97070a0b2262dcf551bb636240d28e2492eb3bfc0a892fb1dfe14dc97185d102a21b4c6ab8e051a7e374c6eb91a7194e316c01780870a1614f4179841b087634940c78d410542364472d8cc90f9223c49698974994f322465386d5193d3d567aa8deb033235ba7aac1932175354e6a98d429dff1b4c77f85371b1617440c282772af13bfe3698d570a6e17446cb8d8b0da606148d38dd708863e640a58d7e9baf34fc6e58dd70daa41ca709d1a7030934966928d3e9bdf17448eb4d57887e173c267853e9aa7355c36a8d529ab706446844d259c0a356c69281930daa3af26f4ca8f150a2a344238a949ba73bbc74186d51dfd33366e98ccd0322063c65c4dd7a0ea38126ead1a71aff3f8c6bf8cd7032e35ba094c1290309372e69f8e05032234626d4c0450632322473d8e751bbe086c79a4d7f8322063c66343df87be3912671cd7f19c6068c6ea482f905e377a1efc3df1bf535b66758e151c66089439a44699ada384c2348dd69a7f3d547074cb58332067465a4d259a7e37a40c78da8998b372c6928cc49ac737bc0cd8d628123024405c502ba0961582811c6770d0a11f26dbc3031b6e0bfa5a4d49116924314567500197920c0a6eec63514c62c6424b8a2a9b3b4da417f43d585220f5265dc043197534960cd8d249b1701fc6c54129a34e04a26cbc07900ea14f26c8ce5b19921ef26c7c4430cb6362e03d853c9ae74fac9814d6d9c2635a26b0d3a91a8d351611d8a449a7f064c0cc8d6c96972d0c5a54d398cea5422552c63b0c6a2a925a4d0c1169134be6978d3899df10d420b43f388760fca5a4c771284a52447b18620968b4b6496b816e94431b44154427b947212a4510426d84f609b213bc18504ee061a23dcb4908f62d125b9c13916e5319e0238045008233ba632c0211a890c660188035005e319a0ecc22f0632076262dcc5b18c932ee0238cba843f089410f8d3e9a73400469681351a71356e6ad81931b21356e6ee81991ab535662d1816e9a833504099813f1b1e1b546ce4c7d808a010c6b94c5b81ae316a632cc5b01b6034c63e4033806200cc0178c649a8f008ca054ccb86c61c9a240c41f090104a666581289a8b00940b74acf8cfa2b3a6a0c133027e365a67bc10d1a82351c6a24ccd999a065c6b04cad833e32b2664c0431b15330e06b8cf6825304a46618cc9035e35627cecf9d19ed34be09c8d2e9f3b036c7ce50218fbe407640e8570801b00d43de87c908d64b4c00690b2a0374d440154d478772351a432c8650fa246aa6c5c047008a362a80ac0df255540468ac8dde9707383c67d81971b2920be707818f1b2918f65c18d091c4a065c6d5400388ca4bd400187c90c7a20bc1f4500b8cfa093c1238f6ca00f03540648d18a00b00c494a4f4b81b23d2a50fc425143d400609d8139026235da7ffcc9f247a34627fbd2a7014a02146874a45809229127f7d2d701713fae36894149997330c665819d033232b2705ce0f1cee0eec73a4c87990e3bcc2118ed8990f10b420f8ee498f308cc11c82fe98b7316c06880d9190d316e63c80d51c15315e62d8feb01aa033c62b4feb98fa03246714c5b81a203640658c5a9fd315142b54fe39bb633ac0d18d8899531d8c6544cf9832e066c67c4fc39a32065c6df4d2f827e04cc6974f4b8196346267bd18b231233da706c23304720c126bac4391e95336666c8d75036238327dfc1c7039202021dace751c1e0ed473c4fab9bbe36547d4c1a71d093d2e0748f4a8cf319e434484829f47415c397918e9a6b0ac469a4fa19b3e378c0d18cfe9ea337cc71d818f1b7d34d683583bd07723852695c1391ea132a66548d35032e34aa7cec0cd19c53e6632d887f010107f60e681fc8863013c21880809acb065c6b24f83843e3c227bfc7511e993d9e13080ac9ea7)) (q (ReplayFast.packedGroup 6 0x89c7794bdd9d8637240d78d2284bb305414d41e381aa0972058c0b103c50cfe392833e806f107c01b4b97870a303a5caccfd19b92d3606a92348ec7056c3b14b498d363e8a564c5871591118634b8460965f04c47af4ae5827234c2556c4512a0d2aa60a3900c8c2f227430b48c1a09e2302552c6cb23052a2639d8ae489271b0c24948f181a223c224fc57b093d00e611d8038806f035401b4a878ee62fd253bc77317c9285e0088bdc909b1ae45f1480d9cf2377c0d68e848feb348c72281911bf51e9e7048d8d032e33d23cfc19b033e33023c6cce31d791ace7228efd03363722305d4d50b0e0d6a1dac1d112c90b3e16783b4899703545ca44af9de2474c74244819b9a37f40d18d2680672a9401944799f263e5c01e427984f21fd2238cc8b08ce11ac74743d987b2325c2318c9c87b3119c2358ecc854f19d433e82a684f309e453b42c185820afc04043d582da16a218cc2331b6d09ae1358ddb1b12069c72442b985723912135c26b031e06546e642b9990611ac7164033955a2aa2000c033000214dc0a88275000205f4426803305721e9c00081510a7a10ec9b290df19de32644578a84857300cc00081510a6e09d4000817d05720f6400042b98a6e00040a88033057205f413a42b98a6e00cc000815104ea00040a8853d08761b4c01990df1b1e4d946cb853719de147c0b8817f25c60c6415c855b0aba1c6c80c43198f1a1e3c3878c34857338142d890df0ee20c64456904b1fbe422c368829f1eba1c3c15c928f1e02069c6e742b98d66182c0ee8c99057237a218ccdd3194e38140438480855b03b42ea8f2e80033d9400083d5095e00cc18c8471055a1772238c31900020f5436991f11ea90ab6238847921160a34156431980660f542578318897f067c0cd8cc687ab12fc21f8033000212bc1ea90df0da633bc8d384c9099611746c78477101a179411380d70f3d12fe0198001095e437c36985dd23e247446928f0302f612fa3cfc79f02f6360c2f2479f99521d8c34e8ccd027206e46b144af895e1e7c11c88b5915a441a3cfc00101ca00cc86f86d3095e428c8f085d502e6469c3cf8fab0daa34a46e781b11e0112be36980010302367425748af9d9222d445744af800203940b991e10b62175401990df0da6363c00091a70066437c6778d530f3e381407b8fab095e1b541128ea0895f00c465d8c8719221e7c50b84af0f7d28fe0bd8d34942f3b249f78975819e036c67d44bfa60634d21eacf3b01d21772000c4bf02960f5400044bf897e25d4369803321be00046c785371b16365c2ee82c91fbe22b4845828d0d723d7414b82ad0e1e11bca2b90df251e203225fc9750066000429b81850bba12fc848953d0996336c1df85e492eb0004426c15525ba378a406ccc519d117966c48e49036233aa109ccfb1d0a06d473c40018426000401983198da614dc2ee843f25510ae66ee8a2f14ce20344f942138da6084c21f8d970991084e7b2803321be1b4c6c780010426365c8488d248427000401990df0da633bc109814b258a44442f292df063e0c641968c671b1e34fc6a981390572372a109c03321be1b4c6c78feb000300cc28f86d302aa4b746c5853d0a1610ec000958f1fbe22b48458297067a44443cf8c991d922a2c5448a3f092e285a000d2dd0da600cc86f8d8f1aa605546cb850b1b16000499d80c5115a38140109111260603dc1098cc91cb62132000d2dd0da600cc86f8d8f221a055429e843b0a1616c400088ad22dd00066e98ca70f3e3264764800115122a1c31a8ed6909b329c6a98c87109a231e06980d51cfd21360168ed31b3d1e7e6df8ef103623462301cf9d1cd117fe34a8b2f0a8d132e66c8cf9169a364a240cd91194e316423380a70f9e20f42408ec9096109ae6b7819b1bf900ce4ba803302ee09ac01983d982a20f5629e93650c050b8e21f847e84d725d4019817712ea4b2c01981510a1614dc6cb90910da6355c0b8853d0876110c2d88d8b20aa1b4c7f58dd505920964148826a84f3119c2318c7a84d7120465d8c57193209ac0df827918c233d4784821d1eb509e60cb8c75006e36e2135cc57190633ac01b8e32843f132c70d40338066469c369897504f2110c6f7803325961dc429b88791b16365c97e8d8f0b3e173c2f091491e6e1b343a5817b04d6117435880b705920b8c1ea847d1ec6330c6978e4d07b217fc0868cf71a86354410f81b88bff00143cf825f02c10f6669e8d891c66081471643d59d26431414e862a85c71ac48dc85ff159e11f48e38dd907b20b8c393426b8da609e46c7874b0d9a3cdc6c591491b2e25d401987710122213413583d50d65213613c92fd12ea00cc0bd84431bde34d23cfc7dd263636c22fecbc9060d09e601986d304f2362cabc89750a6e173c2e892cb1fd509e60198975259614dc2cf85d10b9e3fac2fe801104f205ec3ce897502b615cc3b888c7172d17f67f18536806725d481c879f12ea1b4c01984431b1e37bc79b818d06c221346c7874b0d9a17a43b8847f0bfa43146b645fd88fe1ac42fe9481282900ce019884d8b9e14da019c9750f3e2134019818d08fe14dc2cf8b4906c2351c9f94b4992ea4b2c3cf863d109b37bc301c43b08fd00ce3cf845d12ea4b2c35885371b16365c2d8859f0ba2173c5a4818d08fe120c462843b0a7a055c31e879d06c2) (q (ReplayFast.packedGroup 6 0x10fc5e34bcf979e2fac1128bec984f469c80b4c178dda1a1e58a951081431c6433f82970f45004e342868700261ea47db80a097fb118c61c4ba7a2ea28ea5afc0bb174e2d7c6518c169727118c54b452f827204fc5c9404180820a4c2974bcf843608645fe4b999886170461f4b7b984e02ea405cbcf10162f62020c04700822dea35bcb990d6d3d7657d8abd1632211c5764f5b846e0c025e7c14302822f3a56bcad71609398e29b85a48bc301ac03485e09c7f1d546b185071ee535de3648d76900747148ec88028dc31b84ad046618cc229a26f9c321075534ce71f8e62835306a40ce819319ad0d963ba83651be533366998197195532f6a8f94ec880f107c20390d3096911a62348ccd08c632f2708c6e10dce4d426c2ceb11d5e16fc7554d778dea47a43794c27883a109c6134d3f9aee361469f8e109e7b1d5419d4e079c0e104a3b0c73924661d82765cecb1dd52dfe10e8b7e9cb308841148e589a9f00c401a8d4e9df73f0c71e8c829d971b5477d4e23a5a216d26a4c67d1e7934ee21084271d9534b62e091a29a57050c09d8d4895cb2b94695427d84de09f43474bb58a2a013c5da4d2b9a5634ec09b8d2c8c27388c30f86129aef05046bb4f5584922ec2255c72509a2100c3a388551f1612aa797c72b24c13bb61eb84188a9f056c2a74483897a1aac2414ead8806234475688ce9dd30b0c36594069dcf2dbc4eb4ed795f20e745124885910a5152106c24f04192d1e16a8304892f11ec5a3438f871e125a3aec72b0eb93b3639c874314dd3b263958a66892f1cac24b466196460e74518424384862b72273c8871f1a45a224bc2cd092e198480184e7100a2dda756c89510aa12aa6dac4eb09d236d2255d15709553a8643788d322b53a4e7578da509d63aca747ca9108c227aa249c403092510061fe84009d13415c3c086a313d9396e721847c9c9b1b2c16193d090832104752486580822192721c67b0d021bb2450c6d51dc9015e02b88a08f1b1e3473c4d3b95ca34ac69d4e3f8436089472f4e3d9f8603246754e37844a03347694e358dd22fd2716c0111ac6546a711c437237e08c270cc4cf241d375e0838dd69c030be46db4df9957614845574def844a089c7444de3876e15a46eecaed0a422c8a1dbc3b71519372e533852114b50a3e1478b1e9b632d646a390008c9f19443278080981f303c7244d9d88724fc2046c087011a31826ccc0db044a3c226c9c0ed1e9d341e68389849b1f0b541814d078ad224da640d30d00464c12639c90f0236255a1dbc521153106a66ed8ceb035238921d8c3b71cee0ec473c4c5f9d660ef47424b33990231cc62f4ad39a0e369c0cb8e2295872b0c599859715a52b5631d8ad486331cac9c3426984d20c626c6c273063135de09b81431aed361609f81331b31360e77b8dc909da3b826c0c0f52ad935b603c95728113022c04486729ac7004490f4d5781d202426a8c71b067534fe09a8d809a631b2c5434d25887210cc1ed4c578d46315a106c20d0551339e395914c840f093c1034ce58cfa0aa2671c739240e1d7a5e0c72d0ebd2556662829a8b7b311462085c117c116d62da85bc8b4b4dc42d248b787760ec445b87608b4b16945e0895519c5162e34a86bd0b15338e5838ce31a4a2ccc5368ce719c934966738b090b3253d452f4ce79c36056c0c7818725c636924b5c9f506e229a24a5c94b12d516de2db8ce69a171a8c2c54ce99e421ec432e4ce5958653d24aacce5211116f64aa8ce90b7616f477349559c7a390c2dc8e368b6b16d44aa4cfd80fa4bda67cc373148133de124802a99d33bb42e28ef499cf391477b85bb1df933962d685b69297252c72085bf1c75255667289551c7d16de67e8cf68b6b16cc2db85b51c6933962e085c31dd116962d2886983be33a22d2c1df19ce33942d2886905363f4c05b818d03120f540b492e31fe612fa434c37723fd16962d28b068b53113c43495408b4b16a40ef85a51a1516a667285a919fa33dc2b2837705360f540c480b713d133de72485c11df133966728cf719f1348643785509a1738642e08eac99ef339467b85a995da16a467ec5b30b6e39022d4cb230a4216a477c4cf799ca33dc67cce451dee16ec6744cf78aca29742b28afd0aca2b841b9857f07263f7440788db02b63c843d881890cba0a6c05b91fe99d316a477e4ce599ca077c673c5a91d6533965838ce386e6297a66ecce7035e361266dc39d1641336633d86810de52fa605d83dd17d22fe487792b698770d0c61d4cc995f2158c54c47498cfe19dc3a486ec998b02ec1ee80b716c12436071890c9987371ca358df8997736e46e786111b1932b67718f010c2239c2654cc651a8e03fc80d4c9d888610fc37a4207840e0aa2171c43b05c5325e77092051cdd32465a28d7e99170b14163808098f71a842b484a11195319e5128d0b15e91de63c287790f0531661c289e8917b3ecc3c188c91f9e3c3c45e4c578d3627b2147c56515ed0386070904b051d30d614c82910c55303e0c98ec495cf2b9c6078e3b0b6e3bc2607c5b50b8639225fac28d05321a3a3cfcce50f3e371c0cb8d20958306cc0da8cc68ec71d8c56081a50352331a560ccd7035e35ba3b1cd091b56068c6f5469d8796107420445e58ec61a74560819b19590976875825d188912fe2f284bf2b052f9671c83aa97c7) (ReplayFast.packedGroup 6 0x3cacc48c1801e2432442c00f17210fee00783fa907f003c49142f5801e0bd2409c00f2829202e0078aa48ffb003c7eb47ef801e543a3c5c00f26a11d2600794c68e6b003ca5f4727801e3d62391c00f27191c860078b568127003c0494719801e471a17cc00f05f11c4e00792e085f7003c17d46f1801e4cb2371c00f0dc5144600785108ddf003c8fe46cf801e49f235bc00f22791a5e0078b428d1f003c8b84687801e3dea282c00f0a091a160078f6e8cff003c7014677801e1a3a331c00f0e4d195e0918bb488130f2c20446459e8629aa2f6c72b164917ae1b98926862344849bb81b9062210bc10e82fc8bd319f434186ec8bcf04b4095801f0bc301d4062403d8d2e00f22dec0230052115c3314519965a14622a5cb3f0b1a2ce22a0c00f0ee2332a297d16922b62a6228ccb3b0b1a2d02289c53b0c7912ee1ca8b768853221439d8428892f3d4c9d140e1801e0382242c3951e4911be5168cdb14c910a635d9512882b4734531438b9afe0a5c62d434b868627221a3c00f06520eaa0d4c38d03510cfe0518e3c86730dcca7a425d86e21ff2116c71b067d0836367820c83c311bc6ce4003884a000a0dcc73f068d03be0678734817700c479a408f82720432019c43f1181004e2108e1c801f004c0358067001e1504047400f802617840278049001e19fc34287210bce19dc2f480ef011e17442ea8c450ab210a487586ed1712125c0198aa10ace2512047c3390027003c05d83dd0d0a19dc3898013188a06e40aa822d069607843c58fe702ea1214968911b0a82023c3cd8c11083630dc5b38c2b1ce62f120f0c00f0372055400992a3182a311400980bb07ba408c14d41b98cee4dec12e822d188a3054009800f01760f7434285e70cee17a42f5829b233211745b081731c0e0e2c56b81e103710e2e05d8c3f17362f14615813d25850d2e116852e84bb30546228013001e02ec1ee9242845b19dc9bd8c45182a004c00780bb07ba1c8c2f385ed053625545b08527147500d60a3920e8027003c05d867f0cee03bc6228035188a004c11680ef017612ec28c422d8c5a003c39185e70bda2c545d39026802731140778c15001e02ec12e801316ce11ac875822d0715004e62280bb04ba30fc21380ef0b62003c7f3817d17360e2c1a5846309ca30dc20a85d30025097662280ef182a003c2f385e90e26194ca76825d0a26152c116c17f02e23064116454b988a1c4c2f485e70ca653b412e838b0a2702ec25dc46b16d10e2e07787190e421c8c2f385e9152a2a4c54c8a9b0e761cb451e8b9f068229042a5875e84bb3114077800f182a1c4c2f485e70ca653b405d872302fa05cc0c08c19045a118c61c90c7060508b65208a9b151e0dcc0b18bbe81df02ec1ee9023097a1a1a01ac5d5006a1bb45fe87ee806b17a42f38653001e17542218748801f02ec1ee85e70bd217b4007803500d2013402785e101de2f6c8988bdf135626cc5e981f5071626fc2b48cc5127503be01a92a5006a178402580490a2500d600780bb07ba00d40779023087e331494e911b0a8240c40ab8f48811f179c2f4808f15ad07863189029162106e6591944b182a2be2047c5190ac6023c60a8af30c622bd2047cc15199100d600785e90bce00d42de8ad6806b08b400780bb006a179c33b85e918862f7c61f808f1732109c0a08aff12c6305457890eb160e0a6c4aa856723fe078417e81b909ca231461541e18bce17b410a81e103ea2f9a116c00f01760f742f385e90bd6194c077845d204612ec32b90c71e36104c2de880b179e2c045598c2d079606e4201808f26122f62077c25d001f1c64390800f01de0ce42e7822c8853013c02487210e3220fc2f0804b17662e1c615903718910ce62f0804f0096497c4ab92a514a503be00785e10cfe19dc37680ee845b20fc43c40ef801e02ec1ee90230096012462280ef0066118c8c240ef8092013c05d83dd2046178461b8b8708c61bc4499400f8d6e191400786870cee19fc37780ef087e322c38c872302a2052c9088339045a10a23f7c0332a211ade2f485e70ca6003c86e8c08806717a42f38033154e461c55546458c8a19fc33b8c168c8b003c33f85e70cee17a486e86f30ca514662f385e92519144e5d98197170d09c623184b684472a4c93f8a94814303ec96a404181ea40fa009cc490d0a1c842ac8c3f0e32144c61584e9151a2b842b38aec801f1c6433f86770bb6177c34384c3097a130400985a10f46003c97180411ea205e40bb86450dde3dac14888131f5e2d7a020c0a11811003e00985df0d0e19fc39185e70cee17b4622800f031a19143779175060d003e2ef86870d6e1c6433f87a30bb616845ce8b7b0e4619dc3f786ef00820284138829117ee003c4148304801f02ec01a800f1ea23fc4006817b0fba2d4c9978b548027177c60a86870bb62e7438c867f0e421c8c33b82230b5e14640a287a917a20d3c0098645060208cc377401382f2060c0098c088c8b195c8638d348447177c60a86870bb62e7438c87210b5e139428c8223030e498c0c64223988a1adc3698b7b0cfe19dc3f786ef008209c405d803517c231046288645011e34b411192988fdf195c604452f962a3142214c0bb006a2f846288bf917d2023c29784290fde484a322d289101602ec01a83dd17c2304c62890ef011e396432240ef81de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbdc04443639e120bdc039400980123a0a044ce4f042e0a8472f4009838636546a180f5038a0a74644826d068206f45c1819b1d0a20bc9ae8e7f04be025c90b81991816301c0c6836f0782208c23380092702212c3ee84b1096e1f2c35f8b4d014e1a64044429d838606f48d38b8284db070c6ca819b1d0a06f45c1882f1a6a40cc0bc8d4301ea4d7473f825f012e485c02185e12ad9097e215841f084a3a0473e8e7b03fb13ec86241c3890e070c7408e850b7606f42ed837e838707142438e8103fa1394283850f0a1a39f43888d430062097c21080470636070c17e425f81a2032c64491a719f5070e0fe85070a1e070c6ef87110ab2303410a893f1cea34cc114825f1d0e0044367866300fa186c51f8363053a249c176867b0bf62bfc446826d29f528fe0de82ce927f30343ddc01112191c4660687108387121c0fe850d1cfa143c28384e50ab230340c8819319f639e499585e10386350c388caa50f51070e7408421008e1c440e18b728e233a0421092bc8bc30a8469941fd837a4b8c0fe8e7f0bc24d7470945e1890e3a040fe8e7f0e224b8c2ac81270292350c096800519f6032c0ce8e79065a34cc2f04711884e108473d8e7d079e46c22f0c0310636023e7f887dd011d07f69718559024e052409684871d020c6c0de842b03fa008c2f0800519f606440ce8ddf1cf20cb4699871083fb1564093807503fa39e40c9819d1bbe424467d41fd890e3a0421580d90ab2049c0a492e31a8600c4096830b00960c6c0de832d1cbe34cc02287bb1fe21fe43ee81fd19f606446ef8711947e03646a180310f7a1f2464485c5a6463a0a0fecd43063607f404b91b31bbd07f60fe802a8ab303fc6ef819119f606f407d8d43003e121c74080c500ea038c73f85c50856156427292bc8ab304ac45685df0b59121e18d8711173a121c73c92cb258213fc49f8ddf004e007c19681911cbe34cc67d8045234e03149728c8901c639f473f841f11e2119c74144878e2239e45ce814b1d0a067c0ca8cfb1bbe03fc8ac848709f2469c73e84e51d0a067c67d81951bbe025c0de8c891a6a07141b0816f0ab23a0c82d88271cfd2e763888e791052340c27f8ddf032a3a12388c1930342377c9658e84863730340a0813f026604e47408e751b2a350c3d492e3064e0c6c38884f90cc50fa6033807b00fa3efa016c13101ea00b408582150fba1f7c5d28431106221447438e7b07d218fc81e4b0981ba09640e7937e806f119c01b4b07a00e3ffc8038ff69607426c5824b018b5616da578c1c506fd2b8e0de8dd50b8a52ea565c1bd02c20eec10f4ab38b6a0dfa14cc2991fa50b9617281652149211e4cb884713452a460258d7e94bf211c48c4a2794c6296c52e8847149927ae36887a289e733d41868cc686270c4c3ac84f28c6f1bbc7c243fd87fa18dc8be42658d462e749c1826492cb3cbc5b7469f80963fea255c6ef02591136364927486ff113452f837f29562c221bfcb0506fe2c1c395844d14be1a7c1be947f09564cf456589eb144e0ddc9c3437f889a0dfc52f44ab889a297ca3a8a2705ae0deca4a8b090e8a2594a2e8af10b264f5c2558a911f2a4dd2255c2d706f643d4a178299109911365828ab3144e12ac581941913d60cf45838373089910b6230842c956722b458484ab160600445f38b0707120cf483e8e8e89572fac5848b0516022b8c39e8be906e62acc34f8781119e21ec22682d50d2e1d3c1d48f03278e12aa580cbe906e62fac5848ab30d3e1e04464844d05aa1d3c00882f515e2514c37c4ab38e562c12255c573160212ac559444d960a1a7c3ca88d50f6a232479c88cf100e11325f5cbe917cf2c1434f83730f2a2f9c4644be9aae22c1a5f3cf0f22022aca37ccf3902c60e4437c8e4680b70ddc02d4be19b5a0db25efc2b713ad12962528a928d534dec3548a9697b721f401d833d13ad10b635e869906e2090412e82b71e4e26a41e086db078a0884216813f11e12f66833872097a71cac39c94da96d304b40808b68979f159424f4bb386e22eca5e2c6bd056e1a641c98241070e469445294170b861b6a5dfcdbb1e222ece0e29416974f18d442345498aca0dcc84185489313165c4c44b9f89a616347234b9d8d461e024edc5990b36276a5cdc37721b20adc7e4466982c619a25ccc24d19ed291e7648a4720fe29ba5c8cd49055128566078dfc8a9728542a54b899b4a3acc595c19b1c3528562c98599165517de50a85f70b2628525c3c01127492dee52986f296ef243431e4b698f52496c181467f8d5a19fa327c6a70c9e1bb25a5c6a716952d9e7c88b618d8a2ac2563c58d0b222b1a5afc37d16b12d5e9328a8496ab16342c88aae86930e7c2c9914302c6112c38183488a9f0df400882d70e422edc268854e96a73b5c52e48b394822a644598a1888df11bc58e44938e8e124a5a5c23f0ced2c3e3978b0e968709443714b41a6ba12fa151c2a312452cfe9ae9159097d2ce60b18f46801f003c71f4365801e0d92370c00f0dc12cb60078e1084fb003c13e4b15801e38d257fc00f1c010ca6007832895af003c7164aa7801e4452552c00f1ac509a600782689543003c6544a53801e2fd24b1c00f25cd25560078b4a84db003c1364927801e3762176c00f05d9248e0078dbc852b003c14a491b801e30ba486c00f123511ce0078472918b) (ReplayFast.packedGroup 6 0x1340258cc709e608c400480411955002614e8c61005e013c689801d05de33ac19f8009084610746948d0f236a4c0467685ef012d0026118804d009633d46638135001203e41dd8cd702f23412177cc610462013402584f319ea086c663813500ce00140bf81711a0a335c0d380f91a4e04743f083b9000640342e985d11a32347c21585f8853b05f40c1829d19d50a7e1dc8002853b0eec682425fa36a343a118c04b198e013c68984ed1a3e139443c4097809a33d40e7804b198e4adc3f687c1238501063f18b2e805b17bc1f3400984360c3441b40038082000c0048e0f012e00b478e821381be04e60a681ca812f0024707802d00823c7404b8d430012383c01680411bbe3c7406f8003181a478474181cb1d024d6c03e87dd11821f2c9778e7e80833a0c02081391cfa0024707802d1b2a000c0b88d43042639fc20f823119f64bac74084ed0b7e40fa118ce830012383c0168d9502e2350c0b98c89042639fc098804104d9084e0048e0f02e632240b88d43008204e473e802d1b2a010c001935d17de364c67d8e811cea032421084ed18c63b4c8d787d7068a1f8459740418012010470741398012383c02080091c1e097c74180091c1e4cec67d81711a860024707802d1b2a04c4001810b04da1f7473f87cb01da10cc9ab931e825f03948f0411382a24b8c3d480fb1eea13e455240a79a0634d2044c2ef0cc501160a0938a808300b46ca80f901ea0a7c6ef402d828e000c80a92ab00f2483c73f802d19f6039464491ab00064aac0728c89028e483c73f901519f61f4c3e385c4805b33ec2478edf1d0a4b5428693268007000c6ca802d00823a0409e8d4301f6050c73a8045181a0044995890d1019010601680031b2a30340448e0f027e04e473a8d43008200b40448e0f027e39d40018d950272350c07d8f3105e60ec2044c0450ba2203401680031b2a480404492e31052350c09d8e748113000c6ca8c0d0a0613e40088662808b00b409780031b2a011470781711a863f1409e813b1d0239d4965831f2676084a022c31b0059010628184f905f500b6044802d1d02175473f85d11d0a000c6ca80450a0239f4245841f008e3a0c2d880a71bbe05c495c8d4300624cec4ba82131a060cb4699804127dd029e0018d95005a3a0402285011cfa13942e88e850baa39fc74185b1035633ec4138097a34e3222022c02d1d02174474280031b2a49b46ef9267003e06ac97f8cfa805b000c6ca802d1a864b8c0168d430112147c27280450b62029c2958427012d029e0b88e831bbe3a142a285b110ba1fdc2b5817d191211ac04b4045800636540168d43011205c46ef8e830b624b8c2e984e51cfe10ac0be852b1912217423388c7265100b6044802d0a3e000c6ca804b0b62011474285d71c623a1c21780a709ca4af42958ddf10c6217407f87f90fb242a4191830b1cbe08748f2810a814f3a1c21780031b2a16c49368ddf257a13a473e8433264e499a022c0031b2a24fc016c02d02190106233825e805b022473a802d191216c43ef885107c63a1c3ee87f3000636540a380e50082029c2208bcd0462085411b8e5f1c9e011495b92b322ee17bc73d825908ee4daa053c041000636540a38e75005a32242d887df10a21f740188c0d1cfe10ac29584e524ce04ac8d380051fe234cc196801106661a1a020ce75005a32240018d950b621f7c42883e31d0e20743ee87f300ba14ac272926d1bbe010473f91a712e9010607280031b2a051c74185b10882174c5e682311d0a08dc72f8fe91c9e117458481ab19f500b62d887df10a20f8c40e87dd0fe61f2c016804100ba0344064852b1c1e33ec27285d319023a142748e7c80833a1c2208e830146000c6ca85b10012383c0a385d301da2f3402082311d0a08dc6ef8e5f0a8a393c7f4929f0ada4adc235826316910106220814701da2f3411882371cbe393c8bb817500e500b63ef88510fba1f2c28f8e83000636542d88e7f0bbe10ac23381470a563134272901080070224020802d1a86000c46383e88007010414e8e831cfe044c0018f1d234e4bfc644808325e1000e2d88041053a3a0c1b18e81005a350c0018e7f085604dc3e4885f0a55000e73f842b026e377c27284ed1cfa05f464488c7010e119c05387cf107a431425b8e7b143e000c1e492f91d0d0fa60be8c88805b0a746ef8e83026203e40208e7f0b62042c3ee87cb06c63a04215903f09ca13b473e90c51cf6118c6268c8901ca469c4ba83e900590d8e14e8ddf0ba23ea214ec29d053f05c46a1429d9d06010473f933b19f604c407a825f04db46dc99140418b62174c2ea8e851d02010473d842704d9097e0b98c888083174c74285d51d0216c4606829d079e097c6a181a70082377c2178e8708ea18643c581b1261a33ea12fc5d304be3a1214ec5d31d0a16c42ea8e811cfa1084136c0411a86097e0d381711bbd01062758040812f39ec7408c0d0012383c0a68171012e365407d87a91eea2a940bf850709b6175c4068439179a4cac1fa81c383e2223a04bc0091c1e05c46ef8e8309ca044c0d38137034a03e478e8e851cf2168404b829f25fe469c73f80831912231c2338897014e0eac3e4830b0fc9025e2e980899c1e002614e8c8904da06f40e1882f170636540cd8e8526ba39fc12f8097242e010c819831b001205e4741846706c6)) (q (ReplayFast.packedGroup 6 0x47643f804f00960474499893b080636e408d88ad1211047600b801d08b621fc027804b023a25144cf84031b72046c4568912823b1b2443f8771210241fc822894f137a1bec397886d0d8628d45a589b680a755c40248009071a0134025806900d619d47e688df11ba236c44a887b023a014c4be825b13720a042468dbf1cd60c3448f85bb0cb218244df4281809e013402586031156247c2dd89be84b71ce43d8888b009200241c6804f009a012c034806b04b60a0431686590eba16ec36383a10bde12342158e690c06086c47284888bdf013c026804b1db236fc73584ed16510a063d8804f009a012c643862912de26cc82b828106de12246df8e6b061a24649df83a30c6d12260248009009e013401f804b019e12346dc8e690c0604d461e425b8e5622543b480490012013c026806900d6183c32c86090bde190c76c84891c9a3a24027804d003601a462b81f513da178c12d8c248c8712343088e6a8bdf17bc8be46098c6222ac2f7c48d1de5014e1c68fcd11c61ed446d87b111ba21ec36280490012019c02780690d0e014c2f789bd0b760d4a2f7c04900120e34027804d009601a4035860f0cb21bd465d82b12271014e0248009071a019c027804d00961ce42f7872b19c618b437a8e430c520ac49fa8053078e0c5c5b783730c12065c65d4609936623ec53190e929f2436c32145ef809e01344dc8bc1214e18b431489be823b0e347e688df112a04744e186cf0c1217ba367d237137e1a9c026804b06820d0c48f82d51e7a1b3c36b899a823b48dc1c68fcd11b61ec408e89bd0e5617bc1a0834316de246484e88fa8bdf1a9c3628ce30c5a1b2c376411d92fa1a9c1c68fcd11ba21ec46f88950e5604743628ce30c5a1b3a08ed097071a1d0435392370bde0124004804b0d9e18b460e917d0eba1c2424681431b7e0c3436c8e5726163b3c08e882b07cd04763f087c123ca047236cd2b7235a2db2367c04f009a1bd45fd8e4314a51a1e74c848d1d2919d61c6894f12a2458446d87b116de39344764643933e159c49d46379dfe23ea157c04d00921b2c157461b8cea339202dc90f00b623d201dc387114a00ea304c72b130917e620189be8bc3056c0b683391251171635894808b7b0adc47a45bb809e0134363936e8b371b146854549889e1bfc38585770a911566670819f033632e228dc59b118514467128deb032a3b1205cc0e90171140e8ee83711b9513ee3d0870f209d13cea0e90fc89d72f041a08a3c89d300445e48662849b1ae433b824d1ea912de02785bd083112c62cf855d0ab61a0438d922e893f1b2439344878ad2421c46888c911a6211478787b321e511de3b984530d72294ca17442d848e0b0c6138f0a8813161c19c43e992ce159c75043c98aca058c2bd83c887cb113c1de43c99e8a127c43795a2877b0dcc0b186f90722232446c8547102a1bf469043639c5634340cb8dae868b0e641c88a4a867f07142c38c3a8637089411486d885df3c84184429d9c4a356c6f54263830e062c12fc0e5039508c687f916f0e9a1bba10bc6370a064442102c5a30001079635e8393085a3e92090c0ff21fd0236288851a805b177c2ee868525f90026004808d005a34140258d7f0c7a0d8449440f9884240fa004c00919fe01947a7804f1a2600b4682817519ae012c663817f1956069c07c8d26811b00b4682804f1a26012c663808d02fe05d46558cd7034e349c4b480f98b62174c2e88d191a3e107c27692bc811b012c1aa800919fe019c032806900d635fc25f863d168a15541a9800919fe2e2c1908aa4805b02ac1b9802d19d602340b980f9274224a207cc0ab06ee00b4675808d02e644dc47540abaa6a2612046cc61005a33ac07c8d230156343c235817119ae02340048cff009a33d417b860919d902ae0168ceb01f205c466b808d18c2002467f804d19ea007403582f719da0fc4131845d015503e66308cab0242007403583f51956012c663932f0fba213c0268cf501f233b40048cff05d204c40168ceb06de013c6898069000a17bc74b86011a520874308842318a6190c00181cf8da6563a090c04b198e013467a8c6101f233b40168ceb009e344c032801b00d2343c20e83cb00224cbc09087dd04b2098441881f5000617bc1f282c908ca32143028f611a3104860278d131a1e10740258cc702623184004932f0fae1f743ef88350f9620c44288b070242347c27688030a5a10248a783e68243013c689804b198e04c407a91fb08ba26d207cc26315b1035e2f780979ba2042a020c3bd000500b60278d13009a33d40258cc700ce0194034806b008232ac0168fc301ae3d2c00180f919da2b6412c8d75012e3fba07cc04f1a26012c6638067002e01a41398e5d1aea025e22e82051a1d00b60258cc7008232ac99787dd10621f2c3ec80310266013c689804d19ea00740028b7f1a52025c67680f90f7246d4687802d009a33d410c8003003601a40fa917504b231849b38b0681f3013c689801d083a097a04bc04b198e0104655932f0fba1fcc0188133009e344c0268cf500ce01a40028217039e480c0f288bf1fe231842f78d19083a4d4c68740418096331c099800919fe013c689804d19ea007403582f719da025c0208c6104c6480c09087f1083a1f24687930f0159010602581bd0081025e0de804b1f8601060bb8d7e8013) (ReplayFast.packedGroup 6 0xaf446d8f211e4e24041c2804d15a62fbc029404d803224c43a18951057a237c42286c509ca031c3c8801b093a013c1d584771e0e24f4026925280b3139400c80c70bc1014e027804b1d72369c2768ebe802f019c032806900d62d12004c0170b3a255c00d85cf002e05b44a085d300321e440278049009618f400490af0756065c7838db9080625ca026c5f912a1007649583391335005e033806500d201ac5a280530036174c3ba806700ca013400b801d0092012c034806b0992116c31e8b4306c234d4826835280a700fc00d85d300d2019c0358065168a54d400c83990092012c25e837d043e26143be837712ee006c2b98019093a1af4ad488df10fa1b6c88e88f4807f00fc00d806700ca4c54024804b117100fe024804b0f3e006400d804f00962fbc28a80c71df900ce03280530065006601f898d02120164a9a8019070a22b403280690592016c4e083a11201016e03280690592016c48e892d11fa414c80488d516de2c7202dc5bd000500660558059115a21fc027804b27820064000805b06e6298c483892b023636e4201894080b7013c0258ea91b4a3abc27689568033006400b804b123a24b44ca837300b6046c0b789a102c6357202dc0490096167ca584059a282006c033806900b2016c2cf959b0e3a1d3c1a980a902ea05c418140a980ce2cfa02dc059003612f43b88019002e007422d816f1686013402483a7054901661b69141003612f4a9a8049009602a42f285d509623f843a7806900ce0d4c43f8771002e007422d872300b601645d189a7158e3caa02dc9a3129e24bc02d88ff13a6529202cc72b00b2263c2448a8c80b3016408e890680b30e3c02c89090ace244a054c01b0ba602a205fc5d31afd02a60248a9080df159c49b405b9346134c4cb405380ce01ac2e780c2807f2634029887f009200240338065009e013401f804b06fe016c4a888e7137e02f405f88ad0396247c0e287a71b1238cc0fd81f9022a0464200405b8036019403584cd0d92131c43f877100d242c465e94ed09f6196403788b11b522c52029c0490036019c032804b00d201ac029889d0e9a133482483a703963242029c87f00a626ac027804b1322251c2018db9023622b448a40538036016c4ab87770092019c025889d03a2014a02dc4e510fe013c02589731282100c6dc88ad18e50166027804b1b05014e90788b88037006c02c805b126e014c02d8977003a01ac1f88c990092012c4a084a3050205cc6c8405b80a625dc032801d00d201ac02d80a90592000c15b825b296e2402054c053003625dc02d83bd08ba16c4024800904b20cf487c80b721b6269c4a882af088e163c2f780a90f9e44040d1881d11b63ec42b8854c877b0ef419e89c680b7006c02d898c877b019403482c912060e8615b800280b7014c00e806b00b60fd412d42af809e012472a8c9e84b70194034847f159e4fec05b898080b7014c4bb82af1282257c227858f04b617bc0248009009e0e641de85e312520e8c487830d03e6016a157c04900120194026806921f2491416480c700060adc15288ed11ee17bc08d81a311d20ce41d188ea8037014c157801b0212019c0328019002e012402581cb129a12fc6bf8d590002252c4a3401b80360abe15781090741006e00c8017003600743ea84b327820002259c87f1292007400d801700321f544a7863500d201ac32d804f009a01240258009197612cc0d889430b4232b2259c04f009a012c7728e6d09da32ea157c04f009222ba084c3a7021233543a4405380a6180c30784b30c5241249a4874f055e250c4a7890b071e2482314c953021233543fe8393124112ce30180530da6013c00e8049009601ac0048dab1d7a3aec20f84b31a9a18dc22e862907e23ada259c0531d7a013c75d841f00920024067804b1b56183c30186d3265e1f7441c84b5096615a47614637819e12cc42587c703464c7c6f58177192918a62318ec28c1f180cab889508c130e4c49845ef80920024027804b0bdd180e029804f0092012c00485e3035e17beac38db88bc73af42468eba855f0944157453f8ace2ce2244c567125623dc891891080a7014c02780490ae622bc4a040c391ae14f2029c06900d6014c061848910fe14fc4a88c6d2162196229fc05301861224024804f115e1e747dd83a0891355c44e343a1809200240338065009e012c034806b0502072c2cf8b451b2212346dc81a31be1096e0248009009e0134734848d1cd5030e02980c312a62714024838d009a0a040de86cb1c9a2e4448182b116de0ddc7e440c381862274034806b10fe35dc12d8943129e019c027804900960474485874f2b36403429f894715c642ba12dc067009e0124457859f201a0a02061c06900d621fc6bb806701864504806825b0503012402790b90012012c6ea8197091a36e212dc067201a01240258945128e159445c40c38502030c4a7811d115a242a08ec067009601a4185834302360d4c6cf40c385020474061862d10fe096c42389bc84b721fc316825b115a297c489425b80920024033804f00d20c2c1a9825a850301240048067009e01a44cb8943115a0d4c488825b86861a1a08ec06900d621fc6bb87710ece0124004804f009a005c00e804b08b604744cb8943151a263c4c9872b08921a842b3873311a223242f18fcf047e153437081a31975))) (q (q (ReplayFast.packedGroup 6 0xc542a3858b16a62bf22c5c31514ba151c512852500da0dcc3b8914115c21c8c774811b20d204b46d24547915a2bf4292831514ba0dcc16194010cb1149618a8a5d06e62bdc2928afd07262f4c57c45258a4a148e368877115ee1a5418a8a5d06e62be44568795144a233c43d85228a4b2bdc18a8a5d13d2162c57e806d01572be418a8a5d015650645708a250b423c0a036c31514ba0dcc1bf852500da2bdc2ff862680db149446a87b50fce2be41bf854713d2003e18a8a5d28de28940558ae106e61ddc0368afd0ee207141c883c306820ea40078f028a8f151c579852511a2222c9df4547862a29741b987770c522bf43b893728a4b1f9c57c831514ba0dcc3bb8b6f0a8e183c32789e88a47258408c8af289770e445d94119848e046223cc73916cd10a66a485e11d450dee8a08ae101562be218ac37d267a28941ca94ab15fa2be41a1831515f61abc579896d0633486c57b4315a67a28941ca873f068609440558ae10e56225ca558afd0c862bcc4b68af703a627a436e8ab083a71b2c16b8011267a09443ba86ad0cfe0b0c785939321ca01348d386631efe0aa2055c72b12b22574272873d08522bf418c80ab144a2d4c1a183970d264f6408d912105ae237447085230a4a43b4403885510f61fac0ad831509764ddc242821d03a61c2c0e087af09ea1f048fc40ab95fa1394055431986de10a457e84e5015616645128b5306320dec35189e8885311e427280ab15fa0ea421484e501562bf43a7904888f328941c7839514ba289408d84e5074e2f82214caf708f210344568afc84af1a5439593bd080622447c584290f6222a42a383b904ad01b62d8863700da297231bcafb0b6218dc1be933d13d228941bb833e8c9f529c57b462793d2234443e837f15621afcac045ff95ee1a543278ab10d7e07142ff8585119517fe32785b10eee091c14d86270bfe0ac41c28fd08c4f1cbc313464f89522ac223cc62d0c6a473457a40ab95c24f6432d839905aa11e41b7837706e627a452e81f307422be4579897915122bdc57a86ad0d8e1d4c5ec80aa88f32b849ec88db0f620e643278af308f22be45b78bd313d251e457b465b8eee01b4a078a5c88f32bd41cc8fbd11b61ec457c8b6f08f11966579864f8732415c4648f0f2b122ac2321c3990eee193c52e864308f1193e5128745073207cc4f48b610fce5342321cafb06aa342c35e86c115ee2bd4a3d8b5288f327a41c2832b21fa031ca06862d07d62a3c350952128022bdc15882c108f22d8c3a28a248c6f2bec0f98af30d361cbc125862906de18dc46f88db11161ec4874829b016e074444c9063199d18a631488c91e1e18de1bf806d0b0e4df452e8ff918cd18a657d860f20ae189e0638af28c1f18a457d406d95f60dfc1cf85870c4e01b430788c915e63c7c46d8f210cba27a406386298536456c547462786e62bea307c06d1f1118261a188108c07207403145fd80921ada2fcc5370b6913a62688fe480130024274424d801209322a7c0090a9d17d60048b988bdf002432745e1801238ba2dec0091cc516ee0048db08b4b00246984595801216922a6c009154113ee0048c8a8583002416044cd80124f82264c009200112ce00485fc894700247df448980122b6a0ffc00903fd11de0048b84800f0024003445b8012241201cc009007110260048c108803002438b43d18012189a1dec009107d0ed600485f4874300245cb436d801230121b0c00926650b760048c0284ab002412a42bd80123002157c00913750a260048bfe85030024543425b80120b720fdc00917e107e60048a7683a30024426416f8012285a08ec00917ad02ce00480b2823300241e8411580122f52084c00917a1031e0048bca818700245e440bf80122f1a055c009178502a6004903481030024144406f801225ea035c009177901a60048bba80cf00245dc406580123c3202dc009176d01660048e2080a700245d8404f80122eba026c0091759012e00488a2809300245d5402b801200aa01fc0090101006e2d3800906fa2df200cc377208227b200bc19b19bd002600c8957002e002400d8049009602fc024801b002e0024027804b0a2a17542f24019802e002400d8049009602fc00480490096179400c89410b2a005c00d85d5009e012c00ecef90f5a3b8a00bc0090092012c4b48d7e801300fc00480172a6a0072019cc5f1c910076494816d0769005e00b953500120dfc00c815b007e00242048393135e24041b88f27178a40244e088e31f7a26fc2dd89c3073a247a00bc017070a0064004815b0036019c024804b06720dcc2b9920f1729005e004803f067a26bc1c28049009625a468383b508ee18f2004c009002e006c019806500d6176c0ba921b0ede132200bc009007e006c024804b002e0074026899a803b006c00e806f097a255c00c801b093a1a7c28f897d128225dc39c872b0d8a163c34a8245116e4cc200ec01b0092012c00e804d8d3e175425f401d82b600644c7816d018e007200bc01702da1394004815b00321e442fb894100323e7c46f887d009a0064362801b093a19942278449127212f44d086db056e0ac47e988f8809b00647cf88db1f62006c24e8067009e0124025806924ee48a44cf8f0712260d4c4d1921d068632ca00bc0190e861394004815b003601240258017018e0164304893112a2) (ReplayFast.packedGroup 6 0x14965098343023613948b785251b3e48bc38e854689e722b4509834302361394279916f0a4a167cacd871d0a8e366c2cb8a588a8f441c11a8b7109611496509834309ca29e4990910d0a42441c74d44f39426046c27284b714f2167c2ed90df2222298c52c8cef131112de2728521038a39048888d88894313cc15a87770a46128452b88ad14221394368922f0b3e1d2c08d859724a23734771853b096d128627982b514ae22b450884e508ba2c14250811b038a345467e920f02563622279c777149a148c15a84f30a4a0dfc27288ad0da248bc2cf874b14c6100c771841719de478c8bd909a8a4b165c15a44f38e56148427945238a4629cc15a8a810b1a139422e8a468a4729a400782b50e56558215ac2b5078f54d453442b5856a4f0452d42b5856a2c1453785691362423c5398a570ae6224c68b42b5915a1b44291874d211e1e8c2b9838d06fe446446a87b511a61ecc467887b0ad21cac22e8f33038a282c2e5834326ee127415a93b5078d148e39588ad141e29b488c88cf10f6372c89744f38afa171a262c5650ef10fbe08e840f29020fbc05a803e894b3e3486b424984924ffa034c023003e02bc0344479895a088a236c31d111d0f86a088188872f33f4907432785aa00449718963064e0c0a0f7c34f03de223a19ec7551549095e4338f3284470e5c46e887b067a286411183151536013c54c89610949088e12b8a9d044629021cbc04f04ae2a7435e924714320cf61c4833d14810e2612b8388867b0c54a4e8a9a862b095c54e822314820c54a078a18862b095c54e82231482013c93988db0f621d1416b869506fa2a6456a8b6f072d095e027837b00021b4c1f0846d04ae0dfc1db81c51c823864990919d1e9e441c16a8003016635b4765425787c2013c18a82570e961b3486f922f150a15cc007833d15360f941d38a4088db0f840278a9906f60004236837f076e3a6c1a18a19067a0e141d28a9b19f23aba236ca99115a28641a1804f06f62a3400086d31432046c6cf916f025649042ef4257952a2a641bd8a8d04ae013a18aca9906f62a340278f37152a095e542831504ae2a6a1f0c04f15321b4c4eb8bdf000622b450c942b0686488c52083a7072a3a32177c391038a12ec5cd88210dfe0bba1bdc37b27820dfa1cbca9303e6275a1bdc04f0b621b4c0e28a85098a12a454c85b1115a38ec50c93210686441c74c43159532013c54a863500021b4c5428de90f120dfc26284a9076e3baa027c04f152a0f845468747152e0c543b9839714821aa454d8223153a0dec16a874f0d2e3c0c1d484d10aa615cc542872315323ab4773437b872e29043548a9b07c211b45464315862a433418a83e1151a003c0278a952a6a2a6c61188dd06fa21ec99e8a1906f62a6218aca4108f22a7418a9535153511e60088a9708f253b454d447987c22a34456846d94320e3c54c43e1952e2a641cb8a4104462a748a0957107220dfc54d8373073a286434b83fb1e061344007829b0ae6391c4649168873b1cac3044397809e2a5454c8a9729562a74360926f1536503c50c924722f20dee39586c10e760e5c1a1889b29a2429c31689d706562a4a027ca97009e55c454d404f809e29041bd838984462a721bdc04f148200441bd875105a62a4c3bb914107121c9416d82d505b228641ce829b0b460a221cec46d15310e261bf8777110a0bd4268800f0536058cabe857b2449013e008837b0ea20b4c549869b15321cac3bb82d70e420bd4268800f009e2a748a0837f053615ec5ab404f8ea2004416b82f5001e1c84268804f0e72164c44b913302b60e343cb88db1f621c342a8437b95322a341bd8389153a088c52093d911b61ec45b78f7c871300443a5837b2b360dfc1db85370ee60e2434b84df2ae90e265468a190956046c6e2437b950a003c2278a8d0b1a2a6439e872b0ece0dec54e85af29fe0f843628c4b11be236c7d8927702b6058c520837d112e3acc11f877d0ce50dee4568f37089e16342698a990e7a1cac50c83a71482058c1af927680771af401d422386aa1e44459837b044618b41ce837b04462a64318863515260e2454b42238726088c54c8739152e3e4c20688df17b62a6a111c22306e20dcc4eb833d15350e768e68a9486f72a6439c839311ba3e443628a8484471e441aa88b307122a4c54c82d50e5a1ce4008839310f61d7c1a095351536088c18a8a3d06f632343b983fb0222258a1c4c01106aa1e441c48a9506f60b4a1c4c389001e0e4c7de88db1e421ec4ab8915115350e261c488db07260d543c88fbd152a0dec00882d287130e4c79087b12ae22a6c46c865d02b6275c279940d08ae157a1bdc75311650c664e4839d13e50c56585800e81574e8c029400f86322bec0368af90fce3164055837f06322bec0078fc716dd02ae18a8afd06f62bdc18c8afb071202ac4f44389862a2bf41bd83190a462bea18ac31915f60dec57b806d062a297435e8d0b18b10dee1bd8afd06322bec1c489e90d4601b41b7831514ba2be43f3878111920e4c787847886f70c641bd8afa87130e140364319871201b60368afb06320cf44f4431980da2bec57c831900da2bec29286b5151e0adc18a8a5d04820dc43578af3283220049ea8a2503ba208c447834128711496036878f15f501b618a8a5d00da14942a389e906f62bf42cd8ab08a8f)) (q (ReplayFast.packedGroup 6 0x1cc1138f0880db0dfc0a88e1b1d62170c9518eaa80bb05dc028c18f1bcd009e5c4800d804e386c0068eb329a606840ca8ea51bce0a5c0534027801a3acc0288eaf004e017475585b900da05c4051848b091e3aa4682850901be412c2b087a9115a175ca6a40a380da05c46f380511d5e0174755842b001a3acc2dc817d1d62324c23380d5205a4b6a036c0511d5e352c09e805d1d5610ac0068eb30b72009c272852b10ba1f1c0368de702e64cec6498d0526463ac2036ceaf1a961394755842b1d6616e495e405d806a009c27280511d5e051c0068eb100ba379c0b890b51a9605cc018813d192601b4111846b1d4e10e4918406d8b62117408e84b9042a4cec0028d05263e03243e4891705fa3a9c2178421079e0fd475a8ea90c92104a02ec00d1d66009c758815b1ef21514036405584323992028ceb1001a3acc028926d1bce151493381030ab601b2028c0510baa3aac2d88147001a3acc27285330a023aa420f848b00aa012c00180db00ba03940548ba9047a399475a86d50c2212d4869840a80ab003475980510b62175475584e50a023aa402e80551d4a05cc0d68de680ab3a2c2808ea900a214cc2728eb10baa3aac2d88147001a3acc60d81131a9604ec02e8173015201546f3405d9d62209c6494055842a306c0898d4b00620034759848b1e7e3a9c02a80db019e39dc14b8d0480ab107c02387af27de20d422e840524f101460288c1b0af901460978c9300a2062c0288d4b004e048c2808ea9028e0034759933b1a0a12440da8ea526560cb45548e8b1a6604ec8dd886480a3306c0894027828e049c9368de7001a3acc00f92ff2995003602a80fb1d1604fc6f3800d0ba213fc92792c11a9604ec83b8ea9008e4b247558051004e04bc64940519d16086c11282290442399473b8eb5064a3942013c0bb0a723a9a006c055001a009c64980d500b9009e006802700a23aa2013c055028e469c96a8d05004e033c149405180a23a9c02a80fb1d1604fc0be8de71a963abc75881431e7e017602e8eaa80a3015407d8e8b027e00340be8de71a9603dc75780511cee4d6c3ef8851028e01747558d85019e0f8c6828eb5087a351202ec5d3006901466a5805100ba38dc682806593c24bfa006ceaf00aa0034649817d027e379c6a580f701f63a2c0a180651d52011c21087bf044a08840a28e771ca23a9c06b8d8c80cb04fc6f380f700aa039407d8e8b0286051c8d383e7000a1efc10a8229174a3ad2006c0fb1d163abc0a1813f1bce01540a3800d1d5214341f392d525c6009c0798d4b23623aac26584651d4e18240a287be801b03ec7458eaf02861084017804700ca3fc43ee813f1bce01540a391b31a964b8c272800c80cb04fc6f3808701f63a2c02a8147044a08a40a28e771d6a023c0358eaa801b3ac47578421008e028c0178e8b02862e0417e800d22be1f242d88d851d4e53c494f80ed1e52019411b8072827f03ec745805524da4b2c0b884e50a1a34ac754817319264cec6828085019204fc01a8eb11d5e3aac6c28467091a277a09fceaf0842011c6a580311d1634ac2d885d305fa3aac0a2808e81f7306c3dd408f9cc23a9a02ac0fb1c36108c0c88ea901f6386c0658e8b027e064c75783e7052a431464091a725c63a9c7558c93011e01540f1429583223aa40c98eaf07ce386c07d80cb000a4b8c047419383223aa421a80fb264e4b020c8ce1b0a0e4b2c6f382951d1606440c98d051d4a0a5c296c3bf00050a5628392cb1bce386c07d82948a0f03ec9718eaf0842386c02380fb0196023c211c7651bce0a560c988291d49023e6a5808f1d5d051674582210289023e70d80311d160efc73b8141011e3a2c10d8e65052221020a2c2951ca103ee07d84ff1d5e14347548e1b028a170475841459a963abc2108e1b028213942c540cb81a2032c64991a71a0903ee0a280fb0a0e306c19e812487cf10ac1e78293a3623aaa031c13709da3a9c75a8423005e010c3148e770a5a0f9c502882b106620d434e86110c72399414980628a5b010c75a8ea709da04dc3148e770a3e0f2c211802f0c6620d442d852d29e218fc3d780d10bfe386a319c6291cee108c017869d0c2218c43198e6522be0a4e14980c91a0918a6211802f01a6089c3dc87af22be1f0c41a83e70c621a722ffc1371d4e46742d885ff2611189e0d38eb28c1f0a8473242959d16306c10d82250452399473b82951d69182602390c51d5118064608d048bf705c40d38de6891b123499d8d048a4f17ec29343cf8842109c75483cf1d4d0c960088c1b0c12180474582911d4a0c9438c86ef1bce06946d24325864a1872304c0fb01fa0a4c14887628c030d0400f8027099117fe2358eb08b9704f4018842b2429132e26591b28b8f08dc300934d236909be341826f12350a568da8027052916862e988c083af0f3c30c8475260e187c0eb905f0ced162e295929310b915f60088216894b12945b742e18ea60b8433145478e422a941d5452587322efa28bc6bb247d065e63a8c61032e320a25dc4e100550e4e1c9824106e21a921d1c81f09750596462851704a2458c36583a308aa0594a80802a8a471634ac94383871a0e0a279c57b0b0a293a25bc0eb27ce177a250d48d0e32061a15aca6709420ad427288ad0da254d42918a13023613cc53e80010a4a12dc53c859f0bb5) (q (ReplayFast.packedGroup 6 0xce0198fd504fe4e840f48721022205c40b4805304ea16f2019cb59003b092c92a827f05d20dac1b38c7f1faa53ec6b28d39003a04ec19087512606441c2ed816d006504ee12582e906ce31fc0db831d027d00767ea824b29f6495413f82e906d60d9c6818c7f1aca1dd40a0813b220e054c18e801103d20be438c814302da05a45da802b205e0f5c2fb8efd194a3b5400e8b5a828709fc0f48fd5049653ec6b2925517de194c0b6816900a640bc28585f7193232b42578aaa8277092c6b294fb18fe4cf409d403383be00ca09dd30302750506190813fa606441c09dc3530bb6133c559413998fe0d4a09bcdc91c8a22e40cc82971d8504ce17f830705aa4c0a097c6ab0876110c72d41279af231ac6be8d870be235c2092c661164d048e9fd8360822f3264111411382da16bc824836520ce1502085c6ad050d040e0a0902482030eec00640fb8bc63422079d27907e210e42eb40e9803e00943aa865681b30c9c5b440d784820dd42bd81631e8a2f3c1ae886f0dfe234c3c340cb9e8a23247e78bce819315942bb854914a902ee1cc915d10de088c82186a10dfa1c0c89640a98632272a053d22d29421bd2051c0110e26363a04bcd3b1da2107476e408f89be0f6a041c6a1089614fa039c0e908b501b635883ee80d716441f240698cfa09ba031c38500d1018638f824c80bb1dc41184055828e1bc2028c00700d6175a018ce8d1d821d6c763402d9b5637ac0d38ec4804f049409584dd02022212006c02d001a032c70d400d805a00346d280271a0a03240d1805d1925009e99d91a7004e062a016c051005a3614018800d043e01547548433005a16c407684c708ba00c4682800d1b4a009c6a580f50262042c0d187dd1bce1f2c98f807280ab00c401685b100a23abc0068da5004e352c07a8131008610843df80a701da015475380511d5e00346d284ed0842009c6a580f5026246bc8fd809708ba18fca8b8eb480ab10e40364031805a16c40288eaf183600c420d842b11823aaa018c02d00a2015475480611d5641b406f80511d5e00346d280271a964bfc8d380230106324c0478063006201b610a814502a600fa018c03126c64c42031c0df23d600b2030c0511d5e00346d285b11836469c4608c93087211040314055805a16c460d80550866230202ac02d00a23612016c02d00a23abc0068da5004e352c07a8131183640fc085842b084e10bc21083cf0fae3aac7538eb51d5211d43f08619165e0c2c0eb8e65061e0c347528e8b1246178410f402d80a23abc0068da5004e352c07a8131008613942768ea902161f7402a92b3005901560068da5004e352c07a813102161f7c42887dd1072014475784ed1d523a4c2728c1b00c214c402a8e1b00da3a2ca788225043610dc73b8e651ec6184c14586e080db018410a815300da3ad411386411cee03ac8ce84310ba63a9c75582711d6101b60a9800d1b4a009c6a580f50262178421b8eab082202a46828c9304da3ac202ac1bd001a369402a821e80a301b470d80cb001a36940138d4b0086087c0cc8ea5052e000c0518d8100da386c0068da5031e379c0288eab03363acc20f84251d5207f475340a38432183a036c06d001a36942e88eb32962069c99d8de680e705cc649406d80da3acc0068da516564bac036800d296101b6036807301464bac68280271a9600346d2914b23c2000c07282b31e26324a051c0a3014f003410f40a380da386c0068da500ab066402a8ea480db01cc0368eab001a36940138d4b01ea04c402187bf083e1c04754407380da3aac06c82ab1c3501b621f806d1bce00346d28c1b03461802036cbef00a300349ae821e804f009c053802700a23aac076814d001a36940d393151d650146013800d1b4a02ec6f3805101be068c682405180a2341405d8de7001a068c6d2405180a202ec6f3849d00da009c03985d102fa1dfc6498ea708fe326404380d5084a4bd454687c7004e17440be8c93005e05340068da50086045c3dc8215201a249401f8003088637ba039c00d01ad01460288eaf0856324c06a8eb108ce02ec6f392db001a3694021802f026e1f243de8de7001a36940d18d05001a36946f38055034a3a9202ac29705420154001406d804e05c40068da51bce189c6f380731d4e03cc7578427001a369409b84e5004e028c2d8852b00a2217464987c700d9028e0518de681e703cc29980790272009a079c02702e2379c0068da5034e20ec7594073804e00346d2807302e2379c07985d10c4d03ce4218073801a01cc06bceb3004e17ec6d240bb82e2009a053c1711bcd028e013814d001a36940d192e91a0901ce01381711bce0144649802f001a369475781370086068c0d28d051d4a01cc05185d300da3aac14b87c901aa0a8400180550f79028e109802680e7306c20d842b0b423aaa036c0870ba63aac9798eb080bb05cc6f3405182fa009a016d0c51d4d009e0068da51c3601440138eaf001a369470d813300863ac40bb8c9301a2066410f8ea526ba0a5c75580030856119c1df8e8b05ee39440398f82804f386c0068da500a200b4753843b004e01b40a888890a7a009c07e800d09fa1674390958b043d00b670d800d1b4a0174013806d0b9e3aac7588463084a386c065800d1b4a04cc0218c1b192600440cc821f1d4a0a5c00183bf1d160bac01682f71d6a) (ReplayFast.packedGroup 6 0x54d45664429aa6a2a2a213d53514351096a9a89fc884754d44f24421aa6a280220ed53513a91046a9a8b22881754d45184409aa6a2c42203d535163d0f96a9a8b18879754d44fa436daa6a25fa17dc0d320750b7e16f811484c7061c0a98262858f144450a81a1035a376a039cf0b1ed201cc72642bdaa6a53220dbcdfb1dfa06ac691407785aa0fec1a781b71b1e4b8c19d871b033206dc03b81c307ca1a3434094088387066469a406d96c60044358806d0c0e070a13fc74f2b3509b6714849e845b06240c68dd705f508569ae933b0bbd07de116827e810354d4136404d8d961aac77484bd280e561423e952f058a0db43448451010201340b282bd2a6a004434285df030209b4006404d8d96501c25e8acf2b0a07dc1be8897009a05dc10a41f78d96501c16386ab097a11f4040904b22821144935862d159e54bc2d886d3278a0eac51993e503ee41e475e8ebb01f63adc68487090796033c2034081958a1aac25e847d081611443659407058a54bcac280810bbe06040be9107099102063659407058e1aac25e847d0812412c562840b058a0db4567952f24d6561404084110f3a0e9c888847d0d122b3c00889271afd104636590491e6e4f94387861d0c1a4a1a204cac50d961022205c6cb280e0b141b688ad0b5d1026a0382c50b5e0db2202d53515d9081e36584fb040d100ea9a8abc87df54d42c3859916610f9ea9a829b285e47fa1f2c1710abd0f6e0b490a487471bbc9f4438386e215ec1d1405980b601640ad838287af0dc47fe43a38df20e8a1eac521225e215c6af43cf904a1e5a1dfc047008613d217ac76d0d7e090417a43a588d6088a1b5cac915850d9e1c88395056a28221b2c1c505250d861cc839115050d7e2b4804e86bb2fcc8f34105842e04149f4430d8e760c321a9c76b04990cd60a89364864f3bf477884631da90c963658b7a863317742eb8cd91c860554028430f88e2323c748430d8c6a145a17acb4f0cde229a13ad2490b3a04160828274845b06645c342118c5a18d420a408d85aa38e47838211011a08b2175d01f0f2d0ba611e93028177164c05d42e7801e0ace2c88593157d0aae28d8acd0b262b7a14ad1e3082e130437a428b87f60a1a03dc28b0b3e01ea144c71b2ab9041639282df020a0a22149c2cd072a134c2c68163228a1fa42424287852a1674a2c8fb92982492482d8287052617541d5889e852b167414a42a981be4cec815429d82ea1322145c59d05160a562ee859d275249240b5817102ea030c26a428b85161b4c2ce9245052a07242ea8f710a290a567dc905b0b3a0a2c25f42938b3a4ea426c952d0a2a29ec2eb428b8da61674922924902424ae46108fc4850f048495c85da84eb1d5417a42718c5a18ec1958a2884df1afc7c74139816e0e14873813884db25ac1b983771395094616c93a303d20c041178b86849b0b341cd84d30cda148c269835e848b0e140f78237a1ce1ae405b811d04921332115c16306e616345cf88c90f2a199c1154231969a119c80e87ce8457199440b4229889e100c2c48d1124ed08961be81710429087e0d381ab1981085616b84d483af10ac9b141d38d5603820ddc4f906790226008808882470044173866282270fec19340ed866a2d1a047c373010501ee00085da80cf08540268c9d05ae01ec37a80110eea019c1818cf103ad019e0a8936d02a214f434285dc809b085403d82d700221dd402680670d0a2b9c1bf4067809a14dc10a404da26a05a416b82150eea004403d85dd0d0a03b489a80fd009a00a4047806709c5023e10a82d70eea004403d85dd0d0a44d41288f770a8206ea026c2d704a23ddc3ba80110d0a03f4015808f08ae01342a085ae811f0b5c03d819904a21dd400886851092054437086051b2e00fc3cd81231c3e023c38d85af074a044c35681d2842b01ec0f04213852e4f0a076c2d7292a0b5c87693c300f603b40f0c5df03bf252c1bf40ed85ae0c0c076877500220a5c3428d03097d03b616b8303033203b40ebd33d260506a6389930281db0b5c181807b0bbe0f546818297097d01ee07694ab00f606a42ca85db037716bc03381ba819b03347ab40ed85ae03b426084a3033207f41b58ea308523d6a076c0ed241e3d3c0eb41d383ea2e1a03dc2d7292a01ec16b825103a60daa03dc07b05ae084c0ef81e106022e1c9fa823d2a75078610981df05ae09441b5807b26ba1b2c16b836b035200440f08d01055206640b6821484270b5c128836b00f606a40088775067a1fbc0ed821503ce084a10ac109241e2c041bf41db8eea0cf416b836b1eee11b40ed821382d2014a0efc77504a21b8c16b836b0d9619dc9ae861b036e077c5c341fd82e22dc411a830280f7094403d41e38b6e0dfa03dc2d706d601ec3ba933d170e077c08886cb0606054c9ae82a90dc60b0c3e6818c83bf4cf416b836b1eee0a440ea8f4d2a1a074c0fa41d782222d620d4c2d703520c0c0ab8307046a10220d4c15108120b5c0db815103521b2c12882a926ba43b20dbc22f04560c020d4c477033308e432f4195869e0d4401f41938656122487e419183520a720c7c47f022d05362df8ca0828b334c0d88d68803b00749d041439c0a069c6a04141848a3bf45c98ed4827f159c111401d82e6007209dcb55001d00ce2b3800e803b00745ac824b00661c741b581711a69))))) (q (q (q (ReplayFast.packedGroup 6 0x272400c86a1056a511c80488d50f2a2bac4f18729140500660398019001d01562958041844a44da00cc019008201541bb94ab13ed006602083770ece01640ad805b0b1e1b1422780670f26237c46e88db11062114403887b1f621df43bd92770aa21344385836714860ddc02a8019008227cc11f836f0d8a16c43ba87211eee0cf43a8838d11de23cc1a589c913de2cf43b08ce303720ff431c861105fa02f424d4067889e163c38182830aa1016e020837713b1016689b805480830104039800e808301540208019074204fc05d404180320154039808d001e0e849d081f3153a2c4c0ad82b3274d006600c822306ee01cc0208055011a45ac1c6800f06fe2de44fb404180aa01cc04693a106fe15a402082d707b632c43ba886900b20894844405980221c4c18e80aa80832d7c0b882be803301540578055295601cc1bb84cd06fe01543ba807310d2010419e84d10eaa0b5c008837706de00644fd8059140d006602a82d7002201cc3ba837706de21a4272804106161d5419e825b03b6016c26d84dd03ba05a401581cd03da07544f680191cde442431f863104021fec416869d1dc214143058efc80830dbc89b822500ce391415f942b008102be0e88cb0811b52ac02a407380aa0dbc9c7405580aa023416d837f00e60d6c02a837f0b0e01ce02a837f02de02041b980af00e62de42b2822314ce031c1578ce6815f0dcc16d8a6a80e70234007405582de023404082db06e60dbc02a818b00e604e411182e7015d01ce1b7837305b60204046816f00e60152057c0af14cd01ce0c5834100e604740748222823b07bc5b180b7023a143461440e99d92299c10788cf10f61a845358fc10e723c6420a40af8d42339c535407383de3b0c8c0831d1be601cc2d785f71df901ce9d18b630392064c0f784a305aa00440578073188e4f4c2828a630ca6325a057c53303de03a45da8515046e02bc8de8433022d062e0088211016e439c09c8c7f048a07fc087868903161c6419087550b5e17dc7624055811a02041b781b700aa02c410882bf9c163912058c0c70d7202dc05883e0836f0234040836f00060ee474e942f0421015616d836f16a205bc046808100220afc1088ec3188e0eac14b82d51b1e05c40db80550b910afe1b78b51057e08da108c13f001d083e399800e82df0dcc76483ad075e020416d836f278a2d8c1078003072a4f1416182c102de1a54108830d081a105421b8730841f0e64541416f873229fa046c37302de3b241d683af071a1dcc04082db00220dcc1b793c5011a298c216839906c229fc34a830c82df2ad4040854905b60dcc3958a6b02de121c1bf94850516088c52d90851f1a083a243c7390e5629342438583044644b406382af8d3629820b7c0810a921b4c1b7816f06fe529c1af416f85b60dcc53580810a920a2c52d820f11be237444a887b02de2984195862d0c8e298c4668a4c841f3e7c526416f86e602042a4828b05b629ac1b7816f141a0d0c1d585390a6105be39c877305aa083c5e084eb0682043c0b78722841f1ab43b9862d0c62298c3638e390ea6538426f84e10c4a083c2fa82af0c4115261b98a65156a020416d837314d625e4206942714c1044e3b98b63022514e6506811b14b5018626e804900c114662b2800e85b7020428c822306de1ae405b82490ee21b442fe82db021e063445684d48a4f1bd429386f2843f05f40c08d8e828b330c10f8144873f41841cf866886cf1c1c3818f16849b112c49a41d39f621ec4262405d849a22b44f586d10ee214e402e81d3280d017602e89eb0a3622b41b3405d849a27ac456908b16d615242618539018a424400f805d025a174c62d405d915a09344f5854909862dac3688539018a008c8d38c951d861c3c2ef805d038e36ac2f78a9f19460fdc75b4549915a422c5b585d12222365c2a4909118b515264f588ad0a71127e7638dcf034a37fa126c9eb0a3622b4845859f1e6e2dac29c824d00020854007849f14ce298c31a8a26893f058c6f5839b145628bc50e8ba71445093624f8737145a101c88f8af714ca0934574453996d614e4289871d0a8305d40b884d489df134ca0d44178bae13bc26084168a7f4cec84982ce8a27144c0c84369844a0da229cc19122de1d8a298ce8d24b636aa295c37d00cd146e38e94a88a330dcc15a42dd8e72233c46e90d10f2909d613a8286853354bc16e41d185320742277c4ef1b8236d46e344ef8a323bd42778eda8a3336d488245178a2e072479d451782fa21248f085d5031d035e2b280d6802f06c400b45118886055c01f43638ab20d8a12ac37d04a9143617895368977045416c81e923960c1c4ce855c89731dcc25d8008892f0084012849688db12e48c9846c8883154c1e842bd857a273c1bb8440857b0dcc15e4125aa6a0492155d5350555090ea9a82428a1754d43304509aa6a4162283d5350a311406a9a8f5c89fb54d46ee428faa6a0a3a27cd5351bc513d6a9a8aa288f754d423d427baa6a09ea267d53514910a6ea9a829a899b54d48ff44c7aa6a465225cd53513f1127ea9a9050892354d44d2448daa6a260a245d53514251216a9a899888fb54d452c4477aa6a2b7223ad535150111c6a9a89ac88db54d45384465aa6a29d222dd535164d115ea9a8a38888354d453c443faa6a2b42218d535167510bea9a8ade8857) (ReplayFast.packedGroup 6 0x3b0c02180eb06de3d3c554829b1d1a2d446d5845d18c6562c3ee80c11a110286050804302e2019c6a68173192a3b0c07580190a8604543178ec1027a0f1c08683710fba1f7c3e5881d169a15bc2b68ebd08ba16c41cb40a182e2019c1b78029004212cc0f4808080cf0dbc9e140438006010c64a826106de0ec47128019014201740668ec50556019c145842f0b2e10c2066c5b10ba63b0c1188ebc8143000c0218c9501a600bc098836f076238940038ec102a63d3c6c980df1d7a001468480cd0f921f143e387d101b646ac07d81330b96075c6a680a11b5504ce60f822704323b1c73380110c3e478c0ec850481b7342475e813106de0ec471280071d82006476285b9091e10fa021c13106de0ec4712815304be00441b783b11c4a04c400180190b6203940038ec102a6307c0be8d4d02e604f47618deb236603dc3ef881d026615c4762890d0ba636ac75e804301b6118c9638eb7044e122424f41338b6615142b64131853e3a32097c01922d103be25684a9085102fe239940480cb37f40d28dcc8083034c7b3401d9d8a349c0d78dcc800f443c0e4812f0082175400380bf047214cc21d8517026609cc0c74007a21e175402091ef02aa07240c98007025e05342e881bd1c9a472400e851700ca01fc21d84bb026603bc09c81410f1a35040d984ae81df04c415240658392128c5d4949f18fd00760208155221e07240c991c90baa14cc0ca815c800f443c09780410baa3934123800724324724020812f221e00740a6800707560c7c18e81c90ba20d3c0ca84bb0a6610ec28b8d4f00ca03ba0a0c54b028103be28b815503921e6c2e885d50bee03ba003d10f003a05341d5831f063a072402085d10baa001c05f82970a6610ec21a85171a9e03bc9d181150bed00760978041221e174400e80eb017e51d48bd414d825e443c9e085170082174445a8239046a4d543d0871d060d04be1c28041808208d488382f1267a0104178804b81020032020d10f025e14cc02081c903290106887853300961754174814d02ba4f0402083aa82bb01741b493c50f1a11ba097c15f221e072409783170baa28ec0ca82e30876045a097d10f0baa057c0ae80eb017e08e4164812f05aa03ac05f843b221e175451d811682bb057c1a7910f02ba3274251415da21e01740af8517026617442ea81bd02de110c21d818105c64eec08a85f702b905be251910e82bf05546b9415d895e05020a6c2e90de904c6153900b293e0a147b6802125fd03be7388d271b9a35547808cad1de23b8c10e813101dd052600c89c906e2122a09cc149045e4c5a090c4fd06fd047600c81c518f503a63469526817b05d4006408d96de002a036c0190019019e284828b0555017e144922e808b093c12984b88017017c02d808d001607141bf828b13b607041cc8543003223bc47989e70e864f644ec82eb11ba236c43d87b113e61b1439587610ebe139c78a8227008a21dc2b5405f80b6023400581c506fe0a2c4ed8399003227cc3958bd3068645844e488db0f621e5478a8e890d2227c418a948300da114c0bd85a4801702341cc805b0ee60064005805f00ce02f41e180a9815227ca05ec08d07320064410881f0f623c3c78f95890b0e2772033c08d00b613644f393d911ba21541cc801900be0dfc2c3874309a2238c3da8e17078623843d983cf11e600344f9853723ba019c86a91f30b9a13c40c0841f1b32053202fc08d0732016c2a180190b620a2c05e84d111de23cc4f389f327b21cac5e988db13e23c843d8947f0f2a3c544e5878300be199c33283150ad605740af835705a22b1443989d90f560f741ff83cc817b002c046839900b61dcc00c89f32b2e02a6552834a80bf279c4e585990671002e046839900b6006438d873700160a2c4ed805f1e5a1e5c46d87b1015251fc4e540a993e6006478a838880bf056c0b6880f1395002e057808d0152006402d800d0e361c3c04683990ee60c2c3aa83b502f205ec0ba8d3d076638946418713065e0ca46978e1518fa38246c4810d04361f5c3e091c30406002c02f82fb234102be00c80aa811b016c02c89f680b7003c02d808d13ed02ae1be800c811b0e6400c808d13e22f4c4f9408d8b260e6400c8f23139601cc369808d0ace013c4f984bd0e56464416e887b0d561b2c0b28f811391023600c88bd13b101ce1bf805b001e133400c857b03a6236c45d89f680b7006402d808d099a02ac039837f0792272a039c0af13920dfc02d80190af601cc3da9489068627ca057c05b003211341bf857303a622047fa89d923ba00642268573038a31ec0b2837a815752ac02d80ab0d2a17ac4e540ab803227441e489fe811b016c04694ab13e2272c03589d8811b016c8a08a4300ba0e34a5589cb13ce08ac4f9407390e2235426240678e721cac00c86a12026234c3d988c91e1e233c43d85690afe555c7ee85210ded016e0078059915a428402c89c900ce01cc0e294f300b61604724407380ce428402c85b100e613643a6950305523de40b381211ac200ac8cb851d086a452c106841280cf019c2d180739392428402c85b1221a016c4e491dd14a1019e00885a3139201643b880670f3a12ac2d181c51b12046c4f34067939241ec02c405b939a0e7457540598da20dfc7ed84010b3e12c47cd80291e06437c0ad853b0c2a106487182231e06)) (q (ReplayFast.packedGroup 6 0x155c0f088b9297a17043b8838505da048c00481591a4a0ab46d091dc818306ec08685a3034e15540d585570ee21a5c5b481e1001a4d7411780c1297906ae0b681a7a956069a08ec4fd1bf204741db41a7821a168c0ea877103561e8ca59871b034e45bc3b180e10abd069e1bf81d5296604342d181a70bce316a0d5c1ab03e604343ce810d0882157a0f9c10d0b4615cc0dd81d50ee2154c456822f050206e481781f3037a0e5c0fc8121080a3b4477b8eeb14a2118c21341f986fe07e41af8ef683f30dfc6fc83b7018231ea0f9c10d115a2e3c0dd837f0b4637dc27c83de835707540d541a7834e35fa0d5c1cd03f1069e0d3810d0b4622b40fd8cfd0255069e0dd894a821b3c0c0868617021a069c7d6837f037606ac2f2812b19fa16d20d5c10d034e0dfc0dd855d20b616d20d3c10d0376156c2ae8fad1ef2138422c926706fe4bfc0a284f9034e359c66881b11be9069e0d38dc3035632fa0d3c1a3034e346a086c1f30431005e00b810c83ef006420241f3822a093c0f9932103ee46748838925063a28820fbc1f302d605d40b893a9099107ce1bf85b7037714dc26c874d07a24cd429b41ad830a09dca0240e18cf603840ae404580220a6411e82c107da011206ac72b161d019601780d508ce4b6c3e39212805b00b403281ad03750666233819883c71d3c10741bb9ad637aa0dac14b002206ec10b833112c5066609e84ca82bb416c15f40fb81f60174178862d071a09b43b881cd074e294c223845125f205740b4c00f01022d54513850101f2002a0aec74b186903e60b182410df2205c46484d3080a2dbc575401781f2005c65b819f1af5050e0cc81ce821b078c56940ad881e16ba038c143095d01060388041016e088a020c24b07023ddc172810d265609641aa800d02ba206c3e588190fb601c49d08041052e02b499e8224808300346d18003008231a49978c74821b09641aa8381001a057440d87cb00e24e840b482d728ba092c7bb82e50b7605c40bb933d156e02b414b8d34815b3bec056819680e34e8416b81f304960e047bb82e528ea2adc1128071036a1174286810d2942523c0f0410d99320ae49ae8aca80e34e84172838128ea08941258f7705ae2adc1aa825902ee2d7c038823526062b94006815d10321f6c08691a70109078e4b88cdc837700440dd8216836b0e140fb41a189ae32d49348d78820b076c15140ff81fe1c5408281e281f3005c0d081b5195d032e2bd80cb0ce103d607a84ed0b7e03e218bc557045d0c567d38798861b3e1c22b43078d4214a2027c527009d0c06295804e85fb105c027405580aa013a0a6c14d009d09fe13f804e809b0134027416582ca013a136c26d009d0a5614a804e85f70c64027410b8216013a053c0a7009d03ee07d804e85ef17a402742f1aa72013a175d483009d0ba6ac2804e81a71b4c06942e7a90a013a171c325009d0b762f7804e85b7393402742d38906013a168c6e1009d0b26596804e858b3ba402742c39c86013a02bc057009d0b06553804e857f336402742b38da613d2157d529009d0ab627d804e8553327402742a7a7a2013a152c6d305590a7e261804e85333214027428f918a013a144c6d31ee10a1e7b4804e850b3c2c0274283958a013a139d407009d09868ed804e84b7202c0274255aac6013a129d141009d0936aa4804e848f2a7c027423faa66013a0fdc1fb009d08f6169804e847354340274237a95e013a118c6d3285508be391804e845349ac02741098212013a113c6e3009d08768cd804e84333f2c027420f9fc2013a106c651009d081e326804e8407192c02742018dd6013a0fec6e9009d07a6373804e83b71b9402741d98dbe013a0ebc6cb009d0756364804e83a31ab402741cd8d56013a0dcc6a7009d06de369865483670b0c02741a5897a013a0c9c6d30ca5063e162804e831b1304027418b8de6013a0b7c6ed009d059e37a804e82bf228476c415d80320de20aac0190791054e2c785a8811f0e4404740d1849e034200bc1b3002d053e2b1824c829b01fc10341418d8608a209cc17503f904ce2ab8ba0826305b412a40698d1601a207dc6c9280d03ae00c879481b708f428840d3896e0b22068c0212a01016e0b183910ead013e0278b212956013c59080d101a6101c532839107920dfc02d955f15d2445c1158b1c80b7036c027c0d30b26150c20380191e46299405d804f01d60a3c1bf83a100b6129458e40eb880e034c00c88bd157102ee22e85670175037e35881ed0531034e2038b1d01be034c57480eb071e2992075d47f001d037e00780d329e6101c185828706fe0064590833f1639034e069800f07f628b2069ca2d01a6036e4568b2081a72ba42038019163a00342cc84a5070a27c2068c019080d0336033800c8183140c1bf40a5a1322bba050c2d7060102166668d3c80cf0dbc0508e2507763a34042817700ce0294a4680ff018102960b380a50183469c31e408581420dbc042818c814b044c85440858142389464a80d107763a340088043021e0bdc72993cf018201e48488d09010a02943e487f12406399c191863c8183053c11c8e25183e2914684819f16ee3b12050c36f008605c463c8d4d02e632547618019014216c425180c10446119c2358ebd08723ada060cec308ba0b8c760813d20420432050c0a102e2019c6a68173192a) (ReplayFast.packedGroup 6 0x15ec0b18403089e02242a8822310e20ea4781900901a2169c1eb80610795023e1bf8059003605540074059808a006c578837f057608142d1805909fa39048078eeb115a09ea02cc04500da0bbc1c280588037006c0228af129560dfc15d82050b46372c720900f1dd612a44568a0a8037006c1d3808f06fe13cc0498a668037006c533837f011e006c27980938a3204bc4648fcf001e283452684e90d2d006e28d801b0f49023ea5583c68113158c12b814e810712c42cf81750bb501a614d93131ddd01962c6816309a61cf4166835302360e6c8a2880510a60c4a02fc01f00120144007805f00ba100c227838d080a1cf4291886b100e2154456840b059a444c1a9875916e9017e028800906fe003c202857502420004a5c4051801e007c004806b00a201741c68aaf09a608aa004d3c1001e01441bf805f05361d343b886d1115a0e0c26686b708a211541c2800904a2018202fc4a90af6058c3db85f280a30dfc0aa8402803f014400f93c11609007ea558a6708221dc4007801f0da2046455d80d520c90146028841100b700641c2800c80a31044028800a803f058c2b2801f01950146208805100b652ac533405b95d6163406b837504822c1402e838d09de2aea028c9fb295629cc20888ad146e1f9ca37401f86ea27ca009d4ab003e071c009817f02e2014402d80450ee2096c00782230102379415a405b84a60b1407d4051803e004c0be81c9038e06f4129804503aa003c0118223006610141e38293006f22b42054023834a0b741234013915a007c0e381d5039201442e982dd00ba008c14b85d10f3a15cc12993f522de0b6c0c7805b1b6e06042e4805d05b60a5c0ea82dd27ea063c6db836f055a0a34148838d04a601143b88fa1002618b403482d1088e05a2009c2db08363644a12825301f601741c685b1008a1dc40098eed0446003c05482b508be03e2009c03700be37fc6b78d371be21d6c009405f80ca017c0d183e31b9d0196655819918c100de04180371a3a33cc62e8cbf026a019201bc1a318e200dc6d9408399a237b401b8c7680bf218441c885d0f8e033c0d1932318de12d202dc01f00a2174c16d81c9038e008c9fa81d505ba011463281751f6a0bfa028c023003e071c129804503aa083c0f180510e3a08a40c782ad0212175c21d810d00ba0a5c8b7814509aa0604111813b07b1008e011801f03aa09cc129804500b6059c24e85d321be0844202800f07ca017c0a0840280bf058c15a84ce80b70754139801f0392071c034862d008a008c129809e804722b400f81c703920754139802300b6174c0b3805f00d3081c101803e80bf0754139805b04a645bc2b9829500be360c546405f84a6011415a829522de017c6c1840480bf023c007405b84a6011486f81e322de0bf45468aaf03ee101457082b50d42164402d402384a62fbc97d8166803f017c0418089030a469c0c3805d0f3a094c02281d50ee2024c114801f04ee039c0d68069123600440118095044e06e42ef83a307e611a4111401f8452059c15780b90046007c2718ad71afd024e02f80830112061c0c291a700ba1e74129804503aa1dc4316809304e6027413e82a720d206347b18d7f025a0cb431587f5013f003c09f8500813b1dc40ea805d00be020c0448093030a469c3ce82530022027403a89631afd027600882731236076c2ef83a31afd024e0c2827703d2039c48d8093051a02fc02640898106094c9718d7f011201741298771052e04142ef815101810226041805d00be1e7412980450ee202748d382970312059c044930d021e4f7a04ec25325c635fc041c05f008a020c0bb809f0bbe1dc41308d47026601740bc83e1013a089c129879d0ee208b469a408380be0114129809f04c2056c02e879d0ae60e343b8801109420dbc6eb86630596088c15a8359102a21bc007844b010649dc202409f808a017402f879d03aa1dc42e7809f01b603cc64c80f081e7351c8d4821d102503c604f82e90445036e02f809f008a351c2e781d5045205bc0dc83f303aa08a408b409f813e017c02e879d008a1dc40bd80110941027e02f804518ca05dc02e817907c2027c1698d470ee207543c581b907e607442e780fd2b16094c962879d01b60b247da8dd7045a1a5c078827902020c3a078ca8d1596049c08d81490019036e02f85cf02ce03c406d8d3480bf094c02281e30bb6444402f80f301fa562c25f40f383c6176c02f8253222201742f28151052e0306154853c80bf094c0f185db222208fc02e877100be179414b815d045e50b202fc1e304a6176c8888b410bb901160ea8771008a0174917805f04a6167c13f870f0e3a1c6c09185db1b16365c0d484b122224ea407985dd21220cd41b1879f0606088c0bd80c082470754022922f0e3a09fc2a084b0821b05d426a40c188d6013e7ec8b330336067c62a40458182069c0ba817103aa011445687a30e3a1352022c0c1021a01148ce81a702ea05c42ab81d50ee20bfc13481b914a5011606081a7021a05d40b5932102e215542d181d503560c0c26482ff0e3a0b640918db7008a013c92e8aad072d06ae4aa8f4e808b01146db41238182069c0ba81730509030608681a70b4606ec0ea81e126ba0304a598512818304340d385a30aaa1dc43ce8ad7021a1e740d381bb03c24d741bf85a30aaa03040bd817902d6))) (q (q (ReplayFast.packedGroup 6 0x20841e281c1037e0f0445386950d7e01ac13784a70636180c2b5406988b6002c00c8695044602bc5358abf0722112417a40218eaa0a2c00883a1004209144ad810f16c901965788e2480430e145b181ef03fd005e2b980070a0d0006034931300d20194010801700020484775406580ca003a034c06500c2003a032c02104460ad401b840500ca1042010c2230042018400482b48043423c2d1802100d101c61ca8d5f07aa0d0c42c86ff1012444a030c59f000d011e3b886d10d6d00a601484968063177496585de804303bc1594017802e530c1bf8031008a000424e80170042252c0c0847f0b8a2c5c1e94021808a00c401085550002127400b894b0e4a011c088817d039611fc2e2807907a5011e13183028063127400b90f91e5a00c40ba817302e217149908697220e36da01cd321039d00c624e80450002077a010c01721c6005c24e871b1f5a0dfc2fc817323be1e8200bc04508f20dfa002c017008e0014a3f8021000e16743b980130b6201842ef807100ee00441c2890d0072355c2aa853b1df60d1c56b8e39066649741cc82cf1cce389464a8e8d1d823aec713821b005e00c40814077a5c6061c089853a80e301842ef804728fe004c6bf863d075601c40bc811100ee0422038c047000e51fc31e801300c2177c2ce829f031a35fc03883ab0ee606540b085550a8e0cbc3d3821b1c72497469f8efb000a02145a38c33200a042404b81f1294101c6003877300f5018602380070b3a1dcc2e78d9700e235fc45c8dd500c201ee18b8090808f005c003859d008e173c6cb807b00e242441c54047802e1dcc0708215045e011a03dc017000e469c2ce8d8b1b2e0aa4848953f007d01c60a5853d266e110c161406f9a16002a010c021050e001c00b80470aaa004c010947f164a00442ce877300de4b143b28347042a427c018819d216d01be0038017008e1554009802128fe2c94008877300de085431e94bd1c960eac3ad871302c101be0108017008e001c2ce85cf1b2e059c8488091026e3754030c19708ce088a023d47f0ee6004c01c8d7f18b6037407083ab031206142af82a105aa0bcc6a84039a8fe0044003859d0ee6004c9718185234e06441d581b50652075c19685df0aa60a040fe861a804318b4003859d0026008428f8aef0446116c3508b25004b1cf43ae90ab01d5008601085df053e127410081db03b218b401080070b3a167c2b9877304462afc22d8aef0892124c58d8239164a17b4053873d0446116c350801901d60034467838510f6246c3af852d05710086010816d000e16742e985d1004205cc0b88117218a1554936933b0b3e1dcc0ba802501460eaa012cbdd004a0d1401c8dbf035e346201cc46718d2328464d80f518e900966a68dab1d823aec07a8ebc8043001c2e9859d0ee6008403081c7004a036400385d300420184012938f022e469c3b180070b3e0eac01084a300c2001c2e98077004b060408b402180f201f40128021002e001c2e9859d0b3e51fc0378fed032643f401c8003008e32645ef40478302012a012c02100fa01e400385d10ba616742cf8445002251fc0128047171a3fb4037c34d278a3adc75e8ec308c6088a023c0070b3a167c3b9855f20963c145f28762804b1dcc93392bb266e04ac1708f048043001c01083eb087a1674862807f00fa005c2e885d30ee6150c2d88025271e003406c940d01a6000c6a08ecb02be13b42364025883601fc03c817f030200941c28b5c804b329c6a98dd31c0a000c46380f7010e3b2c0af8875027a011c2338be30f7d005e00385d3002e00949c780410392071c0c081170042018421e816726c20b72030d0e127e2157a012c025000e174c0e481c703ae0b72012c017000e174c010811703020b6c0254021a7ee40bc2af4017800e05cc2e98117000e005c0ba81710ba6008401284a307f2083463c8166804b00a403f83eb03ea05d46db8b7105aa441a010c0070ba60b6a00bc00702e6174c00b83f1087a0fdc03c807d05ee059c16e806f02ea4d840f5810a802f001c0b985d3022d001e1458025002e045401092ff038e001c03085d6800f4ea40388025002e045401089b5000e145c17d829d0ab901c6012801705d605cc7d64061829a0422012c131002e018408a8021275207243b9807b054a001c01283ab27760a2c9e681e703da06d428b938916ba064c264817500e1009600b8007022a008497f8025038e007487f92671eea0b7c19b85330412128a03dc017022a008497f8025038e07242eb807b003a499c7ba92450512496203dc115002e01841d5820b2776008497f93cd03ce073c074855d010202f2030c017022a004c7ed93c109620004041956b02e600341248080809f38346788166803b00745608d09036236aa00bc28b022a00840308017009e031403c80e30a7a176202cc3ab00f6004a027c061097d005e08885db2752045401080c300ea03142f2816d0f3e005c03e815706060c1402c817b0af207b41d5804f06760fd438d836321c60e92030c115004a4fa42ed40518c5a0cac23d4037806e006c009806d00b2007c39588ad2782000403081bd0bbe12740098695003e03ac468887d00da52ac1c2800b00a209bc5054061802601b402e838d17360e1400540598026559c04182750001006e02c800f011e0dfc02c801b08161a5c02f81d509a2) (ReplayFast.packedGroup 6 0x4c0b98031008101960098001034a07341714063802600043b9828b05d63cb40c181810e3604a41d1826080c30004002801280af006402b404980020124009405f89a21a3c0234017802e00a4111844b091a10441b6840307961ce4362858f161a0e4c46f88dd11b60f1c422880710f63ec416b837d267a102c87684990686056c0a992770dfa1c2c188405d878e0f5c1e5405b8052535c39c841080af3c8c5334009a28e50a40044053805245847e68476809f000402a403f80020b5429a8533032a00fc027818302fa070a028c5b10025012e0008254809300ac12640478a86131c2024041a34e05ec0d040178026000400b82c50445005e02381c70002005c02083850066012401e4047802e011c1118033000201041c2803d16c601260f7810905b5011e02083850161005e00980170002001200bc00105cd000e0018016808b000c05640438006029201ec003024900ee00182aa8073000c3224037800617b201ac003146500be0018b36805b000c1d5402b800616ba014c00308b5009e0018b34803f000c592401d800629aa00dc00315dd00569b0816e8027000c00980150b5a51fc1fd83ab278a006c00e801f02ea033200fc0030b5a4d043b1850f08810076001877300024cec07093408037000c00a85ad002651fc1fd93c50756019200ac013002a006c7bc8003002a004c00d910f29ba0dfc1b5801c803705b40ba8171022a00a402540158006004c3b98015113e12fc00d816d01fe00441a3401b8006005425f801306fe537400d8cfd029616d200dc013002a12fc44f801b0ac2007c19883d0803f000c1a6401b8ee61c5438d84d912c5005600180130ee600041bf801b052e057400a94dd04d6158438a871b09b20dac1d1801d823a3be200ac01506fd006e1bf82c7002b42449ae8e228027005400185ab0002007c009801d006a2aa402b4013800616ac305801f004e32946939321189e000400d845d039a4c7c3e487db00561a0401684811b9a004c0b881651aaa441c6318e9e805b000401a8aa9031500ae00081cd189e0a3c1718013006a120200fc0030c1616ac6278001202a4cec97f809903ae00b404d801b039a19da00dc0030c1616ac627800104460e5c778801f00360a5c0ae82e28037006c013c25f02e6051c240401f80060e5c111860b0b5600040dc81d1003e097c072832700fa4daa00fcef10446006e65284671df90056001860b0b56411c1bf401380060eac00081d7039a0dfc6a38c650f161534015810701fa028c0ba84bf05462b9a004ca0b110e2842001c015000601040008045001e007c004801300360d940388474803f0004009801f0616006a00fc003002a00040228041078e10143a6800f03a2096400981d50ee2102c2088343045e06cc0b18011070a0944031881323960f9c02982f91bc100560008013003652ac0048003078e104424a83ca80130004009837e80070004009837f2956000c55d8003149a0e7401b4003800600242c2801903a62084ab7803680130004022800e8007299c00080450a32004c2c280030fce00dc00c81c5224631ec03982370445000e0648a668003000402d8002800310440008399000600241c2800d12f2188c46f887d002a102c20482d5018e02cc11182b1007900560008003001218b413891cd00a10026020830b0a15000e00a83cb004e007c00480ab06de4cf4888800905ae4e3c0008791003e0adc0018213028616bc25f401f856e007c013836f00121dd4001933d036e08c400882d71e82084c3428143097d009e00f836f056e002400083990d7a1e440138799062a237c316887d1f1e1274001933d046200bc2ef938f0b5616d4581402f839e08cc0504027802a0024000879128fe0aaa00fc0ab00110056057800980021af400a806f0002002400f828b002a14241e586bd07321e6447187b511b63c8446e885511be21f43ff830903ca1c2c38283bf0909007e00083990f22007c1d58027057a010c0e280391c49009e00f8001002a1af401385250795009e1868420803f000400a800907321af41fd83ef0f32237c46d88e30ffe21f479087b50102007c0e2842108e2079200fc6bd0f32238c3da83c5056e0f2a00ac3c7008e1a64004800107321af400c8bd30a4a2c141458ec91d9a4322004c001001200541cc846500322f4c53940158002002402386990d7a164c00a80192662299a00ac001078e002603583990d7a0adc34c8d0b00760e1c12e846106e2090440f88a5005e3c8c91583c507823e3c248808b037e07041ae4001800201a401b830b2956002402e80610022005402f801f0686011c15b8003036e08c414b802702c205d47d040478016107200ac00100d252ac025400180d200dc18594ab00120e14036800121ce1ae405b942f008e4fd41248b510091002600a8385001a002403494ab00320f1a00ac00900d200dca55839515e20f1c0058ec9173500260348015001201ae00583ca801301a41bf82bb29560e140368001008e1cd40048da8802b00dc578801480d3116c00c8069001a0e14005837d06fe0bbc535406988b6016c22d80af00d2117422d800b056e006434a806b0f0a234446488d50ffe21f479c87b514d6262c1c882411e4e0f041e289a904ce2afc0df822104de129c478406b80d2117422d800b0b6229ac4c3898b157e0adc00c839119d2)) (q (ReplayFast.packedGroup 5 0x3e0098001000a069487c800b000e15cc04684a511923ce400e945103f500360098001000a114c17581a50ee60194006803100c5000e00a80170446000c05d800e8007006c0018015002e088c3aa8033001e006401b83071192153c01c4017802e006e00a8019001a013c1c2800b001e00d42c984a500ad005e0008013034a005400c80030012003400b801b039206048ef80228037004c00081a5047e177c27f838b03ae09ca00bc013000207340d2952f02ea05ec11f85df05a611fc33c84f708a20b0c8d483bc802b0004009800300520e6400b82230076014c46d8f21004a10ac01382d50042006c00a842307ae11f418081390945009e014804f04850096012804f0079009600980290732005c111803b0006014c46d8f211f620094a07802100361194a338424804b004c22780110042006c0ad855100be017200dc0130002008400a81a500d202d401f8195043e098200bc00f00a200040148399000611742018011002e016c1a484d1078e1a3c02a4003801e004c000801b00524f6c02482230896011c00193d711b610147d885230aa20f1c0ad916300a9006e00d80490445006e00c80bb07d2006a004c01300122d8c1b7802b02a2055c5af8027004a00a429a83c7080a0e7c00740278002004c015815102ae14d400480070b9e01840e6804b008a43e42e38b46804b0004009802b004a001c2e787730032071c03a8005001a0734a9782eb08a603140bd8065032100960098001003200ac0a88157029614d428f8009038e0b545b18c31070a0774005802527b6009c395808d12ca23243168f0f04aa088c019802d02ce0ac413281d70cd605bc7c881b9071a03b2013c02500122d8c1c2800b005605440ab8b5f14ce166c55d402580122d8c01582d5001e007c0098001070a002c35181571862004400c81510a6a147c04688cf10f6010431685c7147a1d7401280270e760a6401740418002004c01b814b0a6a071c12a82230066010c01685730bb900b600985cf0d6500ae0098009038e04441a88159023e0b54618944316c601f4016802b0bb500b60008013000a0bac14181a501be05ec1e98f2c801300040098009038e0c0401e4009802600040e3802d02220064004804104c20842020c001002651fc145800505d60164a43804102510026009802d038e004c000804d00320c042ed82610ae614bc4648f0f1e720022026c001060200d2016c013038e052c0a8815716be00b462d853f0c7900560098001002a10f40264015802600040d281cd002a059a034c013000207340d2952f00220b4c23f867908a20b0c17d82bf018610f411d84a304c2061434288488063) (q (ReplayFast.packedGroup 1 0xbac22991a7266e004400580290732019400680670ec5002e0008013000651fc00281a521f20a2c005800f003e2bac1cc93d911b61ec46748ec921b1) (ReplayFast.packedGroup 0 0x40098003000e0a2c3b98009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31455 : (runProg 6 (evenMask 217) (s31455,get4 s31455 0) p31455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h64 h78 h87 h90 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31455 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z5176,Z941,Z941⟩,⟨Z1777,Z6470,Z1777,Z1777⟩,⟨Z2602,Z7398,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3759,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,(R Z5584 u124 124),Z1124,Z1124⟩,⟨Z1973,Z6790,Z1973,Z1973⟩,⟨(R u117 Z2744 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4184,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1336 90),(R (R Z5769 u42 42) u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2224,Z6992,Z2224,Z2224⟩,⟨(R u57 Z2920 57),(R (R Z7852 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4582 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1534 78),Z6082,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u15 Z2408 15),Z7197,(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5462 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z6602,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z7456,Z2658,Z2658⟩⟩,⟨⟨Z225,Z3806,Z225,Z225⟩,⟨(R u87 Z1172 87),Z5685,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2032,(R (R Z6877 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u53 Z2761 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z529,(R Z4380 u103 103),Z529,Z529⟩,⟨Z1374,(R (R Z5785 u42 42) u106 106),Z1374,Z1374⟩,⟨Z2248,(R Z7031 u110 110),Z2248,Z2248⟩,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z715 15),Z4636,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1572 15),Z6182,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2433,Z7248,Z2433,Z2433⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5522 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R (R Z6686 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,(R (R Z7482 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R Z304 u23 23),Z3863,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1211 87),(R Z5717 u103 103),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2073,(R Z6913 u110 110),Z2073,Z2073⟩,⟨(R u53 Z2817 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z5837,Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),Z7110,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4716,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6266,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2467,(R Z7283 u110 110),Z2467,Z2467⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,(R (R Z5545 u42 42) u106 106),Z1090,Z1090⟩,⟨Z1928,(R (R Z6730 u64 64) u128 128),Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z7586,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),(R (R Z5753 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6938,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2892,(R (R (R Z7829 u64 64) u110 110) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4562 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1476,Z5994,Z1476,Z1476⟩,⟨Z2347,Z7180,Z2347,Z2347⟩,(R Z3075 u64 64)⟩,⟨⟨Z877,(R Z5143 u103 103),Z877,Z877⟩,⟨Z1724,(R (R Z6346 u64 64) u128 128),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7349 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z945,Z5419,Z945,Z945⟩,⟨Z1789,(R (R Z6490 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2609,(R (R Z7422 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z181 1),Z3778,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1128,(R (R Z5660 u103 103) u124 124),Z1128,Z1128⟩,⟨Z1981,(R (R Z6828 u64 64) u128 128),Z1981,Z1981⟩,⟨(R u117 Z2749 117),Z7695,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z436,Z4324,Z436,Z436⟩,⟨(R u90 Z1340 90),(R (R Z5773 u42 42) u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2230,(R (R Z7008 u64 64) u128 128),Z2230,Z2230⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4586 u42 42) u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R (R Z6098 u64 64) u128 128),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2412,(R (R Z7201 u64 64) u128 128),Z2412,Z2412⟩,(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3623,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5467 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z6642,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2662,(R Z7464 u110 110),Z2662,Z2662⟩⟩,⟨⟨Z251,Z3828,Z251,Z251⟩,⟨(R u87 Z1178 87),(R Z5695 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2038,Z6885,Z2038,Z2038⟩,⟨(R u117 Z2781 117),(R (R Z7753 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z543,(R (R Z4384 u42 42) u106 106),Z543,Z543⟩,⟨Z1379,Z5789,Z1379,Z1379⟩,⟨Z2261,(R (R Z7036 u64 64) u128 128),Z2261,Z2261⟩,Z2946⟩,⟨⟨(R u15 Z719 15),Z4648,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u87 Z1597 87),Z6206,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2450 u79 79),Z7263,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3263⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z5530,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6702,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2696,(R (R Z7487 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1234 u96 96),(R Z5724 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2079 u103 103),Z6917,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2834 117),Z7801,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4536 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1412 32),(R Z5860 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2316,Z7132,Z2316,Z2316⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z799 78),(R (R Z5092 u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1659,Z6294,Z1659,Z1659⟩,⟨(R Z2477 u64 64),(R (R (R Z7289 u64 64) u110 110) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R (R Z5549 u42 42) u106 106),Z1103,Z1103⟩,⟨Z1941,(R (R Z6747 u64 64) u128 128),Z1941,Z1941⟩,⟨(R u53 Z2728 53),(R (R Z7617 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4132,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1316 90),(R (R Z5757 u42 42) u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2194,Z6944,Z2194,Z2194⟩,⟨Z2901,Z7834,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4566 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1496,(R (R Z6026 u64 64) u128 128),Z1496,Z1496⟩,⟨Z2362,(R Z7184 u110 110),Z2362,Z2362⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u90 Z895 90),(R (R Z5149 u42 42) u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1738 u42 42),(R (R Z6398 u64 64) u128 128),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7368,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z961 87),(R Z5428 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1813 u103 103),Z6514,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2623,Z7439,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1160 87),(R (R Z5665 u42 42) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1995,(R (R Z6838 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2753,(R Z7708 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4336,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1363,(R (R Z5777 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2235,Z7016,Z2235,Z2235⟩,(R u121 Z2931 121)⟩,⟨⟨(R u15 Z707 15),Z4596,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6122,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u15 Z2416 15),Z7229,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5471 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z6654,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,Z7471,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z263 78),Z3835,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1182,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1182,Z1182⟩,⟨Z2052,Z6905,Z2052,Z2052⟩,⟨(R u117 Z2785 117),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4416,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1386,Z5800,Z1386,Z1386⟩,⟨(R Z2268 u42 42),Z7048,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u15 Z723 15),Z4674,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1609 32),Z6222,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2454,(R (R Z7271 u64 64) u128 128),Z2454,Z2454⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5535 u103 103),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1903 117),(R (R Z6710 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2705,(R (R Z7530 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1253 57),(R Z5736 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z6927,Z2083,Z2083⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7811 u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4548 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u90 Z1423 90),Z5954,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2321,(R (R Z7157 u64 64) u128 128),Z2321,Z2321⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z823 1),Z5111,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6314,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z7298,Z2487,Z2487⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,Z5557,Z1113,Z1113⟩,⟨Z1954,Z6759,Z1954,Z1954⟩,⟨(R u53 Z2735 53),(R (R Z7631 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,(R (R Z4150 u42 42) u106 106),Z384,Z384⟩,⟨(R u90 Z1325 90),(R (R Z5761 u42 42) u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2210,Z6965,Z2210,Z2210⟩,⟨Z2908,(R (R Z7841 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4570 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1502 32),Z6042,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2374 u14 14) u42 42),Z7188,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u90 Z905 90),(R (R Z5153 u42 42) u106 106),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1760 u106 106),Z6422,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,(R (R Z7382 u64 64) u128 128),Z2576,Z2576⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3601,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R Z5444 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u103 103),(R (R Z6565 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2645,Z7450,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3797,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1164 87),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2001,(R (R Z6862 u64 64) u128 128),Z2001,Z2001⟩,⟨(R u53 Z2757 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z505 15),Z4352,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1369,(R (R Z5781 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2239,(R (R Z7026 u64 64) u128 128),Z2239,Z2239⟩,(R u121 Z2936 121)⟩,⟨⟨(R u15 Z711 15),Z4615,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6150,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u15 Z2420 15),Z7243,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z5492,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R (R Z6670 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,Z7476,Z2675,Z2675⟩⟩,⟨⟨Z277,Z3859,Z277,Z277⟩,⟨(R u32 Z1200 32),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2067,Z6909,Z2067,Z2067⟩,⟨(R u117 Z2789 117),Z7779,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4484,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,Z5813,Z1390,Z1390⟩,⟨(R Z2290 u106 106),Z7071,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u15 Z730 15),Z4688,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 Z1617 32),Z6238,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2459,(R (R Z7277 u64 64) u128 128),Z2459,Z2459⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3724,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,(R Z5540 u103 103),Z1076,Z1076⟩,⟨(R u117 Z1917 117),Z6719,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2716 u124 124),(R (R Z7566 u64 64) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5744 u103 103) u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2121 121),Z6934,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2881 u64 64),(R (R Z7822 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z595,(R (R Z4557 u42 42) u106 106),Z595,Z595⟩,⟨Z1470,Z5974,Z1470,Z1470⟩,⟨(R Z2342 u110 110),Z7173,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3068⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6330,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u110 110),Z7304,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3746,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,Z5570,Z1118,Z1118⟩,⟨Z1966,Z6781,Z1966,Z1966⟩,⟨(R u117 Z2739 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4160,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1329 90),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2219,Z6979,Z2219,Z2219⟩,⟨(R u57 Z2914 57),(R (R Z7847 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1525 u14 14) u26 26),Z6062,(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨Z2404,Z7192,Z2404,Z2404⟩,Z3175⟩,⟨⟨Z926,Z5163,Z926,Z926⟩,⟨(R Z1764 u106 106),(R (R Z6446 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,(R Z7392 u110 110),Z2598,Z2598⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z942 u23 23),(R Z5184 u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1782,Z6474,Z1782,Z1782⟩,⟨Z2606,Z7409,Z2606,Z2606⟩⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z1125,(R Z5585 u124 124),Z1125,Z1125⟩,⟨(R Z1974 u110 110),(R (R Z6792 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2745 117),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4188,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1337 90),(R (R Z5770 u42 42) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2225,Z6998,Z2225,Z2225⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z695 78),(R (R Z4583 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1536 78),(R Z6086 u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2409,(R Z7198 u110 110),Z2409,Z2409⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z5464 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R (R Z6626 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z7458,Z2659,Z2659⟩⟩,⟨⟨Z228,Z3823,Z228,Z228⟩,⟨(R u87 Z1175 87),Z5691,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2033,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2033,Z2033⟩,⟨(R u53 Z2762 53),Z7736,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z535,(R (R Z4381 u42 42) u106 106),Z535,Z535⟩,⟨Z1375,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1375,Z1375⟩,⟨Z2250,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2250,Z2250⟩,(R u121 Z2943 121)⟩,⟨⟨(R u15 Z716 15),(R Z4640 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u87 Z1590 87),Z6186,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2439,Z7254,Z2439,Z2439⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z5525,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),(R Z6694 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2689,(R Z7483 u110 110),Z2689,Z2689⟩⟩,⟨⟨(R u87 Z310 87),Z3864,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u87 Z1212 87),(R Z5718 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2076,Z6914,Z2076,Z2076⟩,⟨(R u53 Z2818 53),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4520 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1401 32),Z5848,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2295,(R (R Z7117 u64 64) u128 128),Z2295,Z2295⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z767 15),(R Z4724 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6274,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2469,Z7284,Z2469,Z2469⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3730,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R (R Z5546 u42 42) u106 106),Z1093,Z1093⟩,⟨Z1935,Z6733,Z1935,Z1935⟩,⟨(R u53 Z2723 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R (R Z5754 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z6940,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2895,(R (R Z7831 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4563 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1485,Z6002,Z1485,Z1485⟩,⟨Z2350,Z7181,Z2350,Z2350⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z885 u26 26),(R (R Z5145 u103 103) u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1734 u42 42),Z6350,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z954 87),(R Z5420 u103 103),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1790,(R (R Z6491 u64 64) u128 128),Z1790,Z1790⟩,⟨Z2610,Z7428,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z182 1),Z3780,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1156 87),(R Z5661 u103 103),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1982,Z6831,Z1982,Z1982⟩,⟨(R u117 Z2750 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4328 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1341,(R (R Z5774 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2232,Z7010,Z2232,Z2232⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4587 u42 42) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1546 78),(R (R Z6100 u64 64) u128 128),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2413,Z7220,Z2413,Z2413⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5468 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z6646,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z7465,Z2665,Z2665⟩⟩,⟨⟨(R Z253 u14 14),Z3829,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1179 87),Z5698,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2039,(R (R Z6900 u64 64) u128 128),Z2039,Z2039⟩,⟨(R u117 Z2782 117),(R (R Z7758 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4388,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1381,Z5792,Z1381,Z1381⟩,⟨(R Z2264 u42 42),Z7037,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u15 Z720 15),Z4656,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6210,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7264 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z5531,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R (R Z6705 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2698,(R (R Z7488 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z5725 u103 103),Z1235,Z1235⟩,⟨(R Z2080 u103 103),Z6923,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7802 u64 64) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4538 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1413 32),Z5864,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2318,(R (R Z7136 u64 64) u128 128),Z2318,Z2318⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5105 u42 42) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u1 Z1663 1),Z6298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),Z7290,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,(R (R Z5550 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1942,Z6749,Z1942,Z1942⟩,⟨(R u53 Z2729 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4136,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1317 90),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2196,(R (R Z6945 u64 64) u128 128),Z2196,Z2196⟩,⟨Z2904,(R (R Z7836 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4567 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1498,Z6030,Z1498,Z1498⟩,⟨(R (R Z2370 u14 14) u42 42),Z7185,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z897,(R (R Z5150 u42 42) u106 106),Z897,Z897⟩,⟨Z1741,Z6402,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7369 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z5429,Z967,Z967⟩,⟨(R Z1814 u103 103),(R (R Z6530 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2634,Z7441,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1161 87),(R (R Z5666 u42 42) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1998,(R (R Z6847 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u53 Z2754 53),(R (R Z7711 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨Z1364,(R (R Z5778 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2236,(R (R Z7021 u64 64) u128 128),Z2236,Z2236⟩,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z708 15),Z4604,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1557 32),Z6126,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u15 Z2417 15),Z7235,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5472 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R Z6658 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,(R (R Z7473 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z268 78),Z3837,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u32 Z1193 32),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2053,Z6906,Z2053,Z2053⟩,⟨(R u117 Z2786 117),(R (R Z7767 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4472 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1387,Z5801,Z1387,Z1387⟩,⟨Z2273,(R (R Z7052 u64 64) u128 128),Z2273,Z2273⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u15 Z724 15),Z4676,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1611 32),Z6226,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2455,Z7273,Z2455,Z2455⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3718,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5536 u103 103),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1905 117),(R (R Z6712 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2713 u124 124),(R (R Z7538 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),(R Z5737 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),(R Z6928 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,(R (R (R Z7814 u64 64) u110 110) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z589 68),(R Z4552 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5958,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2332,(R (R Z7162 u64 64) u128 128),Z2332,Z2332⟩,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z825 1),(R Z5112 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z6318,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z7299,Z2489,Z2489⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3742,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z5563 u124 124),Z1114,Z1114⟩,⟨Z1957,Z6761,Z1957,Z1957⟩,⟨(R u53 Z2736 53),Z7641,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,(R (R Z4151 u42 42) u106 106),Z387,Z387⟩,⟨(R u90 Z1326 90),(R (R Z5762 u42 42) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2212,Z6966,Z2212,Z2212⟩,⟨(R Z2909 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4572 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1504 32),Z6046,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2401,Z7189,Z2401,Z2401⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1761,Z6426,Z1761,Z1761⟩,⟨Z2581,(R (R Z7387 u64 64) u128 128),Z2581,Z2581⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z5452,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R (R Z6568 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2646,(R (R Z7452 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1165 87),(R (R Z5670 u42 42) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2003,(R (R Z6868 u64 64) u128 128),Z2003,Z2003⟩,⟨(R u53 Z2758 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4354,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1370,(R (R Z5782 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2240,Z7028,Z2240,Z2240⟩,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z712 15),Z4616,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1565 15),Z6162,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2421 15),Z7245,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5496 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),(R Z6674 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R (R Z7478 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z281,Z3860,Z281,Z281⟩,⟨(R u32 Z1202 32),(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2068,Z6910,Z2068,Z2068⟩,⟨(R u53 Z2807 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4496,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,Z5816,Z1391,Z1391⟩,⟨(R (R Z2291 u106 106) u124 124),Z7077,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u15 Z731 15),Z4694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1618 32),Z6246,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2461,(R Z7279 u110 110),Z2461,Z2461⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3725,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1081,(R (R Z5542 u42 42) u106 106),Z1081,Z1081⟩,⟨(R Z1919 u103 103),Z6725,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2717 u124 124),Z7567,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5745 u103 103),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2123 121),Z6935,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),(R Z7823 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4558 u42 42) u106 106),Z599,Z599⟩,⟨Z1471,Z5978,Z1471,Z1471⟩,⟨(R Z2344 u110 110),Z7176,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3072⟩,⟨⟨Z859,(R Z5139 u103 103),Z859,Z859⟩,⟨Z1706,(R Z6334 u110 110),Z1706,Z1706⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7306 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3749,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1121,Z5580,Z1121,Z1121⟩,⟨Z1969,Z6785,Z1969,Z1969⟩,⟨(R u117 Z2740 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4172,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1330 90),(R (R Z5766 u42 42) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2220,(R (R Z6981 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2916 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u90 Z1531 90),Z6074,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u15 Z2405 15),Z7193,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3177⟩,⟨⟨Z932,(R Z5169 u124 124),Z932,Z932⟩,⟨Z1765,(R (R Z6448 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2599,(R (R (R Z7394 u64 64) u110 110) u128 128),Z2599,Z2599⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z943 u23 23),(R Z5190 u124 124),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1787,(R Z6478 u110 110),Z1787,Z1787⟩,⟨Z2607,(R (R Z7410 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1126,Z1126⟩,⟨(R Z1975 u110 110),(R (R Z6805 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2747 117),(R (R Z7686 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4314,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1338 90),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2226,(R (R Z7000 u64 64) u128 128),Z2226,Z2226⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4584 u42 42) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u90 (R u78 Z1543 78) 90),Z6090,(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨(R u15 Z2410 15),Z7199,(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5465 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z6630,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,(R (R Z7460 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z249 u14 14),Z3826,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1176 87),Z5693,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2034,(R (R Z6882 u64 64) u128 128),Z2034,Z2034⟩,⟨(R u53 Z2763 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4382 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1376,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1376,Z1376⟩,⟨Z2252,Z7034,Z2252,Z2252⟩,(R u121 Z2944 121)⟩,⟨⟨(R u15 Z717 15),Z4643,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1592,Z6190,Z1592,Z1592⟩,⟨(R Z2448 u103 103),(R (R Z7256 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5528,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1865,(R (R (R Z6698 u64 64) u110 110) u128 128),Z1865,Z1865⟩,⟨Z2692,(R (R (R Z7485 u64 64) u110 110) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3866,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u87 Z1215 87),(R (R Z5722 u103 103) u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2077 u103 103),Z6915,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2820 53),(R (R Z7795 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4524 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1403,Z5855,Z1403,Z1403⟩,⟨Z2299,Z7120,Z2299,Z2299⟩,(R u57 Z3012 57)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4728 u124 124),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6286,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2472,(R (R Z7286 u64 64) u128 128),Z2472,Z2472⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z5547 u42 42) u106 106),Z1098,Z1098⟩,⟨Z1937,Z6734,Z1937,Z1937⟩,⟨(R u53 Z2724 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3914,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R (R Z5755 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z6942 u110 110),Z2189,Z2189⟩,⟨Z2897,(R (R Z7832 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4564 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1487,Z6006,Z1487,Z1487⟩,⟨Z2351,Z7182,Z2351,Z2351⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z888 u26 26),(R Z5146 u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1735,Z6374,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7358 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z956 87),(R (R Z5421 u42 42) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1799,(R (R Z6492 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2611,Z7431,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z186 1),Z3783,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1157 87),(R (R Z5663 u42 42) u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1984,Z6833,Z1984,Z1984⟩,⟨(R u117 Z2751 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R Z4330 u42 42) u106 106),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1349,(R (R Z5775 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2233,Z7013,Z2233,Z2233⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4588 u42 42) u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,⟨(R u15 Z2414 15),(R (R Z7226 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R u68 Z1002 68),(R (R Z5469 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),(R (R Z6650 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,(R (R Z7467 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z254 u14 14),Z3830,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1180 87),(R Z5699 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2044,Z6901,Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z7760,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4408,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1384,Z5794,Z1384,Z1384⟩,⟨(R Z2266 u42 42),Z7038,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u15 Z721 15),Z4667,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 Z1607 32),Z6214,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7266,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1883 53),(R (R Z6706 u64 64) u128 128),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2699,(R (R Z7500 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R Z5730 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u103 103),Z6924,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2843 117),Z7805,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4540 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1418 u26 26),(R Z5866 u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2319,(R (R Z7144 u64 64) u128 128),Z2319,Z2319⟩,(R u121 Z3037 121)⟩,⟨⟨Z811,Z5106,Z811,Z811⟩,⟨Z1680,Z6302,Z1680,Z1680⟩,⟨(R Z2479 u64 64),(R (R Z7291 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,Z5552,Z1108,Z1108⟩,⟨Z1948,Z6756,Z1948,Z1948⟩,⟨(R u53 Z2731 53),(R (R Z7626 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4148 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1319 90),(R (R Z5759 u42 42) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2198,(R (R Z6958 u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z2906 u128 128),(R Z7837 u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4568 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,Z6034,Z1499,Z1499⟩,⟨(R (R Z2371 u14 14) u42 42),Z7186,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u90 Z899 90),(R (R Z5151 u42 42) u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1744,Z6406,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7378,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5430,Z970,Z970⟩,⟨Z1815,Z6542,Z1815,Z1815⟩,⟨Z2635,(R (R Z7443 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1162 87),(R (R Z5667 u42 42) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1999,(R (R Z6855 u64 64) u128 128),Z1999,Z1999⟩,⟨(R u53 Z2755 53),(R (R Z7717 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z499 15),Z4344,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1366,(R (R Z5779 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2237,(R Z7023 u110 110),Z2237,Z2237⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z709 15),Z4608,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6142,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2418,(R (R Z7237 u64 64) u128 128),Z2418,Z2418⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5478 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z6662,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,Z7474,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z269 78),Z3854,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1196 32),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2055,Z6907,Z2055,Z2055⟩,⟨(R u117 Z2787 117),(R (R Z7768 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4474 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1388,Z5806,Z1388,Z1388⟩,⟨Z2275,Z7053,Z2275,Z2275⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u15 Z725 15),(R Z4683 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1612 32),(R (R Z6230 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2456,(R Z7274 u110 110),Z2456,Z2456⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R Z5538 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6714,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2714 u124 124),(R (R Z7551 u64 64) u128 128),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5740 u103 103) u124 124),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2100 57),Z6929,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2878,(R (R Z7816 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4554 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨Z2334,(R (R Z7171 u64 64) u128 128),Z2334,Z2334⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z840 65),Z5113,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6322,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z7301,Z2498,Z2498⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3743,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,Z5564,Z1115,Z1115⟩,⟨Z1962,(R (R Z6763 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u117 Z2737 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4152 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1327 90),(R (R Z5763 u42 42) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2215,(R (R Z6970 u64 64) u128 128),Z2215,Z2215⟩,⟨(R Z2910 u128 128),(R Z7843 u110 110),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4574 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1509,Z6054,Z1509,Z1509⟩,⟨Z2402,Z7190,Z2402,Z2402⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z913,(R (R Z5155 u42 42) u106 106),Z913,Z913⟩,⟨(R Z1762 u106 106),Z6430,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,Z7389,Z2582,Z2582⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5454 u42 42) u103 103) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z6578,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,Z7454,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z218 65),Z3800,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1166 87),(R (R Z5671 u42 42) u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2030,Z6871,Z2030,Z2030⟩,⟨(R u53 Z2759 53),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z517,Z4356,Z517,Z517⟩,⟨Z1372,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1372,Z1372⟩,⟨Z2241,Z7029,Z2241,Z2241⟩,(R u121 Z2938 121)⟩,⟨⟨(R u15 Z713 15),Z4620,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1566,Z6170,Z1566,Z1566⟩,⟨Z2428,Z7246,Z2428,Z2428⟩,Z3256⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5500 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z6678,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,(R Z7479 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z290 15),Z3861,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1205 u23 23),(R (R (R Z5715 u42 42) u103 103) u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2070,Z6911,Z2070,Z2070⟩,⟨(R u53 Z2808 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4508,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1392,Z5822,Z1392,Z1392⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7081 u64 64) u128 128),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u57 Z3002 57)⟩,⟨⟨Z758,(R Z4700 u124 124),Z758,Z758⟩,⟨(R u32 Z1620 32),Z6250,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2463,Z7280,Z2463,Z2463⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3726,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1087,(R (R Z5543 u42 42) u106 106),Z1087,Z1087⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,⟨(R Z2718 u124 124),Z7576,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),(R (R Z5750 u103 103) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6936,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2885 u64 64),(R (R Z7826 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4559 u42 42) u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1472,Z5982,Z1472,Z1472⟩,⟨(R Z2345 u110 110),Z7178,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3073 u64 64)⟩,⟨⟨Z864,(R Z5141 u103 103),Z864,Z864⟩,⟨Z1712,Z6338,Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),Z7334,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3756,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1122,Z5582,Z1122,Z1122⟩,⟨(R Z1971 u110 110),Z6787,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2741 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4176,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1334 90),(R (R Z5767 u42 42) u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2221,Z6989,Z2221,Z2221⟩,⟨(R u57 Z2917 57),(R (R (R Z7850 u64 64) u110 110) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z6077,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2406,Z7194,Z2406,Z2406⟩,Z3178⟩,⟨⟨(R Z938 u23 23),Z5170,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1771,Z6450,Z1771,Z1771⟩,⟨Z2600,(R (R Z7396 u64 64) u128 128),Z2600,Z2600⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z944 87),(R Z5191 u124 124),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1788,(R (R Z6489 u64 64) u128 128),Z1788,Z1788⟩,⟨Z2608,Z7421,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,(R Z5658 u103 103),Z1127,Z1127⟩,⟨(R Z1976 u110 110),Z6823,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2748 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4316,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1339 90),(R (R Z5772 u42 42) u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2228,Z7006,Z2228,Z2228⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4585 u42 42) u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u90 Z1544 90),Z6094,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u15 Z2411 15),Z7200,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z5466 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z6634,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,Z7462,Z2661,Z2661⟩⟩,⟨⟨(R Z250 u14 14),Z3827,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1177 87),Z5694,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2036,(R (R Z6883 u64 64) u128 128),Z2036,Z2036⟩,⟨(R u117 Z2780 117),(R (R Z7747 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4383 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1377,(R (R Z5788 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2259,(R (R Z7035 u64 64) u128 128),Z2259,Z2259⟩,(R u121 Z2945 121)⟩,⟨⟨(R u15 Z718 15),Z4644,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u87 Z1594 87),Z6194,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7262,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5529 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1871,(R (R (R Z6700 u64 64) u110 110) u128 128),Z1871,Z1871⟩,⟨Z2693,Z7486,Z2693,Z2693⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u87 Z1218 87),(R Z5723 u103 103),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2078 u103 103),(R (R Z6916 u64 64) u128 128),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2833 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4528 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1404,Z5858,Z1404,Z1404⟩,⟨Z2302,Z7129,Z2302,Z2302⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z797 78),Z4732,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z6290 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2475 u64 64),(R Z7287 u110 110),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R (R (R Z5548 u42 42) u106 106) u124 124),Z1100,Z1100⟩,⟨Z1939,Z6740,Z1939,Z1939⟩,⟨(R u53 Z2725 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3966,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1315 90),(R (R Z5756 u42 42) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2193,Z6943,Z2193,Z2193⟩,⟨Z2898,(R Z7833 u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4565 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1495,Z6022,Z1495,Z1495⟩,⟨Z2356,Z7183,Z2356,Z2356⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u90 Z892 90),(R (R Z5148 u42 42) u106 106),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R Z1736 u42 42),Z6394,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7361 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5422,Z958,Z958⟩,⟨Z1805,Z6510,Z1805,Z1805⟩,⟨Z2613,(R (R Z7433 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1158 87),(R (R Z5664 u42 42) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1986,(R Z6835 u110 110),Z1986,Z1986⟩,⟨(R u117 Z2752 117),Z7706,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R (R Z4332 u42 42) u106 106),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1358,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1358,Z1358⟩,⟨Z2234,(R (R Z7015 u64 64) u128 128),Z2234,Z2234⟩,(R u121 Z2930 121)⟩,⟨⟨(R u15 Z706 15),Z4592,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1554 32),Z6110,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2415,Z7227,Z2415,Z2415⟩,(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),(R (R Z6652 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,(R Z7470 u110 110),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z262 78),Z3833,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1181 87),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2046,Z6902,Z2046,Z2046⟩,⟨(R u117 Z2784 117),(R (R Z7762 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z546,(R Z4412 u124 124),Z546,Z546⟩,⟨Z1385,Z5795,Z1385,Z1385⟩,⟨Z2267,Z7042,Z2267,Z2267⟩,(R u57 Z2951 57)⟩,⟨⟨(R u15 Z722 15),Z4668,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1608 32),(R Z6218 u110 110),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7269,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5534 u103 103),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u53 Z1885 53),(R (R Z6708 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2704,(R (R Z7511 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1250 57),(R Z5731 u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2082,Z6926,Z2082,Z2082⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7807 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4544 u103 103) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u90 Z1422 90),(R Z5869 u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2320,(R (R Z7151 u64 64) u128 128),Z2320,Z2320⟩,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z814 1),Z5108,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6306,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,(R (R Z7292 u64 64) u128 128),Z2485,Z2485⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,(R Z5556 u124 124),Z1110,Z1110⟩,⟨Z1951,Z6757,Z1951,Z1951⟩,⟨(R u53 Z2732 53),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4149 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1320 90),(R (R Z5760 u42 42) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2207,Z6964,Z2207,Z2207⟩,⟨(R Z2907 u128 128),(R (R (R Z7839 u64 64) u110 110) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4569 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1500,Z6038,Z1500,Z1500⟩,⟨(R (R Z2373 u14 14) u42 42),(R (R Z7187 u64 64) u128 128),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u90 Z901 90),(R (R Z5152 u42 42) u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1750,Z6418,Z1750,Z1750⟩,⟨Z2560,Z7380,Z2560,Z2560⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z5443 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1816 u103 103),(R Z6554 u110 110),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2639,Z7444,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3791,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1163 87),(R (R Z5668 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2000,Z6860,Z2000,Z2000⟩,⟨(R u53 Z2756 53),(R Z7719 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z500 15),Z4346,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1368,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1368,Z1368⟩,⟨Z2238,Z7024,Z2238,Z2238⟩,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z710 15),(R Z4612 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1560 32),Z6146,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u15 Z2419 15),Z7242,(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5485 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z6666,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,(R Z7475 u110 110),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z274 78),Z3858,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1197 32),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,Z6908,Z2056,Z2056⟩,⟨(R u117 Z2788 117),(R (R Z7775 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4476 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,Z5810,Z1389,Z1389⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7067 u64 64) u128 128),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z2999⟩,⟨⟨(R u15 Z728 15),(R Z4684 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1614 32),Z6234,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2458,Z7275,Z2458,Z2458⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3722,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R (R Z5539 u103 103) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z6716,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,(R (R Z7556 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5741 u103 103),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2102 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2880 u64 64),(R (R Z7817 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4556 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,Z5966,Z1469,Z1469⟩,⟨Z2336,(R (R Z7172 u64 64) u128 128),Z2336,Z2336⟩,Z3062⟩,⟨⟨(R u65 Z849 65),(R (R Z5128 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6326,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7303 u110 110),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3745,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,Z5568,Z1116,Z1116⟩,⟨Z1963,Z6774,Z1963,Z1963⟩,⟨(R u117 Z2738 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4156,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1328 90),(R (R Z5764 u42 42) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2216,Z6976,Z2216,Z2216⟩,⟨(R Z2911 u128 128),(R (R (R Z7845 u64 64) u110 110) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4576 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1515 32),Z6058,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2403,Z7191,Z2403,Z2403⟩,Z3158⟩,⟨⟨Z917,(R (R Z5156 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1763 u106 106),Z6442,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,(R (R Z7391 u64 64) u128 128),Z2585,Z2585⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5461 u103 103) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R (R Z6600 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z7455,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1169 87),Z5675,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2031,(R (R Z6873 u64 64) u128 128),Z2031,Z2031⟩,⟨(R u53 Z2760 53),(R (R Z7731 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z522,Z4364,Z522,Z522⟩,⟨Z1373,(R (R Z5784 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2242,(R (R Z7030 u64 64) u128 128),Z2242,Z2242⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z714 15),Z4632,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1569 15),Z6174,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2430,(R (R Z7247 u64 64) u128 128),Z2430,Z2430⟩,Z3257⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨Z1023,(R Z5521 u103 103),Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z6682,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,Z7480,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z296 15),Z3862,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u87 Z1209 87),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2071,Z6912,Z2071,Z2071⟩,⟨(R u53 Z2809 53),Z7788,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,Z5834,Z1393,Z1393⟩,⟨(R Z2293 u124 124),Z7084,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4704,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1623 32),Z6254,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2465,(R (R Z7282 u64 64) u128 128),Z2465,Z2465⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R (R Z5544 u42 42) u106 106),Z1088,Z1088⟩,⟨Z1926,Z6728,Z1926,Z1926⟩,⟨(R u53 Z2721 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),(R Z5752 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6937,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,(R Z7827 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4560 u42 42) u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1473,Z5990,Z1473,Z1473⟩,⟨(R Z2346 u110 110),Z7179,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3074 u64 64)⟩,⟨⟨Z871,(R Z5142 u103 103),Z871,Z871⟩,⟨Z1718,Z6342,Z1718,Z1718⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7342 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3758,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,Z5583,Z1123,Z1123⟩,⟨(R Z1972 u110 110),(R Z6789 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2742 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4180 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1335 90),(R (R Z5768 u42 42) u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2222,(R (R Z6991 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 Z2918 57),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4581 u42 42) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u90 Z1533 90),Z6078,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2407,Z7196,Z2407,Z2407⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z940 u23 23),Z5174,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1776,Z6466,Z1776,Z1776⟩,⟨Z2601,(R (R Z7397 u64 64) u128 128),Z2601,Z2601⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31455 ok31455)
