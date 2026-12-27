import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29887 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244369) (lf 999907980068044838) (lf 155653)) (node (lf 7010483411371519295630) (lf 1035953267681312868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8338874188302428700867) (lf 117653784674358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 140754334384208) (lf 909355) (lf 909355))) (node (node (lf 7379454317793767374980) (lf 3383707) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1400875) (lf 8486466131094915432478) (lf 1400875) (lf 1400875)) (node (lf 44535523139599) (lf 139646433427532) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057856689) (lf 7305631307199385174030) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 927837185984806919) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 1144031961552699436) (lf 7583703085) (lf 7583703085)) (node (lf 2007237) (lf 140752723214348) (lf 2007237) (lf 2007237)) (node (lf 8121147481) (lf 5903651740395191353366) (lf 8121147481) (lf 8121147481))) (node (node (lf 10404224882845061103626) (lf 102263641817146) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227824150620029082) (lf 1080962874132054068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 140752723378208) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 1153035864151556122) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1153035865627951152) (lf 1204363)) (node (lf 12013838499) (lf 8926494840) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 125352647884854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056395) (lf 7969660049559096819724) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 837756401169678366) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350181) (lf 95661135872044) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606491847) (lf 1035945570361720918) (lf 131406606491847) (lf 131406606491847)) (node (lf 958547) (lf 1153025967741452302) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 963869285229969460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 810743598491795502) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 140754333843470) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 1153009475603660822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269909) (lf 125353386082380) (lf 1269909) (lf 1269909)) (node (lf 12685099188) (lf 8486430114392524308532) (lf 12685099188) (lf 12685099188)) (node (lf 57731273252903) (lf 1022431475763118118) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 999895885037305888) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1153029269497610302) (lf 1105927)) (node (lf 56628003282983) (lf 783713200205316126) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 8855364999165921312826) (lf 5973286983) (lf 5973286983)) (node (lf 7584211047) (lf 1153012773467504652) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198713999) (lf 1144001175831429150) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770743823) (lf 1144013269854748716) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 1035953266943115364) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056419) (lf 7231844334202947633172) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 102263641554998) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319574676) (lf 927837185985052718) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901719) (lf 1022405086409916438) (lf 8120901719) (lf 8120901719)) (node (lf 9408965512754617893054) (lf 999903580947726358) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022454287) (lf 1035941173053407310) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 9371981916323250487348) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 1022424880169648188) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178809) (lf 7674737335355692335136) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 140752388145222) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 1035914782559354910) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 102262903865402) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 8559955861018387841038) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 131950321729580) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221903) (lf 1080966172666970156) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 1022395190134030348) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 7010609506107596963860) (lf 2007221) (lf 2007221))) (node (node (lf 204821) (lf 126452763508790) (lf 204821) (lf 204821)) (node (lf 991285) (lf 9371972905825460846638) (lf 991285) (lf 991285)) (node (lf 140202699514015) (lf 1022431474957811738) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227913) (lf 999887088541499418) (lf 3227913) (lf 3227913))) (node (node (lf 88521357582479) (lf 1035945571099918422) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358177) (lf 113254932774966) (lf 4228358177) (lf 4228358177)) (node (lf 132506789388489) (lf 1022435875822960708) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260741) (lf 1153018272636338212) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548871) (lf 3408215) (lf 1153040263003439142) (lf 548871)) (node (lf 8191210140627843072142) (lf 125353386246244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953832472922519257092) (lf 117655797940278) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 109412288176133264657432618) (lf 127558584352872) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 3020251147) (lf 86869472395294) (lf 3020251147) (lf 3020251147)) (node (lf 12322920481182758551566) (lf 113257751461966) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419314385) (lf 1153009475066789902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 1035923580867362862) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849705) (lf 139646433181740) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 8559982887014198624278) (lf 1040507) (lf 1040507))) (node (node (lf 12550660251) (lf 1080966174210916410) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 7600896326860307644468) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 1022420480512458788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 7674584212968361459744) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3440993) (lf 7674701321951836094524) (lf 1597587)) (node (lf 55528894341157) (lf 139647037456508) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 126452159529014) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389533805) (lf 6493929530858903093260) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 927828393717252126) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59927477723149) (lf 95663551791148) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781587041621250719886) (lf 117656066654294) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 1153035863346249742) (lf 974899) (lf 974899))) (node (node (lf 1243022086067363844) (lf 1080962874132037637) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12550824083) (lf 927837185984872494) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1022413882368851988) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953199) (lf 999890386807996438) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12684894357) (lf 131950455947340) (lf 12684894357) (lf 12684894357)) (node (lf 4228341791) (lf 8855401024664405458996) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 140752723427366) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162407) (lf 7674692299359418548256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3457387) (lf 1153035866567475262) (lf 581639)) (node (lf 56628540203047) (lf 9371729702649489375262) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 963872583160873018) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 7674692288364302270476) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198828687) (lf 102263507337260) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169894) (lf 117653515976748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965201) (lf 125352648048740) (lf 7583965201) (lf 7583965201)) (node (lf 1859763) (lf 1153009475469443092) (lf 1859763) (lf 1859763))) (node (node (lf 118208171532435) (lf 113258623778870) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405335) (lf 95665565302830) (lf 3691405335) (lf 3691405335)) (node (lf 8120901657) (lf 1022424877619511318) (lf 8120901657) (lf 8120901657)) (node (lf 17249059056) (lf 1153030366324899862) (lf 17249059056) (lf 17249059056))) (node (node (lf 34636831121423) (lf 1080977169327194190) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 1144013269855305780) (lf 69823216607263) (lf 69823216607263)) (node (lf 66528037642341) (lf 140752723607612) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 1153030366995988512) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384583) (lf 3473785) (lf 140752388227152) (lf 1384583)) (node (lf 335909) (lf 1144001175226859550) (lf 335909) (lf 335909)) (node (lf 6107537483) (lf 1026933971449659468) (lf 6107537483) (lf 6107537483)) (node (lf 1974385) (lf 7010438366023221690382) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 8053424135) (lf 5436219409) (lf 5436219409)) (node (lf 131404458745999) (lf 6040420396) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 1022405085738827788) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 999903580813508628) (lf 8121147479) (lf 8121147479))) (node (node (lf 729113) (lf 8926462006) (lf 729113) (lf 729113)) (node (lf 1531963) (lf 1080959576134516782) (lf 1531963) (lf 1531963)) (node (lf 139652943691934) (lf 140754333941786) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178765) (lf 1153012774407028762) (lf 3178765) (lf 3178765))) (node (node (lf 122606352326799) (lf 117656804884566) (lf 122606352326799) (lf 122606352326799)) (node (lf 499761) (lf 126450682921014) (lf 499761) (lf 499761)) (node (lf 8855486620552901755048) (lf 1022431477910601798) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211591) (lf 1153035864822644772) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 1153024870511509552) (lf 548899)) (node (lf 270361) (lf 126452897874022) (lf 270361) (lf 270361)) (node (lf 15369576645) (lf 126450683035702) (lf 15369576645) (lf 15369576645)) (node (lf 1941707) (lf 140753059471464) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 117656804573189) (lf 9597722763) (lf 9597722763)) (node (lf 3959775267) (lf 1035914783767707678) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 8855473096552094679118) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464107210014928) (lf 8560081961807954444302) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094675) (lf 95666572329006) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 131949449314348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788998) (lf 1022421578547707918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056379) (lf 6493974572352735019030) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776331) (lf 102263642062906) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504365) (lf 927840484519936052) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 1022435873675477028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 7305658338692754096160) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3424613) (lf 1153025970828460092) (lf 106501)) (node (lf 125906229469349) (lf 837756396002181150) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 1144046255204073526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693645) (lf 1153006176397639692) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863667727) (lf 1035914784774340638) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421238057828838834188) (lf 1144009971319816236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1080990361923141722) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1153049057485979662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957909) (lf 98965107179572) (lf 12147957909) (lf 12147957909)) (node (lf 4094074901) (lf 1035923578652377134) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 1022431474555158548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358887615) (lf 7674638250666331865110) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1548449) (lf 8926494796) (lf 1548449) (lf 1548449)) (node (lf 8523341879) (lf 98964368736308) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 1022424879364341808) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 7674701306558673305632) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3408241) (lf 1153049060707205182) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 810734802667208734) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 102262903619642) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 1153025967607234572) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574581174406) (lf 9060319276) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510375) (lf 131948911968300) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422773448) (lf 9372026979807314968678) (lf 131955422773448) (lf 131955422773448)) (node (lf 8389599349) (lf 999890386673778708) (lf 8389599349) (lf 8389599349))) (node (node (lf 963857191877664902) (lf 117656804573238) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638307680279) (lf 927837188803641390) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311374549144) (lf 124809469149206) (lf 119311374549144) (lf 119311374549144)) (node (lf 3416479) (lf 1153040261929697302) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 113258758340686) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551768223) (lf 963872580610506806) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642281) (lf 1022435875420307518) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1153035864554209312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3375485) (lf 140753059430504) (lf 1384581)) (node (lf 860201) (lf 837756400163045406) (lf 860201) (lf 860201)) (node (lf 113263322349706) (lf 125351037190220) (lf 113263322349706) (lf 113263322349706)) (node (lf 13577312605488510992432) (lf 5903651735997144842254) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 139646432804869) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 139646433067052) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728709) (lf 1022420478901846028) (lf 1728709) (lf 1728709)) (node (lf 8523800631) (lf 1153029266679037972) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 9060712502) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 1144009971320455214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 23622975520) (lf 1022420480244023328) (lf 23622975520) (lf 23622975520)) (node (lf 3326221) (lf 7010609509406131847194) (lf 3326221) (lf 3326221))) (node (node (lf 122606218076311) (lf 126452897726554) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441185969645944864) (lf 139646433067062) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 909421) (lf 140750776721478) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 8560081975002093977638) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 8560172052492199690288) (lf 1138823)) (node (lf 88521290481808) (lf 1144040758250029158) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630151028807) (lf 139646433181750) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958091) (lf 1152999579327774732) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 783713205641134110) (lf 10403045515) (lf 10403045515)) (node (lf 12550758563) (lf 86869741076510) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 113258020143182) (lf 122609573945487) (lf 122609573945487)) (node (lf 9445818464106941382832) (lf 8560136005003482988558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013756563) (lf 98965106638900) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 139646433427500) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1022435872199081998) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065690684) (lf 7674566193072293806102) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684894363) (lf 113258623778892) (lf 12684894363) (lf 12684894363)) (node (lf 8389107765) (lf 1080962874132234292) (lf 8389107765) (lf 8389107765)) (node (lf 8707908163813707907236) (lf 1022420480646676518) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244315) (lf 6936768493214165762080) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155205) (lf 3424615) (lf 999917877149237308) (lf 1155205)) (node (lf 1026919682161262724) (lf 86869472018462) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 927843783054819386) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 999887087601975308) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590043142) (lf 86869471903751) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 927840484519739436) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465225) (lf 131949717749850) (lf 5436465225) (lf 5436465225)) (node (lf 2007219) (lf 8559982885914686996500) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1144013270459334708) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 1144009971319881774) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 1130531059751780372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 7010609507207108591638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1548429) (lf 963883579015348302) (lf 1548429) (lf 1548429)) (node (lf 34638576148527) (lf 1026919679140855860) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 140749300326448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522863) (lf 7305793446681575456800) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335877) (lf 3359091) (lf 999913479773749318) (lf 335877)) (node (lf 1035920284480454790) (lf 927828389891850270) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 8855473085556978401338) (lf 14027399365) (lf 14027399365)) (node (lf 16175194319) (lf 1153040261258608652) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731791) (lf 8926216236) (lf 2214731791) (lf 2214731791)) (node (lf 97318524477583) (lf 102259682132012) (lf 97318524477583) (lf 97318524477583)) (node (lf 131955422724240) (lf 131949717815408) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566517) (lf 7231916391796985692180) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 9060433974) (lf 2214797335) (lf 2214797335)) (node (lf 8120623157) (lf 9371909855430677545006) (lf 8120623157) (lf 8120623157)) (node (lf 12765696388194831515674) (lf 1022405086678351898) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 88521357615255) (lf 117656670388310) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196232862) (lf 1080966172666970166) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789404901) (lf 140752723623998) (lf 132506789404901) (lf 132506789404901)) (node (lf 3547567) (lf 140752387833888) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3473789) (lf 1646737) (lf 1646737)) (node (lf 11879653541) (lf 86869472280606) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 139646433181772) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419363537) (lf 6051252710184853962766) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879587985) (lf 95666437537838) (lf 11879587985) (lf 11879587985)) (node (lf 3288719405) (lf 1035945568885194796) (lf 3288719405) (lf 3288719405)) (node (lf 1777813) (lf 1022431474018287628) (lf 1777813) (lf 1777813)) (node (lf 17114783975) (lf 1153040261795479572) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 139647037456438) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 963869282075590708) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 1022431475360464928) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 8560145018799807512602) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 9060679770) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 1035941170838618166) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 124809469624400) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 7674701309857208188966) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3260753) (lf 1153030367398641702) (lf 548869)) (node (lf 8191075032088930599054) (lf 1080989263955099748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1026938369496236086) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 124809469689944) (lf 811083) (lf 811083))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 8855401012569777553438) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 139646433460300) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419347153) (lf 7674566188674247294990) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1543675923) (lf 927837189810274350) (lf 1543675923) (lf 1543675923)) (node (lf 7583703081) (lf 131948912263212) (lf 7583703081) (lf 7583703081)) (node (lf 1613973) (lf 140754333827084) (lf 1613973) (lf 1613973)) (node (lf 8121032793) (lf 6493947550754970746902) (lf 8121032793) (lf 8121032793))) (node (node (lf 10404368998033136959498) (lf 1080966172666970117) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227824150619963546) (lf 98964100005940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930430971973) (lf 140754333990944) (lf 59930430971973) (lf 59930430971973)) (node (lf 3277077) (lf 999917874867535898) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1153040263674527792) (lf 1335435)) (node (lf 11476983971) (lf 9060712568) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1144039658134208566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 8559955859918876213260) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 86870344695838) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 95662612267052) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439662223) (lf 1080981566367072342) (lf 122609439662223) (lf 122609439662223)) (node (lf 958515) (lf 1153029266276384782) (lf 958515) (lf 958515))) (node (node (lf 1243006692703223812) (lf 98964972716084) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12148170915) (lf 9371756733043346669614) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1022401787740766228) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884832141374) (lf 1153011674626949142) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269901) (lf 126450682920965) (lf 1269901) (lf 1269901)) (node (lf 1564735) (lf 8855364995867386429492) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 1022435873809694758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 8560081971703559094304) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3309929) (lf 999907981678657598) (lf 122887)) (node (lf 56628540153895) (lf 6862972508620426952734) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 927843785873408058) (lf 7047028807) (lf 7047028807)) (node (lf 8523751535) (lf 7674638245168773726220) (lf 8523751535) (lf 8523751535))) (node (node (lf 96217938911371) (lf 95666571690028) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 102258474139692) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 9371981942711529554020) (lf 7583965261) (lf 7583965261)) (node (lf 2056403) (lf 7674566191972782178324) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 8926101558) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098977826827436180) (lf 963865983540887598) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401625) (lf 1022407285433204758) (lf 5973401625) (lf 5973401625)) (node (lf 17249059056) (lf 8560145016600784257046) (lf 17249059056) (lf 17249059056))) (node (node (lf 34636831121435) (lf 1080977167783411717) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 1080962874669400116) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642343) (lf 1022431477239513148) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 7969885240535582031904) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1106053) (lf 3408249) (lf 1153049061244076102) (lf 1106053)) (node (lf 3288670247) (lf 1080950779504148510) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1144016568390189114) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 1153002877996924942) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 131948911886343) (lf 5435957261) (lf 5435957261)) (node (lf 105015105904783) (lf 102262634922028) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 1022398488668962828) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 7674692292762348781588) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 126452897726518) (lf 5972893717) (lf 5972893717)) (node (lf 991273) (lf 8855473078959908634670) (lf 991273) (lf 991273)) (node (lf 139652943757518) (lf 1022435873004388378) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260681) (lf 1153009475872096282) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282391) (lf 1080981567373705302) (lf 105014166282391) (lf 105014166282391)) (node (lf 516145) (lf 117653516156982) (lf 516145) (lf 516145)) (node (lf 132506789388457) (lf 124809469526084) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293509) (lf 1153024869706203172) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 140752387883046) (lf 548875)) (node (lf 8191210140077751713934) (lf 1144039658738401380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 117656066375734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958125) (lf 17181728990) (lf 1958125) (lf 1958125))) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 3154468899) (lf 8486529181489698734110) (lf 3154468899) (lf 3154468899)) (node (lf 12322920480632667160590) (lf 113258019897422) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419314353) (lf 1153011674090078222) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812127763) (lf 1080959577141149742) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849681) (lf 125352379449388) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106587207) (lf 1022407284896333838) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007707) (lf 1153006177068728342) (lf 1007707) (lf 1007707))) (node (node (lf 12550627475) (lf 102262634921989) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 837768494790950964) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076771388835266596) (lf 1022424878559035428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 8560027928508030550048) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3473761) (lf 7969849227131725791292) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 783713199668428830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 1144040757645852726) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194637) (lf 8559964867118130970636) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797121270329483268) (lf 963857190736281630) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90671650296583557193433100) (lf 1080959575597105196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781650092566125297806) (lf 1144031961552978006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811091) (lf 999917874062229518) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 1080962874132037639) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 963865983540707374) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976533143) (lf 1022420479438716948) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358953183) (lf 1153012774138593302) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1319061) (lf 8926462028) (lf 1319061) (lf 1319061)) (node (lf 8523341883) (lf 963869284357554228) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 140754334040102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211559) (lf 7969840204539308245024) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3506539) (lf 999917877283455038) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 810734797969588254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 9371909862027747311674) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 8560136003903971360780) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 102258474057735) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169870) (lf 6040240172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 1144039658134372452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 7231862348601457147924) (lf 1728691) (lf 1728691))) (node (node (lf 711652314142883974) (lf 113254932594695) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309031) (lf 8412643134799017001006) (lf 4228309031) (lf 4228309031)) (node (lf 12691900403601495359512) (lf 1022425977131155478) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2105584) (lf 999913476552523798) (lf 2105584) (lf 2105584))) (node (node (lf 17044242358287) (lf 113257751363589) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911243935) (lf 1144013269855338548) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500738633) (lf 140754334220348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473723) (lf 7969930276531855818784) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3506553) (lf 1153049061915164752) (lf 1646727)) (node (lf 7046766629) (lf 7896044219945569435678) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 113257751363660) (lf 6107553867) (lf 6107553867)) (node (lf 62129856716849) (lf 7674521152677973508110) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956877) (lf 9060679724) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 131948912148524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1022407284762116108) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 8560145015501272629268) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 8053506055) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 1080959576402952238) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973352481) (lf 1022407286104293408) (lf 5973352481) (lf 5973352481)) (node (lf 3195149) (lf 7010555466210603302938) (lf 3195149) (lf 3195149))) (node (node (lf 122608365609119) (lf 1144031962157006934) (lf 122608365609119) (lf 122608365609119)) (node (lf 499745) (lf 131948912148534) (lf 499745) (lf 499745)) (node (lf 1049465172316979368) (lf 1022435875957178438) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227975) (lf 140752387866660) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 999903582692556848) (lf 77978150488493595035746308)) (node (lf 270353) (lf 126452159528965) (lf 270353) (lf 270353)) (node (lf 1026930679425286276) (lf 131948912263222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941675) (lf 140754334580840) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 9060679685) (lf 10403029131) (lf 10403029131)) (node (lf 11745452195) (lf 1035914784036143134) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945543) (lf 1035941172046774350) (lf 122609573945543) (lf 122609573945543)) (node (lf 9445818464107210014896) (lf 1153018271159943182) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403111059) (lf 1144009971790233646) (lf 10403111059) (lf 10403111059)) (node (lf 131953275027600) (lf 131949717749804) (lf 131953275027600) (lf 131953275027600)) (node (lf 12618104419557713788950) (lf 1022424877082640398) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065756268) (lf 7010483406417541988374) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 102263642095674) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 98962086920244) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497435301) (lf 1044959919126413348) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326231) (lf 7674593220167616217120) (lf 3326231) (lf 3326231)))) (node (node (node (lf 172037) (lf 3457381) (lf 1153029269363392572) (lf 172037)) (node (lf 810740302977712260) (lf 86866519228446) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 8322482230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 6493974566855176880140) (lf 7315693613) (lf 7315693613))) (node (node (lf 81604190059559036492267526) (lf 1080950781048127518) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307602444) (lf 98959670804524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523156041) (lf 126451891093594) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 5903633724897170210836) (lf 2023669) (lf 2023669))) (node (node (lf 1253525) (lf 98964972994612) (lf 1253525) (lf 1253525)) (node (lf 3557072917) (lf 1080959575597170734) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 1022435872601735188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358756543) (lf 7969786155846221561878) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684796045) (lf 9060712524) (lf 12684796045) (lf 12684796045)) (node (lf 4228243487) (lf 1144013269855060020) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394310) (lf 1022431476434206768) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 7969849211738563002400) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204807) (lf 3441009) (lf 1153035866970128452) (lf 204807)) (node (lf 127005338427555) (lf 9371756724247253647390) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1144016568389943354) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 1153029266142167052) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574514024582) (lf 113258757996588) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155307) (lf 8053506092) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912791167120) (lf 126452159676518) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121131109) (lf 8560036929110215540756) (lf 8121131109) (lf 8121131109))) (node (node (lf 963857191810515078) (lf 6040240133) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 8855401021365870575662) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558312547387064394) (lf 1044959918186889238) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3449251) (lf 140752387751958) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850933027127318) (lf 113258624155726) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 105015844126878) (lf 102260621656118) (lf 105015844126878) (lf 105015844126878)) (node (lf 108807751456828358694338600) (lf 124809469476926) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 999917875270189088) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646725) (lf 3391869) (lf 1646725) (lf 1646725)) (node (lf 11342766245) (lf 837756400431480862) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 131948912263244) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510795824) (lf 7010456380421731205134) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 139646903238700) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715618958) (lf 113257751363628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728661) (lf 1022421578413490188) (lf 1728661) (lf 1728661)) (node (lf 7986798679) (lf 999907978860085268) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 139646432886789) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 837768490630168628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193519952724000) (lf 1022421579755667488) (lf 193519952724000) (lf 193519952724000)) (node (lf 3162383) (lf 7674692296060883664922) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031887) (lf 131950321729626) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 963883575726948406) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 140752723689542) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 1153018272770555942) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1153029268558086192) (lf 1204359)) (node (lf 1335331) (lf 131950321827952) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 1035953265466703926) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958059) (lf 5903624713299868942348) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 810734803271188510) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 1144001175227400222) (lf 12550758539) (lf 12550758539)) (node (lf 122609439695047) (lf 117655797973078) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818463007429755056) (lf 1153024868229808142) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161240211) (lf 98961147199493) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 139646433460268) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 124809469083662) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347516) (lf 7969714098252183502870) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319067) (lf 113254932774919) (lf 1319067) (lf 1319067)) (node (lf 8389107757) (lf 98964100186164) (lf 8389107757) (lf 8389107757)) (node (lf 9003056068993060733092) (lf 1022421580158320678) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277083) (lf 7010555469509138186272) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1220741) (lf 3457383) (lf 1153040264479834172) (lf 1220741)) (node (lf 1026919682362613892) (lf 86869740453918) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 1080966172667117626) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1153009474932572172) (lf 16175177957) (lf 16175177957))) (node (node (lf 96216999387275) (lf 86870479274014) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189316623) (lf 98962086723628) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965263) (lf 8322482266) (lf 7583965263) (lf 7583965263)) (node (lf 2023651) (lf 1153006176934510612) (lf 2023651) (lf 2023651))) (node (node (lf 47830836371475) (lf 102258474139653) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996881045) (lf 837765196256067630) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 140752723279892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106302) (lf 8560136009401529499670) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 846764701211852940) (lf 113258623877198) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148511) (lf 9371972909123995729972) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 140752723509296) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 7674728328156437577760) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3424627) (lf 1153035867104346182) (lf 204817)) (node (lf 1035923583082487942) (lf 963857187447685150) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 1035930176930496570) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 140752387670028) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 9060433964) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221927) (lf 927843783054671916) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1144046255204139120) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 7674638249566820237332) (lf 7852564533) (lf 7852564533))) (node (node (lf 204823) (lf 125353251864630) (lf 204823) (lf 204823)) (node (lf 450601) (lf 1080959575597465646) (lf 450601) (lf 450601)) (node (lf 140202699579599) (lf 1022407285701640218) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 7231844337501482516506) (lf 3383707) (lf 3383707))) (node (node (lf 88521357615247) (lf 117656804606038) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650795946142) (lf 102262634922038) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608659625) (lf 140754334236734) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178821) (lf 1153049058693939232) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384601) (lf 3506557) (lf 1384601) (lf 1384601)) (node (lf 15637749925) (lf 1144001175227039774) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 125352379449420) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507191877809) (lf 6493974567954688507918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 95666571755566) (lf 14027071633) (lf 14027071633)) (node (lf 7583703087) (lf 1080981565829988396) (lf 7583703087) (lf 7583703087)) (node (lf 16443449541) (lf 1022435872064864268) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 1044957169273602068) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 102263641702458) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648939) (lf 98962086740020) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 1153025968546758682) (lf 3326223) (lf 3326223))) (node (node (lf 122606218043535) (lf 9060712538) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 1080977167783411766) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 1044959922079203408) (lf 909411) (lf 909411)) (node (lf 3490127) (lf 999903582021468198) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 999913477626265638) (lf 90119)) (node (lf 8191210140627843104918) (lf 125353252028516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505150531) (lf 1035945568885194806) (lf 55530505150531) (lf 55530505150531)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 3020251171) (lf 963857189729648670) (lf 3020251171) (lf 3020251171)) (node (lf 43435743043599) (lf 8855401038958056620110) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419347121) (lf 7969714093854136991758) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812111379) (lf 963865986829303854) (lf 1812111379) (lf 1812111379)) (node (lf 7583703057) (lf 8053801004) (lf 7583703057) (lf 7583703057)) (node (lf 16443285653) (lf 1022399588314824718) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466164312) (lf 7010456384819777716246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579283) (lf 1080966174076698682) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 98964368441396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 1022408385884373028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 140752387784730) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3375457) (lf 140752387964976) (lf 1597579)) (node (lf 12013854883) (lf 139646903238776) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1080990361923141686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 1153002877862707212) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 86870478913566) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 927837185984806956) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 1080981566635507798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 1153030365788028942) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 98965106933812) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 837765192095285294) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 1022405086275698708) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884832075838) (lf 6494001593950499291158) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1548443) (lf 126452897726540) (lf 1548443) (lf 1548443)) (node (lf 4228341815) (lf 927840487338524724) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 124809469280294) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 1153018272367902752) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3359083) (lf 1153030369009254462) (lf 188423)) (node (lf 30239724199971) (lf 7895990176750040891422) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416069) (lf 8855401027962940342330) (lf 5436416069) (lf 5436416069)) (node (lf 7584211023) (lf 1153018271025725452) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124955787) (lf 9060139052) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049777679) (lf 5100716076) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 1080989263216902244) (lf 5436448785) (lf 5436448785)) (node (lf 2056371) (lf 999887088138846228) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279848181766) (lf 9060319286) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 95663552036910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 1022408384944848918) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105598) (lf 1153025968278323222) (lf 2105598) (lf 2105598))) (node (node (lf 18144022421519) (lf 1080977169192976462) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672815) (lf 9372026952319524274228) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500755017) (lf 1022435875286089788) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359035) (lf 999907979665391648) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3424633) (lf 999917878491414608) (lf 1187975)) (node (lf 335911) (lf 86869472100382) (lf 335911) (lf 335911)) (node (lf 1663051) (lf 1144016568390221882) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 5682272792713718054926) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 131950455947308) (lf 3288604689) (lf 3288604689)) (node (lf 105015105872015) (lf 102262903357484) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 1022399588180606988) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 8560136008302017871892) (lf 8523817079) (lf 8523817079))) (node (node (lf 270361) (lf 131950321729590) (lf 270361) (lf 270361)) (node (lf 991257) (lf 1035923579860729902) (lf 991257) (lf 991257)) (node (lf 122609909481630) (lf 124809469181978) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293449) (lf 1153011674895384602) (lf 3293449) (lf 3293449))) (node (node (lf 122606352326807) (lf 117656670634070) (lf 122606352326807) (lf 122606352326807)) (node (lf 516129) (lf 6040420406) (lf 516129) (lf 516129)) (node (lf 1080992019110461640) (lf 1044959921273897028) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 1153025969217847332) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 1153049059096592422) (lf 286739)) (node (lf 1318945) (lf 1080990363466727526) (lf 1318945) (lf 1318945)) (node (lf 11953940561512800755716) (lf 1144031961552699446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941731) (lf 17181925598) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 86870478536709) (lf 1812062219) (lf 1812062219)) (node (lf 3959808043) (lf 1026907584512950302) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 8486529207877977800782) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789224625) (lf 999890386271125518) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422740499) (lf 95666438078510) (lf 3422740499) (lf 3422740499)) (node (lf 97318457376912) (lf 1080990361923141676) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 1022408384407977998) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 6051252714582900473878) (lf 1007675) (lf 1007675))) (node (node (lf 12550627467) (lf 102263507845178) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 837768495059386420) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132933) (lf 1022425978070679588) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 1153011675298037792) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 999903583497863228) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 810734797835304990) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 131949449314358) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 1153003977374351372) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174300680324) (lf 86870479028254) (lf 79174300680324) (lf 79174300680324)) (node (lf 90673421238059478307651620) (lf 95665565057068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125265038) (lf 1144031961553010774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811059) (lf 1153040261392826382) (lf 811059) (lf 811059))) (node (node (lf 1220755) (lf 98964972961844) (lf 1220755) (lf 1220755)) (node (lf 1482805) (lf 95663551856686) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 1022424877485293588) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358953151) (lf 7010555464011580047382) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684894349) (lf 9060679756) (lf 12684894349) (lf 12684894349)) (node (lf 4228309039) (lf 9371909858729212428340) (lf 4228309039) (lf 4228309039)) (node (lf 135805324288167) (lf 1022420481317765168) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 1153024869437767712) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1153040264614051902) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 6862999530218191224862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 1080966172667232314) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 1153024868095590412) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600770206283894702214) (lf 102263641554988) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 125351036895276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595529) (lf 1080990362460094566) (lf 132505178595529) (lf 132505178595529)) (node (lf 9224480056518695862450) (lf 8560027921910960783380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 113258757996598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309015) (lf 8486430111093989425198) (lf 4228309015) (lf 4228309015)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 1153035863883120662) (lf 3227907) (lf 3227907))) (node (node (lf 34636696870935) (lf 113258624122958) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866543) (lf 102259682132022) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500738601) (lf 1022424880303865918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506491) (lf 999913477223612448) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3187075) (lf 140752388292696) (lf 1187973)) (node (lf 401449) (lf 837756398149779486) (lf 401449) (lf 401449)) (node (lf 13893198019) (lf 117655797940300) (lf 13893198019) (lf 13893198019)) (node (lf 62129454063665) (lf 999881590177972238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 8926494764) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 8053686316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777875) (lf 1022408384273760268) (lf 1777875) (lf 1777875)) (node (lf 8523800679) (lf 1153025968144105492) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 9060679734) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 9372026949020989390894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 23623041104) (lf 1022408385615937568) (lf 23623041104) (lf 23623041104)) (node (lf 3244301) (lf 8560081968405024210970) (lf 3244301) (lf 3244301))) (node (node (lf 87421577519247) (lf 125353251864666) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094042145) (lf 8053686326) (lf 4094042145) (lf 4094042145)) (node (lf 1080992019110232232) (lf 124809469542470) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260743) (lf 1153049058962374692) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 1153025970023153712) (lf 1138821)) (node (lf 10805829785) (lf 126452897906790) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 8053801014) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 5903597691702104670220) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 139647037456389) (lf 11476770955) (lf 11476770955)) (node (lf 12550791339) (lf 1080950780041494558) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 1035941172315209806) (lf 114912858267791) (lf 114912858267791)) (node (lf 8892402629997261095088) (lf 7010609502809062080526) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013723795) (lf 1144009971924451374) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026295952) (lf 1144046255204073516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511405016791359471638) (lf 1022425976594284558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050675347516) (lf 7231844335302459260950) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805797013) (lf 1144016568994218042) (lf 10805797013) (lf 10805797013)) (node (lf 68723570860077) (lf 1026919677798481972) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229124) (lf 140752723410980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 999890387479085088) (lf 3162395) (lf 3162395)))) (node (node (node (lf 303109) (lf 3359079) (lf 1153030368875036732) (lf 303109)) (node (lf 1026913085091496068) (lf 963857187447603230) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466154191170060422) (lf 139646433427510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 7231844329804901122060) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370651179753903570950) (lf 86869471903749) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 837768490630152236) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 126452159529050) (lf 5436465229) (lf 5436465229)) (node (lf 2007267) (lf 8559964871516177481748) (lf 2007267) (lf 2007267))) (node (node (lf 12147957909) (lf 98965107212340) (lf 12147957909) (lf 12147957909)) (node (lf 33538661720085) (lf 95665565122606) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 124809469132820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310257855) (lf 8560081966206000955414) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220749) (lf 139647037456460) (lf 1220749) (lf 1220749)) (node (lf 8523341871) (lf 8486529193584326639668) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 124809469362224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408175) (lf 999903581618815008) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335879) (lf 3457393) (lf 140752388128836) (lf 335879)) (node (lf 783718705347707014) (lf 837756396002263070) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 8855464078357723643962) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 1153030365653811212) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 117656670355500) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 8321941548) (lf 97318524510351) (lf 97318524510351)) (node (lf 131955422773392) (lf 1144040757646000230) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121131061) (lf 1153012774004375572) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 8926216246) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 963865985822670894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547387064346) (lf 140752723296278) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3482023) (lf 1153049058022850582) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850933027127310) (lf 113258758373454) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139650796044462) (lf 1026922976333217846) (lf 139650796044462) (lf 139650796044462)) (node (lf 108807751488355205487591464) (lf 1044959920871243838) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408193) (lf 8560262115688654241824) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253521) (lf 3416479) (lf 1253521) (lf 1253521)) (node (lf 11879653543) (lf 9371783745845017919518) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 8053801036) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 7674539167076483022862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 139646432804871) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 113258019799084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777861) (lf 1022424876948422668) (lf 1777861) (lf 1777861)) (node (lf 7986798647) (lf 999913476418306068) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942553) (lf 139646903238710) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 98961147215924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 1022424878290599968) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 1153024869035114522) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076303) (lf 131950455947354) (lf 122606218076303) (lf 122606218076303)) (node (lf 4765294659) (lf 113255738097718) (lf 4765294659) (lf 4765294659)) (node (lf 1007725) (lf 140754334302278) (lf 1007725) (lf 1007725)) (node (lf 3408207) (lf 8560136018197622521894) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1153030368069730352) (lf 1335431)) (node (lf 2617548835) (lf 131950456045680) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 1080989262411497526) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859787) (lf 6493920523659648335884) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 86870344515614) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 1144001175227432990) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 1144031961552732246) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 7674701296663068655630) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 98961147199495) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 810743594062610478) (lf 3959857203) (lf 3959857203)) (node (lf 135804653084887) (lf 1044959917650018318) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 999887088273063958) (lf 2089087) (lf 2089087))) (node (node (lf 10403094669) (lf 113258757996620) (lf 10403094669) (lf 10403094669)) (node (lf 68723570810925) (lf 98964368621620) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 1022424878693253158) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408159) (lf 7231916398394055458848) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1351813) (lf 3506535) (lf 140752388063292) (lf 1351813)) (node (lf 1368103) (lf 1144001175226777630) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 102262635069498) (lf 4899528773) (lf 4899528773)) (node (lf 16108069092) (lf 1153011673955860492) (lf 16108069092) (lf 16108069092))) (node (node (lf 96217938927759) (lf 86870479306782) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 98964099989548) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465169) (lf 139646433460314) (lf 5436465169) (lf 5436465169)) (node (lf 2023635) (lf 6493974571253223391252) (lf 2023635) (lf 2023635))) (node (node (lf 47832447049751) (lf 102263507337270) (lf 47832447049751) (lf 47832447049751)) (node (lf 846776247694688404) (lf 837765196524503086) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 140754333892628) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 1153024868766679062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 113258758094926) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 8855473082258443518004) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454243941) (lf 140754334122032) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 8560172043696106668064) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335889) (lf 3506547) (lf 999917877820325958) (lf 335889)) (node (lf 1035923583015338118) (lf 86867458834462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 1080966173204283450) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 1153049057351761932) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 125353251864620) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155279) (lf 963872580610506796) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 139646433460344) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 8560081965106489327636) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 125353386082358) (lf 5972893719) (lf 5972893719)) (node (lf 450585) (lf 95665565417518) (lf 450585) (lf 450585)) (node (lf 122609976598687) (lf 1022420479841370138) (lf 122609976598687) (lf 122609976598687)) (node (lf 3178761) (lf 7305631313796454940698) (lf 3178761) (lf 3178761))) (node (node (lf 105014166282395) (lf 1026938371710943318) (lf 105014166282395) (lf 105014166282395)) (node (lf 516157) (lf 102262903357494) (lf 516157) (lf 516157)) (node (lf 132506789404873) (lf 1022425980218163268) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195205) (lf 1153012775078117412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646745) (lf 3539325) (lf 1646745) (lf 1646745)) (node (lf 15637815465) (lf 927828392710619166) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 1144046255204073548) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347177) (lf 7010483402019495477262) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14027202705) (lf 837765197262700590) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 117655797940268) (lf 3288703017) (lf 3288703017)) (node (lf 14564237461) (lf 124809469067276) (lf 14564237461) (lf 14564237461)) (node (lf 16577781975) (lf 140752387735572) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 927843786880041018) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 1026919677798301748) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 124809469231136) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 1153029267081691162) (lf 3178773) (lf 3178773))) (node (node (lf 122608365592727) (lf 139647037456474) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 113257751363638) (lf 13624729795) (lf 13624729795)) (node (lf 1007727) (lf 140751447810128) (lf 1007727) (lf 1007727)) (node (lf 3178833) (lf 8560145025396877279270) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 1153035864956862502) (lf 155655)) (node (lf 8191210140627843104910) (lf 125352379449351) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55530505183301) (lf 1080981565829988406) (lf 55530505183301) (lf 55530505183301)) (node (lf 614443) (lf 140752723837016) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 3959791659) (lf 963857189998084126) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 963883578008715342) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057660081) (lf 999887087736193038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 95666572050478) (lf 3422724115) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 8322236460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098997070428668052) (lf 1022401787338113038) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1024123) (lf 999883789738131478) (lf 1024123) (lf 1024123))) (node (node (lf 10671579275) (lf 1080966172666970119) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 1144013269854765108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 1022413883442593828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 1153049058291286042) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1153049059767681072) (lf 1335443)) (node (lf 1351717) (lf 139647037456504) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 126451891093558) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 5903633720499123699724) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 927828393583034398) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 963865983540641836) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 9372026971011221946454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 999913476015652878) (lf 974931) (lf 974931))) (node (node (lf 1243022085866012676) (lf 1026919677798285319) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12550824099) (lf 95662612332590) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1022407285298987028) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529086) (lf 7674593214670058078230) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805747853) (lf 131950321729612) (lf 10805747853) (lf 10805747853)) (node (lf 4228341807) (lf 927840487606960180) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 1044959919260631078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 7010609512704666730528) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3391851) (lf 999913479236878398) (lf 319495)) (node (lf 56628540137507) (lf 783713204634501150) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973286981) (lf 963872582892437562) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 7010609501709550452748) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198697611) (lf 102258474057733) (lf 113811198697611) (lf 113811198697611)) (node (lf 91276186993368266130636814) (lf 113254932594732) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965257) (lf 9372026978707803340900) (lf 7583965257) (lf 7583965257)) (node (lf 1859795) (lf 8560009907512451268628) (lf 1859795) (lf 1859795))) (node (node (lf 118208171548823) (lf 113254932594693) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098981675319459988) (lf 1080959575597350958) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901705) (lf 1022420479572934678) (lf 8120901705) (lf 8120901705)) (node (lf 17249059056) (lf 999907978994302998) (lf 17249059056) (lf 17249059056))) (node (node (lf 34636831121431) (lf 1080977167783411719) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672799) (lf 98964368982068) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500754985) (lf 1044959920737026108) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 8560181050895361425440) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3449251) (lf 1153040265822011472) (lf 1253511)) (node (lf 7046766631) (lf 86869740535838) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 113255738097740) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 5903633721598635327502) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 8926461996) (lf 5436088337) (lf 5436088337)) (node (lf 131403384938639) (lf 1144016568389681196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 1022401787203895308) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 1153024868632461332) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 131950455947318) (lf 5972959257) (lf 5972959257)) (node (lf 11511308763640348606488) (lf 1035923580129165358) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 139652943757470) (lf 140752723329050) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326217) (lf 8560036932408750424090) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 117656804851798) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228259873) (lf 125351037075510) (lf 4228259873) (lf 4228259873)) (node (lf 1080992019110461608) (lf 140752723673156) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162439) (lf 1153030367264423972) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 7010609521500759752752) (lf 548883)) (node (lf 270367) (lf 126452763656294) (lf 270367) (lf 270367)) (node (lf 15369543875) (lf 125351037190198) (lf 15369543875) (lf 15369543875)) (node (lf 2056429) (lf 140753058463843) (lf 2056429) (lf 2056429))) (node (node (lf 2885902347) (lf 9060139013) (lf 2885902347) (lf 2885902347)) (node (lf 3154468875) (lf 8855473070163815612446) (lf 3154468875) (lf 3154468875)) (node (lf 122609573945547) (lf 1026933972792016974) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419117745) (lf 1153012773601722382) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10134659219) (lf 95666572296238) (lf 10134659219) (lf 10134659219)) (node (lf 131953275027624) (lf 126451891093548) (lf 131953275027624) (lf 131953275027624)) (node (lf 47834326425623) (lf 1022413881966198798) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089211) (lf 6125039690877872898070) (lf 2089211) (lf 2089211))) (node (node (lf 102815008776339) (lf 102262634921991) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107771) (lf 9371783757939645825076) (lf 8389107771) (lf 8389107771)) (node (lf 130307766132901) (lf 1022431475628900388) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277079) (lf 7010510433512864399392) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8560145037491505184828) (lf 1089541)) (node (lf 125906229436579) (lf 86865042833438) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 131949717749814) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 5903651734897633214476) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 1035914784640122910) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 95665833492524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092016033906830) (lf 125352647884890) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 679987) (lf 140752387686414) (lf 679987) (lf 679987))) (node (node (lf 12147925139) (lf 98964099989511) (lf 12147925139) (lf 12147925139)) (node (lf 4094074917) (lf 1026916379263418414) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 1022425976996937748) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887647) (lf 7231916392896497319958) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1319053) (lf 8322121733) (lf 1319053) (lf 1319053)) (node (lf 4228309023) (lf 98964100300852) (lf 4228309023) (lf 4228309023)) (node (lf 128108608413863) (lf 1022421580829409328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 7305766425083811184672) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3375473) (lf 140752388079678) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 810734802398773278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 102262635184186) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 8560145011103226118156) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 8926101548) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 126450682740780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595473) (lf 1080990362728530022) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 1153011674492731412) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 117656670355510) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691307031) (lf 8855364992568851546158) (lf 3691307031) (lf 3691307031)) (node (lf 14564384921) (lf 1022435872735952918) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 999917874599100438) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870927) (lf 113257751363591) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866527) (lf 927843783054671926) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642313) (lf 1022431477373730878) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 8560226086891635212320) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3219847) (lf 1153049062452035672) (lf 1253509)) (node (lf 7046832169) (lf 8855274911780210950174) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 1144031961552699468) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992464) (lf 1153003977508569102) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 9060712492) (lf 11879456911) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 8322121772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1022413881831981068) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 7969876226739257507860) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 8926494774) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 95665834098734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 23623041056) (lf 1022413883174158368) (lf 23623041056) (lf 23623041056)) (node (lf 3260685) (lf 1153018271965249562) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031895) (lf 125353386082394) (lf 105014032031895) (lf 105014032031895)) (node (lf 401441) (lf 8322121782) (lf 401441) (lf 401441)) (node (lf 1080992018976014504) (lf 1044959921408114758) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342663) (lf 7010555472807673069606) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 7674728336952530599984) (lf 1204357)) (node (lf 10805829777) (lf 1144040758115811430) (lf 10805829777) (lf 10805829777)) (node (lf 47834058006599) (lf 8322236470) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056431) (lf 7674485122781442850828) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 86870478651422) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 1080950780309930014) (lf 11745452171) (lf 11745452171)) (node (lf 131406606508239) (lf 1080977168320561230) (lf 131406606508239) (lf 131406606508239)) (node (lf 9445818464107209818288) (lf 7231970431693979353102) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161207443) (lf 98964972421172) (lf 14161207443) (lf 14161207443)) (node (lf 131953274978448) (lf 8322482220) (lf 131953274978448) (lf 131953274978448)) (node (lf 12618104419007622332438) (lf 1022431474152505358) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436586065756220) (lf 7305631311597431685142) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805797005) (lf 113254932774917) (lf 10805797005) (lf 10805797005)) (node (lf 4094074925) (lf 1035926877187440692) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041039229092) (lf 1022413883576811558) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 1153012774809681952) (lf 3195163) (lf 3195163)))) (node (node (node (lf 565253) (lf 3408231) (lf 1153035866433257532) (lf 565253)) (node (lf 8412526037914533249156) (lf 86867458752542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 139646433460278) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 7674566187574735667212) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723237347941498886) (lf 86870345056286) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 98961147199532) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 131949449314394) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 1153003977911222292) (lf 2007251) (lf 2007251))) (node (node (lf 1482901) (lf 1144013270325116980) (lf 1482901) (lf 1482901)) (node (lf 93091568025196665124454420) (lf 95665833558062) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 1044959918052671508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203773386943) (lf 1153018271696814102) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1548437) (lf 963883578881130574) (lf 1548437) (lf 1548437)) (node (lf 8523341855) (lf 8855464075059188760628) (lf 8523341855) (lf 8523341855)) (node (lf 8781695141208057757862) (lf 1044959919931719728) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 1153025968949411872) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598023) (lf 3482023) (lf 1153049061109858372) (lf 598023)) (node (lf 8486285992611741450374) (lf 86866519310366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 1026922977675739194) (lf 15638012103) (lf 15638012103)) (node (lf 17114734831) (lf 1153035863212032012) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 117656804573228) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155303) (lf 139646432886828) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080978823360086160) (lf 1144040757646032998) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389566565) (lf 7010555462912068419604) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 6040240135) (lf 1677910037) (lf 1677910037)) (node (lf 450613) (lf 963865986091106350) (lf 450613) (lf 450613)) (node (lf 1558312547386998810) (lf 140754333909014) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850933027094542) (lf 1144027564110495822) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139650796044446) (lf 1035930175722176566) (lf 139650796044446) (lf 139650796044446)) (node (lf 108807751488355205353373736) (lf 140750239850558) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522881) (lf 1153040262600785952) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384593) (lf 3441021) (lf 1384593) (lf 1384593)) (node (lf 15637749927) (lf 1080950779504328734) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 8322236492) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 1153006176531857422) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 139647037456428) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 117653784674348) (lf 1450033) (lf 1450033)) (node (lf 2007257) (lf 1022425976460066828) (lf 2007257) (lf 2007257)) (node (lf 7986667575) (lf 1153035863748902932) (lf 7986667575) (lf 7986667575))) (node (node (lf 972865490711134356) (lf 139646432886791) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105016045559987) (lf 927840484519755828) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 1022425977802244128) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 999903581216161818) (lf 3244303) (lf 3244303))) (node (node (lf 122608365592731) (lf 8926462042) (lf 122608365592731) (lf 122608365592731)) (node (lf 5033746499) (lf 1026933971449659446) (lf 5033746499) (lf 5033746499)) (node (lf 893003) (lf 1022435876628267088) (lf 893003) (lf 893003)) (node (lf 3440975) (lf 1153024869840420902) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 8560226095687728234544) (lf 1597575)) (node (lf 11208532131) (lf 1144046255808168048) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 125352379449398) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 7674512144379207122956) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 86870478733342) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 810743593928343596) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439694991) (lf 1026938370838528086) (lf 122609439694991) (lf 122609439694991)) (node (lf 958563) (lf 8560145012202737745934) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 927840488210939956) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 810743595539005486) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 140752723230734) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832141422) (lf 8560009908611962896406) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684845205) (lf 9060433996) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 1144013269854945332) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 1022425978204897318) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 7674638256163890004000) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3539303) (lf 1153049060572987452) (lf 1613957)) (node (lf 30239724216359) (lf 6641611579735509680158) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 1144016568389828666) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 8560036924712169029644) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 1144001175697211422) (lf 113810124972175) (lf 113810124972175)) (node (lf 25841409253391) (lf 98964368425004) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 1035953266674679908) (lf 5436448841) (lf 5436448841)) (node (lf 2023603) (lf 7010483405318030360596) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 102258474139655) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675319574692) (lf 9371783754641110941742) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973401673) (lf 1022401787874983958) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099197104318) (lf 7674701301061115166742) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 18144022454295) (lf 1026933973664432206) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576082975) (lf 1035926878395613236) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500755045) (lf 1022421581634715708) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 1153029267484344352) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3252619) (lf 1153040265150922822) (lf 598033)) (node (lf 1384489) (lf 1026907583170396190) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 9372026955618059157562) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 999880490666328078) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 126450682658821) (lf 2214731789) (lf 2214731789)) (node (lf 131404458762415) (lf 102260621656108) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586627) (lf 124805308178464) (lf 6107586627) (lf 6107586627)) (node (lf 16443547829) (lf 1153018271562596372) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 126450682740741) (lf 2214797333) (lf 2214797333)) (node (lf 991287) (lf 1144009971320176686) (lf 991287) (lf 991287)) (node (lf 140202699579551) (lf 1022424877887946778) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 7674566195271317061658) (lf 3211529) (lf 3211529))) (node (node (lf 122606352326811) (lf 1026938371845161046) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228358193) (lf 1144016568389681206) (lf 4228358193) (lf 4228358193)) (node (lf 132506789404841) (lf 1022431477776384068) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 8560081973902582349860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646761) (lf 3359103) (lf 1646761) (lf 1646761)) (node (lf 1044931881915957412) (lf 963857187716382750) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 8322482252) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 7231844330904412749838) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252850316) (lf 95666571935790) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288702993) (lf 117656066375724) (lf 3288702993) (lf 3288702993)) (node (lf 16443449493) (lf 1044959917515800588) (lf 16443449493) (lf 16443449493)) (node (lf 139654554501334) (lf 1153049057888632852) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 50031738707979) (lf 963872583899070522) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 1035926877187260468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 1044959918857977888) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 1153030366593335322) (lf 3195157) (lf 3195157))) (node (node (lf 122608365592719) (lf 1035953267547095140) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 113258019799094) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 140752723771472) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 1153025969352065062) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p29887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44842ab4931902e20643ad8751104a1e742b881d5096202bc05884ab1749074e0bc8bc70e0e0b3c527846512620e8c8918bc90e5a2e0c1078baf0aae205c40c875b0ea220943ce856f03a614f409c813d1756138c29a51238e3a1d12498c7450c320b3c527871112621d0437d8b83175604f488883af1e8144460898152a113190c3dbc6f10e3d0b3e3db818921120b3c3a25089859e2f245d7911107460f2c5c18b210de22e6c8448abca2230b3c5e48b830762413a883c30f20490b3e38883cf070e1afc88e8b83059e199432e8b21224a2efa3dbc29516422af430f861b05022ebc8938bc90ca2448c5d58b830de21edc8888ba508d6441c5e351298e8a413a891cbaf224e448c5e45127852a2c8414c861b12620f3c88e86f917062efc12e912584920eb47fd512389ba1bbc14a8b210ca21c2c5c183c50e4e220c3a888190aa644862348b9aa21f18dc887871ea23f1394273802ca23b1c441e787408a7302fc186431384fa0c32187c31300ee0c3a299c5390d7a14ca88dc6510e121bc41e28720a23311bc236802ca22f1c243898753222b1c2437686490e41444611e824922222efa889c57b0cbe444621786fd0b71443e3a98718a21b0f3439d510b84ee09cc2cb51098af615fc12b51078e1218dc422875b10e21c4c34e869f210e1c7a422c817108a154c3558608a20b1d6c4228608a2071824164884710ea1ed240fc757103d440631a90ff8e12135438990a390e21d6c40b887f21451356235864f0e121a74350871f09aa154a87ec8751031135626a8818a1f70c0433848399072221287cc6a70e3d43de2be857f0059438e871871ea1eb1bbc38f50f390f21fce42b87f2a1e3063c0c8802ca1df19c4876c87310ea2142875d07d109d43a6234870921cf220c3a8881910fe1d6c43887130d42154a86fc64321b71c2439047c7860219ca3dcc71121b51d56112825c890b032414a83cb05e10b3e1678bc921ba2f1c242863715791d4e86b887e890b182c30a875304ee09cc5e38485059e2f2487187070c7e1c8443f875b10e21c542d3c39b1579121636786d70b2e2ee2167cbc70ea609d403b863f047a24c433186570cca19745d28bc316422efc3148b8304ba008c06783ad059e2e2c2428731079e293c17d80b11d25121632b8bc30cca2c8417d90150e5e404a167c6f50e0e0a3418f82cf06da0e5455e42cf8aee1f1c3e587510eaa1ed441b8849059e169c24286088eb31d643dc50dd87622e0a3dbc7090f6d20e64338838a1a70a341644753847a434c10f90dd1642094c32d866517922f0c5df86ed0aee18fc38f88850ea620e42d285bd17721b7486f5085a10a1822872c41f0b4d437615a90dd179224c432e825aa1c71bc45c150dd856a24c486e8bc30caa096a3dbc283076a1c9c44387550f6e0be416450dd975e1c2c31f823d17060f143788727110e1d543db90dd05062af2870c31f06d9437e30a860b21bd1c7e384871ea1bf165c845859ca1a724c486947f18aa611ec40b88810fe1437617d82c8a1b706241c350d9902e435e4408870a1ab215c3db50d384aa198412c50d1909a1d8a867c3f908650d1e01e8273043e08da19ec33d0d720d1a866c04f04ea0b5c12a405980ba016404380a6a0030c841bf4fcb8d7e1b2c2984fc384ca40027e0cfc11f8610fc7e550cb84da09c47d14fd5a1963f542268fcaa197113c2258fce9f8311042258fc0a193087c11a4fc78dc20d027ded0c91f7a11147e74fb99f723f1c21e8fbc9f73110c2248fb8a19311342248fba8937126c83b50c5809e4312863c3d30cca0f5a862c259005610d2861c4530926135a860c05108ae020285fcfdb217b19b47e850bb8af61c3c37c86cc8f4721bc3d150b984e6013c10f8258a16f013c13a825a8fcf21b43f3471b8eb621c438d50b58e0e1f143e6875b0eae21c440f85550aae1a842fb871aa1671abc2ac50b188c20202857c5f30e3642b6438875b0f8a21641b686050d6117ce2f985f90d620db442d88670f9142ae33384aea15322043e250a7a13e15b2852c881104913563a8888289a3134403c84d4a13712d4233847aa0f310a40164cb1896a15c2586c321068917f658685fd199d31662bc8594951f1e3442f87768bfb18dc66885fd0eb621c438490788bfb1f1440b887f19a2333c84d8cb10e121c7c2ff87230746154c54785fd18b1428e384864f08d61c7c35385528faf1d643eb50a182f60dd284fd07d1049427636c8637073a1c5284dc6f1184942663849098a1271c24849875b10e242343e387511106426639187250d3a17c438a508d86de1a8c84650979106425643a87c6a1271c243e2887f06de1aa43915091863a0db2847c4b50ad942361b885f90e29422e22e85ec96c71c2440b88190eb61d4443888830e2617c438f4a8f8e221c2438f8a8f0bfe19442ab8b6302f20a541c350898e121c8c4418751103211a431c90890d56154a844c7090ca20a0c39090878c12220c842c875108d420e36886350e29420619382588bfb1abc30085fd21020e3c1b65081877a309283fc70b02f60dc283ec88110fd41ee31b907987361c62648c13706812a3e61286f1064e2834391871f07460f1c1e2863f0c9e2a3c5b18c91052a032417a82f104ea096283bc3fd087141d6233841f090d41ce03a807b062d179e1468287155917962f2807f0bcd) (ReplayFast.packedGroup 6 0x3aa42d082bb16c91c5675891cb0576291a335c13b04b605440b98599966a309c17d90270b7a307c2bc825b1fe6168480e843500560fe42ca85990dbe08ca0b9c173152e47220b9cf35152e0d3c7aa413b84b60d7c09d807502e62c4c813817502de170c7d28f3714c207140df8e93239a3dba0b9c07506be3cd43358173222205b40a98fdb0042032c75891cb05762902335c5c30cda2cc47008dff05763aa42e8c0cb0136173e04e862482e7098c023815500ea18a4707906b1eaa19ac07485cf0a7a05d40b98fdb1dfe040c2e88b3114c20aec0df8eb1239a3e1a2e8c0330da21c1c373870510d2218c42b8875107621cc2d18715087e0cc4090c061024245e43af45cf85f6329209dc25b06be054404080d523862c4c7f990271b763cdc02385d10b9e170c2e4815b12be30145308c1b00c204ec36e875f0b2a21bc27e877f02463b7a8e1c35f2386170c17d8b30a3870bec2a88ca5965615048374a97952e2dae7f9834f1e6d2a5e79a866d069e3d32549c25b0bda471403a8a93199e2dac6178a97194a0924888816d02a600840658f699ed23e5c0e08e8e95272a4c5b78c3319a609247f98f35a01a19b48034a9380ea470c589817502de2a4c6148a670b863cd47d181bf038a3db474891cd8132032a8e5ceb103823e1a8e2c25b0bda05448e24a93a392170c5498ca1027a3cda8e4cff1069e3cd2652cccf16d630bc54b8ca5238f092409e8f2aa38b2abc8e291c7204e170c1af8c28a38f333c5b58c2f152e3c9465251c596de32a454c8c3319a63c9609e82491e49470e17d835f166d2c4e813870320452abe58982fb06022aba589cb6b05f22c4a1ffc4350afa0ffc36651c18d9a04748dc51bf8c3e0a6c14c86cd237b13a4275802ca3773eb481b856b207546e630f861d014643da8dbcfad07de40428dac6490b491246078849123650ff61fe8432a367027406651b18096013c17751af8e161c3462851ad8c6608a415651ab8e161c2465e47278c9a1bb439351a988ce12d424451a787de3f628b5cea105763ffa5b3c6510c922d9a7d7c02508de45aa77ac46f018a028a779c069003a08da72fcef51cbe120c7794f5b9f5e39f42418fb09cff39fc78a81cb1eb51c6e383871a8ea31d4443947218e0e1c828d2c6d70c5e435e38387148f63215c3d84845a1ae21128d1c7950301468614690b28e2f1c1c38b5091851a42423fcc6550d251c8638a90d70e411f1642b87f88e371c6c3e2519f850e0e34859519d8c361a5a8cdc6cb0a0d466686a87caa32f08a46c4519584c2369a8bbd17700c1464e16a82dd070d464603091770155463e32b873aa31b19542da518b8abe44f23e9d0a90fa5462601d803f0a0e14f42b64817902e2204412856ca30f083c7ec483390ae20ca8c2c6490b451d8642f876100c1459e8b38060a2d301848b4822aa3071b5c317857506860d0411383890b121c54418c83110ce21da8c0c2d704ad1e264368788a2ff455440e517d8a1a26e23b1c76300c145ee15d850d120945e6437877ea2ef1dac3af4d8387de360a8bac103028145ce0b7814aa2d710d42574b3da2d631941da8b3ca2d70eac8b55171863a0c7c5c247bf90ce1efa8b7c5370ac5216e433885b0d611dce4368772a2db0eac1d88bdca2d70e9c5b8476b90de1daa6fac17501f202026d5ce131b5616846fa49ef93de27b404051698f461d7a3b1c763024621343c151678ec2217c40047a590be1e928b2c0f10101458e07d821900fa135a886c70f0cca44323e7c7cf0fb220828b0c70f0df2197439d515f8e1a0ef43ad515d8ae24296852881685230a1c148822aa2b703e410c5141a2821cea405c8671015211e32284b70c12211c24347fb905e1fea8acc7d90f9d455e22f8532a2ab215c41d50e18e1a0ef487051538e1a0c7c1dd836c8e4321fc3e287090e421aa41b65149a15221c2859c70d074a438240cc70d075205ec40c836f0c0e42ca872c4dd0aa5438e386817b0aad437607e84d920ff01fc18b4819875241fa3a8c875104d169e2bb90e483a7074c40c875111061c2486e85a683a71c240e9914921c617fc3278ba5175e154c35384dd0e462eac1db855d149d454637686490e3d453e07780cca29b107c2d150f98e6243e28a4cbaf22922f1a8a5c39b05f20fc2392cbc7076a19443848725175e45268738b9a8f2b21b43ca50d1a1a201828a3c0b11d5d211e42388750fe91f0e41187c2a28b137428951438e220f3439f51418d7e0dfa89fc6430e3d21264248608a27b195c39c513b827a3d4a89cc6fb0e7144de3a88872a1cf1c2c234863521cd44d614a8624a267032425551318e220a541e6866506fe1afc3a0512f9102205a87cc70b0aae15542ff90f8a25b1c24392512b904e15c2893c20f0ae1169e3ad8b82859f193c39241d383a62f1c1678fd90362169c81e482d8cae1cfa167c2cf041e293a0e9c2cf149e20b45e382cf149e074c3a2820f079a2c8455e91258e0e18dc1cd82f90e3244861f8893190e621d43ea41d383a60b3c52787110e8a1d2c10786571f6a1d0435f81b10701074e1678a4f03a624c4107819b1f691d6e37887228e631c1c43f88830eb61d4443888190e6124c61678a4f105b0ebc5c147578eae20b20e9c1d30e891cc62ab85550bee1a8438941d38746074c0bc8bc7059e293c1e687311642083c4988baf0e0e)) (q (ReplayFast.packedGroup 6 0x2c42358eb10e26034443c80ef22aa0adc4215083a0ee04ec84186fb0e6e41a433190c917f5420e36e8c251666193461686d1027641dc2ad8bfb14c602c487285790df61c3c27186cd219e316443984f5210614da872c6270e262fac43c87c52351433e5318b3317f602c42f6807701a23aa4864c4b517d5428674481c71cdd4276107856ea12309f42f4508d88d6154a841c11502954206089814aa0ef41dc617507b88d2155a83bcc2d1666298c83d8c308b4b1b4483b42b78b4a0adc813507b8da20f24612907797d641d631a911682770c3c09d500984f208ca800c27d0bd93ebe33187368fef1fdc40585109f4703bc0684e9198620f2474844a78c32129a09dc96702753db680485a120bd3cd6381906c9e4b0fe421a4ef3857e210a748c3db209d384e01891909c1f1c1c8c1484788ce211a3f8c70b0fe13806383910e9aaf1c1c85745d1809617422fac0191f5d17ce2fa85f2994b1c1c84648818de64532437c70f228121b631490e890cf1c3485048658c9641d242fc57723692176388919290b31c348484857808a45d242ac57723092136387918a9097013c8c04291806a0a42424c70b21c92106383907a8eb71c243ad482f81ea0c5a1b8c70d06e1161e2ba85868b4715dc2d1422d806a08b2115c0350455102601b8408881700dc20540a78062029a054c031015102ae01880aa828701140a14141808a05020a2c045028904fe022813e824b00cc09240b3808602ca05bc043016d02d602180b48173010c05c424d808e0932127c047049d092e023824a825300cc094440d806e1032128c04704a1049e0198126824700cc09144238092108a212c0490849108602484208e471c2439145a58aee16923b2c8810ec9201e44088068027213400947e1909a1f823b7c84d0edd200e42688408ef321343bc47ed909a200a3f5c84d0fd91d3642f874c8fbf217c3ef47ad90be1eb23c6c85f0f191e0642f87808fb3217c3f547b38fb21eca3cfc7d90f3d2036417880c9087215c424482390ae21523f2c86710c91ef643387bc8fa31f443f248158fa22052402c7d110091fbe3e887ee8fbb208c42147bb90461eea3d7c8230f5d1e9e41187a68f5321bc3ee479790de1e5a3b3c86d0f511ac642e86b08ecb2164358460990961822030c76700c11d7e3b280608ebb1d7c030474f8eba0182009c74f00251d363a68012859f1c24167436d8e1a0db21bac70d06e90dbe386836e86e71c341b947138e0e1c4a38cc7070e312e0638390828aaf1c2c2ab45538e16154a2aac70b0aa9156638585588b1315d42c4458b8aea162a1fec05107f92dae02591b296cb01348b94b318e1e463a589c04b229d2a5e2bd918c905b1c3c4164a938e1e44f24afc665228521fe38791388eab013c3aa48758af2442a439c051219d12163338484908b013488848358c9e43d23bfc7112001126e028849a8e8309cc8644255809e095212bc04f04ad0966027825884bb013c12e443580a210d221cc051087110ce028843288630144218443780a210da39fc05120ed1cf6387873c8e771c3c39d47398e1e1cfa39bc70f0e711c9e387874084b7013c12d4235807a08d238ac04f21010e1e3888386880315f420040cf8096033a069c04b01a516e62bd85b8829b01340a6414f809a053a0a9c04d02a50546026815081a3012c06840cb8096032a066c04b019902b601c80ac829701340a545978af2165a2cdc5790b3516de2bd85b68b6b15ec2da45b38af616ca119c03d046508ee01e823a846f00f411b4239807a08e2209c03f08250dfe388837e87031c441c043838e220e0a1c2c711070919ae383909c8b3b15e42ce4491809612422ccc707235d165638391aa854300f4779427f809e442209dcc2f166604ec3138beb15a20a0c61686d1166630943268707182611a4422871282e70a941508e3c827730bc09d8615184a301c3798b3314c630b4368859918620f2488a887f1102218441d8c251666298c61883c9222a21fc440887102e609fc12d877e84ff30b461285bf183a16ec335870704fe08c42ca45999666301c6128663086e2fec38a841f00ee4074830825b0e6e400c15c90448b2b2b4484e8b80827716546128c070de62ccc3268577185e1c1c4b28151185a04ec368807710e617942bc87270b32169441a888110c220ee2a087048e4f30b460385510a82408a2cccc2d184a301c3798b330c9a15dc0a882b90576166443a8c310e4e21fc443888110ae218441d87050a1a168a43acc2d180e1c3c2e885510a823ab2439c6f30c9a15dc7098e11204e3d542e88eb1057640342d2825d106a00ac440843510c2418c28687048eff0f6c7ff47159666301c6128a63086e2fec06880b1083e3a922cac59512ca30b409d8551184a16fc60e85790e064024335c6dd221516565998173847a16ec616859502e516667378d551aae174209dc5ed152604ec12d81510b321c5433590268e2b33346168a9516d23c94651466b82a2096c2f68b6b02e730942df8c1d0af23fcc2d08173203916660a8825b0b3233346168a9516d2471c651459986be2ccc2cac2f915a105ce36e843507f2165209dc25b027619ac2cc807502e644440b681530052008421a80cb0e2a1dfc7f98fa51ede407474981c10b422a423bfcff11eda3e8c74881c1148e092454847159e6a42fc38a866d20b6) (ReplayFast.packedGroup 6 0xa341654f2588a23c9293ec21d04552bfe1c68afe956b0e6c1c78399156949ee107912d213e15c228bc6370e31075e37b83af027a075c2418516a4f305b40a8527781da034293ac12524e745e43c54e7d839639f291bc3cd246d49c614a877ea4df09ac868526d879a0a5488686bf070d49ae3688716a4d30e041c186bf0c361cea933c76f0f05499603a8314a4c70a541c3525fa1a2497a930c6e50e4521be1e6886ea4bf204c2a5525382f6494a92ec3b724a9496e31a8718a4b3044c0a652578d4e17fc2a951258766449290bc3b30506485a91ac295246a46aa92ac88910f644b439185f10d3a1c4a925c17b0752492a929c38f0752482a927d24f18814946201853d2439493e25a8c3aa49b186c1c3524b871e3292924c6e5245d491e37086cca483208440f915911124902922c65f0dfa10bc2d9524388c617ba36dc2290db616221e3c3c70eb549061e1912d0e461804354837498ab18bc62a521f872621621b9d21f06e5489631a9224a47f19941e68726a47b0e7c8f9c32123e6488a3bfc39f0efd3afe0d0819b1d7d488e1cf9222a37f0c848df877ea47704dc7e352398d42450291bc295221a21bc35f9235834a0e1a919c46921c548c688c8624a45f1c4c3a98722a45b46fc1c246038c06154a915c387034a0dfa914c0910059489e37886eb19b5489631b8aeaa4470c841c052218e621c8a90fc6070aad487637081370a0d486e14d8382a4331b6438b5153850e0e548a952178162194c165521582a6211408a8380a4271d843bb521184923ffa907c0b10ca646a2906c6d12281482e85a836ea41305bc0a8486f8cca0a54437520782e2141a902c0790431480e86c8556a40301d426c51ff86420d028fec16d029547e632782cf096a47e48d451fb8bee1c4a8fcc1c90ae147de19086cca3eb1d442b751f3870a0a541ed51f1889a09c48b3d167099547be40f88890e45471e37286d116c504ce09991c6a3db18bc36b8712a2eb15048ba908282771d2c09d40d38136034a8f5c299229b0a6c88f4a63882a14c2245d1e10add04ee531813b091645348f4c6f90cba1cda8f3c6370736435a5b1cb630aa617dc2ff87130ea61c7a8c0d0970e45122e2458a63182646048a6cc31185a30bc372914d23cb0edc3915181a30230ba8f1c5410add46062ad8c07230230b28f0c827104a44dc83e87130be21c7a8efd07d0aa617fc38f51dd8b7610542d951db903e15528ecc75321ad08861108232a3af0fe421851d5a28212d4864d0c910f5474e43d87572139472613b85eea31706fc7a250e9852e02ec178448b97f604ec2b485650e1e1be432e848b00f201f403f84270b6616e423084632316095487480270d6e052c29b518b82761be432e85b922c2298c1728219041e44e67e88fc909063a22874c13b0af6462a245cc2f14c62fec60985690aca04ec616865d0df21c3c23586d122722ccc32980b121d2474c3fa848b082a47242d951d3a26e1c4c31786dd1839472609d85b904ee1b742f750e994c62fec59980b10ca630b4368813b21d216cc8e485b8a1d311ac20a848b21d21fd28e4c13b0af609dc8c5c255044a138c366518384ee095289cd10d22722f6215bd0fd0aa504ee09d8c251826462c8a88c31056e460a8a1c4090fa2018209dc13b185d43a689b91428277460c6168c250276156c618914d22a104ee2b48c2d027601fc03c89650df643a4271854d00fe01f403c85e52182117436e91c8a3a3083c8e7cfd71f92143479051cd852a0bd2358c81f0d61472e04c80caa393141c29b91c7821e052a8e2d13710c50ade53191090df646145fd8b33056e02c403a80d11d5d462e8c58c2ea3871f9440d51b5873e0e128d9c75f0f5e092a149c2f105e60a4c12c51af8a22202c40d51ab852a0dfa8c7d18f0aad464e04c80d2a323469c8124f359e6a41c28c7d0d921ad4636138826510bd04ee09d9182826b04d41a051738206453e0a191478f121d3a09dcc25027601ec03a8c2d0bda43a4618914f22a144f636e8c58a1d3298c874918522122ccc068914717f543a637d8a630ab62fec609846b21d2443489e8bd8a1d32fec6128a631666096c06880b11d1e3ac42d087031d4a146c756505f8132033209dc13b184a417c874918522e5462e8738beaa30b199443f505fa0be460e6038c2d185e304c8c0d10f17d545d6852856ea0bf417c612855b22e730c48a88c2d229f30bc8a6c883226e1b448a1c7130c6e2b4282fd05f0ad1450631a8712a0bf2fec09d8c252282301c21b841f185a15442a0905ea283298c37d910d18262f642358c2d227b30bc89cc6d1071e445e8719111a1b21c5a432c4b510c9443e368910b8c6a420c872d0d90e253a4607880d087931f1440e413b82762ccc6128a6321ca0f248748e912213198c43f50e9985a301c2a885a58a8241b21e4c4b1166612646178a6321d230c41e485a5185943a66168a630ab6054460385511826150426e8ead1ea215b40e5882721fa1552872cc2d1666309426b8bfb00ee03c4058825b0bda3a3c7588eaf0e0616847568ea5219f146c2a850c98eae15b2841c4dd20ef11a42a9413b827630ba15bcb3314c61cdc3318bfb01623abc06880d301da008404c8fd902963e140df8f52827730b43688707184a1b9c83b813b166619342bb8a63210630742f2862f0b7e41c42ad8bfb1826))) (q (q (ReplayFast.packedGroup 6 0x37fc2b58d80940f1164209496b9b260ccc69b492f88b2200a474c3ef1b6d200e07b84d88fa703dc26945b18ece1d3a297cd8107de36ea27fcded1c0614346a844ef88c21a3407e84d6868f0e948cf87d307e1015e32186e521b5014e02280531cdd0156305861305e1014e68f8d21008e3a3c0248ea512d616c4277811700a64b0c7564053868e16040238e8f1a3e34840248ea512d616c427781170b5e3ac42cf805700aa1c0c2e988031026014c9a2814e868f14bc0238e8f00923a944b585af1d620d1c74584ff1d5a1c0c4978a07045223a2282c225065513fe0238e8f1a3e34840248ea512d616c42778117258513be0248ea5008e3a3c4b585af1d6216c42978d211a3e1ae436e83471d16141475684ef09fe3a8c9a38e6292d7011c74780491d4a348468f896b04b2009c112934b0a4e43140a7534b80923a940238e8f12d6096401392c31d5a42e4745852f0dba141475884570bd5141636e934b0e063a8c49785050666398a961c16f258525ae0248ea500fe01ec4b58ead0a4210d4014814e92d7011c74782771d6214bc381892f06ae25aa297c0491d4a14bc2958eae8a5f4d149a686e1008e3a3c0248ea51a42347c297534582da05bc74493451d59014e0248ea500a6015c28485210a963ab29a6c13700923a9422a845100fa1b8428384e309ce053a9a5c7030b0a281a9a4c7e110254d1e1998585124d14be0a78029022e16c421a45278a4e14bc36650c580fa01ec862534580923a942b58ea91d5e114c24992bd0a5600a4956814ea687087c119529b89ba4a6a9a0c32705320dfa99fc5b9230616ca99ec59d04f6316299dc4c309762d0299cc0ed23954cde026804b041517562ea87dd0f094cd637890daa66715ec37e924789c6491a998c6ef09ba2d8a997d1d90e3d1a6e26e932a8d331a6c3058698910315dc440532da1b21562995c71321b24232994c6630ac24472993d1e721da43ea992c6e90a824c8e3899321a38a1c1298fc31b0dee1d9298ec5a30e0a105429e8530a63710bc922930f0a7616e45b282772633009c12a53179f3e0f8c7d85315841e4c4e09e8f1ca62321e4411866ea61f10bc37e8530a61b119c24348538fca214a985c6fd0b6543ee31690faa613176432a8690a60f11742095305a6024232981c3892603207c43d8718a5ff0a1c1b652f1843e09528a6c6cb25e245341c252fd81f60862436c64310da1c7a97dc32502560d0297cc6d90726435a8dfc711237d4bde26884d901e212ba97ac14f022f045c08a86cc8ef71fbc3bd52e9a5d21d3a979c10302494bc6193829907094bbe21e83f502461e1c20452ed8b420932975c0df0062057c09487830ede434400280a8a5d31e243b3813f049606f415a80ca8cff037c018804502061d8a33ac67f0cea1892972c63b0bd51b7e36f859c895b1fbc3c944a7894e12b23ddc65d0e4d0c1e3af87bb060d0c0e1da83a7075a2f7a055c0ab06064642709c56b20d90c0e181807f00f219a418b430381563f6418191e90cd24b94834856b20da49942a88e1300f601d418b9024a5cb19a497292e320494b9e15a830ea5cb02ac8d3477188121f443b85265a4ca17b2971c0fd09b141be03a85509edb3db483752d980fe499603d8550a30b01ec9325107801a092a838cf250a0d2d0e3b680a88157441c1818669015605d48ab807900fe118c10c8e1325be4612055d107060619a45a1866501561ce418092d8968741a483684c30cd241c481282fb169215045a140aba0d2130c0d780aaa0e303e418a81b1035609f413c903d067a3bf483883310e062e6a055d06920da396c26480ab0eda06c40d5819b0f0240f477e8f8502c604141988124a5c3115c21b52df8cca0f4439c52d9a04a0c3c07c907307a20862883c3030cd203ec96e86630e72441c1e8821900fa1362883c669220e0bec18092d925be455c83652df88be41b296ccaa70a822ab28c2c31520491e1e3e88786a2af05d42a8490182c64afa181c66922121bec39e83031202458c07d81e309ae114c8ab4901a0d24b6418082fb230a44244804e13a0d219b4838490189762a92181cfd925be4b64180830506060bec8c2910904220fb4834903d0976130c26389011c2606e472d52dfa2124b7633484d0a5b3461496c52db82262d9296cd02525af19a418752d588861d82969c0fd09ae4b4603f831489f709a401a804502b64342277c4ef09f61b32188c2f506214a8e07592a2a59f048c966c7810eed4b2e08c86cca593040c09152c78a421542962c5910bdd4b0e290814ea5831dbc05552bf820a048a95ec4930a5610c295dc85725731e2c95bd17902454ad63b387a0a5671e9c3c252a9810a4aa2958c76b0ee94abe092927302814ab603a84d2a557021405b52a9816a1dd43b580a8a54f024407580cca54b436c941d09706d941e68de92830a62052483c423784f208da5c6d0d100c21e3c3f78143001e108255fcb8d071a2afa572c39707162b92951c09101594a861ea80c907ad4a1e9429286a5371ba494d4aff871e2bfa94fc39b15b94a76370911f0a0d4a6e2a08510a5330c7c6ab52979062161a94ac6a906d94a4e085813ea523023405a4ecb806600dc01a8ecaa51f112c6fd528d8ebe1f742eb528b8be21c4a944d285162e4a1e1c78ae2a50b0e6c1c68c60a50746f429a52818dda445441c8854a4ff) (ReplayFast.packedGroup 6 0x46948a490b2a5ff0e3c86b887121520eac37890b30c02476297cc8710c0251128c7c469231d1ece3d9887ca3b3476486d521fa5f2452490f4391863a0e4497f539789c24e5a83cc55d20f148b6388922ca10f1c2484353358c524cd2000c441000120460b18810a6ff10f49e1431180d20c429bed37d26fd0ffe02883fe908f18ac42347f188d21fc29a4c441269150d62279434951f072c54753f981ba4fe2832c6e520c94fee08593faa77302349dc467f82b219fa932c46324c9512e22c84d2a8831974a25400382ba000aa19c161286550b6231942c8567058415953fd81ba4ff29ddc0dd27754e8e0ae93a2a72703bc9c952a981ae4aa2976c26725d950ee07a9440971b09ec5c65427893250ea94ec461284d04be097929ca58b09ec96253bf88ba4efa884c6fb221149f6130927ca73307d49cc48818c962202984c63b26114af622992bca557035c955544d84f208d28c6c6ed23194896314922490bf1bb442f485782ae215a42ac6ed10a9213637d884c909709d442552f184e64bc2029c04300a51eee37c87baa3af11448eb487388a221ca3a0c03d0e81512e37c933ea10f15dc8439114a84b0c94a125335a3b24cd2a24d15910fa1c5aa23c217042a0202a22d0a906d917e62f885f92549510e20980250159510613c8316a87f1184346827d0bdd4d260ae83f50a1a102c9a4854aa87b1b742cd53f188a6124c21b4b8d88ba4fc2001c50d0216050a000c0490a1a2e3400180010f1e050aa1dc1fb1d211f66013814e8ed3196418a40b7890603743b687690fb21dcc210800b016d0b9e14b82e70b9d417e078849903ea417aa1cc611095550de33384a8a86b09c43efc1690ec1002601b87df0ec200242045433866604a2a18c2bb271d50be0e0938ea85b1a242f7542b8f024afa858c0f1019d028613e90b0813f028404f8624a85303ec26c54278d1a4002a12c3230059508e28d8564a84300ac11a541f8932507607884d288f318d42348478a8371bec59851f78e2247daa0cc66507a21cea0c6c323064a44620c5c18d031643daa0bc2d50ba303bc2e8541588ce11e2a09d0ed0ce541be2298432951f4edc0858a8e85e701e483742eb85e6186c17542cb8c8e0b2aa08c8791066162a832c6d1265d4176755906509064172a07c6550b652ede0818bb6a81b055c964540b8a560532a04c76b27c9501e31d8596a80b01ec03b8218a56f4adc3f452cb8eee4e3a08dc11b2595500e04280d70151500610e824aa7ff00dc22290d0a7fb02349dd53fb810e00c40738159037e01143a7875d0f121e543b5813f0282060c0c09375015213748cf87cf20ed4fe60e793baa7ef079410c534783f64d1a9fac4a303d24a9a8bbc08701c645dc9f4477188ee1dc49f453f380921d8a963c16f258d4a76010801b002e009c94e4a8f951e04fa408c54b256e20429f8c5910bd54fbe2318550a7d705d49f553ed8206055c28492baa7d703b40f48218a7d3038c23b80a8a7cf07640a553e5810e02a29f1c6fb0ab64eaa9f0c43f08414f7e0ba80ed04314ae60ba8218976f055c95c8bb6a7bb05d49e753db83be08629ecc08501ae02d29ebc17501f606f410c53d58e661d12460c16f0aa122fe46088bf01014f4e3318738a7a31e0409453cf88be154296ac04925a94f3600b801b01014f2e00a8019010149660f89258a743045c9d053c988be4f1e07d84d2a78b0fec20953c380920fd48a153c18cbe16d204bc15f257d025604a80970c49496628f9258a77f164420953bd84e64d0a9ddc48301694ee60e582bb01654ede0e592908ec700cc3b153b58066058c2258762a76707cc8e5525982de49629d8c4e30a754ebe22f84d8a75b10f41fa842108121ea43f453ab8cc61c9a9d4c38b074e21629d3c6d121ad44262ad923e85c3156c88442d585aa0b8431253a583e249629d1c50d02810ace082833302490aae15585f905654b1622e92c4a74305bc28f814ca73f00d40ae8045089e49ba5b5c49f16d54e762518430a40b05d49029156a737098410e822ca733128c82f40038fd643440018420a72f042c08686b10ab14e5622884a323ad42c607e90b0a7270b6412b8023019d4e4601b844721a14e3e04680b2a71b0fac1f28dbea71714346a9538987ce0f846d6538787d60fbc6d65385806e43426e8cdd10ad6373a9c1c09921ed4e066b1856b1ac10c46025806506214dfe9bf820f14e94dfe1d2820f14d14df61d583b1041e29529bdc0d91a2d4de63368d78a6df0cc4093536b82ae2ede081813e976b15e42bd8bb51772170c5db5195a6d637942228dfa9b274dbc8ca8d92a6ef1a2c2f240eb81d60244065537581be4dce04380a6846f15e42bf8236a6af07a417a4bbfa6ae2efa9b8d3711a560cbc693537186620ccc6c4536f84d6099c6c2536d806e00d46c5536b889a11246ef5169843a45a29b3d3670eb94da606f80e719f14d9e8bc8128a6cb00cc01b8d2ca6c71e0c09253619bf615ac702535fa6be36dc1318da6a6bf09bc1338d96a68b11549a2535d9afa4d6e6fc856b1c054d66699856b1a614d5e2de8bc29ab7035c8684d239ab60ccc69153558b0a35d29a9c15902814d4602480451a954d3e35d86c70af615f429b8535092610ca9a6ce110e06381a9a5c36117294d1e24c92a68aab13742aa53458af615f428d8434a18b42541b64d219c0e)) (q (ReplayFast.packedGroup 6 0x180494a558f851a5252ac6c5eb0d3149d6081815724e9562e2de8a90ab1315847d75587841e44921dec6f10779561622b827b0bdd492e43d924aab070e3c38b531b8cbe4c6aac0c6810c4955fe1f48670a347468c3be557d8dce18a42e19322aaf751c48ad520fa41e20aaabcc5c30b7a3322abbd4f9214f130c853557588aa10d2ab9c20f196155c60d58506a1cb18d4353869d21ca41da92ad0e724aa1c8c40f86a720ed55be413882521fa41f483b86a70e452c1e04f8b06aadb03e418b556ba4ce5032ab4c0990325559e2418f4caacb3abc0e28f52a97b15b420a94bcaac70e6c70055618dca1c7aaafc4e32a17542ca58555d8dba165aaadd1370e31316e350871297af316c1af8bd6aab3129425480c90acd555e13a822305a209528b4c26122d11da604280b28ba303bc2e8876901a104860b181050241512614a9448aaab062487a555384ea0bd2358c70b21061374358479b80261e6c0c0549d852a0624a4e43458dc20d12aa8c39f026e47fe37091feaa9f1374846554da8fe21c2aa5c447089611e2aa4c1e705dd551e0818762a93352648cf554588d2210a857c4dd215d47168e291a4a9ef15e4a7b54e98d9253a2a3fc70b28fd44d63889134a7f302349fc53b981b64ee2a41c63b29051b6e31986daaa874304040804b094d4ba602392e8aa8301dc2f7553f82be1d8a663c5bf198d483e3e2920e87f702741fd553d88be134aa5fc6f9297d54ee13d833ca18f1cdc863873caa7343f442445158092011428a5537807a00ec19e5535819242aaa99c4b5282954c6413856caa5f45248d0552d8c8a12ec337552b882a14f4a585529841e3f5a957c103255d549e84a9525851a0db2a89c6fd2a25548ea068ee6aa430fe4209535783d64d5aa8fc659095151562ae94548ce712ec33954cf898618ac339546d8c9e51b2986c4b52619520e32a94ce848f091ca4152318cb248c2a8ec047008a0d52a4bc635292d546e2ae930e98d312ec2618c689723130c5c855198a8215b2a8bc8730a0d545631182eeaa2710bc29d52ff8c9e2e8a1dec31f077a4bfaa88c6fd0cc216d2a87c6550b6d54368eb85b68bbb177437e8655084e16caa85c415090d54260b5814eaa0f17e48ec530b8cc24c2a1bac31f06e91c6e38d836ca9e71954a7953358c864cd2a82c42d0b71540e3148712aa0310a420051dd88ce19bc8ee84868c0721dc438885b225e180aa7fc11702a553ce31d94f2a9fb118426954fb851a4412a36c46728d953e6372913ea9ef15ec2f28e10866f0c7419b52a58782194414692a4a9eb188c17854f38bb21a4a882c65308ce4412a4ac46b292953c63289064a9df18ec62c54ed8c9e1c7a42cc39310b14e4e13a9392a9d703b406654e98d6a15e43a0833ea863036ca1850938756424aa73d03b0e0640faa72c6fb0d99538e19c86cca9bf1cf4a6f8726a9c300f401d8344a9bf195c3a5414d82d60532a6ec42f0dfa197c99f54db870e1afc393521785f2485a881c5770c9a092488154d98bb2491297fc5f925fd1f1e31687c6a9af190c31491d8a893030c0514859a892216289ac65b2269535613a830ca8ff15dc235947ea9a71c3c3329134a5a301e496854d19d5a07147a854cf8bb21a52a66c3a906d9532e37d855f22395326190839f2355531e10087330405523e0818157291d5306a608ac8a98b0f44a61c5612755530651794ad154146ae1e691aaa97f19742d94b6d85f62db2a5ec4b1094d52b637d86652959214e32085c30dce214aa5dc55f0e4d52e62b087baa96f0beca5b54ad8abe52b2a5bc6470ce552d601f803d0b3952ce1e794a4a9631bec29854af8cca52b61e88726a9570d7c5b954a9810a02de22280b727d1529e2bb864b08d6210a94cc38f074a4a62a52c189244542be1c78707074a0c7c37b90aea94742a4302c6050d5a0db2a50c7a90ffd2d7e60c83ad16bd46d619091b4a93f11343b0549d87960e0aa4dc32121e952668a491e6a92f119c42154958ca6210aa44d29102ca5222a49c04f00a216e293fc2fb0c8e0dc493f81c107e14a663759298a9231e5c0c04b0396060be45ad447b88d211eaa47d275027d52360828124a917170c87d5489889a484aa3cc57728f10dc61d3828d06e1521e05e80fea90b1b9c2d1548380261e3aa40c5770c96210aa3fc64b2209214e42990faa8fb15643038370a8f70e9c80754798de6216a239c4730ce551de0148192960f046c0c94a73871a2c1a51dca73071a28eaa3ac3cb24e151ce37e8a96a8e301ec03a830ca8df03d4056546d8c72210a1fdc3fb08e151aea358bc706ae30caa35c35f28b151a61e68ccf852a0e0a662ccd9198a16fc667545d8b92334a931c3cd24c504d609a814a96db191c3384b1596da517458a5461a8c2519e5e48357186910b6028842d0059519613e831696db0c0417c8b6ca8c7170c661546186c20d7c5c3545f809a012c104545d85f62ac2589c2ed16260bd243ac87504b13f2e7e58b650a75516e01280cca67b4cf42f68c58855f18b4157545986c22e12429c8530e09515e0778316a8ab032410354538b3a4cf411951338cce44ca87ac29507960e1a15bd0f509ba0adc441484fa20a213aa28c5bb0ce102fe05f84a6829b043c0a6544f8de241f485490db0c0242ca2c4c62f0dae1622901c469240647b2a22c02d00a251029e1c38f051a) (ReplayFast.packedGroup 6 0xde25ddc04d009e351a1edc3db177624e4514839d0726579c4ca4bbb87b623ce479893715820e348788b8e91e70e5c1c588f321e22b9a50bcd451aa616846a543db8d921ad464843798266351a0eec57b0afe0ad412e81dd07aa366c1248cd70af615fc15a825d03ba0f546cd85790492330c9e1961683bb0774b0d86c90c3e07741c283891a220bdc2bd857906ae0e7c5608bc117762f2c141864d0592580c3da41dd8af615fc15a825d142e366c1ed837903ba36641f58d6c942f0ad42bd960d0492285c0c54d11856a15ec6cb960d0492285cb0d95fb07b654146d7933905763442b0dc57b04920ad430f86c9070e0f6c1ab95b31781365e2bd857f056a09746cb835f05f22c626a3cd47069e3662b0bcbd704922cfab0ad6171bd13346b0a8d76999715e42be8412998f384466585790af62da46638cd0a51f4a3c227844d1bed4a3e9478e04ac3315e42be8a06ac2f37ec2d08da0ac2b35b42d08d7eac1f583c70854118c5e1b5ca0891ecac2711242278de0ac23362c9cd8d9c9b1b37742c28d8cac1f36a42d08df2ac1b25e450c82491229582e7088de70b0a36529aad3551afd57ee0c7819121ed579e30f86c92bf60e12878c61f0d92579a524cb39075e2922489c61f0d9215fc2be8913167224541d28b3f21e20e1ab04c4632c0f09f494156059b1e33ac23b8d8aac0744dc8d256018d8e1ad428355ff99e2370423b8dc2abfb33a46b782a31ad557ee47b88f3031557e60db93869a7f34fc68381c51ab157de13b8256abeb1b2435a83a12be706a41a155f196360e3463255ef870e0e82af6c26904da361a290c57b0afa148421a55eb81f257826c2cd850b0a3672af4c18b070d579e0c58384a6ab4d546b555e5834e06548dc55e380e601ac35d86c70d921b0435a81ab033647026ddcd951b760a8c68055e183c60862aefcd95066634eaa31c5790af601e403b85e8999715ec6654cd583360e12474c8e91afd332e66585c90b7a3352665c5790af6518c66555d98cda36ea9c3d3871ae20fa46b755d78af215fca2653799afe4de46b755a39b920fac6c0538382264e0aabfc5bf1c2155f623185e8aa0b36bc1f78d72a9c315e42bd8077099e17a2a1cc6130c361a4a8dfc6e129c246fa8b2c45f22c948e631b93a6a333182ca1c517f871e1c62899c4dd238d4456368957ca14f16eca77497ba0d241842418eae80c7264c4c0806312f53336033806b196e1542031c06300a2012c29e8ccd094e25f466dc4b50a39333629e84b10a3932de37d84e31389147666c953080c714f465b897d132626044bd90e500c6198c666899480c732dc4be8993130225ec027801b0032018c00e90e719b621c4897908312fe156c28e9505132a3f2e8a88bd699b748344c84cd9a1fa44dc91c9076999b18fc32c871f214e262265bc991196e1b444c94cb78a7a264c8ea897a9947193cab04c9780ce01ac2a84c5d8cba1be4a494539a26614e2616c45508be129202bcc2d07ba30b4314864300ae55fc4434c2d8c52568c9d34bc3805210c24e2c04d00a214ea41fc9c9138a00b241bc6bf1f950aa615480a68eb30fb41f390308b4f194c1d282490b4e20dc41f90950eb246841f490d296d30b3465b4b1188d621248bf85a6859b0b345e1835718592a5638593050d565252166ccd916220b3462e8c97299252cc5b495871529325e66d95d707364452166cb1119b246641668cd91622466464b8a95077630b264bccd9162246641d18395050e18dcaec8871225e328c3dd8ccd28fe325caeec6630e961ce28ccc395050e576443890a906da0c7c616511599b644543a995d89947157c2b08ca32a9e325a166c3ab19b50b1e1668601058d1c86326919887830e5414383c10ca21c82843c649050e18e484355d9abb21c62aedcf1d0e663c82aecc6371621575e1d88c2ca22b1d6c616485fa22a20e442f55d588a610d2ae9c31d0db21c6aae8c6a321ad169e37985a6ab9f15ec37e842f0cbe544c36685b9022e1412ae6c46f018a12baa51c3a72029355e38690d710f221c4a51958e8d5b1aac34f86a50d5a355a941c57b0af217aa23dc63508f5436e143839507561c8639090db0d464a0a86dd0db0d3a1c82ae5c62921ad18262ba863108ce1822ae4c81f111220848ac9596a3330ee48d0824923320b22ae3c27b04690a661938299070d571679e81c51d35570e886830ea2070a0c17c91028b4f192c2d355c188d6155aadfc40f28a53bce978955c858b0b1477955bd812600b28f7d1ef0aad56ee14395b9871a0db2adbc6690e9156d635786a10c0217c438d55078d5e1a9c350838f07564be62fc950725f2435aad9c189236956c6370803d00760d0aac2c22f0e8216e4ac285b494570c0451555afa292549278dc511228a108c1a484ad027d3a167d98e8503a23c6aad6c55f0e9647a2ad5c6690e9545a60239168a1db43b4a9655a98e960b828a5d1e71262452a41dc6e910754cfe32a933ea9f71c34a7d531d8dce4c72ad3d01b0b0a3f82a6ac0ef05b2535242ac5bf10a956961af8c16ab47190c43c8871104641f433883e300ad568632c84a4aaff208cabf559f84d216228efd12f23bd56768478c76885310a425245b18b6209428f2c6e523c9566e37283ab0e4556661d8875aab2f0eac94a55958ca20ed489655938ea644b2ac8c3b1222a2f5a94ad12d0e46)))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c9694cd799ae07bc49b8d9c99af34446c5819f1abe04140b08bc1024a1e0c3b78db119ae33d41518c2499af36c40d68cd69a2315e42bf823899af0fa46e04c25810e03840534bc18af215fc5ddc3330472362a0cfc19f033635d20cfc57b0afe0f941f78de71b9a36c4347884b1b3a4b9c0cf45e98af215ec12f827104da37946d8868d08c217a25c7c26f25a92dc604280a683db01bc0f6814a96c30b749d94a49a2f2025a4b5c10514911ee62bc857f0469004697685a10022109217fc43b0d761b24360857b0d6a3784220934f12d509360f082188497011c133875c83df03e40f7834f069635243d58dcc83df067c0f78b711bca1c0c6f08175171e456c0de824b1a92523c0d58d2c8497078c0f08dcd0f72344a0f7d5d71b161b242bc86b5183e07bc5698229170606a419f41ef9b161b2435a8d2d06860ccc5c1419f849607bc0aa816502b635d46a4804d021e30940cf41ef85fe07bc5b082652bae011c6c5936d043a46ca0f7cb610496099402385790afe0d3c1a58d491b9a043c0998d45037a07e40f78d751a26357ca268165049a4e3c9b6921296c315e42bd843b1bce2d846f29195088603f43478ddd2186378a126c0d901be344c67a81f905ba024406a80ca84972f046ba95d704960d3c6a48d2d1b1608740b0936504ca011c17f8de719ae1d3c3b3824d177637942d08ddd1a22114c22a8ddf0ad63782688c57b0afa10d42958de299af15e42bd843b19ae2d846f24cd78876584c2218cc78a4237725e0d5d704960d2c6e6834f1a921f0607c87ab82da5782125cd2d02c24d94132823d008e362c10e833304961eac3b387a30f8258441b382ff16e21d3c2e58de4971f0cb411b8d8b066634425b8c5790af64ddc6f347a18876581c8ca42ff84ca2f046c5821d171e36c466382ff1aea1d9c489824b1a920d2c0b695eb1b990bfe3d082ff0f82331c6ba8cd71a26035c06e8cf51bbe34a45b84d45869e0d2c6a48dcd02da078c0a54d29998e35d45e08d8b00b60354132832f07ba0d9c6f38dcd069e1a3c6a490732bc134461978d2d0352370266bccc71aea1e8417f87c11782362c02d826519ae37341a583dd06ce370419981a91a59335e0f382dd2af5331e1f280d901ce37346f38d131bbe324616e868f061d0bfe5e082fe984b07848ad4bc1abae36c45c7c0e501c20fa46ba8cf516e306b46e042ff847a0d7c1b08d8b2c2249f417f8db116e22e1e6ef80e319ea4a8c06e8d1296e315e42bd943f1bca16fc2e48de70d1e30925b0c27d0d1617a2524c15f024925ce1f78db092d70ffc6ee491384ca0d3c1254187830e43da474c3b116491ee62bd857f056a0b0c12e8d9c8a5f03640728d0e833f00ecaf2412d8b7e16f45b4412b992206fc0e08d04822304440cf812d02560ebc2978a528b13185430f83798096013c17a412b825a067c0958111074a0d5c5c7412b825a0e8c30f86c90f7104460cf812d075a044409683a312262922088c12d0746185430f857b022242e41bc41118d921ad41a195b1033e04b41d186150c3e1624027893705e204441c3812a8b131b2435a83432b62067c09683a30c2a187c17682f50096044442e812b825643dc0618587875e0e9453a452f86ae067a1bcd5d705d9067e3a28c37025a0e8c30a861f06f224dc0cf8b3905ea25e42bc8c230d921ad456b95d7073636546e483e5045236045c395f5068604441c343798af630ac2bc8c23025a0de44b583e31b6d0de609683a30c2a187c1ed82ed1672067e4ba8979025a0e8c30f86c906060ecc1c395fb14d104b609688e906f2067c6e4852f0af2308c36486b5186e2dc42dd91a510f220cc2c482272be651821bcc12d12ea25e41c48379186d067e4748dc9025a30dc474812d0af630ac2bc8c23033e55fc61a419f91d22d8434685bb0af204b461186d70c5e575c49b82f712e625dc6ec8d951b5246946ff8269043a21e443e88330fae161c1f8844502ca039c3af87af04960ad40cf83d491e70fbc69448e98af204b46118c3711d216ec4798389234a21e44198589044e1b2435a8ad717761b6c5c38343035257e25ddc68b177523ce474812d12f215e461186c90afe1ad456b95c7067e2e1c479919691d315ec0968c2b0af2308c474896b8b7e30d2474c12d186e04b42bc8c2311d20e248d288791066162411381b70af2308c36486b512d6383c5c3419f873e067a474c12d12ea25e46e38379871e43c45ef41dd9ba235ca0cfcad704522e1a096c1dd06f2335c09687452bae1b2435a83a10686067c0d9812b2b6215e46ec88e905ba46e25b0c5790af6179466349378af615fc13a825891d3282c514899511ee1b5ca4c412d86f21854363861f0d9215fc2be81dd23620d5c49b8bc116c2335c1eb88e905de07cc06181f9005a04b408e48e98af642e41ed95f511d1335e1bc8cc3873e518249bd5b1126d2f062dd8bc0992335040e58d0897831d145b8c6150c1a1a4c6634111807615fc2be8099022200b25b0c6150c3e0bb41ed8dd4964705ec905471b850e1c6a0eec1dd06f22d841cf835716452d860ee8b710af22d8436b8b3f29322ac25ddd46328c90f6e2bd857f04ee09621bcc3db1b7e0de435a86150c3e1b241eb83d528c20cfca7495d72a924e1a1bcc3db17760de41ab893721e10de6364861f070a2eec2bd86b52b620cfc1a095fb2172) (ReplayFast.packedGroup 6 0x2ef46f58f250a5619fc6a74bbd84e2003c06f80310af215fc024875d22f204a4a19832d047236425ddc00f000e58649b08bb526b24d6c06f803102ca4a3c01f856b0e0609c45dd8bbd1bd201243ae806122f2205430a861d281a152c6a68509009a07c49c184a90ac92ef600780070af63c94295867f1a992eee00780072c324d6c06f80a50af64e045dd8de910e6128c6484bbb820a4fca5dac503000d2e9e0e093fc9743039406f8cee969f01240238d9e969711a41d59086940f039c9bd427f9c0a4e2c6f741858d2a1d2a0aac68f0e95003e0aa80072c3213d40078b4b035e06ac665807d00fe11440c2412d8af62ed4503812d0b922ef20c2d28f01da012c01f857f0afa061410c802d03ce07840f480c326a213fc13f8da519fa37e47018d511c12374c69a826706a600c4071816322e5003e0aa800f000e06bc665807900fa578c10c81e51a352d2e5c4800683db15e42bd81ec82ab001c0078d090af215f498396190a060552471c3ab17ad05566bf8d79089a34949518ce901c605540b08b4b1ad625cc6b6821d008e35fc1358035007e1d748bc88e3257e3562471c9731ada03bc025857f0afa02649c1802d1a820404974835316c235ca0aacd79254633a40718d251afe11345a58d6b04d600d4025803f0c2a18349bc86952bfa238c0aa938315ea35020aac8e319d234946ac93730eda1d840aa815702c635046bd845b0aa2147c6be4b4b9afe586427a8d7b0e06575c30a860d26f21a545b44ab9abb238420c2c04b0d8e1b2410c818503c20472503c57b177e2ed20c3c6bb0d8e08640f481e10a75042630a85790c1a15ec2f296070d2d003e003800f0212001c0c3857b08fe21cc5dd80af0af215f40d784132bc601e403e93f68b7b055c9574185830a08620c3d619000d04262bd847f10e635dc2418108801f001c00781870b7a35da0c3c0070af215f45038ab8830b06140c34ab9800e15e42be9307035606bc05785bd0c3a18542548b4b01ba010c01f85790afa104c035807f08b6066c0d891b921e22ae22dec5790afa16f25a5c5790afa37a42dec4510825003e003800f021206ac5c496190c3a105430a80af0952187c2bd8ba11b9e16f449b96151b420bd41618b4c8b7b373c6fd80af0c2a187c2bc860d0af61a546d982f1057a2d2c5a685bd169d2e86698861d0c2a02bc25486c90af615fc35a8ba710965854aeb8d8f06860ccc5d04ba78c2a183434a84f51bf615e42bd8df70e06324c0968c8e82e305c410c4af582ae551a3f7c0fb039e072c67987ab19c9041e2bc857b020d1f7e22087de821358646bc41078d1a4242007caf5000e12c430e84150c2a02bc2548b890af215ec2bf857d082601fc00781071919003e2bc857d000e12c430e84150c2a02bc2548af5082601fc2818d2509ea2e246bf8d7b19be0374021857b0afe003c64a810784b23342007c163006610fc36b91ed282221dc13593b500c2003c08481070fde108ca3c93e0971315e42be930695eb001c30e84150c2a02bc25884a901ba010c01f861f0d9215e42bf857d035e13d40cd81b10356028c1c2841300d601fc22e802d1573040436485790af615fc11a923b15722bd46c893b504b2364a57acb891b8a371c13593b49573338c6958d27054e2ae457a839315b52e2619a8ab997122e9c1ca8ab8998f3844aec8dfe9923586401f86150c3a1b1c364857b00a221cc79291b90956140c295811c97830d3c4a84bbb9bf2120c6f64b87a562029a290c4550a4117a635d86c707b70134028853685ff01a4035928283df156c3a24007800e34b40d581ee85b30d4c47d422b809648a20f7cd75000e34b40db83eb1b8107b634485e4833f15ec2be95d4800f001c13682691b62575c6c54007833e05840038d49020607bc0928b8703d907be2bc857f065a2eea0f6c103008a377c0b080330af615f43be87830f12434421d9195087e377421a850902860d3c1ed8d9c800f067c6ef81610066013417f85e90f0607bc0038d1300861d743d181ed1b160ccc15981251abe0404006822b05b233d415381a51b810b662bf857d007256f20f6c1610bd21e0c08f86c90d6a34441968341024a04140d28d5e800f17a43c1804d02c215e42bf80071b1600f49c18d5f020a04941968238800f17a43c181ed1b62067c6ef81ef05fe01340b0803306660acc0928d5f000e00349c1875d00721e8c67a82a3045507b602681612bae362c19982b3024a357c08081ed270507be06a80e901ba038c0738db11a2633d46ba81ef012207846ce82d9019517a60cf8b870bd125ce13a82d904fd17a60cf8ddf05fe058401986150c1a43440248047008637746ce8d130bd201fc22a845704fe37846f282d90e0636c434a866d16d117a6019819f1bbe0bfc0b090d10086344c0248ddd0af615f421984a31bc50bfe21d844b087e331c6f0419f82c2047c01986c90d6a17a40cf8d5f020a25cc1968343024a575c3be87831b621dcc5e08d130086036c868857907de0f8c6ba8dcd01f60bfcaf08d4927721d046ce42ff82ea05b417f4bc1823e1b2435a89730686575c6d885790afe03c41f783e31aea37340f3821900f608d24b9ccd71aea25cc66b8d75033e357c6488d13011a2f02648c3e51bce32446e64bc199ae35d40cf8d5f020a05845e081250efa1dcc06c942f03820ad405a847f1bce)) (q (ReplayFast.packedGroup 6 0x1e9c05b87370e4e20dc7b081bd0cca1c3c036803b0072005401f87ef1d0e0b8c16e82e5019a125424e86250cfa432c7de87f1008a3b1471c8fcd01c62bd23f8c03b007200bc01e8e271d663c3478c8f111e1e058407182a322d11fbe0e58f1c816f14240de806d007200bc00a803d007e01cc2ad851b019a134c73f87ef016e39e470a8e671d023a0c134815b08ee038c9bf40b7839602347138f19016e3c5a3f7cf5d1ce23d7ca548e2e8fc711dca0147a7837a199403680150e9656a439d80cd1d12576c0e58f6280e306f40388017007600e400a8193074206ea38dc715125a0d5c4b4471586be0d8448b407180de00ec01f807300e248fc2e9c6b30d7a1bec2a8850680e30f3401d803f246a1ae48cd86bf221a0f3414a866500de01b400a807100e615442ad851b019a2c4c1788715297e1a2c3a545839eb239f4789457d9f123f3c2c28fba8a5f130c810450f8c5e18dc46e44ad8da24c92219c96f12660d6451043ff8c6e1c6a13fc08501ae2e1c3b4424f944a0d7c4ba422b809e012c311861905e908762289520833f063c19490f4830f00c40218d5a828b03749ff405b8ab64c3a007c091001e016c0d78d408223124c5de405b801e06d400781a3001e024402d800708061b1c36485790afe047408881451a4a342408180dd01b635e46b7944d020e24dc6b593551ada06e46b88335024a4acc9cd4145835e003a088c0390afe15f4115400f8122001c20186c70d6a0874070800f022255c46b741118222003c0a28937020e061c0cf95d7049e05549a6424f8af215ec60f8c2718122efc13f4145926e041c0c3819f2bae15e42bd81451a9e354c50b8583049d05160a28007080615e41a78d9f1b4e36142868703193d061e35d86c7095a14da0a2c34f1b450446007821d01ae038c04880d5000e100c36386b51af2345c903821903d237e2007c6bb0d921ad421986c10af611541ff8509043a038c007818701c236cc06b8d1712e636846a6834f01c602446bc817501ae345c02d80d50d7608640de81e703b605146e794c31ac21e2c088810b010e1e5c1d581808867061c10e80d701c6003c68b80911af205d40708db30c2a187425281e922b5061e007821d01c603846d980d71a2e25cc0488d7901aa061c23184551bf6585410e80e301c236cc06b8d1712e636846a68007080615e42bd834f18362fa42c295d72c09061e4b98da1009605d46a680070af215ec2be8433030e020413c827d069e363c6fd96150b0a306a0c3c6150c3e005406780cd26ae37e2007c50f2792003c10e80e101ae343c24c8db4801f087406b80d50a1e061c646800e830f14bc0838937030e347468a85a11a1914be083845f126e061c2974583800e100c2c28d85069e350a0c3c17508be061c8ab452f800e15e42bd8d051a3a34341a78963183625842c28df504f2342a287c45f043a038406b809101aa34246b7850f0932135c3478d808a1f02446be44ad88a64d3a10ec09119d206ac363800708061ad410e8cf719fa4d142834237800e100cb00421d843a02446748cfd046e33840f484ad000e100c36386b502ea141a256c09119d2035410c4237843a3394256809119d2037467c80db19de338c02d819b0362339c67887ef255e0cb419a823719d512b606e8cf901b633bc0838cff012233a46718103000e0fd402d805f0a1e066c67387ef011a5034977877d0f061e543f081830816160c3f8421d812206ac674409180be001c06f80d90a5e02449b48ce1020e25cc67f8ced191a33dc1fa85a1043a33942e98ce7021606fc3d387e3084a12b49a947e3991a33dc28684f919f51e9e04880df043a33949b480d919c214bc4b98ced020e33fc6468cf70b421b242bd86b519c6575c1a18ceb06660d3c5bf45d3a0be33f210ec0df012214bc9b4810719fe0364670897319da323467b85a10ba6012c9c1821c8ba7001c2bc857b007a27fc2c28cea843b037c0488ce70a5e575c04880df0a5e0364670897319da33ac0039369020e33fc2c28c8d19ee16842bc857b043a33cc0e18a8b03f633f210ec2dd284e33f2048c21d0122281a10ec52f126e0364048821d191e3454003852f020e34742bf8579289a342c2c28d0d0b42346468e85790af6093e3818cbe843b03640488c8f1a2a001c29781071a3a15fc2bc944d1a1616142bd821d1a0a24dc68685a1069e306a10ec45f000e03640488c8f1a2a0fd429781071a3a15fc2bc944d1a16161401c805f01aa01340b7808104ea34342d0821d0fc6102a10ec21d00be01743d787a70fba093c9cd83590ba5323e06c8091177a124c68d4c8d892a2ef25dfc007080636342d08d84977b15ec2be906e8123024406a80ac820f11840834ba187ea1082297c52f25462e82007d3451a35001e00384f5001d2ee606f8097176b499c9f24b61887e434233fc44321a1003e0038b89001d142e0778b60868350243ae400f800e58640079361000e140c5da867f001e0594b0c928f0af215f42098451177a0d046fb8d3319f6039c0d18763020a358a1a0c6c90af21ad4381856b26b233e46f481a303724e046e18341020a0cc45cd8bb9175e2044318850b0fe12ef600385790afa104c2289619001e01246f5856b1bd12eee0828762976b09c412f857b0afe099412c8da68cff003c0b280072c324a3c2bd935b26c22ed49ac8bbb04e2) (ReplayFast.packedGroup 6 0x110c318434180620d020a0c1bf028110863bc87eb016a002c210474d82064e8a205c3f5087a102a3a1c1e502951c8601880d70e9d1c6e06f80e71cad14ee20f929a84a7032433383cb2399052600a86670dfa10bc2dc95352b9a094c88c91bd029214ea38ac0df27c914660b785190aa11b7e32288230f8a12dc8ee46cf8986420c89788252a311ac60b08bba8cfb0a1c1c694cc8ce30fbc1f18fb68cdf005435f86cb138a54040164631806a49ba2e9c16d02264f9a287c15d0281127614b80c701450a7e3e69159103e21f42ac803f8bee1c6201ed12f21522062017c03708ee11148a14015805e00544868015005e0d7c47c402f807a00bc14f88c8807b0a7c47385d3093a1c6c01e803f0c4e1b7c28745d3893a0e9c1c7828d0ba64e9a14fc02f053e0e9c1d6893c853f00bc14f893d06be263214fc29f050612741cd86370ba64e9c8d28a048ba71c6c43890a906da0c64ad8447586320db214fc29f074e11d214fc03d007e1c6c37086df0c760be424e839b0c6e00bc4c28647053e556c4284475807a00fc38d86df0c76127423a85d3293225922e9c03d007e1c6c36f863b093a1b445b44475807a00fc38d86e10b3616ec17c849d0736191c14f932710a21a8ca93402f805e1c6a219c48320c510167589051058640321e1d0111c8a0a9c7f042e3851a1c82166c6e90d610a7e01e803f296a166c3139450849f1b845864229a7a21db2066d0a920fa0f0c94a40738c8619c2037d5c920ed01b60228af480b3190c87d90eb211100ee36b9140802b0054036835f128500e6022914e802b0054036835f12a900be19095b0802b11a401c863100da15d400a8709056a00bc066803b00de151c2a489d30c9e12d46518887110622243f987c5108643f43ab909b282a121c244808920ee155c65880df080a0124a1784e10eee1dd43a687610ed60a1402c406f8076005403680cd13a6423c84f8ca28077033400a803900da1b94037803b007e01cc114824f07461c8cab7829f110e221444183cb10661f9487e907709b6174c2dd85bf0866141c29e85510ade491410788ae849f08a40668469007201b436980150dca00ec01f824f053e0b8c2dd866f08ea1c1429e82cd0a0e10ce3708432859b138c1664475802a01b437280390e3a01bc01d803f00e621a4431886110d620cc87e91df0eae1b6c2ab84db02f211d4283853d0aa215bc106945526f919be84191c310750b8e14f8229002a01b406686e50cde41dc8ef881f104a22248a8867d05c615041f2856e8cdf005403686e50072136c26e82e30cde1b3c8a8867c8d9f221c44288330fca174a33ec8e3002919be0368039002a16fc471429f8452005401c806d019a1b943918887110a220c41987e521fa425483b908309b61abc2e985bb0b7e0b8c14f45d38da600ec01f86db0e0a14f428384758dc224ca171d245059b0d7c4a7429fab762f5a127c01500da1b9414f824f0e450a7e14a846900da220c87e855702f20e1c1908714849f033400a83b112dd08a647680cd802a01b488080cd06be2522066c039002a18c403686e50da648bc1d191c7019a00541db83b11139033601c920302f2136c00a806d019a541c1af893c819b0324037803b007e01cc14a90f507061ae428381b10aa21574103406d807200544d58a210dae47b443c8871106644bc83e88e700da12d44e689f7221643e48a889e502f2283c92289690b76457c1e386db131a22dca4d892c80db005438e8745002a00e451089ab23da21c4897887910661b5c318803b007a01b42c58ecf080e27dc88590f90a3a0414408406d8072239c51089ab23da21ec3ab8871225e08a449686e113ee0b8c83b4039859a005438e870900da00e401e803f00e6093c50289ab0dba167406687430c4e2da426c829f11cd093e00a82cd0e3a01b401e803f00e6093c36e859d019a1d0c31384d908ea26c446789a70da2479c438907d29f111d63848039007a00fc2e9867d14360a7e32184c31cae3fa48298dfd0cde11d414f884e8cfb1b9401d803f0da2483443b88710fca44bc382883b0a7a141c26d84e320ee27622e9c8ed11c2483432184c326210b362dd803f007a50f4502824f86be256a00ac015049d033601e803f0dba18ec2ce4015802a033416694c5116e033416694c5002a0d7c44e42cd80de00ec01f80730ba5033601e803f093a19f436784e3019a27944e689f72a9e207440f882310f647b4502943d0b3a16ec313863b2a5a0b32066c49d0d9e138c06689b71376443c4cc40cd893a19f436784db0d9600fcad886d1002a00f4066943d0b3a16ec313863b0e264cac87689f28d9f19f424e801500de00ec01f80730a0e14f42a894ad116e229c36891d5114519f624e80150d9e1b8436e867d295a03344f289cd140a27dc317869a819b19f4a5680cd13da26fc4ee850f0d350336383857523da21dc438887b10161f948978757019a26dc4dd85410dd2137441d929b1092144c2b7885b0b9616fc1fb8159021a3c6a066c62f019a236434d88d4819b03341b08922819b0e6c3178361019919f645b836111351276510835f12dd0b8e26d9188819b247c49080b789ba4c12038c6290e3100560de806f00da086400a40178c6a463a00ac0712a6e1b84196803b007e56c43658507034a083c03780730aa21b2c36486bf037a005c0a58665056a))) (q (q (ReplayFast.packedGroup 6 0x32f463c8c530c6a45fc43890a91832467c584413587ee043427184e70d96156451489b10a2630dc2798bcb073e56cc09a8a9d0ace4c522acc10d0ab217fe60c83572aa22eca2acc3f7021a15644da85fb073623da2acc3f7021a26c42ac81892b6626ac1c485fb17e20d5c5cf45fb8c6a4c0484145598ab20fdc0868a7b2106207c43d8841147915661fb810d09c606f4107856712c2156428985958e8a3f622acc1bd00ca019c4bc82192625144e0d8819b135513ce1b08cdc87ef04342718c0d021a138c64e8c6f08d227ac65683f709b613cc5d6859510e244bc854855902f2144c625919f160116562718841160113ce26d831b0db2180c8a044f1840e082c10a814e87ef043427184f107ee327437b8c1889e332b437b8c3687ef138c08690e518de1bdc5f8410d89e6043427184db07ee2da42ca869d0dde13c464d45958c861654ab18b048b2b477c436887110822bb2278cb632662439463643f789e20fdc60a859516090fde26d85fb0c6a0fdc98190768bf72fb45768595ab321d4c42043f78d7a136c35b90e516c6439c36b91510e3e18fc28a89690b2a457c5eb83f718ad165660f83f7184d1456a498a108a270e7c4d544f3821a31fc26d810d09e6207c83b8cba89e7138c44484f31112566460544f38dde1c8c38f9151074618fc36584f316ce48d447144f387461af4365949322da26c491543f78bb253ba086c10d09b6138c1a886e509da13c427986bd0b2a221c442888311124554411880b0fca43f43ab85410ade15b428885130a2a17ec25880e7082a10fc0ac83f70c9217fc83b89af15de522c8c691668dab150441d85c3144117fe2a086b718ee322cabb8cb90bfe20ec2dd85bf29de32ba2ffc65913f6139c36386c30d6e1b4c36a8caf176218ec2ce822f12ea26fc4b7809b095117eeaa7959c87ef1b942a0856d0a22144c20a843f07ee31dc6458cb52aee197c2d98cb90b76176438286d3195d0fde42483f708461fa43a29179281a3be22cad5a50dca1c7c2ff87230a82477c2a98825103615bc4058513038e0d84acc8745291e3be21a8c35f181504362ca84e3170e04341af8c00821b13b427884f309b61adc1a886d10dca04321a8c6d1110a220c3f2913723da4504a818c7118e6429c41d410d821a1c7c438928a821b201c36886e50a82145428991e10a221c7c391856f0ada17c42fd81c702b210fc07387130eca21dc1a8810d0fca2edc09f883b1dde1e3c1389384970f1b4437284db16c52db6043818096c3040c9b74b1381ae4dca586c045000611048a34af581da4e62239c62b104611cc4214a3b81c64f92423c577083e211a512c1cf04fd2886073870502ca47c250dc10b0396060a50bc30105f22d1a509d1db0eb5283e3ad8723225a207c92b4a0784e2567a502c1e5029927fe0f5915a93ef0814950820293e7114c24a941c86df1abc1b7475b9112498443d8723225a1d6c34e85f10e2630ca473c3a711cd27b6a488774934711a4996914091cf0e3c6ab46ad826e0d0a04ac09501590dc6252846125ed0b2e23084d885931ab414687070c52191c17d871910f221c443e90d51046210c85487d705960b24a5b8b6d06e2239c1f880dd0902099ca4448df8e16551219bc6d9066d20e67f68fe70b423f7241ac031006a0c041554831910220e441a458baa2a50da059c0b31d490cde01a803307260cda158c2b1142511f631791a51062162a158c9a30c6a27b401b8031006a27cc43c87f30f6211f430382b111bd27ce4d1863513da1c622c5c035006e1b5c2c549ed8736237a4f2d15910fa1c624eec10b039a06023fbc6f3083e192c23584dd0fee121a00ac01522c9062e00a818a93b3005487849d3802a511a4e6c0152a8526fe00a9230885b005421649bb802a51120c6c015031926de00a94248143005405049b1802a47aa4d5c0152299269e00a907893330054916498d802a46f24c2c015238125d600a911892df005488f485d802a4302016c0150059020600a80808ba339341518fe285db1c3ca72409d852a1c4458982f505da026404e83090d0a217436485d092d300548f586cb229a0dfc0bc83a32441259617993ae92c31b1c35e86c30d6e53fa4add5932b95255685081d103923c824a7c15b027d233e02488ce8fbf01243ef4949864246fa4a1c3932ba520de3658836927b1c2cac74631809218c20a4c55d0291051602181448b0f0ec42c3419183225122499c15725e524b6082936e924710f45d0449d88de1272490c39b2471247e1309400922f0364a17490d80f25382274c4e92a011da606b876891f31b848fb48ed8dc24bea19fc6e1067d076e0ed933891cf0efc93f41358dc204d2301c70b0c052386385939691bb1bf498d48d98e0e525a46ac70928d9216636c8858868f1c2ca4a43118da24a62017c3b1289d00060ae80008017013c1884009871a0d1a002c47700121db40548005001600ba467c0e716c11c5623b8714919328ec1c7839b146122de7ec904f03923aba457c3e51f59229e00a861f2bd1228e0bd924121c5227637e94929137182c30884a890d7288c1af897090cb07240e88f188a6f1acc35b853690c33d1c2418f4a90b7019c032821890a3083c427c05100963f3474384831f890f2684183c910c9174616a85d086871b841a147f98a3e48223f8c5df0ff11e9e1528c248c63) (ReplayFast.packedGroup 6 0x186c30c86610bda1794034840f136e028c174867081ff4b141a186c508ba03fc173c1770bda179414bc069081e26da0bbc6bf08ba524c4db83f9081e47242dc40ff85ee0a5c24e85cf09a20b9c17880ff07ae2c240bb81fd234d26ee387865d013e26ea489c58d0c79230e18082fb15462aa42fd8aa690d3163c11785cf005920f63348aaf0c521c6443c87f306020bec5518aa9098611e22e7c2970b9e0bba3b2c5ed18ba0202097c6e1025e1d9408b480d83ea55a2401c1291266058c7a847c383824f623d6c10302851e1635e8faf02191d260428c8e8cff3bfc6688f548b470c0417d88c28a8b16141518888860b012433f400d801a19b409b86e1065a19a4182816102521e0c3b78545033606bc0d8923b0d96015418083e91c9230947b9454587de003433485450e9642f22a2c30502c20cb409487830ede0fbc33484270a8a0694ad58e3b1ec6038418093728a8b0fbcad583e91f59109e09b86e103720764365923a8837389c71a8367889201b2089c113029d0c161f7800d0cda04dc370866906ce06c491d86cb060a015607d805486cf19a43a58ec8860b0fa4771405589b231bc02a400d801a19a41f7874b1fb50766401892f00ab117c283400d80aa04dc334800d035a06640ec8305281a1e0c3b7830106ce30943a58f8686cf06b43a58e5c860b19a477f8efb0e661d1a006c055001a04dc19e92f1035e0d9c172841b281a1e0c3b78301060a0fa47258b711d31106e1f48ee486cf04dc0cd81d986ce50343c1876f06020f8c0ec436787c63baa0ecce4f184a3de202ac00d2aa20bdc09b86e1065a19a402a836702c204a43c1876f03b206b40cc83010e922ae47158c251e11076609b81d907d23cea1b3cd371a72338475a4055801a0cb4334805502c204a43be877305f60c141f183e91e863754817905102da09340cc8cdf1d3e3de40de938e80ab013c17b81370dc234e475a8eeb02da093473082bd03b206b40cc8e231d7228941518ecd04e642e497883390e8201549998c590822274c0a841d982da013c476833d0296053c13990b925e2085c9858427010100360ec82f7195a0cb40ad800d281a040c3be87850f121d9c3e1830105f60c141f4806d0f5a0d3c0a1836704a21bcc20d85450c82168c41e9155101a21a438286a10a211eb67fa81ad033238fc7b380a7810e323a006c1d92aa204dc7698301060a0f8c1f48eeb1dca3bfc0d681991c463ae404380a70eda1e343d6800d0e663bea006c34f02b60f5c1ea81bd056a04fc006891283b304dc33481d91a6e3ad40b683e31dd63bfc0f18cde83b30c14180832d0cd20f8c0b083e902521df43c187730ede338c0ec8f3b035a066471593731e11076617b8ab903b109360b680ed049907660b6870f1ffa375467281bd03c2076474f94311ef133960a8814b0df60c949234ab98e1e1b84334816d03c605440a586fb2b52458c3a58117157241aa671d55119c61d261eb81e30e923d52671c74920a133860b681e307ae05440a586fb022d337e370814b02a20c9427382ed0e91335e763806d1e3d33469f685509997215c939940c997f11549634cbd8a1a2782629c34f12c5306662983a5183132e622291768ee311141fa8770996b043ca84477b89064ff43bd89229963038c3a787610ee61db49ec84b5015132be02480471f2132b6132827104da3fc23c3c7870815328e138949e993f486c0164837865220da64ecb69098612ec6354c959e0a3d640e28e729927324c0e781c3039a399a649c583038206fc73447ef99221fbc0df8e6c99233d843f78e86991f55ac0534c8b82c21d8a641ce930906407263cce19090639522e8c26904da3f821e1c3c302e705cc2e84c778cc6156c21448178a82205caa746ab8c6e0a0c383846b0ca61aac421881d10f2423435091e68d571aac34f932a98e7103c2cd4c6f88b2136246ac64f0c6a0e541438e010e321a9446a887898cb10040164c5789ba46bcaa74c3f872a0a1c31b95d106d9228e23488a29873451c09f4be9a3d245840fb83d297971b6483a4bbf87c646b25dec6e129c50f0631b83c09767138c2a68506802b012c00a4bb18c3a1854254442389064fe43bd84228b231644a1093be975b03b40f4939d0946516a008c7670fce00425d0c0f728952e7e2c88740970f1434081881096cf28842b747ef83821fba195c02306552d8e1128258939b02fc4e64b4d8ad63bda58dcb1b1c3e039c70d4b1b81c6037c7614b0b8c864bfa195c02106552c26027827701012c069228b7686eb0a1c1ba46478c8e19143208b4c953f384c83442a7854e161444443c595660f1454f4af1a49e2b3626184bb18712a767b78f810cda3e1a53dcea90ed2395a1bcc6130c160de251ec34f229d26be8979082877b17dc350855287271b641c983bc935706f41eb4969864608d24b0c8272ae5238e368958291132b341af8b0a900f0c741c5836c8ea315c43a887188fd3066c7d247658806001a0c7c329031e0e022fcc227067d00be1d886f1071e0c7c01785f90e2721c48bf46b780fa480231fce2508ee3bda289c1b9036238ec7df84771fa10fde13d8342826b226c34b410d821a18fc64183f70a26420c4109159026a319461b919f163518fe08683f7026a144c31f8841073621c42fd90a9187e467c5f8463f95e22b9c2acc38f0bf5144e09a810d09e7)) (q (ReplayFast.packedGroup 6 0x6eca2b830f056a13d4196923b067a0c8c11a85810e960b5477383eb1d910b56318815f02521df43b982d507d63932318ce3b1fa23a240b0822902510b5616a8a7b0c621672289c16100090ff625d84c325510d9e138836685ab057c094822902be04a43c187e1098e130c20683eb1d2d08a63be87830ee61dbc46192aa824f19a40089457105e0c3c334874b034a0ad427a81370a2619a43a581a509ea0cb41148105024e1df43c187730ede10b416a42299ec60ff40af82288a273aec7648ef71c4a398c778891725621c52216c3fd122e3aa475187151c310ff67c08e311cee1f8c7be43f782ca0d06138844900090c967618fbd1d66386c7638ec102b6289216ace3b0a2628ec7e840b3992632540e481c71cc90046334830f056a41cc27a8137065a01fc034825f04fa244c13c8275085a06e40d2943d1d961b1436483250c7a56ac2a885092a2202cc16a818d07fa2a940088b1b1d92389476a8ebb1de20594023863f0681004655286b107ee057c975812909861df483590070022416a1fbcfbf195e3d8c7e88161197102ce765825f00a602cc7648ef71c4a3bfc7318ebb1de205942248085038232c2059c07f0aa2142412f867f16ca4b0c0de80b30d62021c1fb467f80fe1544361867f0a361fbc7c24b1586a62eda583c20f19212ae67d28aa987d64042552caa520d6110c82d4aa5889a10fc8314a3da81a04a40b18f32944b09c4002491384f20cf2476c77d0f061dcc3b793d9118712dca0143f79eca3dfc7c388c307ed1ac672b8e5d1c7a395426483f68cff01ec03f85510a12014c12f867f0d623adc75d8e631dee389476a810b01ae1134018815b14791ac612f807b00fe33447a68e2d1e16038c22686b087ef05841fb48c381ae038c73a486990d2037c0738e4290d338cc0718f9e8ecb1d9446188688b9f173c74148c381c6037470a48699c6e035c741476581be039c06c8e16816700cc3b2815f02521df43c187730166416c835900708860042059c0e7119e02ca3b2c03300a61d947448fdb1fa21ddc06e8161194520f67b18e8903963c823b2cf631d123f449fe8fc88d87154428486c302be04a43be87730f121d940818cd1038a050473b47659e163d347378ba71e911b0e7b18e89107a3c82318c1bd25b517be22f86691f4a3b7c7498f37038a1adc66845cf90ca3ec22d6c3e51dad167675481c51e99139606c8ea888bb32742e48c68885b09e41a143f7825218c43c14339a1e611e2178cfa507ca4052174c30105f62aa207fce3b1d92323c790400d801a13b407f4297a34a1b5c94b400d85e206c4006411d86020bec55640578602028a006c2f10cd256ac02b8aaf0c520e2400680ff08c6554409b86e109ea1c6443c8823052e117408e83d30d7e458439d85e50c164cf214bc669155e18a42dd952d08ba047435f958906020bec552411d8dc20fdc85d85ec81470bec551405780ae0bc400680ff08c65544ad58669023a1afc19c84f50372069414b90c7014601dc03d82cb0aa256a418082e910d2130c05dc35f1589028e35f84630dc217bc2f6859d09ca1844309842d093a028c2b280bb0a9e1d92216c323064a26dc200842b085a159214bc3d70ce1047602b800d01fe118cad581370dc219a41fb85ed2176360c9998567234d015e178800d01fe56ac09b84f5034a16ec08e86bf28320a5c18088c300ae16ae1af8ad6852f0c043388b05162e2c6457683a324a9047623182f70dc219a41a183f7250617bc2f6858f045e42ec3308d8326661b342a885ad0b56019c0b785cf023a00b4200846d0d8505de962834302ee179414b908a82ef19840bb48c386be2b52434caed096e2bca173c2f705cd1396330949285e319a400680ff026e0cf413d923b06461b2436284632aa256ac2f785ed0b1e0bc427291e90cba51045f4851b05e6455c04a81ba89cb003433482f1155e16ec58a830105f6015c556445d87aa19c2178c1370dc20cf4334800d258a09ec07f84630bde163c2f6923b0d921afc36295512b5619841789419160e11740dd817500aa086407684e4907b072c66844e580a60fa47738e4d206640dc7ba803302c209b465c445d8dc248ec35f8137067a19a4006955104f603fc23185ef0b1e17b433086c90d8a56ac1789419160e47a49d081d9035e025417995a905ee46dc464845d159a0e3c18084c315dd11767c08fd1037e3d32178c2f72b5603fc0068463026e0cf413d923b0d7e19a42f6866129264b1419188ed2aa2117427281bb02ea455c4e9821907ae03b487482f1136e10b4311840089cb56ac17b80ff001a118c09b833d04f648ec35f86690bda1984a4985ef0b1e1b2436295510dc2066c583809f136e13942a7814901021344a4344e58aa21adc27286c38ac6469a272c6bf0cc2524c215818d2ab1117617b81af05cf0fa48db40ff8cd20034ad5955105ee04dc07f86cb09c60d0c91d83f7071204340dc81a505ce230c55742e789c6139c27286c70d7a1b0ca0c8665218e159424e82e70bda179485c806b10d10b9e35e8c5d2b0a25ba07fc669001a04dc90e8403258a0cf41c4883d026e0034ad595510cd248745c492c5067a06e40d881a501fe0d0c35f831908ba506433282e7093a19a4268830105d22b342618ae91466494c57742e987de3f4207fc66912264b1419e838906861174201883d01fe) (ReplayFast.packedGroup 6 0xeac534482fa79a4f2c0c9439789860e5c55b839b17390e5e1cc839715dd203640684c31735203640684c3173920362619115172d200e25d8bfe8fdf00b44b784008fb31f643b293168fb30e84334871515e24cec17d838b28f515f60b7855100fe1f6411945079f263ec42be834b0a0d16b61f785ac8fc755e4a2e8cc08f0b057c5dd4665841e1392072c0e50cc91d961f283eb20511d0e0e381c51d39026604c880d093e4d04632472182c2056c759471b8e36070c0df8f2c8e373dac0e38f028e2b12ec5c8463da0e618f2361c55f03251ade7d883dd1f511ac6136832481cb0394434466590d203a40708e368c7f0094a3b463d85e641fc2a8437d86fa1b32318d3552bfa22222f7c00719de36b46db82a71b0d172617482fb06022a8c55386cf155913962728a8d0b862a2a2c1c455219d103e2078f3f069e3fe2283cc211836445460f440f869a0d2c79340b38166103a272c5c92b15131e17d8a2a89830894016449d9cd6219479f442d8956129c236843488371994149440f8b06324c73881d11e010fde1a58f0e87b306fc0e38f76865712c419583f700da103c714432587b20c92207c06d000a3cba1ecc25f268632b2195c445089a4062192c26904e23f7a114c32b0325076639087732555015602a84c909623ef466b832502c2106c03680051e29015613482711f15011e02782750101003633486e1026e0034008804700aa0764ad58229049a103a0ecc32d001a011c00886690dc204dc02a95ab045210b40cd81af1dbe40847228f6f147a038c3c1876f03b108a626880f118de12643c2850683b3130c9f24055826e1b8433481d92b560f640b6822900aa134435e84e7021a1d0c7d74229ab5607640cd81af008e00440068137065a408c8108edf1d263dbc7228163025208a447682b5037a073c80a955107a50f66ad581d9026e1b8433483d90d6e015426880fb0d7a0434ac4821887b356ac0ec819b008e00341ec84279d263dbc0e58f3687b356ac0ec81af008e00440068137065a408476f8e931c8a23b451e41d9884e56ac334842d09a211fc35b80470022003409b86e1065a127408681d920463e9476f8e931c8a058c094877d0ee64f6495581bd03920ad480a955107b1127623f832d05c2408c7d28edf1d26058c094877d0ee613040e0849d2049130606c80ab252212769d28f6e884f56ac334842d09a211fc0238011001a04dc19684271f4a3b7c7498f371c8a200c0e2877d0ee64f62216c00d008e0044ad5840fa0463e942b5902087fb25547508fb7038a3d121a0c66915e211747c3905106d640fa16dcb4d1df10b5e2b5904c85ab0094983427d8cd220ba023c669026e011c0d8863c8173038c06b8ea8813f00cc9b340478cd2437433481370c7e5544008832d2b56011c489923b067a1b2c90e92c50172515c16a832d026e0044aa886690c7e56ac023923b0d96487419e92c50172057c09487830ede1c6c04f906720d6103481b87032509027ead58011065a04dcaa886690c7e011c91d86cb243a0cf496280b90376244c196815f02521e0c019871b0cd20c8c36486c5061e0c5c11a8065081e164c4db8083013e0b6c27240b99fa23eb47eb8ec91c763f6c2f781630e0604a43c184c3250a4b02023c0112b5619a409b863f2aa20cb40d2830f0172515ca6a82dd04be09f40238ec902430f947764047808e04841f290488243130c263856b25d63962023c0331fa23f5c7cb8f631faa17bc0238120817319a418782b5065a02e47c08fd11d523bdc4b58177a59a245a05cc0b91d92398c75d81c107f902e602987650cd20c3c15a832d006618c40af81290efa1e0c3b9876f085a1304868825f062e01e416b80b9037a1ac445b8569093a05dc1a046b1865a0ad44d580b885af0cb40af81290f06014c01990d10efa1dcc15a866905ae4584800834184e20d0216bc2b5065a0b5c05c82651ed1130622584c11d5a500c72c40b982be04a43be8773097615ac05c8eac87fb0ff42b58e208c7f06e4a1d833c83e702640f981928bdf038c0738e3a88bb19a422e44e58ede130c2638053015243441328e4086e3039c2724011802219a422f84d901e20354032807725c61344370813709da015435b84f5001a0cb43a5863f121a17bc2f693ef197e147c6de86fd0cbe491c0c683708c7f409c7d2901b1dbe014c138815f006e11249b340118022066c0d781b109ea003409b863f2b5619fe808902120363b7c7228f6f125a038c23b8bb486cf3b6c80f901706ce3cc231fc011036204dc334863d81f2244c18b4127824e3fca206ce5716e23aa21a0ceb1122e3e1a16ac3eb1dcd03fe7448e3b010a03fa0a2c0d50eca012c04040118022003409b86690e963b7c008800d09ea0514334874b05aa04dc196834102be04a43c1876f0c7a48ec19e832304f608d4810858102be04a43c187e10cd21d2c722901b088a11dc206463d8cd21d2c0d290211ede391438a901a868319a43a58fa485ab00340dc8ab8828b004427a800d026e051443482d507ee057cad58e45204e40841a0901a87ef3b6c76e8e1d07ee3b62297c52f1771144e027808085ab21a47cf8f9d1f7a3af486585131c65051600884f5001a04dc0dc81a325460514ad58aa8828b3e7c7ce8ebd1f32432c7ab8e7b02c224b40a28782824f113412540118cd200444178137024e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x520c7924bbb843a12ba421c823299d022e03c95408113022c04488429773116422984008fb318dc3ec4bb598fe0d7c5f74b9d8da2492255ccab915312e5e26e8a1297230ea45ef4b898c922dde31b90da96e3425489b8c3e96c701f49564b4d87ba0fa47cd49ed821627b258dc0f701292c56841881f0eb52bc61d88bd295df0e6c56f4a538cf2294a566c6110c321a5a55cc35f14cd2aa600384031b2a36a4aef960b27352a765b4835f18612a3637e933e85470ccc1518ab692d325a4ac64a8ba69631ea084c6150c1a04243484a7b8e96570a529c6830c4929467a48f550b423caa526c46308be1a5251fd2a3095f19642574a3bab4a32ea50dc45f283d25a6231845f0d3125960038449087a37ba4adc00719fa35f469a8d651bf211dc5dc495586be0d845bb48ed99ba230e1af8c368bbf177c92248a780960144253437b86520dec4df473d8e7a413a44dc65729950c2e4ba84aa86130c24185808090af18d425a8750877b1c641de8716807f541c1d58a0f2b92220c2a99137007d20361d3952489ab135485187169007220c50747d98c5e22223d6d60f14011d960ba915a85bf070c82740718c5243bc03842d385a60b7c312473d87ca3f62390c629282601c238dd0c90e310af664682a4857345ac15c82bd1d1d1c568fa8718884710fc211470b8e161c540e681cf1cdd1c5673b81d11e151c2e7508f4503963dea358c3f5087a10921b3cec91e423e341b38333291d108642b84210f1d050608581408cff0bec1714671aaca3f62336c64312b519960b689548c7f1c2ca5342978c5e0a5a0a0c159028118f60ab87ac8c4311b463b45f58dba31ca2c8c27b0b21172636488a689d311b427445ad8aba573a2cec3ad2205166e7cb8f2b038a3a3a2bec3ad074e2952297c6170c4212ba283c6fb297514162ae86fb298607e49d844ed81f6135a272c2010a3e081a219c4331df9131e80a834d1e6d0bc633882f089831574253445d811a286a219c3331fd5106e0718bb487fb199ca7a943687834f1410e90aa80e7437c8758072872f0bec1808aa686fb039c06c8ea684774bc412e8323067d07ce13c81f2845301449e0842b098107d65298a2d14a229341e08a3e83e725a411d418ba54617d4056411981ba03a474940a781c2038c810409981321cf2002c0052b5602aa04cc7390d7e4932049c41b200500460af81591d6d001600881a100090156ae28fac80230014179809300221cd496c818b0cd2259400295ab0e1e015428581f3151a13dc08d405580aa004439a81f5031619a44b280050e1e1d9427684f702321b3202ac1f50ac9004611486692b56458493281f50022325c96c818b12ca001492c853d09da13d40d284f70aca18fc053957506fa026401382590466166c33280550a0d0df61fe889b227a1392114c2f312de00120fac00503be19a44b281f52b5607dc2b0801125b2062c31e83a106561f620c5c0050cd20e5c2198c9725b20bcc92c95ab0e1e13b427b818b034a21bc8e5831504521cd41be422990de45849a083fd04b2131c114443385e625ba20dc34f1e9108a680a8f371fe62c5476f4119823200441144397831200121bbc59d1fa10d9e790834f1f2d0d06219906a8657458420d432584460952110c221204d0a9635a86c90d8e2612095c12b1a7d08867f985a1203902e67a2834b1e55029e835903f1dfe0cc440640058cd218f405382f325720014ad582e6814f0014ad5866912ca13d427c80110ac2029c0dd822107a202e44618324844356ac334916124ca0caa05cc3a3079e0f4415240a780220014ad5866912ca13d427c8175035e07940f493ef0c7a19fc11080b9014e19b41cb903e854b1c5499d8acd10b20d5c40140a7a06e3d3472b8f811dee0a94053432bab5649a4195943d254615f4100432b88ba0d0483543259fa240dc1f6902085bb0b747d142e785ce2ae2072c0e51ec63c840e68fb68443391472e866d1cad001627c800481cb03947bd81c71e1503960e1918a800b0014334863c800b56ac96c866912ca2a3427a84ed09ee1c3c00881b103720c941b392090aca198c25180e524ca2a7451d80050e3606fc39a86cd044250f43328f5481cb458437c90bb0b720ddc17293190a09001639080e5151a1c3c19594bf154a1cd43668221287a1ac42728a7b1cba001482b4367ab5619a40ff916124ca0cae51d8a9d0ce216b42978e44864b06c433489650372004427a84ed09ee23b490495ab0cd20c94932916121760ddc1d043258e42039451d83a124da17241b38325065523b60d8866912ca06e407280112b5623b40b781fd27de2a7451d816f0aa210ecad593ef00a61ac43c285ac91db06c400888ed04011c6e38d8a3a91db0f3c1d0471b953a1c6c47681c30cda412241ec83d151639dc0e28f0a9547569c8134a8d8cd215ec2bc957d198d2a2e0e081bf1cdd29ee7a68ef7154a01b251ec6d723a928ee85f8fa491db23b47bc81bf1e85024e04980ac8d6f3cb41a78fee88bb117435b43e387c63e624b4c9691f8d28ae9a0818f193d25a64b4833c944b26dc7e349ab8dd21bac3738c0492df05d49ed495583ca456a486cfb919163492476c1c3038e3c223b2d34517611ade3b286b684eb09d45b1472182ca1c82461d18525a2154245bc35717f921a643483e307de3ed2434d01307ca3e82432c58714aa) (ReplayFast.packedGroup 6 0x1c20186bb0d921b042bc857b0afe18c41a195ed02ca0e8491f825d046e23cc15e8007006e25945a7875d22f24afc6918128857b148415e42a59ab224346924209a70e04440f68107037206944ad41119c16041e1ef8209022206c40d781552bae041c153411187be08240aa8111036e568a088c3df2bae082408382a5054e0f7caeb860d054a342c1048107022225943f78615034624dc2be851f192115f6aeb8d0b0cd24d3468a8007006e100c6c08e112c160244687928c854b06940dc83df0d92082407e86bb0c2a187436386c10d6a15f411b4209841206c40d781ab07be066c15295d713b203e410c94052ada33c4345833e841331a44ec83df1a0e08249ea83dc867f001c20186c90af20cfc55f85852bfe2a2a683c5790af658249bb8d20841318542bc860d0af615fc3488dc91b0238441048d211aae0e3c9a2884b2c1e2f5a634c3df03bb06dcaeb81a5130a1b241a18d5b18d1034606881dc98d31b241a186150c1a354a4c2d609046d15f650d953d130a147c6a343df8afa06ac634938683874f540e18d731ade0f7c6b84c69836e15f611b86bb0d8e1b2436086b50afa31a44ec819b035e0a942f28d2927be26122f2c1af0d9215e42bd85e512e60d146a74c69836215f24b9c6c90af215fc7e382388afb4e1c2be823712e606940dc82370d76185436386c90d82183435a874b0d2a34a450d898492e706e467481a5268a25942bc8d410e824d7c5a789728afb08dc35d86150d8e1b2436085790c1a15ec35a84630bca4a0c694827b037206944c28a1b1abe1a5a0e1d3891a9636ba068c0d10afa31a40e181c91a0d357e3648d5e830b185430681849abf0d0c6adc61f0d924f54af74d0b8d920d0c6854d5787c237626a9c6911a1533c603e810920e50ffe1ca83fe96331b1c35a8007080655c2151c6c91f8e001c2018dad1a56362467895ff05450a9635d86c103d207941524585800e36242c28dc687bb4e346b983dd1ae124de4ec95d726e21b241a18007006e003c58c89371b262afc8688d711a5635743c1896a9aa3276455f47ad800e100c2bc857b2c161eb2680d60f14190a9e00385791b92384468082a71b29353e2f78abf0a8924360038403020a1e144864d41800e100c2bc8d4092e7360469d87851acd1fbe3f78973169d35360db82368a8b001c2bc8cf11b1215146e34d4ba7120fb46df4ce9812235bc0708ce895cb14ac0a84abf956a2b9455f4d1582d205946bd47ef8092010c68a458b8cce162a24fc49f018a1fba6a0d60b1b762222694c6150c1a34a258cc16502b635022d5c5ab1631352632b8d109a8f05bc65f93cf095132460b793cf1921335e2418cd69a8b2b34a8f4d43893e196424c94170d2d0b5e16b90489a7f30d41d28c629a7319dcac04d378932134205cc34d017134d637086bf25e91fc630982230fe134a628f8d288fdf128c3f74d3398ee292c1af8a4e9a632cd42a08b2a9a5b18eca294d29949a2302247c6590c4a123c34b4d2789323a42342c71119261a143124d1d81f6430a68dc34f1f1d346622987d29a2f3ffc689c34f1e890c168e783049a231a64972869689db4c640a54497892e13b267dc27b29de08e2182cfc11d923a24790913908423f22133c26706091bae3758cfa9a1f09a41388fec9a1b07f41784d0ba9ee577c096477b8ef64082587cad315c62ab41718b0e9a130ae480a8ff305863a4a632cc651cb11dee80e8e9320361dec7b747f18fe20952682c613233933fe32c91990d2d1fc63f8825c99fb16bcafb4ced8dca1bc46764cfb8dce30aa67cc36117b5047608e8b6899ef2c741b08b3499db1bb46134955856a0f5245bcced12aa22da67ac25d04b6008c03b80ce86df0eac1b74cf389c6545ca584cef96f20d7c5d54ced92aa2e92675c36116d1339e3a592de99cb1584aee4ce386ae0d846044ce187aa413a256c83b095a218c2fb953899bf16ec20a94bf17ad180e26e860299af10fc8b34cd18da24c82663ca1715d52bee17c8afa91bf15dc32688de998b00ac21a4ca5994a2dec1af8bae99830ed41d88b2c934705e44d14caf85f20a0c1564ca586c23292656c51724d6496c5764ca5975e0d5c60a40bb81762bb23f1c4a708ae2fa2104c7e31989044e1048113040d23a6368870486df0ed4474429faa0e0eac14f8ca521b20dba636c7cb10192f8e636835f17c5181685483a70c0a53ea36fc6dd29dd0dbe1b7947c85930e9c164462b8c561b7a64fc5bb044e501a64ed1a521ae18dc4444c958da24c849354c93852a0c32648d3ef0d21323e4579030991b32347a04c738d9631ca0ecc04303b132361a78ffa97d3184430c869087b32fa41ec8fb49917035c5474c7b83824aa2521c03121a21e0ca46832d074115f62be8a4298ef0d841ab8a649487290c1d28a4098e726c41c34c6f95c6150456e4c699ab2073c6844c25984a3eac1ee8fb298cb38ec2b58e56953f2a7c7ec45e3871a4dca2f0c5e30bc2020216fc2df1fb130fe043808d1c311e9e3d38f848d0f1244343867b282d1e9e8128e5b1dfa40f449692670f4d2fa61ec8be8986f412c7a781cd1f050f6661b83d91e0d0b2e07e868d059504960b18124969b51bc011900887c72d341f18fa68eb31d6480883e1202930de0e181bf1e8130961f583e52055253e1a6894e97774f145dd4be99ec2073478e4bdf843a)) (q (ReplayFast.packedGroup 6 0x1b476f44ed83fa40921e1c4fd1dbd065680a816183d64092099c1b71dbd049e03c8f370216040c0ca8f6e810b20442df82a280f305b44ad81e311e605b4126895b03c61eac03c92fd204225940998edf280a058474980f31c8a021406a8033020a25cc95582b5130a1db49f48b13203606c480883c326de16448bc902709da049a4c2c1331dbe0584a15497382663b7c3bb8781125a06c4808496588fe320c812940b0a562f0a4adc95b049a3a4c80a805302663b7c019816d1b7a42040a5940504324bf493c8f6f004e0354810808d039e40943fc8ae50a5a408c80e811702c6112c9dd86e10eee08cc2e88760826704cc4adc1e5204924de6608b5e924f037c06c8e4525463a4a0cac1951dbd243624991d691f3112c21f84452046407480d84a30a36475a479d0811edd03de0ac815f1e6e04cc76f40959b7a03dc22c80950c76510a473c10309f60ccc9b147e3899a1f8a430c8611cd9212e10683770ad653423f8c00d16d11fbe5808b7e8f730dac4ee45e38bc62db23d9c10b06a604fa088c08500620442330c6670cc221ca3d6c4632a7602023d0cf4b069e40123a0ce8f069e39ba39bc1c51f291c4e0bc883c8dd7045c5b246cd892641ba156c6370d161ecc15646c999a224821a1c8790f620be415685f9044e06dc1a14347871e0a34473869f0d460d1c63646c78bb22a5c9de94068d830c0405d46bb8da21b94a6b46b58766452a2fcc8790f6217e41564691871e44442a946058606181215cc2b920291a2e31b90d68d0f0edc1d88a2e8d0b52e49f184348c0b0dbc302467582ba040c95d46318da24c8a2e4c6350b910bbe68282ee8c4b118c5f48c2c85bf0b7c7c2461f8cb212aa30ec1a5040d09ae1358fe2885b19642164615883e315a306c2d30d2d10a64ba8429005915f631d857c8c0b2ce41d28b3e8bdf18d43178c708bd30eac57845e58c6e18d457445c98c0a21c22c4c39f23fd16161cf86e106420c2c4cc84db13450ba61748b028147285c0518cc68aff138ca58457d85020af2003c0071a8515ee00386748af3001c69c4545800e34d2293c0070d09123e003848e8a43001c34344ff800e2c6a212c00714a50dee003837a85a7001c1694409800e4bd21efc00713750f760038bbc812b001c04a42ed800e0bb21c2c007137d0d160039134867f001ca69430b800e23e208dc00702350bfe00385268593001c9234117800e045a15ec0070c490a9e00386cc854b136c531422984522da2038c64300e10a8e1fa8424807b0e3c01e429f8c26186c348424b8cc60c2a0f7d25b03dd08e60179590846f1b6436b8b9484530d7c609420998be43fc620403d807a1c4a0facbf5261e3042072c83d05ba03920f7d26b14f107b667d823283bb338c67741c3871e0a7a0c5d5570fe106161c79092807f0e3c01f412d8dca1baa095d0e721ca44fa088c0431961027632d809c821300cc65c410782ba2c3207ac38f0591034635f8228812311045c3400f8a12325a005d4a10811001e003800f0d8e1aec048806b22ae2714005809f90b6157c3a2400b800e003c03582ff00a2013c30a860d001650a434995d70f59002e30f800700ce003c36386bb012201ac8ab89c503361b240d883850356185408485e513fe002a048cb19001f001c048806700ca01ac04f84f90aa2003c06881ef09a50346003809100d6027c27c80670aa2003c17f8051009618543068bb101a21a5407a873303ba0f7207ac007013e019c03584f90aa21d1400740d18a7a15e4ad58a03143a272451e89a8801f142417f805112ca01340078065009601ac06884d308fe36046aa8d1f1be634ec0e2842081a30bfc028804f0af2034400682a10f590346035810905fe0144027857b1a01027e04f80d102aa001c6a680d103860242068c0070bd20bfc028804f009a15ec7038d552c1e32f46f9409f800e187c364809f046e06841c28d21009601445d8809100ca01343a293d5298e1624068409f800e348404882ff03ba0612048c2ff00a2013435d86c70af215ec4e28c9709fe279c4ef89e10b7e3822003c107013e001c0aa8e0a800f001c0d58090813f001c0d595f9000d0246083800709f24d72003c09f012203d400381b113b2575c0c5812a800f027c048800708061b1c35a96092ae1027e04f86c90af203d408889730bde0d146a885448223027c07a86c90af215fcae38345022207b46a882a281eb06bc048409f8362024607a8091013e26144ec812d2bae062e0aa833e825b2614095d5d7054d02460d28107013e575c364834301ea26142bd857f07421724425809102aa256a048c007006e36047088da9155202440b284490f46092a07ac09f020e1aec30a861d0d9215e42bd857f289a03d40dc834513b2068c096937104121a3c39b92a3046e117ca9e8a3f031614842a7812b04060c240fa4209813e15e42bf944d037226140d1800708061e844ec86c9068a2afc9b886c9068a15e46b88d891a5635742c2809104d2249c3c2412d8af215fca2689850d920d149b8812d1b8e0fac6bf409fa70e0f7c0dc8ce9034a183430a820902221d2c34a85790afe1d043dc823926be01fc03b832d046e4b64269850908fe0af44b28b4f013e059415242bd8d761b0415e409f800e00dc4b28b4f0e9e027c3f389231a5d0f7e0888745037233a40d281070c1a1854104874b0d2a) (ReplayFast.packedGroup 6 0x3dc10780b51d261594251901d119e0d6c04a87f91e6d010e01b9023041e142428f8042816b00dc811820f00262e9c05a901d08fe508a083c0372046083c6dc84b108be15b4a0f882b104e3a4c87e9095011a02d448b8181030611fc84683a7127a1f4c357952505523912021cccb1e6d00de01b820d05cd00de0db8edf0712083c0098037034a3dbc54c8a8914f204140f785fb10f220443f9954a806f083c01b8f370a82332a01bc1b91c8a037c812856b0a8e40840d28f6f012e00dc021852b00924072021c1b91c8a037c018801301ee1e0c1b190d0806f40941078013012e1df43b9856508fe12649488e92806b16a425092e0802700dc17880131d2607fc812401380263dbc01a81f7204900d60098f6f006e3e940d287588027004c01b81b705cd004e01a808d037a3b7c08280131e6e04643be8795204a06040fe94a280273b7c08280371f4a023406c81bd02661ddc3cc80b50302004c524878a802700d4146865302f202bc01b813904020e8c0828fa502be00cc04680d9008606f40a08095063e0d5c4b587830026434c3da83eb2189004e284847f047e091486880130876105c1f98431203900d601b8fa5122e1ddc3c08107006e3e9448b877502120fac80881950ba23f840b08f37037a1ddc3c680950692050437b8179015e08041d1810b02b21e5c04680d9008611740c0835709ba00d20cac33b277900d63d2803505221d841b6853f0f92408c40584fd0a2210f480d416189da00dc17841118eee1e0404b410982223fcc1a5834f021104ce3c08119806e041c7d24111806e3e9448b87770f0204441d18759036e041a088c1bd006e3e9448b87770f1a0254084cf3709da405204ac159252500de0de80791e6e40940ef81e903d63dbc7499015011a00dc7f98353012a1ddc3ba878d0f2e4dac76f87b90352404204ac1bd00f23cdc81281e903be3dbc0f59015021200dc7f98095204605d474982c30a124e3c08c93cf204102561a98e93058614240ae850d0f6640743c8878f0f5e1de49c7805d02320944810859f27e100de027809513a6044415a810900f23cdc81281df1ede07a47498045037a04cc811850d203a114c22b84512042409c80d8119006e4e3ca1a8776826740940f581e9012a044419581090a12117c22a83fd0ac50446027902503d640540f48e9303be3dbc04a8111204604cc12b859f032a117c22d845502c104ce81281df03d60a6481281eb202a0254099825a82c34074810901b07ea108a088d02503be3dbc03c8f37021607ac80a81bd02221e3c4a741118212142403c8f370a1a40740889027204a07ac80a81e9012a0584229902102324e7c9788fe082c307ac0ef816104a9061e749847f09264a4408c902082c300ac14c843502674584302411188ae33f42d78cc4821340940ef8f6f037a01e479b810b02c2408c287878b021240840f48e930f1e1de40468119016a12d40884109a04a07ac80a81e91d2604240c3804f0265061e0c38195812a274a0c3c1bd00f23cdc81281df1ede042c0b090230a1e1e3c3f581e91d26023402280950876118422c84532036407401b83f50546004c2cf822104360962084c1bd00f23cdc81281df1ede042c0b090230a1e1e3c3f587790f1645e40f48e93011a011404a81870876118422c84532036407401b83f50546004c2cf82210436095c15a8769021239120c3d0250aba4f1a0b0c0791e6e40940ef81eb202a07a47498095037a05d40c3819501f605820cac1bd204a077c0f48187012a065402889d2832b40940f49021023201e479b81df1d2606f480e877b11e610fc21083c2830f117c22d84550ef5058628980811fe60bac16182d882673fcc17582c31209025604a892f1edd04463b5917902123914a0181108213069c4808ede812b02548124107812e3b7a04ac109026639140838fa5012a097c4f981fb20423cdc47c93fa8213041c7d281331c8a00c40b2809500a63a4c084876d1a1a3cda084ce9300a63e9417381b71dbe042423f849318f612fc810410984be01dc03f84d320420424226901b204e08742ed8872826706cc083c10702231eac749410780f23cdc0ad812704be01dc03f81bd020e391481281eb202a131c4a78c8b0f161e3c23f876b030e134ca0184b32041041e03c8f37037a06b40d390111dbe0cc4a478161098d02564978f6f012a3e9403c8f37021604443c58797020e391481281e903d63a4c80a808d035a1ee48084107a04a00c480e80951f4a24bc7b780791e6e042c088878f0ef2097c0de81e903d63a4c26380d7276e4ff4083847f20424f24811411180f23cdc0de894f032902560de807f00ee097c80e892f1ede025472281111d26037c02481f9204e09ec7f0898501be00c40b2820d21a20b9c3c182b3026507e6106825f08860b9c17881b703f21642088c0df0062059408882732041044621f811084e70124269847f25221ddc3b087df12e5025604a8f37041a256a0d9c1b905cd02564978f6f203a06f40b2820d04be0b9c0d98edf0066025c5db8783069e1f844678ff3204209dc13980951546102c80d492f92ca24bc7d24985888225ce21e902309ea406a4b2d02503ee0834178495b9a1a4092497c1df204923ce64187ab83d2409204acba1125e196404a476d81be097c03b807f0e9e4fec3b990210f8611fc26945919e6e))) (q (q (ReplayFast.packedGroup 6 0x1be4083863b0bb23bcc2da41078ac247a402d8bef18661be461085750da6305c08385dd0bbe10bc92284e3276214c4a16816f1399041ea5c83cf00b62f746059083059a206c18c822322e1016e02d8125020e2cac12d8b25071e2c9c2fd8b2c824b0f440648561298a1afc092923b03621872092c10704b62ad409282ad981208965f685fb182904961b08b7916ea17ec5bd411b86c22aca083c25b00b652b459294ad166a1b449f183a30df61c3c08382c906320ffc550410786c22c7202dc27b04b6046c02d8bd3194a1bec9f183a30e1e0b2418c8c150da20e3c08386371595016e02d8bdb024a089493541258ac22f6c37d86630e1e0494101c36116e5049643b87e510f2455436884e3138a0ad437082c9024a06345eb864d263a16fc5ea863b057a2f34140863511bd016e9f183a310b20a3427186fb0a1211fc387838f055a49ac43890a906da0c6435482c905da1b745be820316fe1fbc02d85bb0a7a3252156c85903660b2418c952522b221f428b8ad28237096c08d822587360e3c561411b8ac2096c13d811b044a0ab460485fb17d90ab61d38859051a49ac43b887110f6202c89790a90eae0db418c829716f22f8c31a834315910a5e2a0929b109215b420a846509625682112cbd10bf62f3208dc27b04b6046c60a8bd31802304436889ab051a150411285bf181e1b741568aca844b1b24565411b84f6096c5e98c01071e3054368811b0b76176441d91c5181d046e2b0827b182a096c5e9838f0f760e8c37c8a97047a046c112862723324e9c56580af10f20be486a82c6844b09ec2b0825b056a2f4c08d86f9152e4bc460a86d1071e30043dd86632aba1a5460790cd234a089443b8ca504471f94111411b856a1be454b92f10ac230546008541071e1eec1d191e90d0655742f7921f274e2dec43d86e10eae046a111c27b0df220ec2dd8a9725e21ab2101d1a510f24554317864d0b7e237c14b93ad2909046e37c85610e1e12c434486830ae62a5ca5f820d0856123424a842504460c9403d84090406046c1ef42ad87360be43648c9f05590a46a97871684f71584673827b05220aa661782a386be2da2148c2a304b609ec6268c3b052231142fd839b15c10a462b0866305210a8e13d82a305520e3c8d0915910fa0ace92d884115d50aa613d8c1304f60e3c3a582e1180e17ec5f542a384f62d6c331838f168e15842fd8b5305231d2c43f427b8e96158405542738dc226dc153425ba6521afc1e78ce504b609ccaaa8561079e4f4c347866329960624a3894db040a081c311814f0a725684014807f0d0909ce1e793290d7e06240d8838084b70f3c99486bf03120e040d88561079e21a212ac6d103650946907957283df18d43278707228221e4438887b0fe61f1483e8757213646a416791f90e3e09fc16086a5220906ce5e38099975e02645c58b9b036615645d541b3973618d404c8b8b036600f452741b383de06cc5e482e1174a2e6c31a8099171652b41a38b2083a70e3c0d641b3813200fc5c5409983de026459081d3179221bc88683890df62ebc0d98bc6813302643928bc8813307bc5e38251149e0f3c0c48baf157a02643558561174909465e3820f224a2af2122c2fb047f0c3c00141ef957a07bc5c58baf2b562da45cd912317922f1c420839b10f617ec3ab8bab1136293cac39573164244245d241ef978e0e3c0f7422182f21cc20f7cbaf03de293c0d6c17b216a06b20f7c1ef16422ebc5c191a104371f348ac881f03f321f41de41ef8e8a2ebca5681b3975617ec5cd41ad9032207c92541a98b9e1d0c24e419582f648cc3e78374830f083c1f1417185ae3eda0b0c7cf2465047608e80028117444c922808b161104ce0798218824f0ebc1d28a6e824b16b488992450646460a08cd1fd24f21bec08b41098dd6148c9044107ab5e435a07bc1bd10b503ae5578002814f1604021c7870245003e027804d1cde1d0400780a701d6010c73140eb826e029c027804d0e822462053c01d00d20cb405382331d1502d61f48002814f0ccc1978e63036e3a6a007c04d1cde0144752850d001e3ab204ac1eb10b501e618a8002808749d431e403984ca0d3c01c40138a1a2542001c0b50026010c7d2800300f2025421380ed02e1000e0218fa500f2025405a84271e6e3dbc0e69015204a004c76f80a71c8a06b49fa80eb202240741728b611fe61df41a7878900064f7c81140a780863e940d88edf00863e9403c8f3720222d843be87830f12029c31e850900863e9403c8f37012a02d47b79025084e03b400993df0432408c03e8003175a4072053c0431f4a01e404a80b5084e3cdc7b781cd202a4094009834f1fe60b9469392f12042029c7f088f909f502d602187e8812b010c7d280791e6e025481180f70a1a4074812819b1ede042408380b50ee9042607b8509204a004c2b241078946061a05ac0431f4a06bc72281b12022066c7b780b51dbe049c04a902322f21e5c092838b16d903de05a8edf00863e9404a902300f219d479b40b5808606ac7d2409580863e940ba801325fa010c7d281af1c8a066c7b781ab1dbe06c4808892d0f061dbc3be8795024e029c2f14043841a0b9c01b81a51edd00de4938037204613e4812820d1dbe041404b877d0ee61e243ca87830ede00cc08390210086025404381b31c89025601b90230026) (ReplayFast.packedGroup 6 0xa76327870900a2013c0268aa52a1e0ac450085750c5e281c1218f4d18a6401a121c04b001e01440278041009a037424184811e92400c049908502b60afc2d842358da2455438480130096003c028804f00d201ac2cf85eb0576090c169905b09023274028804f003a01a43ec82351112520414e883885a7120c2d090068487090c94042bb8b7e2154121c48320d503060608a22828721ac0099309028628441af89628287050c060c3a3059e220c89b88eb018219ac4c881a9aaa206ca0a1c63b07460b3c44287e5110e4554009804b001e01940348143056a06a418685bb00060aec42f4143802646341d186ed0c764c242c0804b001e01340d485bb10624a04474885f090605a47a68361069e090c7f48b8d20a6050c3ed840a82871e243b391070285090e9cd92b5123d06a60328051009e01a434c8dab17d20b4c18640b3874627444ea9261110644dc49088d2813b47b44f740138e8a004c3998c5d013a013c020804d0e9619a40d480b30abe0b944498a1113f2279c4b689d10de6107c2078b112a9e315c25e84b90486207440f85430ebe455443d87dd110247b42eb42e5802606a4059855f18ba0d7c120c9ab12a225344b18959083e150462b40b38e661cbc059818791760d7c44f40b38032006c03380650432012c02680b3032601a43a5801f034a11c42938186835302743a580130e663174033806500a2013c020804b009a01ac2ad85612a3e154410c84650c4608ac17289e713b62f8c48289e111561b4410790e5076615dc0d480b31e263e3c75f8fb3098a238412093b485cb019c032821905ca0c4645d88a5221e22b2172c01b0032012c02680b3032606943bf82e50a823092172c11312d90b8e27183da85b3006c00c8192859b275c8ea89b4813b004c51187450e960b34033806500960134035873305b2086445e820f013a156c2a889e90a823a1204ec8bd00a2013c02589d5013a3d6c1d9891085b352941b08934859b1d1462e8733142a27ec166855f0ac227a44ea85410fee12d44d942cd80ce0194025804d00d201ac10c88bd105e02ca160c04f0096196c17a41a980ce0194025804d037a08640d440138e8a31740258051094e013c026801313820b04454885b160e0b344be81a5129a44c448182491d1a1cdc79442cd809a012c02884a711522c1c00d801906d2064a160c04b00a2129c00989d50e8a32dc4dc82c1058f25f44de84dd129a0c444e842c18036012c1e7818909e1004e0258051009a21843a282c1058e06f40278ccd0a66417416690590f42004a166c04b00a20134430804f008212f42b5884f0356397c08193b5199614347e142c7915a019c032821910a10b063a2805100960b04666905c85831d14160804b00a20134430846b18ba013c29e815d0a6627a444889e10aee279c36885470dce23845f18cd9096a209c802857106fa00e2160cc5d00a2012c666905d0a8228441e489ac85270d7c0d942778ad2444c2b3410980960134059883d27aa2c1a03cc66900ca01a415a82fb00f103063278b76817f19143394015a48a118c88982770dfa197ca4984e32a2605bc0408015094e02fc06088dc802b138ca89816f248a1bf432f949308c6444c13b8081099e005492192f70a5e1b74236846f02120a9c08b8273005a0c9c2d6425b987a311c1998c6082270d7c1ab81b28013016c12d82cd001252b402d823d04b60b6408982930582456443e835f10822c3a160d19f23420cea149c27b00120a4c170411380120b8413d94ad047a0b6402d8113052710bc92286890a0a1302089c35f16de0b8c669400980b60d7c004805b047a096c94485e721661f348ac881f10fa044c420832e822708f402d825b251200242f390b322b221f405d925b162d002602d823d074a158413d825b05b2198ca6283d125be1be4089820d001202ec1af9289162e0fc4498925a82270324089807d00f610b43478292847b0b04172870704f6096c16c805b250e2b8c61e8c4f0c6e11a419582e127c652b41d18b3b195a167443c8bd721aa444c2179245047a1a2416380af09810cae12d85fb188d0b9602d825b06910b6602d832b05b20cac172825b00b60d0c1a4c35f18c10d0e9f1805b233e1f3440f835f065f32a463f908319750cae02d832b07360cbc19582e504b6016c1a4835f068630f21a4d3e300b60d7c62343438736016c1af83338bf6313a195c25b00b602ec195805b06be0e3c17293e315fa17ec58242e58666096c02d82e506570d7c57142e586660b941f483d100b60cec19591a086770d7c556433385f20b941f483d104b6016c197835f16750cbe8cf832ba2b221f465642e587a2016c17282f9064b0d7c5b742e580b60b661af8b16859b0d7c94442c186be016a111cafb16a5041e334827a80b7158408380c9295a016c6198c0b17de305c092c5412106206c897880b104a52f494d410784f6016c59b81070df61b8c111856100b6302c61981bd024a15044058c1720da451427c8bb71df9088e02d86fb18161cb4092880b00b61bec12d8bdd0dc615840de8c33181615041d38c172096451427c8bb71dd104965f7881b2106305a083c1070ac2016c331870f223a4eac1d18c29166e2fbc5ee8125166e2f741468ad5071a18e4a9287cb11be305a092c28d063245c41648c0b182e11a4424881d11be18e456a41078cc6)) (q (ReplayFast.packedGroup 6 0x1a41e683150b46000a059c96701660f3403c88fa8167259c62e806900d6067447d85ed0165002e0058135075a259a09ac00b07463174034806b0bda0eb4059cc5d009e012c4b6813512c5002e1d1800b033a243c1d1800b033a242c115890318ba02cc484422b914e156c483890511fe1b3c487419d84560de419f400b98ba0144027804b009a01a4035800b048217b40ce890b1212170c0078a5120c641ac0e88483113209ec481419d80d2317403582410bda002c0258261033a003c161809284c30e9c4c442418016243c1d38990833b0e8c62e819d077e09042e189c1046a22c2120c3a3009e012c20242358ac2229a0cecc5d009e012c47e8bd7026b170c20240b380d201ac2f680510096170c1a0800e80170e8c032804f009601a418b82ea8003004c028804b00020904158800b0166506c4168135033a08aca8f82c7137106760ce8561003600640c98235062222aa11ac04b009a1c2a0cec94d12060ee44be413580d231740358657046a3442059c051009602cc32c951f026a08ac060c06500d20c32059c9d7076a240c1158379068a0eac4be400b8026000412082b1001602cc3348051009e0104025804d001e3d148248fff208a037421f819d09963bb4400803302ae09943b040b3a836019c03580b313b627e42a88541209902ce62e804f01820b0405986d11422243c908896c8183506c028804b0c46547c06089b88167506c62e82c1009e3ffc8858951120a09244f0400b85621c1c120800100260144027804b0016275ca8f89b508ca08ac31a8915144e1b448a0800f1bae3ffc162887880170004009800b016604dc77640b380160cb4000801320920144822843f0096003c06e804f1ffe01347a282b1048219a4020803302ae24cc3c187ed04ce4344265905104c618d40018b9d0cee02ca005c0010026412402890450096003c06e804f1ffe01347a282b1048219a4020801d00d2002c98482a11dda00cc0ab82bb19ae09841198fe4857749544f88bcb12490a86000801320920144822843f0096003c0268f45048219a40ce82bf0a0641020cec0dd09961ff43ff87730ed64edca018f7b033a3942005c01f00d60a847f2800b08264102005c04f1ffe09840289045087e012c00780dd009a3d141fa82bb1dda0afc00584ca857f11dc0da8e50857710fc06e806c856309040008013009601444ea951f04560ac44b8804f1ffe013468942b192220eb44b84241848221aa14ec04b001e0144026829c848300040098240853b559c7a44241853a0144025800f0486024c23f82b118ba0d2c12042b1809601444bd847f0ac50a76a0d80930096003c028824305860a7432d822b06f20b041a2889d05020ac44fe899511ee28641c786372a9a145a158c2b107562602158d0ff0c6e00fc466429d922a0ec447d4243a092120c822423580ca01a464982c10619039614188de8003000443540b18432166a049c04b001e014402790030906401a000c093000203944eb8a270026012c00783a300ce0194027806900d608d445f80b101fe2454106865b05de23dc17b89210736448211ac0510026012c049800101ca275c4bd800f009a06f40f581f722720dc411a850913fa090c2418f4d1f0202340a0810b0f161e3c3b587970ef206049c7838f0d5640dc0dc840c8487289c368805120b615ac16642358096004c4eb80510ac625ea072c069002601ac62e8d490002019c028804f0096013411a884d22b6039489c837101fe22b4458824320b63d348038419042222ec2bb846b111a142436886e711c200e2121c4b5114903fe02580512272003c0268377038a120c7a440e580ce456c009804b001e0134454820f01ca0ddc0d181a1034a037402a839b01fd08d6009800104690906120896c846b01a40358c5d1a921c3c383804b001e0194028804f0032007c0268471046a279c4dc8be313b6278436884670c6a450443c8871290244bc14085570af229440e5830d07a222aa11acc5d0096014402680c1135a26744cf89a50dd225ec20f8f4920b6050c45281eb227215ac62b4143827a2512060c019003e11c462e8051018226f44f8841f096a416a060c65718ba1c3c887910b21062744508869f0dae207432588d90afa2822000c0930026019c028804b009a01ac45386592a3e04d423280c10286156c2b089ff0aa20004188884b239d0006033806b0aa211fc025800f00a201344f388ab041e54a41bb8f211f9203741af83630001050e033806500960134034806b144e26d44fe86d1221e27fc8a089eb10e2157489788bf0e26155a060c04b00a2196409a88a700ce0144026806b1452156c2b089ff0aa227a48e888bc8127004c02583a300a2024c45386592a3e04d423280c114464984372888321fa27ec1d18067009601344ff884923de27a40bc855d107a22f2060c3a30cb202cc93086d1110644dc06091e711a10306441913721ce2e041b0838f124a55444c040b393f226b487391510e461b8c28a40938026012c00783a3009e013405982cf110e221444187e50286030411a809309063d34803834f12e1024e028804f009a024c4b842358dca44dc419864f0e12004c025800f07460144027804d00d201ac11a829d0b7617ac4748655113a0ac4241844b1be2400c049826512ba223c317824285630144027804d20b63d34803850d1781) (ReplayFast.packedGroup 6 0x12c03583a306de0bd4160866709ad004e00c800f00020194034801b002619ec18b40138c32185c002871d00020144027804b002615ec32a865b0cf20f548228fff20a20ae42d089088027001438e800100ca01ac26b87470cce004c001401b80320014000806500a2013c034803723620c5c346950f003600e400f8970807300e4477803f11b500e63789181233d006e0078941001e264c002800100ca01440278069119a0c5c00d868d1106543c11c4037801e001438e83d5006e00744a04037806e1bc418f8039122200fc4834039a54a0e3c435403792e200fc4ac401d809e01343a28d16803321ac0078005003200744a0801f918a2e244b1401d8502003c00295991106425400d88cd071e438200cc61b00a2013c44e85b90b6e1b8c2dd8019003a0d7c475401d800a0ec400d88830e45006e89b8840803323144a8896d0a821b22007c00500ca002c91191b500d2324c1cf83690e3a47cc0de8019012a1d14027804b009a003c7c2800320163d4c04689ed2771006638e874505cd004e2d188e505f2242a005c0190312004c0bc8005001626040c289fa8017002c4c987312b322502005c3ab03861d6c5cb881f13d2157400540198032004c0bc80050e3a013c45682771162454439888bc8033004c00c81bd000a1c74000804f04ee12c493d820f0c9215c44f8956f134900661db80048027004c00c804d009619c48918004803303dc009c19b000a004c00c83b1113d006600988ad002605e40028a130d4e488445e401382f20014028804d28be06241d1801300c626042998b9712fd004e0bc8005002627ec0178958801757040054013838621aa005c1c313a9001600587450009002e00980050002007400084b100ca01ac00580190012134a00cc06700ca006c00c82190326042445e88bb1192225c45586370a821c6a00ec067003600649e78ccd0d86027c2af8109030d004eaa8946b00260da4000806500d6134c11e8d33022623ecac388c480270f340ce400b8df60b8a002c00100ca01ac00284d30016002400082e1096201ac62e80690bd600dc033855100a2013c00989f113f215047b6401380d6317403485eb006e012c0078051009e013400f801314a201042a08311135a0074504403798ba012c0078051009e01344f489e11156277c4ed8be314a200760e592028027019c032806900d6004c2b6882721fa44dc00e9083013a27ea00ec9b323da2682009c9e913b614745f1400b80020b8403393cf0016012c000863b18ba0024170847f0e1e003c2588037253a16ec001801d091e007c140801313d2276c5f189e70a3a18d42a3920d0a9221e43f988df04da076423d40138de6004c4fd89f9133e18d42a086308027012c007804d007226cc4d6854100263d4201cd083225e20942b8856d00820fb42fd401d8002002c025863b006e317494e800300120b84331870f15261af400e84ff007205cc46888db11ae04944754039809601341c481b10ce2229445e88ab0bf622b200ec01d00d22e3490e8232806f00241708c5d0096003c2588051009e013400f8a511eda010401b8038808327a42a08a2280732f8c0a188a4806f00dc45589db038a33648954037862204f44ac910f12d9007e4f889a5142a27848878a10802715b441390fd0a3a15540e588a4800b28a400089b50026282c36b80048027007c49c800b145227f400986d1144d004e4da8635021a00042589141002600dc43c8a190b761fcc51384790dce49443184037800212c436f89b508060ce48a0401f944e0d644bc401380a2013c00585d92a1d002e000806500d61362002ca2913fa282c8f68871225e21e43f98575112a012c00784b100ca0144027804d00d201ac234847908f6420c269840701ae27ac8898a27143217ac37385bf14a22384806815b007100060098001000a002c03c804b001e0194028804f003201a418b80ad0006168c180858b05d6234c4bd801f012a03fc13f401f80a2012c63c8e568017287450f801b0032007400f800b107e27d426a839b11c9002e50f806700ca013c025804d114e002c889855d141a22cc10c89f522a2088441e400b943e278c37789f509ba477c438884111c900160008013006e02c40058041000a272411a88b2800b02ac0598005012502ce2ad855f1151001603380650432157c002806700ca0864028804d012a15847a2904522fa4132049c00518ba0144027804b153e024c05988a9116222ac33184a90c8201e4456846511322294424858b103a0bdc42140b3809601342b0820107a20302049ca9f00ce0144025804d00d201ac16c81a3034207dc0a282d7060901060338065037a0864058801b0032012c0268193107900de0098001001600dc028804b001e03fc4bd8095048500de00980010162002c028804b001e090c028804b12f6317401b8a0d131222cc2af83d10166278a01bc04b00a225ec04a9139053a024c62e80410036006425d905b006e223445888a1083e107445586c3115a3e0444f817f02fa091c0a0403780a2416c025800f00ca01a40fb855f07a23e040028315006e45ec83340c180f2240a059c90b0b4e259a058c0b1033a02cc0058135009e013406085a30d6d04d6058819d0166002c62e804f141a484448540b1816631741e783cd026a283448582491166019c032804f00960134058413580ca)))) (q (q (q (ReplayFast.packedGroup 6 0x124a914047808e40f204bc177012d011e06c80d5008e40dc0188f3d00923b9c0ab810102ea160c81a93eb1d36120c07981df1eea0d6c54740f380923b9c0188f3d0eca4ae400180f305fa1d24726410181b23eb40248ee700623cf4107835b176d036606a8047206e00c479e80491dce040c0ab80450ec6111427a903281ab011c81b80e71f5a011c81b80d501ba4ae40f48e9a808f0124773845f008e3dd4080813f041a06ec3e9847f25463a6c06c8111252104fe22f80471eea04047d680311e7a0124773810302ae048c3be8773035e39349e4847f038a064a080c0311e7a072c0ce903c808f0404023850900623cf40248ee727ae332a080c0470a12012477380311e7a332c018805520be40f2023d03d008e03ec4b7404780923b9c82f803100aa3cf45db845f05ce04fc1a780fd207e3fdc0808046827f0b2c17341019f5a00dc0248ee700623cf40228271029a04fc8198443020105360248ee700623cf4022844904e204fa087c04919963b9a080c90d2069037e135903e809306ac02440a7832e3dd2024c1b51f5a070c27c91bb207640f40188f3d01fa012428690350926014e22984d2809339340d08f751f5a00c479e84f92076140c819844701be056402281410f1e1e4c9c8881506c6152a01bc0df01b207647264031a07a043c0f287f9021e079401880371c9a038c0559036806f06bc0874031a076043c0188e4d034e05ac7ba8ee7020a05a401b9035009211043b1826d04d2059c8088fe32066029c0f9403782d63dd4082810f01e605a40b693f502e6014c3b1825f04e2217481f4031a07605a40b58f75021e05b40f28031206a14ac0b9940b140a00a40808ee7257a40dc0ad84772066068c0b38762806340ec0b484410062012401b90d10f0605ac7ba810f257e06ac773403782d63dd4043810f02da09b41388167202240fc0a68037206d05ae2e9810e829b1dc4819410f844208d47ba8fad045646ec81d8203021e05ac0a68ee703764d1c02983ef20220b2c81f82710f0908d608781f1108908ae457903103fa1fe20e1c3ef0005059e13481c2821f3eb40b585090a3e14ac81a810f02cd070e0e18fe282cf40ec22080491f5a059c8dd82e71dce00cc81d82cb207e539c138925e82d7039c06f80d9206e39349a38e9a821f05ac087814b044307f46474173889605cc95e90368407111c227844102e640cc81f9035207a087424986cd059653cc268415d821601140df80e7187102460ae850d206640fc2218031008a080c808809108164d243ed87d10fce1ac4491859f0b42171c23f8ff704420182048c045207e40cc286815d088600c411587e7101e152c2e6874f01be3eb40d580908457080c808844300621ac4491859f0b4216fc2e0847f1fee497c110d39301ae3a6a101c44300620384137875d0e9e497c3d487e7081616fc35840919dce14f4a73809083b34a8c74d41c5893240f209fcfad02ca00cc3ae91790e9e1e240b78f3d020624cc79e8fad02ca0b9c4578357206204fc2858054838709941388ff7173e40fa0d1c04900a64e5481a419da83e3a6a0c9d3d91d3506360cd8f7482fb163cae341738882111c81a83f92065056e20d92be8293148469b4135826a24820a2c46b09ba1a4209ec60721662f82097c30b07ad033e8fd8848818f1abc40640998416081407680ce80f3139c19482a6804704f404c920d10f61d5c438912f028a05cc0a4815b041e15c406384b10046008403c40c78df6083c387857109621884063907702fd031e26d800106be080a04cc149041e05cc5ed81450df61c3c627818d19b2310c4138357213a15c427180990a7a12c429a82c90c4204bc191800100f3031c03c4173829205142ad817d028a156c0ad8149828a52b40b98a70828b05240a28c46830b130c8938cd9104d05260a48193221e06120c9cc4f14da15048e9920c829300240a48509250e096a0a4c18702910636107957310ae209c1cd8cd915bd061e368854123a90616841881f10f64a1c92d417f86be2f4a0becc4f188633644b0417386be29520add20d10f61d5cab9814986be2f3a0a2c35f17a1050e36c86d10fe2026209ecc6106be2f7209ac75323c9049659d835f164904263348301047d03fe83b8c0e81ef1a9c2a940c18986449c852923281672d8c97e40b1896a205a047c08f051a0a2c3cd40ada14a55ca055c16d25f90056217801481430c7c1b6409f8f36155a04ec6d1095900060008272812b00043d6409380021612040c001085101e6000824a80d7000424f4069800231ca033c0010bc10196000837a80c70004184405180022892027c001145501360008148809700044e9404180020e1201cc001031900de00080a0805b00044d8401f8002269a00ec0011319006e000897480330004016401380020202007c001073e2522005c00b069a346a005c3f71e250016825856b208d00060078001126a0d5c4b840018002002c002871d0e8a0064007801b0026061a00dc3ab071e006c1c98292803724644b686d9063a1b9497c401380160014000804b009a006c1d183b1076a080499b894111f60a54009401b801e006c08989188037001438e86d907321c5c438907d24c226444b6801d22360f2c487401980ce012c02681bd25fa20f2009c04f009601ac17a82c1092d003e0078019002600140008065009e) (ReplayFast.packedGroup 6 0x7146508b57049206fa0e2c3af073e0714018872b0e5a40b20e2c3af29920e7c11d820f0736072c0e281bf837e06ac8ff41cba9922a9a0e2c24915f106fe7c7872d1f2d06d632a863b0dba53bcaae92f128e65432067d09d104e43f489b80ce813b1374846881b1016027494d853b19bd069e5e6835f1879068e2ff84f2833b0e6c0c6419587320a1c5df839083273e147a981cb1d5d06363a2803082fb2c9c1da8bf081a70a540694177820a468ca464173871e2bba0b7caff1891006619480188257133430f411b85062a6431b82f90736145c43890a9234229c46998321073e17e201ec12b02de142456a84e315962b14234803d158e12d466d8cd90a7a1fd44139573145e53042af86532a1500f656a8635025605bc37d8009145e2b4c01e8ac30616046a095cacb15aa2b5c0bb818d10e247b44448173159205f45638ac50256439c568915129b22b3a0c6d07d0d0e283a0bec17d15a905de56b8ad502e62b240bb8ac702fb4404562417789c62b542ae8015159e45448738ac482e72b5c56a8acb22662b4a0b7cacb15922b1456a910f15a505ae006809082cf044c67b415da2da23b20abc20f0d69026e3a3809a823b0c3c08e406f850e0e341d5806f141e1abc0ab415b9672237c6154159876230220abd0972b7102fe25d8489090e02fc9654149820a468c09141278db60332035c06b040103c61f180f107ca0fbc80740818aba0202073c1270275038e2c38865076e2e42054c16f081102263a286fb29bd01ce2f48c1880b318b418086f1076201cc3219089110e208c3e3844d11161f5c44287bf0f620d5c1cd933500b220d41f886a305120a141ae835b01ce54743ae876b0f4602a40a44059860218b4321870900b2422437883b106ba221c44291d90f62208c3df869f0d4620d415787c72a3a038c239808919462d0a068c0d10b6505468ae9076829b1b04001414b8cb618320a4c22d055504fe37986148233467c5324115821a4872088c46101f6004a087cea70ad63aaa081c38f0da21c342f990ad274d0406011812481e30e241f583e281d7042c4a740bf817e2e3ca9640cd9842033408080f3180603c460e86570df6157ca56872701d62cba080cc0f02022f540e98a5e820303340798c030df6307c271830b06c22df2066c0cd184503ce6078c2111120e6c2fd8be681e3307c1b0800d16f9033660780f3019a0e8c5078883226e210444440cd819a2f540c480f1294a0a644448b7d0cd60e7443880a720fa300c8a88c1b009a5372079c0cd17aa1c7452f80f301ff0edc50740f391061cc489b8179247a2df4335888881e32fdc60787d921fd03365f380f3228221c40788a5f019a0e5444440f1a28221c483e912f01e22fdc60780ff2662136c60191510aba005460d40f38da2307a078c8d503dd03ae02d8bf7079e2f543ec8347181d038611880490025037e09b8efc81bb561c57e401d8032053c17f801c81b7138c17640d9a3fe34ca002c0051f6903561f580308173181467040a78dde13748ef88710e3217c42fb82b681370c3c075409187422afc0184083872e088a03cc3bb032901b61c7959680cb1b1403240498dba012202fc70f02310176388807880ab1b142a24015802a4c3a029c6e70da9006e00d866e803b007420040498822019ca7740478172345a022d04d0e06414201bc6b9233500d60a5815109d60454176403382b20572018c033006200dc7d64031808e40ec0188f3d006a40f4286903500923a6c0f493f500890126023903b00623cf401a850d206a40f4284803300be01740248ee702ae037406d90372022124c68e93f109de19a42cf92c9207e539c2ea4035806600c479e803500a63a6c06b81cb014e3932029c035037a40f40d780458066372c72680e301c240dc0a49010806b00c40878f3c806700c479e80491dce040c0ab8123008e40ec0188f3d00a6143481a850900aa40dc81e844b00923b9c0ab8033008a372c3c190d111ce099413682711fc63fdc808903f043e16bc67e803502fa126c16882bc80a7011c81d80552376014c74d80311e7a0124773810301aa1df43c4850f0396063202ac053008e40ec0188f3d00923b9c081804500da3eb402a8083176e14fc1ad953e80db01b4048903508a64f1a048c06d00a6011c81d80311e7a0124773810302ae0114220850d0ec6020c07d81672066011c81d80311e7a143422080491dce040c0ab881100861734a7e903e8107012477380311e7a0154665406d8062011c81d8f3d00da40d4286847f00923b9c041810302ae01143b1816720664adc4914083808e40ec220903500db124c81e4053a07a011c81d80530876112ca0f903680a7011c0299035012240dc8dd819b1eea06bc726808300923b9c0188f3d02ce01b2048c047207600c479e850d20be12647ba809b03d24a9ca0f8e4d08b21184048409b80923b9c0188f3d01b23eb2029c04700923b9c0188f3d00a6026c7d691bb20be3dd406cc1bf1995026e25180ed27ea07a457a94eb16d6393493b8f7501360364229941e81b300c479e80491dce040c0ab80451b9640dc0418661057a08742c6859301be1d8a041c0311e7a01247738157206611dc0ad40538946011c0188f3d00923b9c08181570a124e5481981230f061dbc029903723764fd40f494eb1c9a020c9f4405381e2014a06ac0311e7a)) (q (ReplayFast.packedGroup 6 0x586089803c8077047401d8159875e00f201dc023005a06b401d8635034d00ee011802d035a232c463820f0a121c643a8887b10fa1d5c3eb909d07e2112c0b4826d01d200ec92f4153842613242b84151804617ea08ec03d06be28e2049c3570079017601180a6805b00f41af8b048047008c1cc839b005a554455b402d804655441cc81b30da24504438907d073200b4011839b07122aec560811d141e52741e2402d87320e6c01681b300770d7c01e402d804652cc0a98005073600b451c8a370da248340498871135e28d2016c15300460014185839b041e00b4582920d10f61d5c8f184e315ed00b610780230616136c370871107360e240c2907702a2207c25a887b241a00ec5b48af3111204dc02e802d0c76093c117804082a7008c002871107320e6c55b8ae915da0c84a5986d114660b245f18541019d04fe2ad84aa823b0e641cd8abb156e2b0451680f788d20edc92e90e70e46207c07b402380460e3c1cd8ae702e6047456e9133250d0476011838f07362b9c08e88c9027e14f457186d10dca0fac245413f89c62b64873910122a22b6ca8d8bd6823b0edc92a81a680470e6c1c7813f1462083c56c810104a22b6c011817319b2209c2b7811d18dd04fe1c781a707360e3c56f813f071e0e6c0a98ae282ab1fd4aaf41538da24504438912f08d20e3c1cd8849253e040437d855f02a6002456d415390e244bc43c87c508d212d4329908d054a121a09fc38f0a7a04fc943835f0012336c5e7413f82fe313a08ec3d327c5046e87e913718b64232087cb3707322c72079c38f0b924832078c4bb0e4103768a4884081b3008c0d340d382c2219a065c66b0365028e334811c813332a40518cab0132311c0178c088147326c6548099188e0e3c0518a850012321c57e8637260a1a84a4c8c08814702646238ca9071e06b464d40999952032c5aa809901ba2a1204ccc9b1952034c05180988197326c65480cb150a51d404c80d383963022065c1bd019653240d983571811032e065888301b2034a072c005247d0366654839b15f9034e89b90fd19520ef464d40cb950a32ac1e38c08814732a41cf819d15f902660d9809910e219ac57e4099995641f40ac8a0e81131b74363402b904245648cf8b16803b2ae4015801d18ee02245328a5914aa292c52e86d108d60e3c348871709b621e43f980990a7a48742018a57096a11e204cccdb14ad0226699835f14fa2a2404c853d011102665388a7d15120e3c271921d14f2100c25a833924b5022666d8a7880eb43f489b83bc803b00ac03a801d0e56003c699402b8aca0072014c5d90369007603a872701121acc35f8005003a00965438a5b150a29ac36894991469007655c80830f761c3c00e8a71013a29b200ec09914ca2a441d2841f208610e48eb84370e7e0094014802b00fa01fc00e8259191902661af818714ad020e53e835f14b101d639c873b0df6159202fc07701fa095c684402781062abc17485fb014500866828313053d002e0108a64800b001401e800b004e03942a08c330736089201acc3317fa02dc60a4027807a039437c8027001252cc01a9459186500d603a8c1506c22dea013c6fb0d7e009c01a83892356017c8368735209a0e0490a8f51038e07447eb81db1d59017e35f91ab0df61cac396904b070248547a781c703a23f4c0ed8eaa806b009c107803500be06c47eb405f8df61cac3968fd324f2066461b403580621cac81c402781ca1be437186b314ce299453086370da20e6c364892110a616ec2df8879027603cc3d8863b0b2e089c6998caf29922902005c03500be1bec17992d90d7e48140058735004e0bc202fc005007a14f407286f90012017c03a8c1500f72fd40c38be480eb18dc03a8bfd221e2f8203ac4dd027e4cac3688c2680bf30a460b8bff07922fba01ac6fb0e5a1cac17992d90d7e00d43a5872d0e521cac37d86bf0012062493183870c260a6c0e28098806b481401a40058df61afc0df81cb000a4b64179920500161cb401ac869004f48d4186400b92be0c348c84005839606fc07280050e5a009c005913a804f00141e681cb06be008651c811b148d002e39680e50df61acc65a803502a6162403d80270466169421981b2800b072c0df86f90df61afc359800527a61d2c005803502a6211403e8075005200849318387019610d431184ae80171afc00581b103360e02005c005037e4f4c3a581cb0df21bec35e86bf0d66002c1bf83810c46017cad081a120e1017e0aa80f080170e7c0d281d8800b1afc91a81bf0396017c0f78005033606fc43440058d7e072c06981bf00be07bc37c830f28e242dc416915b02aa002c002810f034206940e480d883df06fc0e586bf24460e040d881d987b234ca02fc6fb0d7e1acc02f8035108a01ec03a9263061a21a20e5d4b3022504763a5811c837f07640df81a901ca442c1af81bf0e6a06a435f923503962bb45a4815714f106a636886d903510766aa88ca483971afc07286e3031252cc1c08389195a0d7c0d9831b0db2180c65241c5a5b20bcc460830d149906feaa8946a81a7034c8c9838681cb1bec0728c0b06be32a2072c6fb03ba1afc1cf91ab0df21bec5f18635038a210443c94b3037e29fc52280e51501071637c86fb296628d40dfd4c9037e30246058b2b0da2055c56441bfa9920e7c11d820f075e) (ReplayFast.packedGroup 6 0x2ac407d86bb0145018601f80270e8e0422013c061004d00661938018804f06140688185079e06f403f8389008e009c0df41178c5212ec3a840d1837e00fc5578301007501fe068807f03121d2c93440f1957203c404140ef823644aa075c02328d503a615a824481cf1964312409da2120362042c663027d02063f1812a80fb07340754069837a332a024c07d009101860028a7a807f020404e89871306021401f81bd04520aa409d80e700ea083c03487d5104e0fc42b7857110e20d6c1af835d089603a4897806124be20142fd954f0995027604e8085073e03463a58030813b00fc0de809d075e04ea04ec085007e06f411482a919d624a4495813b00ea083c3ce87d51012209c1f8856f0ae20d6c1af835d01d2112c92f84dd0bf6075c8b34081845200fc1b48085037a0aa409d80e7063e2c8a034c2b305510176383866b263e21c201fc05d00d200fc068800904520aa404e804701022f641a38bfa81030174034803f0012011c04e80d105520204620802313ca4682040c05d00d200fc023809d01a208a41548023068e261c4c18080808f157c023409d8abe52b411482a915562ccc011818722b2467c02381248117086c4064081855208a423593050e32138426f887910e22a54897828b051e027a01fc05d00d200fc5b4814f01022f141ac8c3081030aa42718081004221c483e94ed22a217f400a835917f50206040887120fa55848a88b0b0bfa00562ae801481030aa49068b98807f045c01f8a9d055205a4114403f80ba03bc08b854f0a9a0274045808104520aa401f8a9c813b017437e80ef029e2da429e86e10552138c06884f50c6216ec62c943d0c1e0f7404e414f96d21b949138c3081df03bc08bc39f0552043e011818c81df017403480ef153902061548c55010103be27182290552008c0b4803f09aa546c620409d8e8e0672040c22904120aa2034c2a30275017602e8a83055208a401185fb14ed0176154809d00ba0f3c00282290012008c068871910e244bc040817900d20c2c0778c0706ae2ea2077c2a9004608a405b8bfb06ae2e8a04ec05d16d2002404e80ef0a8208a4154910f0dd213743688023028a1a4403a89c7138617dc413886316ce1c6a077c35f180d027611482a9188a0274620405d84520aa402e8ca702b20ec4603405d84520aa40a882290552017463e40d1a44a0aa2062c1b11f6d021601182a88103155c2aa846b190901ae035803080ff008c55c40778dca1bbc04c404382c6048c3be87e70086111c042406b8336017e1f58fb6809f00149d54047800a0f3ca6f401b8082006c3a280092966007a010c02324d5007e0b3946b194a22dc35581608037006c1d180c52aa25184a3581591949006e06280410312529414c801b0d7e0e1c1c0861b0536062c0d8801f0dfe013c010804700ee081a027c05f040e0804054804e80bf27cc027c5b705960bc200fc01f008e42c424c873c808f00840778d04803f081c29682008037010406294a503120a6402f820d0362085410b81ab0706013c1c0818f031a0a0430986230536062c01086b90d962ee400f83f90d961ae4ab884d3279e160c00d401f977212c40de933f080213d426995bf003e053c0238571007a072408780cd105624dc0be83b50c66056a02fc041018a52940c4829900d201ac39e8081040202a499f825d28c2059ca358ca51a12017c0d4830d266201fc0ee855d09a502a6249852b0ac5020624c942713e6286c8b7406b80820314a52818905321c440358207040a413c54f893701f613dc08b80a90102059ca3586ab116d01aea528189053203140208711037a01dc010922b07061ae419481b700d615740b884f50a36147c27281ed151a33d4023836707ca0722035c56301a202a427a806a80ef01dc17980d080ef01dc2ae817109ea13dc28d84e51a5a2a34077896882e305c40b3946b194a22dc35580fa81a305c4a3083b502cd031600283cf1661020632c80c501010106020947528d50106a4e818921ea0f2c14c86bf0cb60a540cf871103a2010424282530d0209d406881b91de90746032949d28ea32941c484d5116d0196a4e9475031243d41e5829900ca1f641c481d110e21c620e8d12f293a51d40c490f507960a6403287d906320e240e88ca5210608dc86b86030dd21bdc5f641d1a8ea5184a3a818921ea1afca57855f03b9019635f86b90796196c14a8d2d0d8e18ec43a834500ca0fec17a41cb97f2301405b8c10806b00d404c41c99e8a2edc77641c78cb213343128a9e81ff3e140e68f5281f703fc01e40f981f603e20e2ca7318a106fe3a58002836b008c01e838d17b903e607c80ed19fd06b61cf9466834333740118745198600c20cec023006100de1e69235006e06dc0d0946882d3008c03a803f11063f2a0acc02300ea200a07fc3ad07622ac2049c6350e2900ee01d811d0046083c0ce81ad00ea209c441909d01fe2b9c049866902b223c447a802300ea209c2b8844b030e1f5c1f8826d02d203a4aa890d11582204c90c83610a9621c42fd84dd225e42348b3409380461d1c0188ae7073e024c560419d823a00ec01181a3033a220c89b85e50e3106761db9261160905fe43e888b213100ee01d811d005a008c0d68075104e42740bf8c6e830f20840fc4185800a1d2c886417f807a05ceaa8811280771bec271803b0616))) (q (q (ReplayFast.packedGroup 6 0x16045da871d02fa016407d40c18e3a56dc0a6405780ae000a05dc00d0b022ed404186d9156e01645ba408381062ed2056cbb50e3a043c05d81a707122ed41d58b7102fe220c8ac806c813b01843a280e9003502162a08c94809f265c4cd8a20801f0edc0ac4005809e001404293e30df6002c00f800f03a602741e984e30615013e0078085000a002c60a8be50da2013c884803b02ae2cb2027c04f182a002c1078005010a4f8c1d1800f0046008443e87d706c60d941f8887b0eae21c4854887922aa254c4ab855b003e1b84ad5847f17a60f4c15a80ad0ae6131425f83070cfa0c6406d40ad8df6008c387853d0e061c0416484e30afe0c640fa8415020656d4a4240858016083c00f800f00460ab4010887b0eae02148f18c00810b008443d87570016083c0e991e32aa22f42027c01f0016083c0078023010a013c1124085801e008c018800505c2002c60081d3073e2f42027c6d10046002c2a080cf01262f92007c005001630cc1078c17009e0b84007404f803e002c0028c17041e30cc056804f0e5a021418584e3001d02161d1800b041e30cc3878bdd02f62fbc9199175104244bc605879f104a0b240ea8571007202bc2588084809f002c002820f1866013c9f18bdd18160ea42a08fb5240a412a056c00b182e083c619855b001f302c8ba8bee800b003c0058005182e05ec5ff80ad17dd003e005800503a62fd4011820f10ae2f92002c01f001e030406c800506160f3401d84e30c6e008c00580350da2055c6988b2923aa2c9a06cc0c101b2002a007c00b0182007c00780d9841e008c5e78857034d003e00294df001e1592060cbdd17fe002c00280c11866305c01e8361242e2e143da830b21fa2fbc26d907681832cdc1e68c3306c249c45c240ad815a41ea051c0270b32041c05180d9189e32cc64480c1013231d442382871609030605180d91966009c62780c1295a2d74011867f1829036605181070182009c06c94ad01ca03ac29e8629023612eca9840eb88d6041ca5686470abe18a408d84bb02a9036606080270132041c31480d91886008c01a8143215d0366314802301b103964e58c43139e03d45a840b7816e17ec63540d9816e0262051c6f9014656aca0c40c1997631fc060800b020e326425b80d919a64b741e480990abe56ac83440d98182002c0838c9918fe32ec37c865d029e026426e862b103a41da060c02718c232ec0608c7e818f072c61440bf8712333c55f409f8e8a002c07f904e811312440b84083804619b203fc04100c1019682781cf1d5d01760d38997133603d45a0401d824e00f2005c01f2aa20174005806500fe2f5c32e801d01b20f4a03fc00b00ca03640058ab9004604941e9864d003a4f8c09582fb01e101960058ab914ea29b4071815880bb002c55c80232aa229ac53685fb034d009610880be8017047455c8023050e002c012809f14d1009655c83ab16e2220c012869d0e45009655c83ab16e2220c01191e710e242a4acb401da7c60072005cab900ca0094023807f293221e443887b12152292c00581950df202240664025957201744908871215244bc032835f0dc20a1c1b48ab90046009404183a308ea036a04fc0dd2165020e55c80230a2e21c4854919f14ba296c2fd8a56804b04ac00e8a5d14ae4f8c841802480cb0da4ad5816a80bb2ae4011851710e242a408c400b86c22a4407580c714e2027c0058ab9023a19ac438912f10f2008c9ea806501064f8c02e4065917222d455c8a890c6e4c14032863e818f03ac0058ab9023a19ac4388637050e01742ad808328fe2a22005cab9023a1b6406380e5001503ae55c811d0cd621c483e80ea80bb02642bb805c81d7454454d40c794e25264532405d95721b6408e8a6500ba1374544409fa46e002a032c46b05120a1427084df013d007e07b946b008e00dc6998ca5003e03ac032871710e244bc854811302ce0a4402d88b7018e4232089d46b01ee00dc6998ca5008e03ac38b8871225e52b400481dd2a9e22da01bc19f01ee00dc652946b008e442c23481dd035244240b3811302ae00f201bc0f728d6011c45b819f228200dc25a887910e221ec3e2912f0eae46a42b881c120f632920d4d46b008e03ac88b806580ca52ac0d940f7a8c206a4699946b194a03dc0cf41a9a8c251ac0238ca5033e442c88081dd116e138c00a8ced10da006c0b4419f82262dd41b08bec80cb044c67c401f8e3a51ac004802700ca007a013c669004d00fe0e3803e8083010401f40f981f200fa032c065007d006e00d803e8113022401f4029805200fa074c66901d10386070803e8093012401f41438cd2050a0cec297007d0206040803e831f351401f414b829600fa073c0e7007d001e003803e8317503c01f406780ce00fa0c2cbdf007d05e65dd803e82e32b3401f406380c600fa0b0ca8d007d056ea1c803e829f19a4ad6413f8d0200fa09dc659007d04ae32b803e821318ec01f40ef899e00fa069c4cd007d034634b803e81971a4c01f409b8d3200fa023c6d904a900de652946b19b651ac32981670c0218d429e809b008e443c368920d03ba4cac43c94ad0d5e1fcc69980d32a6604042018036808f51ac31a86010ca612d407781b30db2250c34d810103ba011c1078d32813712d4a35863507ca03ba03fc9210195018600d80270136009c01f802300c2) (ReplayFast.packedGroup 6 0x63402781b9000a02bc01e8021008613942b14043800a00f43a28021037a00340218f631f6e38ec7eb810502c6006c30282b5259e1da2021c005007a008405782010e8a010c1f28f7a808700143a2803d0042003408280571ca2396463283e700060b2c72e8563015214240a38e5500361814021806308b2394a02bc00500421d1400685630a1214ac00d8005020a02340af81bd0032025c0a4812306061df43c1904d208a1dcc3ca876f08821f0c0c1937510221aac03788c2809f001401e80210e8a07f4790804f1e15014e0028562809f0014006809700362552008c005023e00f401081bd0e8a0e240dd804f03fa3c847858011011a0fb40018053291a05dc3be83690ee6255448b4053865a0cd45a68f22809f001401e8745009e3d8c1f08f7a809f001401e874500be04140468021037a01261b58049030100f60028021037a1d140f581df03ca06c40d581af031a00f47a28eb71e1638b41b5810516da01263cc8781125900f600281b1031a06bc0d5802103be07ac0de8745007a3bb475d8e2506d6042c5b687990f1a01f201ec0050042158c2848068806f008c0ae4033833201aa010c033000a15a401b819b004100de00287450ad2383400680b3006e00f493b82dd0112052a01ec00500161d1401e81b1033606ac0c987c10f4d00f6002800b0e8a04cc0cb816d032500de00280b30ad21d140068613021200dc0d780050e8a00640058047043a066c0c983d724f220dc027403780324a9c16e94eb008e0b5404d4033800a1d142b49187001500b654f84f5008d00ae00283d6804300140058745013e0b7c0108f84802701240094029800a1d147504025806601c2004c1370dc211645d94005800a002400bc00d003500260128019020200140de800917b62f7402d802b17a62f3c49f893b0da24834011930510f2005c27084df005100260128019020200141af8c61189e002457186ab1885001600c802500160014107803706be0d6c1ae955118c2313c4c5898f004618d42fd87510126131425f925e8053023c54a4025803200a401280050016008c92d88712152454c01d40258052008c012835f074a006492d8871215202840168151013252b42f3402d804a00a4011801924b621c4854919f005900d692d90d920ed00960148025005718dc01e40258052014c015805b004645fc01a887910ee21c443d86d10fca44bc3ab8057018e00f4143863f17e6251c4a585412106009202bc02900a645fc43c87f300b6008c006802b006a1b4489b801f0df2015c5f9930509b6006466d92512a65014e015805b0052008c2f28c0100f600d2015c05b005252b40158b2d17ea3054079801880570034095850707461bec387801f05920c64a568029004600ac0458b34805700a437d870f003e0b2418c86d107fe00f2014c029001200141af800b000a0da402e8018805300ac619802b00522ffc60b80b1003100a60148c0b00570d7c014802b065d00a6006812b00c2002c28383a3295a157c00c8029166e014c146865300ca01d44038b8480eb1bec1b4870f05920c640da836c80cb12d427187cb0f9a1f143ab930d2a5615b2014d46b00c2002c00694ad00321bec386870f05920c8c032802902c21054192828d06be326466486530c121fec986406580c2002ca56832500c2002c2af81370dc233cc29e86fb0e1e0b24006812b295a1d5418f80190a0e0e8c284835f1932334c25a86f5049215b4768882900d21efc1aa4061837a00141b4801906be017665d8c6100f22c5a02cc6350c61015e2a086e91012218c94d8705082a16ec0c5405380b62ffa027c1b119a9011e82a8e5b08ee41a2006c00d003d00ce02c836e804f01840924021849a019200ccbb500420064640835f17e100968f180530ad900860108025034e0d7c1d2831f00462bb465691492b7500960b98021800a016c012812b0046009c36e8be500422f8ca6594ad01b6069c5938bed0632238c8a4880c804300940118021016e18dc5764021804601d443188270da20084374854123c621c42b6912f2a9e013a013cbe5019a001402d8025025600cc5f194cb295a009c0d340338046469443d875710e244bc43b880b0c5e11f405b85550dd215040198084804f001402d802717c100ce8f185cb0b9a1c6c0199144804f18bc1a38b26804b009c0d380250016074c0128005001a0d5c5c94025804e069c3148023020e009402e94ad17c6319c8bf818710e24564897813d1091009602380832a0621ec3ab8871215244bc43b87bd10f2208c3e281bd004e069c00686450c52008c02b833727520c745a2811708d60dcc0a980248107009c0d386d9001a015e58f891d123603d2023c6290046011c35086d9001a4c145c94047a95a2f8c01381a7028a00345c983610145006600c80ad176a5544011804710e241f400c800b176a0f1c5f681350079011e023868b0075006600c8883226e02b4aa88bb5008e015a00cc0ad00320104aca806080af2ed4011871680331c74adb805701062ed400c80bb0c52190c056949d0712419499786f117d9015e96b80568107002c5da801901760edc04140bb801a08da00cc0bb003201c61db800a80b30ed40304019976a02ec1d180ad0046016406082f7003216ec038401983120a64a52900921ea0a54aae85f50c16184400c81910186554c13e40598176)) (q (ReplayFast.packedGroup 6 0x56ea003c009000a008c018800b041e001a004c00d000a008c018839f0012002c001803b041e04ec31b8011076e003c0bf87d707e20bdc00c925b0ea221e443884b1106641f4068809b078e04242dd801280230014011803100020212004c001010e00341b48041004e001400083b50ca20564004887120fa1edc60a4009804632b2000c0050046020c000800b041e007c1cf800780f200ac0624001801a006c0028023010606c40018007000a01f400880090aba008c0418001074100460a8801880130d7c0044001801a000c01f8005000e01f4011926b10e244bc43d875710ee202c0ce88790fe6020c09d81a5036e06e4031801d0a7a146465f88c10a460d7cae684f509d20054023801900220004032804900b205941098d031ad234f42e285c7148500760028a9f0962006400e8478800f00140118006802300143688019228221ec3ab80110ae63f5c23b84f51f7d001e00280070c6a0062003c083036200140018007001a1b4486b88770fca16ec41d887120fa49841d190a929e20edc1af806d0e7a002c2ae807f17a1001e00286d121ae21c483e800723ca002a003c00d000a53c403f800300321b4486b887120fa49848328649000e2f5c92280730bf60ec45e84007800a1b4486b887120fa566a002c01f2aa201ec037800500ee1c8c44190fd147600641978b1506a100160018007000a55442ae807b2aa201bc51d875b209e3f6401b881f00b60ad4757801920f6025c06f4007800a5544037800b076e083c0158fb6800b01bc003800500160064019813102ea16240108f351976228c6304021800a0084003803300064914005806f026216241db8175003200b401580448067003497e915b0135001e001806f000a002c1db80350072413c010800d000e1994295824d031d001e0068ddb041a00cc005870b000e04fc05a81b1010500e60018039001a08648ad80f901da063c01085290a4a01c201cc1310b1200aa01ac06f000a002c1db94050006083408880ab026216240158033209e1264385403380663eda016cb17197631845a58cd2803b100c03a4017801a05640078169004a01040054013803a2dea002c00503d60e8c00b81b101060064009803c800b005c0cd81b1042a00d400c80130006020c01c93dd000a00f401680bf00aa48ea01cc1b10106000c02b8017006a004c0d5800d042a010c82780390102032402f4039801a04ec0258abf122648ec03a8039030a1292021c0e70aa1004e0d5819b036206bc10b821500ae000c00984e900a6010c006854d00960244489805102b63bd2029c215042e015c02180950121010e03a809080270034001813b00ae13d428080430212019c009859704f2032a021c00d043a14cc126808102f100d601a855d000500d600c81e503d2005c0d5819b036206bc029847f008600d401ec0230079010e00b807b0362008c041403d80ba05bc58a81c4806b3a547708e471e723dc406b93b7259a5032016c061004a008c03e8187006a17ec8ac86af0086203401e4005800a079c0068057042a034c077808b0362006c048802d00ea0cf407083c0800b082c04480c9000a017a045c1ab00c7003400d8062800b001404e4089800a44a2043c0050341021600281ac810700140c6407d800a068a03dc00502b901ce002807280f300140714075800a0452038c005025d01be00288ec80d700142d54069800a34fa032c0050259018e00289f680c3001459e405f800a181202ec0052be1016e00292a080af00143a2404f800a30d2024c0051855011e002897680870014625403d800a2d62016c00507a900a60028c62804300142b34009800a3032001c021001a006c002800900061d1401b4009803e001400c8009005202940018745005a0bcc27a953d008d00b6002810d0e8a000c09b8efd065a0ad400c80090052029401081bd20da48740b191d7025241843be87730f121da43a68eaf1ea6093405e944b005900260028029014a000c01081bd0e8a0034284801f065a04dc77e8ccb1ea6006c00c8037056a00f4836816302521df43b987691d5e093405e802d0012134a01ec0050e8a000c00680210052006c01b80190a1206f400f81371dfa332c7a98147014a153427a8063008e4f248c84037800a02e2014c00500061d1472d81af000a1d140018e5b005200140dc8036805300140018594802300140de87451c7606c40cd81ab031a38c471280111c5a0cc42de4011820a06f40f181e11ca230fc0244003800604dc00f4003800a004409c803d00421d1400185630a1201a476482db005238943e98d19174214dc5d94029800a000c3a2803d002200842b1850900d23b2416d80291d7607dc0904029800a1d140108509037a042c04381410f161e5c0c083690122002426980fd0385000e0028011007a00840de87450ac614240018ccb1d91000e00280210ac600443a280050a1201a42a7854d001a007c1f795510006018c1ea86051dd9004600280110e8a00a475b803d1e4206dc06a4029800a00a43a2802103fa010c0db81208087001401bc74501a900a6002800d0e8a008401e81fd1f6e3b240db818d003600da008c011008600143a2802103f600f474481fd07ca00a2021c0050e8a00840088e6f03fe3d1401e83e51e410046002803d00421d1400881f703e23c847a281a507c20632008c0050022) (ReplayFast.packedGroup 1 0xae002c003800900020014001800d189e00bc60a400d804605640538017004a013404c400b800a00240008029009e01a418f806b01ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29887 : (runProg 6 (evenMask 217) (s29887,get4 s29887 0) p29887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h28 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29887 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7615 u47 47),(R u1 Z5 1)⟩,⟨Z752,Z4676,Z752,Z752⟩,⟨Z1706,(R (R Z5473 u91 91) u109 109),Z1706,Z1706⟩,⟨(R u53 Z2729 53),(R Z6672 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3881,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1023,Z5024,Z1023,Z1023⟩,⟨Z1981,(R (R Z5706 u102 102) u124 124),Z1981,Z1981⟩,⟨Z2898,Z6939,Z2898,Z2898⟩⟩,⟨⟨Z387,Z4211,Z387,Z387⟩,⟨(R u32 Z1197 32),(R Z5164 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6026 u64 64),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u28 Z3062 28),Z7173,(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4392 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1496,(R Z5323 u91 91),Z1496,Z1496⟩,⟨Z2560,(R Z6346 u64 64),Z2560,Z2560⟩,⟨Z3415,(R Z7387 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7677 u64 64),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z4722 u124 124) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R Z5497 u91 91) u126 126),Z1787,Z1787⟩,⟨(R u117 Z2749 117),Z6743,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4068,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1087,(R (R Z5058 u86 86) u91 91),Z1087,Z1087⟩,⟨Z2020,(R Z5809 u126 126),Z2020,Z2020⟩,⟨(R u57 Z2917 57),(R Z7008 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4278,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5205 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z6100 u64 64),Z2224,Z2224⟩,⟨(R Z3233 u64 64),(R Z7201 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4492 u102 102),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z5368,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2623,Z6426,Z2623,Z2623⟩,⟨Z3488,(R Z7431 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3797,(R Z7775 u64 64),Z88⟩,⟨Z924,(R Z4922 u91 91),Z924,Z924⟩,⟨(R u4 Z1827 4),Z5538,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2807 53),(R Z6817 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z317,Z4120,Z317,Z317⟩,⟨Z1143,(R Z5087 u86 86),Z1143,Z1143⟩,⟨Z2042,(R Z5855 u126 126),Z2042,Z2042⟩,⟨(R u121 Z2939 121),Z7074,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z515,(R Z4316 u91 91),Z515,Z515⟩,⟨(R Z1337 u92 92),(R Z5247 u102 102),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u48 Z2248 48),Z6174,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3263,(R Z7262 u47 47),Z3263,Z3263⟩⟩,⟨⟨Z707,Z4536,Z707,Z707⟩,⟨Z1568,Z5411,Z1568,Z1568⟩,⟨Z2670,Z6538,Z2670,Z2670⟩,⟨Z3581,Z7468,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R (R Z7831 u47 47) u64 64),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),(R Z4961 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R Z5584 u124 124) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),Z6899,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4174 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1165,(R Z5111 u86 86),Z1165,Z1165⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7128,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R Z4350 u91 91),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5302,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2447,Z6270,Z2447,Z2447⟩,⟨Z3353,(R Z7304 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z736,Z4604,Z736,Z736⟩,⟨(R u32 Z1609 32),(R (R Z5443 u91 91) u102 102),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2704,Z6610,Z2704,Z2704⟩,⟨Z3637,(R Z7511 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R Z7626 u64 64),(R u1 Z11 1)⟩,⟨Z756,(R Z4684 u124 124),Z756,Z756⟩,⟨(R Z1734 u42 42),(R (R Z5478 u91 91) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2736 53),(R Z6702 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3885,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1033 53),(R (R Z5033 u109 109) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2001 u47 47),(R (R Z5729 u109 109) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2902,(R Z6945 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z396 1),Z4236,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1215,(R (R Z5171 u86 86) u109 109),Z1215,Z1215⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7186,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4408,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨Z2582,Z6362,Z2582,Z2582⟩,⟨Z3422,Z7405,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7735,(R u65 Z32 65)⟩,⟨Z882,(R Z4732 u126 126),Z882,Z882⟩,⟨Z1802,(R (R Z5501 u91 91) u126 126),Z1802,Z1802⟩,⟨(R u53 Z2755 53),Z6752,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4080,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1096,(R (R Z5065 u86 86) u109 109),Z1096,Z1096⟩,⟨Z2026,(R (R Z5814 u124 124) u126 126),Z2026,Z2026⟩,⟨(R u57 Z2922 57),(R Z7026 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4297,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),(R Z5211 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6122,Z2232,Z2232⟩,⟨Z3242,(R Z7224 u47 47),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z690 78),(R Z4500 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1556 32),Z5386,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2645,(R Z6446 u64 64),Z2645,Z2645⟩,⟨Z3498,Z7447,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R Z7786 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,Z4936,Z935,Z935⟩,⟨(R u4 Z1834 4),(R Z5557 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),Z6842,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z327,(R Z4134 u86 86),Z327,Z327⟩,⟨Z1151,(R (R Z5093 u86 86) u91 91),Z1151,Z1151⟩,⟨(R u48 Z2050 48),(R (R Z5860 u124 124) u126 126),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2943 121),(R Z7081 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z532,(R Z4326 u91 91),Z532,Z532⟩,⟨(R u28 Z1344 28),(R (R Z5255 u102 102) u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u48 Z2261 48),Z6202,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7277 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z713,Z4540,Z713,Z713⟩,⟨Z1573,(R Z5416 u124 124),Z1573,Z1573⟩,⟨Z2677,(R Z6566 u64 64),Z2677,Z2677⟩,⟨Z3593,(R Z7473 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R (R Z7841 u47 47) u64 64),(R u68 Z162 68)⟩,⟨(R u28 (R u4 Z984 4) 28),(R Z4965 u91 91),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R u53 Z1879 53),(R Z5657 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2859,Z6908,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4179 u86 86) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1175,(R (R (R Z5130 u86 86) u102 102) u109 109),Z1175,Z1175⟩,⟨(R u121 Z2123 121),Z5970,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z7142 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R (R Z4358 u91 91) u124 124),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1447,(R Z5307 u124 124),Z1447,Z1447⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6292 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3372,(R Z7331 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z740,(R Z4616 u126 126),Z740,Z740⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5449 u91 91) u102 102),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2715,Z6630,Z2715,Z2715⟩,⟨Z3644,(R Z7556 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R Z7651 u64 64),(R u1 Z17 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4700 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u106 Z1752 106),(R (R Z5483 u91 91) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2740 117),(R Z6710 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3938,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),(R Z5048 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,Z5743,Z2007,Z2007⟩,⟨Z2906,Z6980,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z418 65),(R Z4248 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u86 86),(R (R Z5187 u86 86) u124 124),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2210 u47 47),Z6066,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7190,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z639,(R Z4412 u124 124),Z639,Z639⟩,⟨Z1505,(R Z5352 u102 102),Z1505,Z1505⟩,⟨Z2602,Z6382,Z2602,Z2602⟩,⟨Z3428,Z7416,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R Z7740 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z905,(R Z4907 u86 86),Z905,Z905⟩,⟨Z1813,(R Z5505 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2759 53),(R Z6778 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z301,Z4104,Z301,Z301⟩,⟨Z1101,(R Z5072 u86 86),Z1101,Z1101⟩,⟨Z2030,(R Z5828 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z7036 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4304 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u28 Z1300 28),(R Z5217 u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z6146,Z2236,Z2236⟩,⟨Z3246,Z7232,Z3246,Z3246⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4506 u102 102) u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1560 32),(R (R Z5395 u109 109) u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,Z6462,Z2659,Z2659⟩,⟨Z3531,Z7455,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R Z7796 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,(R Z4950 u126 126),Z942,Z942⟩,⟨(R u68 Z1848 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R Z6855 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z332,(R (R Z4144 u86 86) u102 102),Z332,Z332⟩,⟨Z1156,(R (R Z5098 u86 86) u91 91),Z1156,Z1156⟩,⟨(R (R Z2077 u102 102) u112 112),Z5865,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u57 Z2947 57),(R Z7104 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4336 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1353,(R Z5265 u124 124),Z1353,Z1353⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6222 u47 47),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3331,(R Z7286 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z722,(R Z4544 u124 124),Z722,Z722⟩,⟨Z1599,(R Z5422 u91 91),Z1599,Z1599⟩,⟨Z2684,Z6582,Z2684,Z2684⟩,⟨Z3613,(R Z7478 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R (R Z7852 u47 47) u64 64),(R u68 Z166 68)⟩,⟨(R u28 (R u4 Z990 4) 28),(R Z4976 u124 124),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5681 u102 102) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z2881 u64 64),Z6917,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4185 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1179,(R (R Z5137 u86 86) u102 102),Z1179,Z1179⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5990,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 Z3012 57),(R Z7151 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4364 u91 91) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R Z5312 u126 126),Z1471,Z1471⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),Z6310,(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,⟨Z3380,Z7353,Z3380,Z3380⟩⟩,⟨⟨Z744,(R Z4632 u109 109),Z744,Z744⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5453 u91 91) u102 102),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6649 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,Z7576,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7665,(R u65 Z24 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4708,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1771,(R (R Z5487 u91 91) u109 109),Z1771,Z1771⟩,⟨(R u117 Z2744 117),(R Z6730 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4056,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),(R (R Z5054 u124 124) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,(R (R Z5750 u124 124) u126 126),Z2012,Z2012⟩,⟨Z2910,Z6999,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z430 65),(R Z4256 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5191 u86 86) u124 124),Z1235,Z1235⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨(R (R Z3182 u46 46) u64 64),Z7196,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4470 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1513 32),(R Z5359 u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2609,Z6410,Z2609,Z2609⟩,⟨Z3445,Z7424,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R Z7760 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z915 u86 86),(R (R Z4918 u86 86) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1817,(R Z5521 u102 102),Z1817,Z1817⟩,⟨(R u53 Z2763 53),(R Z6790 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z306,(R Z4111 u124 124),Z306,Z306⟩,⟨Z1134,(R Z5077 u86 86),Z1134,Z1134⟩,⟨(R u48 Z2035 48),(R (R Z5833 u109 109) u126 126),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2934 121),Z7066,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,Z4312,Z493,Z493⟩,⟨Z1319,(R Z5221 u91 91),Z1319,Z1319⟩,⟨Z2240,Z6164,Z2240,Z2240⟩,⟨Z3258,Z7248,Z3258,Z3258⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4520,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1564,(R Z5405 u124 124),Z1564,Z1564⟩,⟨Z2665,(R Z6489 u64 64),Z2665,Z2665⟩,⟨Z3543,Z7461,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3833,(R Z7820 u47 47),(R u4 Z150 4)⟩,⟨(R Z967 u91 91),(R Z4955 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),Z5577,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2835 117),(R Z6877 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4158 u86 86) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1161,(R (R Z5103 u86 86) u102 102),Z1161,Z1161⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5869 u124 124) u126 126),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2953 57),Z7110,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4340 u91 91) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u28 Z1398 28),Z5284,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2320 u46 46),Z6234,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨Z732,(R Z4590 u109 109),Z732,Z732⟩,⟨(R Z1603 u96 96),(R Z5427 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2693,(R Z6598 u64 64),Z2693,Z2693⟩,⟨Z3620,(R (R Z7487 u47 47) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R (R Z4999 u102 102) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R (R Z5686 u102 102) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2893,Z6932,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z377 68),(R Z4194 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1184 32),(R Z5160 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6006,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z3036 121),(R Z7166 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,(R Z4368 u91 91),Z599,Z599⟩,⟨Z1476,(R Z5318 u91 91),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6326,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,Z7368,Z3386,Z3386⟩⟩,⟨⟨Z748,(R (R Z4640 u109 109) u124 124),Z748,Z748⟩,⟨(R u65 Z1689 65),(R Z5459 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),(R Z6662 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,Z7599,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R Z7617 u64 64),(R u1 Z7 1)⟩,⟨Z753,Z4680,Z753,Z753⟩,⟨Z1712,(R Z5475 u91 91),Z1712,Z1712⟩,⟨(R u53 Z2731 53),(R Z6678 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z175,Z3882,Z175,Z175⟩,⟨(R u53 Z1027 53),Z5025,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R (R Z5707 u102 102) u126 126),Z1984,Z1984⟩,⟨Z2899,Z6940,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z389 1),Z4212,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1200 32),(R (R Z5168 u86 86) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6028 u64 64),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u28 Z3072 28),Z7176,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R Z621 u14 14),Z4405,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1497,(R (R Z5324 u91 91) u124 124),Z1497,Z1497⟩,⟨Z2572,(R Z6348 u64 64),Z2572,Z2572⟩,⟨Z3417,(R Z7389 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7681 u64 64),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z4724 u124 124) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5498 u91 91),Z1788,Z1788⟩,⟨(R u117 Z2751 117),Z6746,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R Z4074 u102 102),Z225,Z225⟩,⟨Z1088,(R (R Z5061 u86 86) u102 102),Z1088,Z1088⟩,⟨Z2021,(R Z5811 u124 124),Z2021,Z2021⟩,⟨(R u57 Z2918 57),(R Z7015 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4282 u109 109),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),Z5207,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z6106,Z2225,Z2225⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7214 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4493 u102 102),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1553,Z5369,Z1553,Z1553⟩,⟨Z2634,Z6430,Z2634,Z2634⟩,⟨Z3489,Z7432,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R Z7779 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z926,Z4923,Z926,Z926⟩,⟨(R u4 Z1828 4),(R Z5539 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2808 53),Z6823,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z321,(R Z4124 u86 86),Z321,Z321⟩,⟨Z1146,(R (R Z5088 u86 86) u91 91),Z1146,Z1146⟩,⟨(R u48 Z2044 48),Z5856,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2940 121),Z7076,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,(R (R Z4322 u91 91) u102 102),Z517,Z517⟩,⟨(R Z1338 u92 92),(R Z5249 u102 102),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2249 48),Z6178,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),Z7263,(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z708,Z4537,Z708,Z708⟩,⟨Z1569,(R Z5412 u124 124),Z1569,Z1569⟩,⟨Z2671,Z6546,Z2671,Z2671⟩,⟨Z3586,Z7469,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,(R Z7832 u64 64),(R u68 Z159 68)⟩,⟨(R u4 Z976 4),(R Z4962 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R Z5585 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),(R Z6900 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4175 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1169,(R (R Z5112 u86 86) u124 124),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5958,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,Z7131,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R Z4352 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5303,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6274,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3355,(R Z7306 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z737,Z4608,Z737,Z737⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5445 u91 91) u102 102),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2705,(R Z6618 u47 47),Z2705,Z2705⟩,⟨Z3639,(R Z7530 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R (R Z7631 u47 47) u64 64),(R u1 Z14 1)⟩,⟨Z757,Z4692,Z757,Z757⟩,⟨(R Z1736 u42 42),(R (R Z5479 u91 91) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2737 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3886,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u53 Z1036 53),Z5042,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2003 u47 47),(R (R Z5730 u109 109) u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2903,(R Z6958 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1218,(R (R Z5180 u86 86) u124 124),Z1218,Z1218⟩,⟨Z2191,Z6046,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7187 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4409 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1501 32),(R Z5337 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2585,Z6370,Z2585,Z2585⟩,⟨Z3424,Z7409,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,Z7736,(R u65 Z33 65)⟩,⟨Z885,(R Z4904 u86 86),Z885,Z885⟩,⟨Z1803,(R Z5502 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2756 53),Z6762,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4088,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1097,(R Z5069 u86 86),Z1097,Z1097⟩,⟨Z2027,(R Z5815 u124 124),Z2027,Z2027⟩,⟨(R u57 Z2926 57),(R Z7028 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4299,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1282 u91 91),(R Z5213 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2233,Z6130,Z2233,Z2233⟩,⟨Z3243,(R Z7226 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4502 u102 102) u124 124),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1557 32),(R Z5387 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,(R Z6448 u64 64),Z2647,Z2647⟩,⟨Z3500,Z7448,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3808,(R Z7788 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,(R Z4937 u91 91),Z938,Z938⟩,⟨(R u4 Z1836 4),Z5558,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),Z6846,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R Z4135 u86 86),Z328,Z328⟩,⟨Z1153,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1153,Z1153⟩,⟨Z2053,(R Z5861 u124 124),Z2053,Z2053⟩,⟨(R u121 Z2944 121),Z7087,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4327 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u28 Z1346 28),Z5262,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2266 u42 42),Z6206,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R Z7280 u47 47),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z716,(R Z4541 u124 124),Z716,Z716⟩,⟨Z1593,(R Z5417 u126 126),Z1593,Z1593⟩,⟨Z2680,(R Z6568 u64 64),Z2680,Z2680⟩,⟨Z3594,Z7474,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R Z7842 u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z986 4),Z4970,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R (R Z5660 u102 102) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2869,Z6911,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4180 u86 86) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,(R (R Z5134 u86 86) u102 102),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z5974,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),Z7143,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4359 u91 91) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,(R Z5308 u126 126),Z1450,Z1450⟩,⟨(R u48 Z2472 48),Z6294,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3373,Z7334,Z3373,Z3373⟩⟩,⟨⟨Z741,Z4620,Z741,Z741⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5450 u91 91) u102 102),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R Z2716 u124 124),Z6634,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3645,(R (R Z7565 u47 47) u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R Z7657 u47 47),(R u1 Z18 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4701 u126 126),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1761 u102 102),(R (R Z5484 u91 91) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2741 117),(R Z6712 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3962 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),(R Z5049 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2008,(R Z5744 u124 124),Z2008,Z2008⟩,⟨Z2907,(R Z6981 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),Z4250,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5188 u86 86) u126 126),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2212 u47 47),Z6070,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7193,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4416 u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1507,(R (R Z5355 u102 102) u109 109),Z1507,Z1507⟩,⟨Z2605,Z6394,Z2605,Z2605⟩,⟨Z3430,Z7417,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R Z7747 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z911 u86 86),(R (R Z4909 u86 86) u102 102),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1814,(R (R (R Z5506 u91 91) u124 124) u126 126),Z1814,Z1814⟩,⟨(R u53 Z2760 53),Z6781,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z302,Z4108,Z302,Z302⟩,⟨Z1102,(R (R Z5073 u86 86) u91 91),Z1102,Z1102⟩,⟨Z2031,(R (R Z5829 u109 109) u124 124),Z2031,Z2031⟩,⟨(R u121 Z2930 121),Z7038,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4306 u126 126),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u28 Z1302 28),(R Z5218 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,⟨Z3247,Z7233,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4508 u102 102) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1561 32),(R Z5396 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2660,Z6470,Z2660,Z2660⟩,⟨Z3534,Z7456,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3828,(R Z7807 u64 64),(R u4 Z145 4)⟩,⟨Z956,Z4951,Z956,Z956⟩,⟨(R u68 Z1851 68),(R Z5565 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),(R Z6862 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z333,(R Z4148 u86 86),Z333,Z333⟩,⟨Z1157,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1157,Z1157⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5866 u124 124) u126 126),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z2948 57),Z7105,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4337 u91 91) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,Z5281,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u47 47),Z6226,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3333,(R (R Z7291 u47 47) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z728 u47 47),(R Z4546 u126 126),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5423 u91 91) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2690,(R Z6590 u47 47),Z2690,Z2690⟩,⟨Z3614,(R Z7480 u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z999 68),(R Z4977 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R (R Z5683 u102 102) u109 109),Z1928,Z1928⟩,⟨(R Z2883 u64 64),Z6923,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4186 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1180,(R (R Z5145 u86 86) u124 124),Z1180,Z1180⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5994,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u57 Z3013 57),(R Z7155 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4365 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,(R Z5313 u91 91),Z1472,Z1472⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6314,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3382,Z7356,Z3382,Z3382⟩⟩,⟨⟨Z745,(R Z4634 u109 109),Z745,Z745⟩,⟨Z1659,(R Z5455 u91 91),Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R Z6650 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,(R Z7577 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7666 u64 64),(R u65 Z25 65)⟩,⟨Z811,(R Z4714 u126 126),Z811,Z811⟩,⟨Z1773,(R Z5494 u91 91),Z1773,Z1773⟩,⟨(R u117 Z2745 117),Z6733,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4058,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),(R Z5055 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2014,(R (R Z5793 u109 109) u124 124),Z2014,Z2014⟩,⟨Z2911,(R Z7000 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),(R Z4265 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5192 u86 86) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,(R Z6090 u47 47),Z2220,Z2220⟩,⟨(R Z3183 u46 46),Z7197,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4471 u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1515 32),(R (R Z5360 u102 102) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2610,Z6414,Z2610,Z2610⟩,⟨Z3446,Z7425,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R Z7762 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z916 u86 86),(R (R Z4919 u86 86) u126 126),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1818,(R Z5528 u102 102),Z1818,Z1818⟩,⟨(R u117 Z2780 117),(R Z6792 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z310,(R Z4112 u124 124),Z310,Z310⟩,⟨Z1135,(R (R Z5080 u86 86) u109 109),Z1135,Z1135⟩,⟨(R u48 Z2038 48),(R (R (R Z5835 u109 109) u124 124) u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2936 121),(R Z7067 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z506,(R Z4313 u91 91),Z506,Z506⟩,⟨Z1331,(R Z5232 u124 124),Z1331,Z1331⟩,⟨Z2241,(R Z6166 u64 64),Z2241,Z2241⟩,⟨Z3259,Z7255,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z699 78),(R Z4522 u109 109),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1565,Z5407,Z1565,Z1565⟩,⟨Z2666,(R Z6490 u64 64),Z2666,Z2666⟩,⟨Z3550,Z7462,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R Z7822 u64 64),(R u4 Z152 4)⟩,⟨(R Z968 u91 91),(R Z4957 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5578 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),(R (R Z6882 u47 47) u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4160 u86 86) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1162,(R Z5104 u86 86),Z1162,Z1162⟩,⟨Z2083,(R Z5870 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z7112,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z4346 u91 91),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5288 u109 109),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2444,Z6238,Z2444,Z2444⟩,⟨Z3341,Z7299,Z3341,Z3341⟩⟩,⟨⟨Z733,(R Z4592 u109 109),Z733,Z733⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5428 u91 91) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2696,(R Z6600 u64 64),Z2696,Z2696⟩,⟨Z3632,(R Z7488 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3878,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),(R Z5001 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),(R (R Z5695 u102 102) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2895,Z6934,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z378 68),(R Z4196 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1191 32),(R Z5161 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2176 106),Z6010,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),(R Z7170 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z615,(R Z4376 u102 102),Z615,Z615⟩,⟨Z1478,(R (R Z5319 u91 91) u109 109),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,(R Z7369 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z749,(R (R Z4644 u109 109) u126 126),Z749,Z749⟩,⟨(R u65 Z1692 65),(R Z5460 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),Z6666,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3686,(R Z7602 u47 47),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R Z7620 u47 47),(R u1 Z8 1)⟩,⟨Z754,(R Z4682 u124 124),Z754,Z754⟩,⟨Z1718,(R Z5476 u91 91),Z1718,Z1718⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1030 53),(R Z5026 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1990,Z5721,Z1990,Z1990⟩,⟨Z2900,Z6941,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z392 1),Z4220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1202 32),(R (R (R Z5169 u86 86) u109 109) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2182 106),Z6034,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3073 u64 64),Z7179,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4406,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1498,(R (R Z5325 u91 91) u126 126),Z1498,Z1498⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3418,(R (R Z7396 u47 47) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7686 u47 47) u64 64),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4726 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5499 u91 91),Z1789,Z1789⟩,⟨(R u117 Z2752 117),(R Z6747 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,(R Z4076 u102 102),Z228,Z228⟩,⟨Z1090,(R Z5062 u86 86),Z1090,Z1090⟩,⟨Z2024,(R Z5812 u126 126),Z2024,Z2024⟩,⟨(R u57 Z2920 57),(R Z7021 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4284 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),(R Z5208 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,Z6110,Z2226,Z2226⟩,⟨(R (R Z3235 u47 47) u64 64),Z7215,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4496 u102 102),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u32 Z1554 32),(R Z5370 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R Z6438 u47 47),Z2635,Z2635⟩,⟨Z3491,(R Z7433 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R Z7781 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z928,Z4928,Z928,Z928⟩,⟨(R u4 Z1831 4),Z5555,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2809 53),(R Z6828 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z322,(R (R Z4132 u86 86) u91 91),Z322,Z322⟩,⟨Z1148,(R (R (R Z5090 u86 86) u91 91) u102 102),Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R Z5858 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2941 121),(R Z7079 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z518,(R (R Z4324 u91 91) u102 102),Z518,Z518⟩,⟨Z1339,(R (R Z5250 u102 102) u109 109),Z1339,Z1339⟩,⟨Z2250,Z6182,Z2250,Z2250⟩,⟨(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R Z7264 u64 64),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z710,Z4538,Z710,Z710⟩,⟨Z1571,Z5414,Z1571,Z1571⟩,⟨Z2674,Z6550,Z2674,Z2674⟩,⟨Z3589,(R Z7471 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R Z7834 u47 47),(R u68 Z160 68)⟩,⟨(R u28 (R u4 Z978 4) 28),(R (R Z4963 u91 91) u124 124),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨Z1871,(R Z5586 u126 126),Z1871,Z1871⟩,⟨(R u117 Z2847 117),Z6901,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4176 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1172,(R (R Z5113 u86 86) u126 126),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5962,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),Z7135,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R Z4354 u91 91),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5304 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6282 u47 47),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3357,(R Z7319 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z738,(R Z4610 u124 124),Z738,Z738⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2713 u124 124),Z6622,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3641,(R Z7538 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R Z7632 u64 64),(R u1 Z15 1)⟩,⟨Z758,Z4696,Z758,Z758⟩,⟨(R Z1738 u42 42),(R Z5480 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2738 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3898,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),(R Z5044 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,Z5738,Z2004,Z2004⟩,⟨Z2904,(R Z6968 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z401 1),(R Z4242 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5183 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7188,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4410 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1502 32),(R Z5338 u126 126),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2598,Z6374,Z2598,Z2598⟩,⟨Z3425,(R Z7410 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7738 u47 47),(R u65 Z34 65)⟩,⟨Z888,(R Z4905 u86 86),Z888,Z888⟩,⟨Z1805,(R (R Z5503 u91 91) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2757 53),(R Z6763 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R Z4092 u109 109),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨Z1098,(R (R Z5070 u86 86) u124 124),Z1098,Z1098⟩,⟨Z2028,(R Z5816 u126 126),Z2028,Z2028⟩,⟨(R u57 Z2927 57),(R Z7030 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4302 u124 124),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1288,(R (R Z5214 u91 91) u109 109),Z1288,Z1288⟩,⟨Z2234,Z6138,Z2234,Z2234⟩,⟨Z3244,Z7229,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4504 u102 102) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1558 32),Z5389,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2648,Z6454,Z2648,Z2648⟩,⟨Z3501,(R Z7452 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R Z7790 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,Z4938,Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z5562 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),(R Z6847 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z329,(R Z4136 u86 86),Z329,Z329⟩,⟨Z1154,(R (R Z5096 u86 86) u91 91),Z1154,Z1154⟩,⟨Z2062,(R Z5863 u124 124),Z2062,Z2062⟩,⟨(R u121 Z2945 121),Z7093,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z541,(R Z4328 u91 91),Z541,Z541⟩,⟨(R u28 Z1347 28),Z5263,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u106 Z2270 106),Z6210,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3321,(R Z7282 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z717,(R Z4542 u124 124),Z717,Z717⟩,⟨Z1594,(R (R Z5419 u91 91) u102 102),Z1594,Z1594⟩,⟨Z2681,Z6570,Z2681,Z2681⟩,⟨Z3595,(R Z7476 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R (R Z7847 u47 47) u64 64),(R u68 Z164 68)⟩,⟨(R u28 (R u4 Z987 4) 28),(R Z4971 u109 109),(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R u117 Z1909 117),(R (R Z5677 u102 102) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2878,(R Z6914 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4182 u86 86) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1177,(R (R (R Z5135 u86 86) u102 102) u124 124),Z1177,Z1177⟩,⟨(R u110 (R u106 Z2163 106) 110),Z5978,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z3010 57),(R Z7144 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4360 u91 91) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,Z5309,Z1469,Z1469⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z6298,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,⟨Z3375,Z7341,Z3375,Z3375⟩⟩,⟨⟨Z742,(R Z4626 u109 109),Z742,Z742⟩,⟨(R u32 Z1620 32),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2717 u124 124),(R Z6642 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3647,(R Z7566 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R Z7659 u64 64),(R u65 Z20 65)⟩,⟨(R u78 Z785 78),(R Z4704 u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1765,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z6716,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3970,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),(R Z5051 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R Z5745 u126 126),Z2010,Z2010⟩,⟨Z2908,Z6992,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),Z4252,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),(R Z5189 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2213,Z6074,Z2213,Z2213⟩,⟨(R Z3180 u64 64),Z7194,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4420,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1509,(R Z5357 u102 102),Z1509,Z1509⟩,⟨Z2607,(R Z6398 u64 64),Z2607,Z2607⟩,⟨Z3441,(R Z7420 u47 47),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R Z7753 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z913 u86 86),(R Z4912 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1815,(R (R Z5507 u91 91) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2761 53),Z6785,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z303,(R Z4109 u124 124),Z303,Z303⟩,⟨Z1129,(R Z5074 u86 86),Z1129,Z1129⟩,⟨(R u48 Z2032 48),(R (R Z5830 u109 109) u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2932 121),Z7051,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4308 u126 126),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1305,(R (R Z5219 u91 91) u124 124),Z1305,Z1305⟩,⟨Z2238,(R Z6158 u47 47),Z2238,Z2238⟩,⟨Z3256,Z7236,Z3256,Z3256⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4512 u102 102),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1562 32),Z5403,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2661,(R Z6482 u47 47),Z2661,Z2661⟩,⟨Z3538,(R Z7458 u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3829,(R (R Z7816 u47 47) u64 64),(R u4 Z146 4)⟩,⟨(R Z964 u91 91),(R Z4952 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),Z5573,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2833 117),(R Z6868 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R Z4154 u86 86),Z334,Z334⟩,⟨Z1158,(R (R (R Z5100 u86 86) u91 91) u126 126),Z1158,Z1158⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5867 u124 124),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u57 Z2950 57),(R Z7106 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R (R Z4338 u91 91) u109 109),Z546,Z546⟩,⟨Z1367,(R Z5282 u124 124),Z1367,Z1367⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6230 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3335,(R Z7292 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z729 u47 47),(R Z4548 u126 126),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5425 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2691,Z6594,Z2691,Z2691⟩,⟨Z3615,Z7481,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),Z4978,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,(R (R (R Z5684 u102 102) u109 109) u124 124),Z1931,Z1931⟩,⟨Z2891,Z6926,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z372 68),(R Z4187 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1181,(R (R Z5146 u86 86) u126 126),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2173 106) 110),Z5998,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u57 Z3014 57),(R Z7160 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4366 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R (R Z5315 u91 91) u102 102),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6318,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7361 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z746,(R Z4636 u109 109),Z746,Z746⟩,⟨(R u1 Z1663 1),(R (R Z5456 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2723 53),(R Z6652 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3682,Z7595,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7672 u64 64),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4716 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,(R Z5495 u91 91),Z1777,Z1777⟩,⟨(R u117 Z2747 117),Z6736,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4062 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1081,(R Z5056 u126 126),Z1081,Z1081⟩,⟨Z2016,(R Z5795 u109 109),Z2016,Z2016⟩,⟨(R u57 Z2914 57),Z7003,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z436,(R Z4267 u102 102),Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5193 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2221,Z6094,Z2221,Z2221⟩,⟨Z3211,(R Z7199 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z683 78),(R Z4472 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1518,(R (R Z5361 u102 102) u126 126),Z1518,Z1518⟩,⟨Z2611,Z6418,Z2611,Z2611⟩,⟨Z3462,Z7426,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3791,(R (R Z7767 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R Z4920 u86 86),Z917,Z917⟩,⟨(R u4 Z1822 4),(R (R Z5529 u102 102) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z6805 u64 64),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z315,(R Z4116 u126 126),Z315,Z315⟩,⟨Z1137,(R (R Z5085 u86 86) u124 124),Z1137,Z1137⟩,⟨(R u48 Z2039 48),(R (R Z5837 u109 109) u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2937 121),Z7070,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z512,(R Z4314 u91 91),Z512,Z512⟩,⟨(R Z1335 u92 92),(R Z5233 u126 126),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2242,(R Z6168 u64 64),Z2242,Z2242⟩,⟨Z3260,(R Z7256 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z705,(R Z4524 u109 109),Z705,Z705⟩,⟨Z1566,Z5408,Z1566,Z1566⟩,⟨Z2667,(R Z6492 u64 64),Z2667,Z2667⟩,⟨Z3566,Z7466,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3840,(R Z7824 u47 47),(R u4 Z153 4)⟩,⟨(R Z969 u91 91),(R (R Z4958 u91 91) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5581 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R Z6883 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4166 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1163,(R Z5106 u86 86),Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R (R Z5872 u124 124) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7116,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4348 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5289 u109 109) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2445,Z6254,Z2445,Z2445⟩,⟨Z3351,Z7300,Z3351,Z3351⟩⟩,⟨⟨Z734,Z4598,Z734,Z734⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5429 u91 91) u126 126),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2698,Z6602,Z2698,Z2698⟩,⟨Z3633,(R Z7500 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3879,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),(R Z5009 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),(R Z5704 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2896,Z6937,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z379 68),Z4200,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1193 32),(R (R Z5162 u86 86) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2177 106),(R Z6018 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3039 121),(R (R Z7171 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z618,Z4380,Z618,Z618⟩,⟨Z1485,(R Z5321 u91 91),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6338 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R Z7376 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z750,(R Z4648 u109 109),Z750,Z750⟩,⟨(R u65 Z1698 65),(R (R Z5461 u91 91) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2727 53),(R Z6669 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3689,Z7603,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R Z7622 u64 64),(R u1 Z9 1)⟩,⟨Z755,(R Z4683 u124 124),Z755,Z755⟩,⟨Z1724,(R Z5477 u91 91),Z1724,Z1724⟩,⟨(R u53 Z2735 53),(R Z6686 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3884,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R Z5027 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),(R Z5722 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2901,(R Z6943 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z395 1),(R Z4224 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1205,(R (R (R Z5170 u86 86) u109 109) u126 126),Z1205,Z1205⟩,⟨(R u106 Z2186 106),Z6038,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7185 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4407,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1499,(R Z5326 u91 91),Z1499,Z1499⟩,⟨Z2581,Z6354,Z2581,Z2581⟩,⟨Z3420,(R Z7397 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7687 u64 64),(R u65 Z31 65)⟩,⟨Z864,(R Z4728 u124 124),Z864,Z864⟩,⟨Z1799,(R (R Z5500 u91 91) u124 124),Z1799,Z1799⟩,⟨Z2753,Z6749,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),Z4078,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1093,(R Z5064 u86 86),Z1093,Z1093⟩,⟨Z2025,Z5813,Z2025,Z2025⟩,⟨(R u57 Z2921 57),(R Z7024 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4291,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R (R Z5210 u91 91) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,⟨(R Z3237 u47 47),Z7221,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4498 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1555 32),(R Z5371 u126 126),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,Z6442,Z2639,Z2639⟩,⟨Z3495,Z7444,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3803,(R Z7784 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z932,(R Z4934 u124 124),Z932,Z932⟩,⟨(R u4 Z1833 4),(R Z5556 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2810 53),Z6839,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z323,(R Z4133 u86 86),Z323,Z323⟩,⟨Z1150,(R (R Z5091 u86 86) u91 91),Z1150,Z1150⟩,⟨(R u48 Z2047 48),Z5859,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2942 121),Z7080,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z526,(R Z4325 u91 91),Z526,Z526⟩,⟨(R Z1340 u92 92),(R Z5254 u102 102),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u48 Z2259 48),Z6194,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z7275 u47 47),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z711,Z4539,Z711,Z711⟩,⟨Z1572,(R (R Z5415 u124 124) u126 126),Z1572,Z1572⟩,⟨Z2675,Z6562,Z2675,Z2675⟩,⟨Z3591,Z7472,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R Z7836 u64 64),(R u68 Z161 68)⟩,⟨(R u4 Z980 4),(R (R Z4964 u91 91) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R (R Z5655 u102 102) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2848 117),Z6902,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4178 u86 86) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1174,(R Z5114 u86 86),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5966,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),(R Z7136 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4356 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u28 Z1418 28),(R Z5305 u126 126),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6290 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3359,Z7330,Z3359,Z3359⟩⟩,⟨⟨Z739,(R Z4612 u124 124),Z739,Z739⟩,⟨(R u32 Z1614 32),(R (R Z5448 u91 91) u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2714 u124 124),(R Z6626 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3642,(R Z7551 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,Z7643,(R u1 Z16 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z4698 u124 124),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u106 Z1746 106),(R (R Z5482 u91 91) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2739 117),(R Z6709 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z3914 u91 91),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u53 Z1039 53),Z5047,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2005,(R Z5740 u124 124),Z2005,Z2005⟩,⟨Z2905,(R Z6970 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),(R Z4244 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5184 u86 86) u124 124),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2204,Z6054,Z2204,Z2204⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7189,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z637,(R Z4411 u124 124),Z637,Z637⟩,⟨(R u32 Z1504 32),Z5339,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2599,Z6378,Z2599,Z2599⟩,⟨Z3427,Z7414,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7739,Z35⟩,⟨Z899,(R (R Z4906 u86 86) u91 91),Z899,Z899⟩,⟨Z1808,(R (R Z5504 u91 91) u126 126),Z1808,Z1808⟩,⟨(R u53 Z2758 53),Z6764,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4102,Z281,Z281⟩,⟨Z1100,(R (R Z5071 u86 86) u126 126),Z1100,Z1100⟩,⟨Z2029,(R (R Z5826 u109 109) u126 126),Z2029,Z2029⟩,⟨(R u57 Z2928 57),(R (R Z7035 u47 47) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4303 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u28 Z1299 28),(R Z5216 u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2235,Z6142,Z2235,Z2235⟩,⟨Z3245,Z7230,Z3245,Z3245⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4505 u102 102) u126 126),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1559 32),(R (R Z5394 u109 109) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2649,Z6458,Z2649,Z2649⟩,⟨Z3505,Z7454,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R (R Z7795 u47 47) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,(R Z4949 u124 124),Z941,Z941⟩,⟨(R u4 Z1838 4),(R (R Z5563 u109 109) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),Z6854,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R (R Z4142 u86 86) u102 102),Z330,Z330⟩,⟨Z1155,(R (R Z5097 u86 86) u91 91),Z1155,Z1155⟩,⟨Z2066,(R Z5864 u126 126),Z2066,Z2066⟩,⟨Z2946,(R Z7094 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z543 u91 91),(R Z4334 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u28 Z1349 28),Z5264,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u106 Z2272 106),Z6214,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3323,(R Z7284 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z719,(R Z4543 u124 124),Z719,Z719⟩,⟨Z1595,(R Z5420 u91 91),Z1595,Z1595⟩,⟨Z2683,Z6578,Z2683,Z2683⟩,⟨Z3596,Z7477,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R Z7848 u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z989 4),Z4975,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R Z5679 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2880 u64 64),(R Z6916 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4184 u86 86) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1178,(R (R (R Z5136 u86 86) u102 102) u126 126),Z1178,Z1178⟩,⟨(R u106 Z2164 106),Z5982,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),Z7147,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4362 u91 91) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R (R Z5310 u124 124) u126 126),Z1470,Z1470⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z6302,(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,⟨Z3376,(R Z7342 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z743,(R Z4628 u109 109),Z743,Z743⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2718 u124 124),Z6646,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3651,Z7569,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7661,(R u65 Z21 65)⟩,⟨(R u78 Z786 78),Z4706,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1770,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1770,Z1770⟩,⟨(R u117 Z2743 117),Z6725,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4052 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),(R Z5052 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2011,(R Z5747 u124 124),Z2011,Z2011⟩,⟨Z2909,Z6993,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z428 65),(R Z4254 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z5190 u86 86) u124 124) u126 126),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2215 u47 47),Z6078,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7195,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4469 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1511 32),(R Z5358 u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2608,Z6402,Z2608,Z2608⟩,⟨Z3443,(R Z7422 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R Z7758 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,(R (R Z4913 u86 86) u109 109),Z914,Z914⟩,⟨Z1816,(R (R Z5508 u91 91) u126 126),Z1816,Z1816⟩,⟨(R u53 Z2762 53),Z6787,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z304,(R Z4110 u124 124),Z304,Z304⟩,⟨Z1130,(R (R Z5076 u86 86) u102 102),Z1130,Z1130⟩,⟨Z2033,(R (R Z5832 u109 109) u124 124),Z2033,Z2033⟩,⟨(R u121 Z2933 121),(R Z7052 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4310,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1313,(R (R Z5220 u91 91) u126 126),Z1313,Z1313⟩,⟨Z2239,Z6162,Z2239,Z2239⟩,⟨Z3257,(R Z7237 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4518,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 Z1563 32),Z5404,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2662,Z6486,Z2662,Z2662⟩,⟨Z3540,(R Z7460 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3830,(R Z7817 u64 64),(R u4 Z147 4)⟩,⟨Z966,(R (R Z4954 u91 91) u102 102),Z966,Z966⟩,⟨(R u68 Z1854 68),(R Z5574 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2834 117),(R Z6873 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4156 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1160,(R (R Z5101 u86 86) u91 91),Z1160,Z1160⟩,⟨(R Z2081 u112 112),(R Z5868 u126 126),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2951 57),Z7109,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4339 u91 91) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5283 u126 126),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6232 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩,⟨⟨(R Z730 u47 47),Z4552,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5426 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2692,(R Z6597 u64 64),Z2692,Z2692⟩,⟨Z3619,(R Z7482 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),(R Z4998 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1937,Z1937⟩,⟨Z2892,(R Z6931 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z373 68),(R Z4188 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1182,(R (R Z5157 u86 86) u109 109),Z1182,Z1182⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6002,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u57 Z3015 57),(R Z7162 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4367 u91 91),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1474,(R Z5316 u91 91),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6322,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R Z7367 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z747,(R (R Z4638 u109 109) u124 124),Z747,Z747⟩,⟨(R u1 Z1672 1),(R Z5458 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2724 53),Z6654,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3683,(R Z7596 u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,Z7676,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4720,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R Z5496 u91 91) u124 124),Z1782,Z1782⟩,⟨(R u117 Z2748 117),Z6742,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4064 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1082,(R Z5057 u86 86),Z1082,Z1082⟩,⟨Z2018,(R Z5804 u124 124),Z2018,Z2018⟩,⟨(R u57 Z2916 57),Z7007,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z440,Z4270,Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5196 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z6098 u64 64),Z2222,Z2222⟩,⟨(R (R Z3232 u47 47) u64 64),Z7200,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4484 u102 102) u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1532 78),(R Z5362 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2613,Z6422,Z2613,Z2613⟩,⟨Z3467,Z7428,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3792,(R Z7768 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z922,Z4921,Z922,Z922⟩,⟨(R u4 Z1825 4),(R Z5531 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2806,Z6816,Z2806,Z2806⟩⟩,⟨⟨Z316,Z4118,Z316,Z316⟩,⟨Z1141,(R (R Z5086 u86 86) u126 126),Z1141,Z1141⟩,⟨(R u48 Z2041 48),(R Z5854 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2938 121),Z7073,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z514,(R Z4315 u91 91),Z514,Z514⟩,⟨(R Z1336 u92 92),Z5234,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u48 Z2247 48),Z6170,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3261,Z7259,Z3261,Z3261⟩⟩,⟨⟨Z706,Z4530,Z706,Z706⟩,⟨Z1567,(R Z5409 u124 124),Z1567,Z1567⟩,⟨Z2668,Z6534,Z2668,Z2668⟩,⟨Z3575,(R Z7467 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R Z7826 u64 64),(R u4 Z154 4)⟩,⟨Z970,(R Z4960 u91 91),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5583,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),(R Z6898 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4169 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1164,(R (R Z5107 u86 86) u109 109),Z1164,Z1164⟩,⟨(R u57 Z2100 57),Z5895,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2981 121),(R Z7117 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4349 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5291 u109 109),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2446,Z6262,Z2446,Z2446⟩,⟨Z3352,Z7301,Z3352,Z3352⟩⟩,⟨⟨Z735,Z4600,Z735,Z735⟩,⟨(R u32 Z1608 32),(R Z5430 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2699,Z6606,Z2699,Z2699⟩,⟨Z3635,Z7510,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3880,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1018 u92 92),(R Z5021 u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1977,(R (R (R Z5705 u102 102) u124 124) u126 126),Z1977,Z1977⟩,⟨Z2897,Z6938,Z2897,Z2897⟩⟩,⟨⟨Z384,(R Z4208 u102 102),Z384,Z384⟩,⟨(R u32 Z1196 32),(R (R Z5163 u86 86) u126 126),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 Z2178 106),Z6022,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7172 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z619,Z4388,Z619,Z619⟩,⟨Z1495,(R Z5322 u91 91),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6342,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R Z7382 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z751,Z4674,Z751,Z751⟩,⟨(R u65 Z1700 65),(R (R Z5462 u91 91) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R Z6670 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R Z7604 u64 64),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29887 ok29887)
