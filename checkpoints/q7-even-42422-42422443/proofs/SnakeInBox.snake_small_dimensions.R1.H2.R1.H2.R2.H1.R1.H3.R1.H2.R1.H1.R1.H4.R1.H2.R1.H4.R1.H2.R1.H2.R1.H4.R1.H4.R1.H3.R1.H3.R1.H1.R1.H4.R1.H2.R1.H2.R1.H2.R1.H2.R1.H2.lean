import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s27389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 10805829777) (lf 981871586225848350) (lf 10805829777) (lf 10805829777)) (node (lf 46734412161093) (lf 7969786150348663422988) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927727) (lf 990910677894496316) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646745) (lf 1135006071070359604) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 1080959575597416494) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 7674728318260832927758) (lf 121510062301381) (lf 121510062301381)) (lf 8523817079)) (node (node (lf 14027071633) (lf 810742494416699420) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 9372080998813587701818) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564253847) (lf 6936696430122569564182) (lf 14564253847) (lf 14564253847)) (lf 3260685)) (node (node (lf 50029859676187) (lf 1144034160575987740) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 1130491477735243802) (lf 16711622837) (lf 16711622837)) (node (lf 128108608413863) (lf 891800691847708704) (lf 128108608413863) (lf 128108608413863)) (lf 3342661))) (node (node (node (lf 1138823) (lf 810734797835190279) (lf 1138823) (lf 1138823)) (node (lf 10773132748219717271556) (lf 9372026940224896368670) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503843527) (lf 1044956069225103372) (lf 15503843527) (lf 15503843527)) (lf 13577312605488510992464)) (node (node (lf 1155085) (lf 1117004866700378188) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 9371783757939645825076) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 6789122476433113088020) (lf 5436465167) (lf 5436465167)) (lf 136904835801273)) (node (node (lf 1220629) (lf 1080959575597105180) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 8855419053356566134862) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586635) (lf 990895282181341206) (lf 6107586635) (lf 6107586635)) (lf 3244315)) (node (node (lf 18143888236565) (lf 8855211861385427648542) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126003273486385306) (lf 114355853721662) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16712081641) (lf 7674674287159932289060) (lf 16712081641) (lf 16712081641)) (lf 3440987))) (node (node (node (lf 1351813) (lf 1144001175697211422) (lf 1351813) (lf 1351813)) (node (lf 11745435815) (lf 9371864818334892130348) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 7305586271203111387150) (lf 15638012103) (lf 15638012103)) (lf 8892402629997261095088)) (node (node (lf 81605370723245044590043142) (lf 139647037456468) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304812884133) (lf 9371981916323250487348) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 6789194534027151147028) (lf 1712209) (lf 1712209)) (lf 16980549853)) (node (node (lf 87421443301523) (lf 102260219002908) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638464533) (lf 1144034160575987796) (lf 31339638464533) (lf 31339638464533)) (node (lf 745551) (lf 7674692296060883664922) (lf 745551) (lf 745551)) (lf 3260711)) (node (node (lf 2214846491) (lf 7527082316872943042590) (lf 2214846491) (lf 2214846491)) (node (lf 16980091067) (lf 5682263784414951669772) (lf 16980091067) (lf 16980091067)) (node (lf 1941675) (lf 6936804530807277813808) (lf 1941675) (lf 1941675)) (lf 3457387))) (node (node (node (lf 598033) (lf 927837189676056622) (lf 598033) (lf 598033)) (node (lf 7046832169) (lf 7600896323561772761134) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 8560009904213916385294) (lf 14698537163) (lf 14698537163)) (lf 2056371)) (node (node (lf 3288473615) (lf 1144050653720461432) (lf 3288473615) (lf 3288473615)) (node (lf 34637770711055) (lf 1035930175722389562) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 936830091722735636) (lf 1728595) (lf 1728595)) (lf 139654890193136)) (node (node (lf 3825475609) (lf 981897974504865820) (lf 3825475609) (lf 3825475609)) (node (lf 12416606359) (lf 9372063008604333998182) (lf 12416606359) (lf 12416606359)) (node (lf 16443580613) (lf 6936768493214165762080) (lf 16443580613) (lf 16443580613)) (lf 3227961)) (node (node (lf 4228112399) (lf 9297996769550045495326) (lf 4228112399) (lf 4228112399)) (node (lf 1548465) (lf 990876589812301836) (lf 1548465) (lf 1548465)) (node (lf 16980517101) (lf 1044956071641022512) (lf 16980517101) (lf 16980517101)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 95666437472284) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 1144001175227105310) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918762827780) (lf 990893082486964236) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16175194343) (lf 120960775290942) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 102263507550266) (lf 1006739467) (lf 1006739467)) (node (lf 11611234467) (lf 9150566940944269787182) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 990906276760911886) (lf 121510062301325) (lf 121510062301325)) (lf 66527500640313)) (node (node (lf 1543675923) (lf 981879282806915100) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 1035940071327039564) (lf 11879702701) (lf 11879702701)) (node (lf 118761350283414) (lf 8560009908611962896406) (lf 118761350283414) (lf 118761350283414)) (lf 3260687)) (node (node (lf 102815008776339) (lf 1135039055815114780) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 137999447212064) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 1044923081460006944) (lf 1908841) (lf 1908841)) (lf 3260743))) (node (node (node (lf 1597579) (lf 927828393583034398) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 6641611587432091074604) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 6493920524759159963662) (lf 5436416071) (lf 5436416071)) (lf 13577312604388730732592)) (node (node (lf 81000833945388945089052676) (lf 1035941170838618119) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 927840484922605620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300559) (lf 7969714097152671875092) (lf 114912858300559) (lf 114912858300559)) (lf 1007707)) (node (node (lf 83418980732527781374738436) (lf 837768490630152220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 9298194954321929224270) (lf 12550840499) (lf 12550840499)) (node (lf 121510733373595) (lf 1044956069896192022) (lf 121510733373595) (lf 121510733373595)) (lf 3522845)) (node (node (lf 33537051025429) (lf 6641611579735509680158) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 138003474939984) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803241) (lf 7969840206738331500580) (lf 136905372803241) (lf 136905372803241)) (lf 3318163))) (node (node (node (lf 319495) (lf 810742499852582956) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 981879282807242796) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 5903651735997144842254) (lf 14564335817) (lf 14564335817)) (lf 958515)) (node (node (lf 96217938911371) (lf 1144034161046044762) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 9372062981116543303732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965261) (lf 990888684977258516) (lf 7583965261) (lf 7583965261)) (lf 16980353213)) (node (node (lf 1253527) (lf 1116994970222805020) (lf 1253527) (lf 1253527)) (node (lf 93091568025196665124454420) (lf 1135043453861691476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 647199) (lf 990900780007997466) (lf 647199) (lf 647199)) (lf 3506477)) (node (node (lf 34636831121423) (lf 8486313008707584557086) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091053) (lf 7231790286609372577804) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 7231970450385677025328) (lf 2056395) (lf 2056395)) (lf 3408241))) (node (node (node (lf 79791760605869320014184452) (lf 1080959577006932014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 8855274920576303972398) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 7305658328797149446158) (lf 1679437) (lf 1679437)) (lf 8389599349)) (node (node (lf 5435957261) (lf 783713199668314140) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221903) (lf 8855419042361449857082) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794259) (lf 990899680093700116) (lf 1794259) (lf 1794259)) (lf 3293443)) (node (node (lf 10805780631) (lf 1135020364117164060) (lf 10805780631) (lf 10805780631)) (node (lf 12349489302) (lf 9372081028500401651824) (lf 12349489302) (lf 12349489302)) (node (lf 134156258181316) (lf 990888685782564896) (lf 134156258181316) (lf 134156258181316)) (lf 3391803)) (node (node (lf 87421577519247) (lf 8043699237328807100446) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515681) (lf 7674566187574735667212) (lf 1515681) (lf 1515681)) (node (lf 1941709) (lf 990895284463042616) (lf 1941709) (lf 1941709)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 131950321729564) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 9298140884738121613342) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 990895281510252556) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 17114718439)) (node (node (lf 10403029131) (lf 1080966174076698682) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 9150666020136072118318) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 675621312126959636) (lf 130306960629901) (lf 130306960629901)) (lf 16712114409)) (node (node (lf 10403094675) (lf 1144008871808172060) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 1144026463994544204) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 6936768487716607623190) (lf 8120901717) (lf 8120901717)) (lf 3277077)) (node (node (lf 120409073901723) (lf 1144052852273938460) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550600218) (lf 936838890701586468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500755017) (lf 990910676015448096) (lf 66527500755017) (lf 66527500755017)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 981871589111578654) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 8855247897879028072492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 7674512145478718750734) (lf 5973286981) (lf 5973286981)) (lf 16175194289)) (node (node (lf 774698310208405636) (lf 1144027563976278094) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059301) (lf 9298086853637220974644) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 6936714443421567451156) (lf 113813078204559) (lf 113813078204559)) (lf 2056411)) (node (node (lf 810731505810817156) (lf 981883680853491740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466531) (lf 9372026966613175435342) (lf 1466531) (lf 1466531)) (node (lf 9224362949183415074970) (lf 7969714100451206758426) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277089)) (node (node (lf 33537319477261) (lf 783713202218582046) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 6124958620587021942796) (lf 68723570860077) (lf 68723570860077)) (node (lf 892971) (lf 990906278237306916) (lf 892971) (lf 892971)) (lf 3490145))) (node (node (node (lf 1368199) (lf 94566926155820) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 9372026947921477763116) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 6125039686479826386958) (lf 5302231115) (lf 5302231115)) (lf 811091)) (node (node (lf 6420178585566483398790) (lf 1117019160351539302) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 8043699252721969889338) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579145) (lf 7969822183543728963604) (lf 132505178579145) (lf 132505178579145)) (lf 17114808558)) (node (node (lf 1302679) (lf 112155823800348) (lf 1302679) (lf 1302679)) (node (lf 134702591025301) (lf 9371981937213971415130) (lf 134702591025301) (lf 134702591025301)) (node (lf 8523571231) (lf 6125057710773940551712) (lf 8523571231) (lf 8523571231)) (lf 3244337)) (node (node (lf 34636696870935) (lf 9371756724247253647390) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705583) (lf 5903633720499123699724) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941613) (lf 990895283926171696) (lf 1941613) (lf 1941613)) (lf 3506545))) (node (node (node (lf 1187973) (lf 1144009971790233646) (lf 1187973) (lf 1187973)) (node (lf 15637749925) (lf 918829987132964910) (lf 15637749925) (lf 15637749925)) (node (lf 12248998395249496195084) (lf 792711603903922190) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8389566517)) (node (node (lf 9731956877) (lf 927828389891653660) (lf 9731956877) (lf 9731956877)) (node (lf 1071953480082866342) (lf 9150620990736868098106) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569875) (lf 5903651740395191353366) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 12416393365) (lf 131948912214044) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 936826794463068174) (lf 1515577) (lf 1515577)) (node (lf 134156257886372) (lf 7969822190140798730272) (lf 134156257886372) (lf 134156257886372)) (lf 3522875)) (node (node (lf 87971601760398) (lf 9371864810638310735902) (lf 87971601760398) (lf 87971601760398)) (node (lf 4765294659) (lf 6493992581253686394892) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 1044956072177893432) (lf 15906480301) (lf 15906480301)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 774706006252159006) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 9298194927933650157598) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 990900779068473356) (lf 13893181639) (lf 13893181639)) (lf 17114718383)) (node (node (lf 11476787339) (lf 1144016568860000314) (lf 11476787339) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 9372062977818008420398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 693635710636474388) (lf 1695823) (lf 1695823)) (lf 136905641107641)) (node (node (lf 12013723795) (lf 927837185984806940) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 981897974504915022) (lf 16174686381) (lf 16174686381)) (node (lf 16711885001) (lf 7231970436092025864214) (lf 16711885001) (lf 16711885001)) (lf 3227927)) (node (node (lf 981871590588432522) (lf 7527046288075924013086) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399583387) (lf 138003474677808) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257833) (lf 792723698531827748) (lf 15638257833) (lf 15638257833)) (lf 3490133))) (node (node (node (lf 303109) (lf 1080950780913909790) (lf 303109) (lf 303109)) (node (lf 10847144904496058220550) (lf 9150422824656682041388) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 5903633721598635327502) (lf 7047159881) (lf 7047159881)) (lf 16175145169)) (node (node (lf 918828891648401540) (lf 131950321729620) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 1116991671688134708) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 8560027921910960783380) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 14020088513050675347516)) (node (node (lf 10256524826167014998022) (lf 1135006070465789980) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 1035947767908483156) (lf 1482805) (lf 1482805)) (node (lf 16913244378) (lf 6936768489915630878746) (lf 16913244378) (lf 16913244378)) (lf 3309861)) (node (node (lf 10478020865789331144716) (lf 9150368773764572102686) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570810909) (lf 7305550241306580729868) (lf 68723570810909) (lf 68723570810909)) (node (lf 109412288176133264657432618) (lf 8560081975002093977638) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615))) (node (node (node (lf 598023) (lf 1144008872278605868) (lf 598023) (lf 598023)) (node (lf 3288670245) (lf 6862999539014284247086) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 720654009865863182) (lf 13758980291) (lf 13758980291)) (lf 2056437)) (node (node (lf 7600842271574514024582) (lf 1135039056419192944) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994343) (lf 9150512904345811009594) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855378520966094717072) (lf 7969840197942238478356) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980582641)) (node (node (lf 5972893719) (lf 1117004865827602460) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 9372063002007264231514) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 663585) (lf 738678303980027936) (lf 663585) (lf 663585)) (lf 3424565)) (node (node (lf 4228112411) (lf 8043618172535514284062) (lf 4228112411) (lf 4228112411)) (node (lf 1432213954964602910) (lf 5903651734897633214476) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 8389501005) (lf 7969876242132420296752) (lf 8389501005) (lf 8389501005)) (lf 3252619))) (node (node (node (lf 1253521) (lf 98964972666932) (lf 1253521) (lf 1253521)) (node (lf 8560118009301034123428) (lf 9150512897748741242926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301387) (lf 7674692289463813898254) (lf 121510062301387) (lf 121510062301387)) (lf 16712114357)) (node (node (lf 10805715085) (lf 1080950779503951900) (lf 10805715085) (lf 10805715085)) (node (lf 1071952929991475342) (lf 9298239979323086733370) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486623764) (lf 6051252714582900473878) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293449)) (node (node (lf 14564139161) (lf 1035947767908483100) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 138003474448404) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 108203214782563847118798886) (lf 7969840204539308245024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 2214830105) (lf 8855364983772758523934) (lf 2214830105) (lf 2214830105)) (node (lf 14161600707) (lf 747674508118507532) (lf 14161600707) (lf 14161600707)) (node (lf 7584211023) (lf 7674737350748855124028) (lf 7584211023) (lf 7584211023)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 88521290481808) (lf 1035914782559600670) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926090784102505085681668) (lf 990888684440387596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735119) (lf 1044956072446328892) (lf 8523735119) (lf 8523735119))) (node (node (lf 1646761) (lf 1144013270325116980) (lf 1646761) (lf 1646761)) (node (lf 3959775267) (lf 1116988373153251374) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323589) (lf 8560172033800502018062) (lf 130306155323589) (lf 130306155323589)) (lf 8121147495)) (node (node (lf 14027202705) (lf 837764092583575580) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 927853679062138956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161600663) (lf 720658407912374294) (lf 14161600663) (lf 14161600663)) (lf 3162383)) (node (node (lf 50031738724379) (lf 1135033558256893980) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515689) (lf 137999044558874) (lf 1515689) (lf 1515689)) (node (lf 130857454854342) (lf 936836688792502304) (lf 130857454854342) (lf 130857454854342)) (lf 3162439))) (node (node (node (lf 1204359) (lf 837756401035460638) (lf 1204359) (lf 1204359)) (node (lf 10773132750418941878276) (lf 9298275992726942973982) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8486430125394151096454) (lf 5534689832924518449166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13577312605488510992432)) (node (node (lf 24740957921293) (lf 1135019265209892940) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350157) (lf 918833285667848244) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 6936696429023057936404) (lf 5302181903) (lf 5302181903)) (lf 1121530463204868280)) (node (node (lf 46731190542357) (lf 1116988373152940060) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 9371927887421373104206) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 8560136009401529499670) (lf 6107521051) (lf 6107521051)) (lf 3375389)) (node (node (lf 18143888236557) (lf 9150359766565317345310) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 16846127166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16175145161) (lf 990893084097576996) (lf 16175145161) (lf 16175145161)) (lf 3473755))) (node (node (node (lf 1613957) (lf 1144001175226662919) (lf 1613957) (lf 1613957)) (node (lf 15503532199) (lf 9150512896649229615148) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 7969669057857863204878) (lf 14027399365) (lf 14027399365)) (lf 974965)) (node (node (lf 96217938927759) (lf 1035947769988956250) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 9150666023434607001652) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 6936768486617095995412) (lf 5436465229) (lf 5436465229)) (lf 16980549821)) (node (node (lf 10268893331) (lf 981886979388424220) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 1144040757645852756) (lf 33538661720085) (lf 33538661720085)) (node (lf 1040475) (lf 7969840201240773361690) (lf 1040475) (lf 1040475)) (lf 3309863)) (node (node (lf 18144022421519) (lf 7600869293167915466782) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 5903624713299868942348) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056431) (lf 990893084902883376) (lf 2056431) (lf 2056431)) (lf 3539307))) (node (node (node (lf 335897) (lf 95666437783598) (lf 335897) (lf 335897)) (node (lf 7046897705) (lf 837765193840148526) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 7674584203072756809742) (lf 13893197963) (lf 13893197963)) (lf 1728691)) (node (node (lf 5435957263) (lf 1144050653854679160) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 1080966172667183162) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107603027) (lf 972858889278570516) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 5972959257) (lf 1035941170838618140) (lf 5972959257) (lf 5972959257)) (node (lf 12416508055) (lf 9372081023002843512934) (lf 12416508055) (lf 12416508055)) (node (lf 16443580581) (lf 792721499508572192) (lf 16443580581) (lf 16443580581)) (lf 3277113)) (node (node (lf 88521357615255) (lf 9371783745845017919518) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548449) (lf 6493974566855176880140) (lf 1548449) (lf 1548449)) (node (lf 16175177933) (lf 846777889176649784) (lf 16175177933) (lf 16175177933)) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 95666571690012) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 8486484145493424947230) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 846753699920838668) (lf 13758931139) (lf 13758931139)) (node (lf 17114734831) (lf 7674737355146901635140) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812045835) (lf 981886982274367546) (lf 1812045835) (lf 1812045835)) (node (lf 12550774955) (lf 9371927869829187059758) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 5903633724897170210836) (lf 130306155323533) (lf 130306155323533)) (lf 13872496543863466164312)) (node (node (lf 1812111379) (lf 1035922479140667420) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 1080976068271833164) (lf 132503030849709) (lf 132503030849709)) (node (lf 14497136790) (lf 6789140491931134230550) (lf 14497136790) (lf 14497136790)) (lf 3293455)) (node (node (lf 120407194820755) (lf 1144046255204073500) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 138003474546720) (lf 34638710399003) (lf 34638710399003)) (node (lf 66528037642343) (lf 990899680899006496) (lf 66528037642343) (lf 66528037642343)) (lf 3342663))) (node (node (node (lf 1335443) (lf 927828389891653639) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 9150368781461153497132) (lf 11611218085) (lf 11611218085)) (node (lf 5973286983) (lf 6789068429939049660430) (lf 5973286983) (lf 5973286983)) (lf 16175194345)) (node (node (lf 81000834017446539126980612) (lf 1080977169192976462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 8486430114392524308532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405666967751) (lf 990879888884105236) (lf 131405666967751) (lf 131405666967751)) (lf 1007675)) (node (node (lf 83418980840614172431630340) (lf 918833285130780700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 9371981930616901648462) (lf 12148170915) (lf 12148170915)) (node (lf 1126020867820241098) (lf 6936696432321592819738) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3178785)) (node (node (lf 33537051025421) (lf 6862972508620426952734) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 138004280344680) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150666052579047833768) (lf 990895283120865316) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408225))) (node (node (node (lf 581639) (lf 837764097616855084) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 1144008871808499756) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 693632412101591054) (lf 15638077641) (lf 15638077641)) (lf 974947)) (node (node (lf 113810124955787) (lf 1144034161180262490) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 9372080995515052818484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595533) (lf 6936804515414115024916) (lf 132505178595533) (lf 132505178595533)) (lf 9335178535360133824700)) (node (node (lf 10671546515) (lf 1135009369000722460) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995749) (lf 1144050653250650196) (lf 103915996995749) (lf 103915996995749)) (node (lf 1040415) (lf 990906277566218266) (lf 1040415) (lf 1040415)) (lf 3522861)) (node (node (lf 2214846479) (lf 8855247890182446678046) (lf 2214846479) (lf 2214846479)) (node (lf 139100905971885) (lf 7674512144379207122956) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056363) (lf 7305757426680649449520) (lf 2056363) (lf 2056363)) (lf 3441009))) (node (node (node (lf 1187975) (lf 1116988374025961518) (lf 1187975) (lf 1187975)) (node (lf 15637749927) (lf 9150422825756193669166) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 7674593210272011567118) (lf 42336231399437) (lf 42336231399437)) (lf 8121131093)) (node (node (lf 3288604689) (lf 810734797835190300) (lf 3288604689) (lf 3288604689)) (node (lf 96218744414351) (lf 9298140900131284402234) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 990900779605344276) (lf 1728707) (lf 1728707)) (lf 3416479)) (node (node (lf 12416393367) (lf 1144027563506122780) (lf 12416393367) (lf 12416393367)) (node (lf 101167016493206) (lf 138003474382860) (lf 101167016493206) (lf 101167016493206)) (node (lf 134156258181284) (lf 6936804522011184791584) (lf 134156258181284) (lf 134156258181284)) (lf 3440955)) (node (node (lf 720663361889681550) (lf 8486421095098641645598) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1450145) (lf 7969714092754625363980) (lf 1450145) (lf 1450145)) (node (lf 1941677) (lf 120958627594296) (lf 1941677) (lf 1941677)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 131950455947292) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 9371927861033094037534) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8560136003903971360780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911055)) (node (node (lf 11476770955) (lf 1080966174210916410) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 9298239972726016966702) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 990874391325884436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712114393)) (node (node (lf 12013707411) (lf 810743593928343580) (lf 12013707411) (lf 12013707411)) (node (lf 11879686313) (lf 9371927886321861476428) (lf 11879686313) (lf 11879686313)) (node (lf 66526426865689) (lf 6936804516513626652694) (lf 66526426865689) (lf 66526426865689)) (lf 3293461)) (node (node (lf 120409073868947) (lf 6420241643651337650206) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 1130506872374657072) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66527500754985) (lf 1044956070567280672) (lf 66527500754985) (lf 66527500754985)) (lf 3457359))) (node (node (node (lf 1089541) (lf 1035914784640122910) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9297969755648862617644) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 7969660050658608447502) (lf 7047028805) (lf 7047028805)) (lf 132507057856721)) (node (node (lf 918813498284261508) (lf 1144027564110495822) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 9371873829932193398836) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 738671706910261268) (lf 131405532684431) (lf 131405532684431)) (lf 2056379)) (node (node (lf 98966046916740) (lf 1035926877187244060) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466515) (lf 9298276019115222040654) (lf 1466515) (lf 1466515)) (node (lf 1126020317460381850) (lf 990879889286758426) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195173)) (node (node (lf 33537050976269) (lf 8043564129339985739806) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 6493893502061884063756) (lf 68723570860061) (lf 68723570860061)) (node (lf 909355) (lf 6789194543922755797030) (lf 909355) (lf 909355)) (lf 3514795))) (node (node (node (lf 1630343) (lf 981879285692973100) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 9298276000423524368428) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 6493974567954688507918) (lf 6107537483) (lf 6107537483)) (lf 811059)) (node (node (lf 7600770206283894702214) (lf 1144040758250029158) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1433647) (lf 9371864826031473524794) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 990893083023835156) (lf 132505178579089) (lf 132505178579089)) (lf 2089213)) (node (node (lf 1677910037) (lf 981896874993221660) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 9150666044325327929434) (lf 103915996881045) (lf 103915996881045)) (node (lf 8523472927) (lf 6493992592248802672672) (lf 8523472927) (lf 8523472927)) (lf 3260721)) (node (node (lf 2080595991) (lf 7527109338470707314718) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705567) (lf 6936651388628737638412) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389533805) (lf 8560136023695180660784) (lf 8389533805) (lf 8389533805)) (lf 3359091))) (node (node (node (lf 1253509) (lf 837768495663366196) (lf 1253509) (lf 1253509)) (node (lf 12416589993) (lf 9371864819434403758126) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 990888684574605326) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7852433461)) (node (node (lf 10805715087) (lf 86867055984668) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 9298194943326812946490) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 6936669408524805292054) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 14563877013) (lf 136347495596060) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 138003474399246) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892455) (lf 990893083829141536) (lf 1892455) (lf 1892455)) (lf 3244351)) (node (node (lf 87421510402190) (lf 927828390294700062) (lf 87421510402190) (lf 87421510402190)) (node (lf 13356277955) (lf 738667308863750156) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 936852081955291196) (lf 1957999) (lf 1957999)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 783713205506916382) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 9371981904228622581790) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503794375) (lf 7969930265536739541004) (lf 15503794375) (lf 15503794375)) (lf 16040714415)) (node (node (lf 13624270987) (lf 927853682350473292) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7600896326860307644468) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7674539170375017906196) (lf 5436465227) (lf 5436465227)) (lf 16712016089)) (node (node (lf 14161207443) (lf 95663149137948) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 1080977167783460942) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711884953) (lf 7305757412386998288406) (lf 16711884953) (lf 16711884953)) (lf 3277079)) (node (node (lf 981886983952621714) (lf 7600833264370896437278) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 102816351084699) (lf 138003474743352) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789404841) (lf 7674638258362913259556) (lf 132506789404841) (lf 132506789404841)) (lf 3211609))) (node (node (node (lf 565253) (lf 1080950779503951879) (lf 565253) (lf 565253)) (node (lf 10847144907794660253702) (lf 9297996777246626889772) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 6789077437138304417806) (lf 13490512069) (lf 13490512069)) (lf 16175145137)) (node (node (lf 81604190059559036492267526) (lf 136348368306260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 1144013269855010868) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416656526) (lf 6494001592850987663380) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1711436586065756220)) (node (node (lf 1252013892092182534) (lf 1144013269854748700) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 31339638579221) (lf 1080983764853276756) (lf 31339638579221) (lf 31339638579221)) (node (lf 138553297944780) (lf 990888685379911706) (lf 138553297944780) (lf 138553297944780)) (lf 3162407)) (node (node (lf 1302559) (lf 9297942726354516951070) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 7674485122781442850828) (lf 68723570745373) (lf 68723570745373)) (node (lf 1958125) (lf 8560118003799113007142) (lf 1958125) (lf 1958125)) (lf 3457383))) (node (node (node (lf 598021) (lf 810743599364210734) (lf 598021) (lf 598021)) (node (lf 3825541157) (lf 8855247898978539700270) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 7674566188674247294990) (lf 14698520779) (lf 14698520779)) (lf 2007251)) (node (node (lf 1187857) (lf 1135039056553410672) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 9298086856935755857978) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823360118928) (lf 990895282047123476) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2072825)) (node (node (lf 2214797333) (lf 1135019264605519900) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 9372081016405773746266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973352481) (lf 990882088712699936) (lf 5973352481) (lf 5973352481)) (lf 3522869)) (node (node (lf 34636696838159) (lf 8486340030305348829214) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685090977) (lf 6936669403027247153164) (lf 12685090977) (lf 12685090977)) (node (lf 8389500973) (lf 7969930285327948841008) (lf 8389500973) (lf 8389500973)) (lf 3375481))) (node (node (node (lf 1384593) (lf 981883683739484212) (lf 1384593) (lf 1384593)) (node (lf 1400875) (lf 9298086850338686091310) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 882783596854099982) (lf 114912724082829) (lf 114912724082829)) (lf 2072821)) (node (node (lf 11879456909) (lf 1116979577059786780) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 9372026955618059157562) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 6125039690877872898070) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 1080983764853276700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405189058262794264) (lf 1130491477466808342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 108203214782563297027211302) (lf 990895282852429856) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178821)) (node (node (lf 2214830097) (lf 9150512888952648220702) (lf 2214830097) (lf 2214830097)) (node (lf 945866985711370435) (lf 6936768482219049484300) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 7584210991) (lf 7969930291925018607676) (lf 7584210991) (lf 7584210991)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 86870344318983) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1080950779504394270) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 6936804511016068513804) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523735087) (lf 972891874627551294) (lf 8523735087) (lf 8523735087))) (node (node (lf 7379454317793767374980) (lf 918836587491065914) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 1144009971320127534) (lf 3959775243) (lf 3959775243)) (node (lf 114912724033677) (lf 8560181040999756775438) (lf 114912724033677) (lf 114912724033677)) (lf 8523800679)) (node (node (lf 7674638256168252850316) (lf 918828887084204060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124826914795094032) (lf 9150512914241415659596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14497235142) (lf 7969714098252183502870) (lf 14497235142) (lf 14497235142)) (lf 3211535)) (node (node (lf 50031738740763) (lf 1144040757645852700) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515673) (lf 138003474497562) (lf 1515673) (lf 1515673)) (node (lf 130857454854310) (lf 972865486348337184) (lf 130857454854310) (lf 130857454854310)) (lf 3211591))) (node (node (node (lf 1204363) (lf 918821194328277022) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 9372062969021915398174) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 5903624714399380570126) (lf 1646665) (lf 1646665)) (lf 13577312605488510795824)) (node (node (lf 42334217805837) (lf 1144026464464650316) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124849165) (lf 9150503893848021368884) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 720657308400746516) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1024123)) (node (node (lf 46732801187861) (lf 1135002771930857500) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 8855473096552094679118) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 120956345892886) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391773)) (node (node (lf 33537319477275) (lf 9297933719155262193694) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126002723126591642) (lf 120960238510160) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16712016073) (lf 846766894060372004) (lf 16712016073) (lf 16712016073)) (lf 3490139))) (node (node (node (lf 122887) (lf 1144001175831429150) (lf 122887) (lf 122887)) (node (lf 11745419427) (lf 9298086849239174463532) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 990874390923231246) (lf 14564270277) (lf 14564270277)) (lf 958563)) (node (node (lf 113810124972175) (lf 1117012563281772634) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884109) (lf 9298239976024551850036) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 792714902438805524) (lf 62127843434573) (lf 62127843434573)) (lf 16980484317)) (node (node (lf 10268893331) (lf 1035930175722176540) (lf 10268893331) (lf 10268893331)) (node (lf 64324987297813) (lf 1135039055815114836) (lf 64324987297813) (lf 64324987297813)) (node (lf 745503) (lf 990895282449776666) (lf 745503) (lf 745503)) (lf 3391789)) (node (node (lf 34636831121431) (lf 810734799982854174) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685058221) (lf 6936642381429482881036) (lf 12685058221) (lf 12685058221)) (node (lf 1958091) (lf 8560118009296671146032) (lf 1958091) (lf 1958091)) (lf 3285391))) (node (node (node (lf 598041) (lf 981880385204600878) (lf 598041) (lf 598041)) (node (lf 11342766245) (lf 8043618181331607306286) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 6789149494732342476814) (lf 14698504387) (lf 14698504387)) (lf 137455329755314)) (node (node (lf 2214731789) (lf 1144052852743716988) (lf 2214731789) (lf 2214731789)) (node (lf 97318524510351) (lf 1144016568389894202) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933443) (lf 120956211675156) (lf 5704933443) (lf 5704933443)) (lf 3227907)) (node (node (lf 5973155865) (lf 1080977167783411740) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 9298276037806919712880) (lf 12013854871) (lf 12013854871)) (node (lf 15637979301) (lf 7674638256163890004000) (lf 15637979301) (lf 15637979301)) (lf 3309881)) (node (node (lf 88521357615247) (lf 7600977379558972555294) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416589985) (lf 6936696424625011425292) (lf 12416589985) (lf 12416589985)) (node (lf 16175177901) (lf 7674692312553558081592) (lf 16175177901) (lf 16175177901)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 102263507337244) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 8855419026968287068190) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 7674692288364302270476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194319) (lf 990910679236673616) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812062219) (lf 1035930177802911802) (lf 1812062219) (lf 1812062219)) (node (lf 11611234443) (lf 9150620984139798331438) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 6789077440436839301140) (lf 121509793800333) (lf 121509793800333)) (lf 13872496543863466164280)) (node (node (lf 1812127763) (lf 1116987273641295900) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 1117004865827668044) (lf 11879702697) (lf 11879702697)) (node (lf 14094483606) (lf 6936714444521079078934) (lf 14094483606) (lf 14094483606)) (lf 3178773)) (node (node (lf 102815008776331) (lf 1135043453861691420) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665770) (lf 1130531060557086752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454243913) (lf 990900780410650656) (lf 62129454243913) (lf 62129454243913)) (lf 3391821))) (node (node (node (lf 1597587) (lf 927828393717252126) (lf 1597587) (lf 1597587)) (node (lf 12148088997) (lf 9297942734051098345516) (lf 12148088997) (lf 12148088997)) (node (lf 7047028807) (lf 6936642382528994508814) (lf 7047028807) (lf 7047028807)) (lf 132507192074449)) (node (node (lf 112711552835723) (lf 1080977167783411719) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511147) (lf 8855364995867386429492) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 8560009907512451268628) (lf 114912858267791) (lf 114912858267791)) (lf 2072827)) (node (node (lf 810731505810817156) (lf 927840484519739420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 9150666037728258162766) (lf 12148170899) (lf 12148170899)) (node (lf 1126020867820241050) (lf 720660606935629850) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3211553)) (node (node (lf 18143888187405) (lf 7527055295275178770462) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 5460875833932270125068) (lf 68723570860085) (lf 68723570860085)) (node (lf 909421) (lf 936838887815757860) (lf 909421) (lf 909421)) (lf 3440993))) (node (node (node (lf 1171591) (lf 918828890909671468) (lf 1171591) (lf 1171591)) (node (lf 8486285992611741450374) (lf 9371927868729675431980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 990876589946519566) (lf 15638143177) (lf 15638143177)) (lf 974931)) (node (node (lf 113811198697611) (lf 1080990363332509798) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488486540) (lf 7600977394952135344186) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858316945) (lf 828743699457835028) (lf 114912858316945) (lf 114912858316945)) (lf 2089087)) (node (node (lf 10671546515) (lf 1144016568389681180) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 1144052852273938516) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523571279) (lf 990910675612794906) (lf 8523571279) (lf 8523571279)) (lf 3359023)) (node (node (lf 4228128799) (lf 9150395795362336374814) (lf 4228128799) (lf 4228128799)) (node (lf 1135011022429913260) (lf 990873291277369356) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1663147) (lf 7674692308155511570480) (lf 1663147) (lf 1663147)) (lf 3457393))) (node (node (node (lf 1253511) (lf 1116988373152940039) (lf 1253511) (lf 1253511)) (node (lf 11879653541) (lf 9297996778346138517550) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 990883187016384526) (lf 44535388872717) (lf 44535388872717)) (lf 8121131061)) (node (node (lf 5436088337) (lf 837756396002066460) (lf 5436088337) (lf 5436088337)) (node (lf 131403384938639) (lf 9371927876426256826426) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 990906277163565076) (lf 1728659) (lf 1728659)) (lf 3514795)) (node (node (lf 14563877015) (lf 119852807913500) (lf 14563877015) (lf 14563877015)) (node (lf 12349390998) (lf 1130488178395004942) (lf 12349390998) (lf 12349390998)) (node (lf 129757942939812) (lf 828750296527601696) (lf 129757942939812) (lf 129757942939812)) (lf 3473723)) (node (node (lf 87971601793174) (lf 8855355976573503766558) (lf 87971601793174) (lf 87971601793174)) (node (lf 103366442483872) (lf 990879888347234316) (lf 103366442483872) (lf 103366442483872)) (node (lf 16980484301) (lf 7969930289725995352120) (lf 16980484301) (lf 16980484301)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 138547391594524) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8855473070163815612446) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 936825693676224524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911023)) (node (node (lf 13624254603) (lf 1116994971095728186) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 9372026949020989390894) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 5903651739295679725588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905641238745)) (node (node (lf 14161191059) (lf 837765192095219740) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833321) (lf 9372026965513663807564) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901705) (lf 828744798969462806) (lf 8120901705) (lf 8120901705)) (lf 3162391)) (node (node (lf 120409073868939) (lf 6641602572536254922782) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124557991190806554) (lf 936845486160740400) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16175145191) (lf 6789194542823244169252) (lf 16175145191) (lf 16175145191)) (lf 3375445))) (node (node (node (lf 106501) (lf 1035914782559158279) (lf 106501) (lf 106501)) (node (lf 10846892702916925472774) (lf 9371756731943835041836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 990873291411587086) (lf 5973352521) (lf 5973352521)) (lf 16175177937)) (node (node (lf 7527046280383705464964) (lf 119855693643860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 981883680853753908) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 7674584206371291693076) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2072701)) (node (node (lf 98966248267908) (lf 1080962874132037660) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824099) (lf 9372062995410194464846) (lf 12550824099) (lf 12550824099)) (node (lf 139103053766861) (lf 990882088310046746) (lf 139103053766861) (lf 139103053766861)) (lf 3227941)) (node (node (lf 10478020867438799962132) (lf 8486285987109820284958) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33538661785629) (lf 6789041407241773760524) (lf 33538661785629) (lf 33538661785629)) (node (lf 811051) (lf 6936768496512700645414) (lf 811051) (lf 811051)) (lf 3539297))) (node (node (node (lf 139271) (lf 1080958477495304236) (lf 139271) (lf 139271)) (node (lf 3825541159) (lf 9372062976718496792620) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 6789122473134578204686) (lf 6107553867) (lf 6107553867)) (lf 679987)) (node (node (lf 7600842263877932630150) (lf 1117024657909678192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 8486430117691059191866) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080978823360118984) (lf 846758097967349780) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2089209)) (node (node (lf 2214797335) (lf 1035940071326973980) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 9298239996915272777818) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729169) (lf 6789140497428692369440) (lf 729169) (lf 729169)) (lf 3309873)) (node (node (lf 34636696870927) (lf 7600896314765679738910) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216607263) (lf 675616914080448524) (lf 69823216607263) (lf 69823216607263)) (node (lf 7584194637) (lf 120958090723376) (lf 7584194637) (lf 7584194637)) (lf 3391859))) (node (node (node (lf 1384581) (lf 918833288956182580) (lf 1384581) (lf 1384581)) (node (lf 15637815465) (lf 8486430111093989425198) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531337228) (lf 7674674275065304383502) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16980582645)) (node (node (lf 11879456911) (lf 981871586225405980) (lf 11879456911) (lf 11879456911)) (node (lf 1071953480082866318) (lf 9371981919621785370682) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12544308436063486623812) (lf 693636810148102166) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227913)) (node (node (lf 12416458905) (lf 138546787287068) (lf 12416458905) (lf 12416458905)) (node (lf 1405154423310975000) (lf 1130491477332590612) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 57731273252903) (lf 846764695037116448) (lf 57731273252903) (lf 57731273252903)) (lf 3277119)) (node (node (lf 1318945) (lf 8043708244528061857822) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 7674584201973245181964) (lf 14161584323) (lf 14161584323)) (node (lf 7584211047) (lf 120958896029756) (lf 7584211047) (lf 7584211047)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 810734797835190277) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 9150666011339979096094) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165251) (lf 990906276626694156) (lf 13893165251) (lf 13893165251)) (lf 1974385)) (node (node (lf 11476885643) (lf 112159112200268) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131661) (lf 8855274923874838855732) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 990876590349172756) (lf 5436465223) (lf 5436465223)) (lf 16712016057)) (node (node (lf 12013756563) (lf 981880382318559260) (lf 12013756563) (lf 12013756563)) (node (lf 16174686377) (lf 1117005965339295822) (lf 16174686377) (lf 16174686377)) (node (lf 136354006106264) (lf 7674692293861860409366) (lf 136354006106264) (lf 136354006106264)) (lf 3293463)) (node (node (lf 981886983952621706) (lf 8043555122140730982430) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1126003273486450858) (lf 936852083230507068) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 136904835915977) (lf 8560081973902582349860) (lf 136904835915977) (lf 136904835915977)) (lf 3293529))) (node (node (node (lf 1155205) (lf 1116979577932939294) (lf 1155205) (lf 1155205)) (node (lf 11342766243) (lf 9371783753541599313964) (lf 11342766243) (lf 11342766243)) (node (lf 14027399367) (lf 6936651389728249266190) (lf 14027399367) (lf 14027399367)) (lf 132506789224625)) (node (node (lf 81605370651179753903570950) (lf 138547391594580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 8855419039062914973748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416623758) (lf 6936723450620822208532) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711436586065690684)) (node (node (lf 1252017190694215686) (lf 918836583665713180) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 33538930286629) (lf 1117012562409111636) (lf 33538930286629) (lf 33538930286629)) (node (lf 138553297944780) (lf 990893083426488346) (lf 138553297944780) (lf 138553297944780)) (lf 3211559)) (node (node (lf 18144022454295) (lf 9371729702649489375262) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685107381) (lf 7969633027961332547596) (lf 12685107381) (lf 12685107381)) (node (lf 2056429) (lf 846767993571999782) (lf 2056429) (lf 2056429)) (lf 3359083))) (node (node (node (lf 204817) (lf 837765197128482862) (lf 204817) (lf 204817)) (node (lf 7046766629) (lf 9297969756748374245422) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 7969714093854136991758) (lf 13758980235) (lf 13758980235)) (lf 2007219)) (node (node (lf 1140973581) (lf 1144046255673950320) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994319) (lf 9371873833230728282170) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080978823360086160) (lf 8560136008302017871892) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2072817)) (node (node (lf 3825410069) (lf 1144026463994478620) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 9150666050922397696102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193519952724000) (lf 6494001599448057430048) (lf 193519952724000) (lf 193519952724000)) (lf 3178809)) (node (node (lf 2080563215) (lf 8855274911780210950174) (lf 2080563215) (lf 2080563215)) (node (lf 1548473) (lf 7674539165976971395084) (lf 1548473) (lf 1548473)) (node (lf 7315497005) (lf 990906279042613296) (lf 7315497005) (lf 7315497005)) (lf 3408249))) (node (node (node (lf 1646737) (lf 1080962875541815348) (lf 1646737) (lf 1646737)) (node (lf 3154485291) (lf 9371873826633658515502) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 120955809021966) (lf 112713566560397) (lf 112713566560397)) (lf 16980549813)) (node (node (lf 14026940557) (lf 1134993975837704220) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688749) (lf 9298276008120105762874) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564352199) (lf 6493974572352735019030) (lf 14564352199) (lf 14564352199)) (lf 3195149)) (node (node (lf 1269787) (lf 1117012562409111580) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 1130506870629826582) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 131407277777095) (lf 8560136014899087638560) (lf 131407277777095) (lf 131407277777095)) (lf 3195205)) (node (node (lf 10625473221738958618640) (lf 9298086841542593069086) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 792710504392294412) (lf 1613893) (lf 1613893)) (node (lf 8523735143) (lf 990906279847919676) (lf 8523735143) (lf 8523735143)) (lf 3408255))))) (node (node (node (node (node (lf 90119) (lf 86870344319004) (lf 90119) (lf 90119)) (node (lf 2617548835) (lf 1134993975838146590) (lf 2617548835) (lf 2617548835)) (node (lf 11953868501719538221060) (lf 7674674273965792755724) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449731119) (lf 120960238354494) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 927843786745823290) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 8855419035764380090414) (lf 11745468587) (lf 11745468587)) (node (lf 130306960662733) (lf 7969930266636251168782) (lf 130306960662733) (lf 130306960662733)) (lf 2039929)) (node (node (lf 1204243) (lf 927836086473162780) (lf 1204243) (lf 1204243)) (node (lf 11216124826914660876304) (lf 9371873843126332932172) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14497235094) (lf 990879889018322966) (lf 14497235094) (lf 14497235094)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 1117024657037197340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2039993) (lf 1130504672277626912) (lf 2039993) (lf 2039993)) (node (lf 130857387475110) (lf 120957016981536) (lf 130857387475110) (lf 130857387475110)) (lf 3227975))) (node (node (node (lf 1335435) (lf 927828389891653637) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 9372080983420424912926) (lf 12148056227) (lf 12148056227)) (node (lf 4899528773) (lf 6124985643284297842702) (lf 4899528773) (lf 4899528773)) (lf 13577312605488242360368)) (node (node (lf 80999653353768227677749252) (lf 981897977390645326) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 9371864822732938641460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300615) (lf 7674566191972782178324) (lf 114912858300615) (lf 114912858300615)) (lf 1040507)) (node (node (lf 83417800140907063963435012) (lf 1144009971319816220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 9150621001731984375886) (lf 1482931) (lf 1482931)) (node (lf 121510733439131) (lf 990906277297782806) (lf 121510733439131) (lf 121510733439131)) (lf 3490077)) (node (node (lf 15944730714125) (lf 9371720695450234617886) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 120960238706768) (lf 1548349) (lf 1548349)) (node (lf 16712016041) (lf 7674692301558441803812) (lf 16712016041) (lf 16712016041)) (lf 3539291))) (node (node (node (lf 188423) (lf 783720902088310828) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 9371873825534146887724) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 8559964868217642598414) (lf 15638012101) (lf 15638012101)) (lf 958547)) (node (node (lf 113811198713999) (lf 1135026961791287386) (lf 113811198713999) (lf 113811198713999)) (node (lf 6936768500368374268044) (lf 9372026952319524274228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965263) (lf 7674638249566820237332) (lf 7583965263) (lf 7583965263)) (lf 16980484285)) (node (node (lf 10671562903) (lf 1080966172666970140) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 1144046255204073556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1040463) (lf 120956614328346) (lf 1040463) (lf 1040463)) (lf 3457325)) (node (node (lf 2214846487) (lf 8043591150937750011934) (lf 2214846487) (lf 2214846487)) (node (lf 16980091061) (lf 666609714825691148) (lf 16980091061) (lf 16980091061)) (node (lf 1958059) (lf 846773491130138672) (lf 1958059) (lf 1958059)) (lf 3375473))) (node (node (node (lf 598057) (lf 1035923580733145134) (lf 598057) (lf 598057)) (node (lf 11879653543) (lf 8486340039101441851438) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 6936723447322287325198) (lf 14698504331) (lf 14698504331)) (lf 2007157)) (node (node (lf 3288473613) (lf 774706000279355420) (lf 3288473613) (lf 3288473613)) (node (lf 97318524477583) (lf 8486484160886587736122) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 7674728321559367811092) (lf 5704933395) (lf 5704933395)) (lf 3260675)) (node (node (lf 10268893333) (lf 1117005965339246620) (lf 10268893333) (lf 10268893333)) (node (lf 12349489318) (lf 9372063014101892137072) (lf 12349489318) (lf 12349489318)) (node (lf 16443285669) (lf 7969786161343779700768) (lf 16443285669) (lf 16443285669)) (lf 3359035)) (node (node (lf 88521357582479) (lf 918821191039942686) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515697) (lf 720652910354235404) (lf 1515697) (lf 1515697)) (node (lf 2072813) (lf 7969840217733447778360) (lf 2072813) (lf 2072813)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 5637373959) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 9150566932148176764958) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 7969840193544191967244) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 1044956073788506192) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 1035930177937129530) (lf 9597722763) (lf 9597722763)) (node (lf 11745452195) (lf 9371981913024715604014) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 6936651393026784149524) (lf 130305886822541) (lf 130305886822541)) (lf 13872496543863466033208)) (node (node (lf 10134659219) (lf 1135001672419213340) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 1135019264605585484) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 6936723451720333836310) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 120407194820747) (lf 1144050653250650140) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178124558541550665754) (lf 936838889090973732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454243881) (lf 990906277968871456) (lf 62129454243881) (lf 62129454243881)) (lf 3457357))) (node (node (node (lf 1597603) (lf 86870344761374) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 6862999537914772619308) (lf 12148121765) (lf 12148121765)) (node (lf 5436416069) (lf 666610814337318926) (lf 5436416069) (lf 5436416069)) (lf 16175194321)) (node (node (lf 112711552868493) (lf 1135020364721520718) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 9150512901047276126260) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 6493992585651732906004) (lf 131405666967695) (lf 131405666967695)) (lf 2089211)) (node (node (lf 83572884127876) (lf 98961684070428) (lf 83572884127876) (lf 83572884127876)) (node (lf 1532083) (lf 9298239990318203011150) (lf 1532083) (lf 1532083)) (node (lf 1126020867820175514) (lf 7674566195271317061658) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3244321)) (node (node (lf 33537319477269) (lf 7600842271570151194654) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 5903597691702104670220) (lf 33539064438813) (lf 33539064438813)) (node (lf 893003) (lf 7969930278730879074340) (lf 893003) (lf 893003)) (lf 3473761))) (node (node (node (lf 1237127) (lf 927836090164428844) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 9150666019036560490540) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 6051252710184853962766) (lf 1663051) (lf 1663051)) (lf 974899)) (node (node (lf 113811198828687) (lf 1080990363466727526) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 918836584202731578) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 7674674278363839266836) (lf 132505178595473) (lf 132505178595473)) (lf 14093884496544902529086)) (node (node (lf 1237139) (lf 927853678659469340) (lf 1237139) (lf 1237139)) (node (lf 103916265447573) (lf 8855473103149164445786) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107553823) (lf 1044956070164627482) (lf 6107553823) (lf 6107553823)) (lf 3211569)) (node (node (lf 17044242358287) (lf 9297969747952281223198) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576082975) (lf 8559955859918876213260) (lf 34638576082975) (lf 34638576082975)) (node (lf 1126030764565676202) (lf 7969840213335401267248) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3482023))) (node (node (node (lf 1384583) (lf 1135002772535476270) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 9371783754641110941742) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 6936768483318561112078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8389566549)) (node (node (lf 5436219409) (lf 918821190502694940) (lf 5436219409) (lf 5436219409)) (node (lf 792729753094504590) (lf 8855473085556978401338) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698569923) (lf 1044956069761974292) (lf 14698569923) (lf 14698569923)) (lf 3383707)) (node (node (lf 10805780629) (lf 126450682986524) (lf 10805780629) (lf 10805780629)) (node (lf 11946737814) (lf 1130491476929937422) (lf 11946737814) (lf 11946737814)) (node (lf 134155989450916) (lf 7674674284960909033504) (lf 134155989450916) (lf 134155989450916)) (lf 3506491)) (node (node (lf 87971601793166) (lf 9150503881753393463326) (lf 87971601793166) (lf 87971601793166)) (node (lf 1597507) (lf 8560009903114404757516) (lf 1597507) (lf 1597507)) (node (lf 16980484269) (lf 990906279579484216) (lf 16980484269) (lf 16980484269)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 801734203301724323) (lf 9150620975343705309214) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13490512067) (lf 120955674804236) (lf 13490512067) (lf 13490512067)) (lf 17114718415)) (node (node (lf 10403045515) (lf 1135009369605242938) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 9298276001523035996206) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 6936669407425293664276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641238713)) (node (node (lf 10403111059) (lf 918829986595848220) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 9372062994310682837068) (lf 11879686289) (lf 11879686289)) (node (lf 12691900403601361141784) (lf 846759197478977558) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3211543)) (node (node (lf 837756402512576650) (lf 6862963501421172195358) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 936845487771353136) (lf 103916399648923) (lf 103916399648923)) (node (lf 16712016103) (lf 6936768495413189017636) (lf 16712016103) (lf 16712016103)) (lf 3424597))) (node (node (node (lf 172037) (lf 1080950779503951877) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 8855274919476792344620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 5682272792713718054926) (lf 7047094345) (lf 7047094345)) (lf 16175177905)) (node (node (lf 918828891447050372) (lf 126452763508820) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511141) (lf 1080962874132299828) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 990882087907393556) (lf 936862535504150670) (lf 936862535504150670)) (lf 1711436586065756268)) (node (node (lf 10256524826167014998022) (lf 1116991671687872540) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 9372081009808703979598) (lf 12550824083) (lf 12550824083)) (node (lf 14832845004) (lf 990883187821690906) (lf 14832845004) (lf 14832845004)) (lf 3260709)) (node (node (lf 10478020867438799962124) (lf 8855220868584682405918) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570810925) (lf 639588117061419020) (lf 68723570810925) (lf 68723570810925)) (node (lf 614443) (lf 990888686185218086) (lf 614443) (lf 614443)) (lf 3359079))) (node (node (node (lf 204807) (lf 1135001673023848492) (lf 204807) (lf 204807)) (node (lf 7046766631) (lf 9372080991117006307372) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 6936696425724523053070) (lf 13893214411) (lf 13893214411)) (lf 111830139851395718072385586)) (node (node (lf 7600842271574581174406) (lf 1117024658043895920) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189349391) (lf 8855364999165921312826) (lf 26941189349391) (lf 26941189349391)) (node (lf 941365585509941392) (lf 7674692292762348781588) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089201)) (node (node (lf 3825410071) (lf 1080976068271767580) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 9372026973210245202010) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729121) (lf 6936714450018637217824) (lf 729121) (lf 729121)) (lf 3375413)) (node (node (lf 2080595983) (lf 837756397747126302) (lf 2080595983) (lf 2080595983)) (node (lf 1432179320012783646) (lf 990874390789013516) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 7584194605) (lf 7674728336952530599984) (lf 7584194605) (lf 7584194605)) (lf 3424627))) (node (node (node (lf 1646725) (lf 927840488210939956) (lf 1646725) (lf 1646725)) (node (lf 15637881001) (lf 8855364992568851546158) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082885) (lf 846754799432466446) (lf 114912724082885) (lf 114912724082885)) (lf 2040053)) (node (node (lf 14026940559) (lf 1035914782559158300) (lf 14026940559) (lf 14026940559)) (node (lf 1071953480082833550) (lf 9150666026733141884986) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544182333624451366932) (lf 990876590483390486) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3260681)) (node (node (lf 14563942553) (lf 139646433132572) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262892568) (lf 936830092997951508) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 108203214782563847118798918) (lf 7674692299359418548256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 2214846493) (lf 8486430102297896402974) (lf 2214846493) (lf 2214846493)) (node (lf 13624729795) (lf 990882087370522636) (lf 13624729795) (lf 13624729795)) (node (lf 8523751535) (lf 7674728343549600366652) (lf 8523751535) (lf 8523751535)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 810734803271188510) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 9298239963929923944478) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503777987) (lf 990910674673270796) (lf 15503777987) (lf 15503777987)) (lf 62129454063665)) (node (node (lf 13624369291) (lf 1080976069681348684) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350181) (lf 9297996781644673400884) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 6051252713483388846100) (lf 44535523106831) (lf 44535523106831)) (lf 16711884985)) (node (node (lf 14161240211) (lf 1035923578652311580) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 1144027563506171982) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 7969840199041750106134) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 981886983751221386) (lf 8486276979910565527582) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126003273486450842) (lf 138003474776124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904835915945) (lf 828752495550857252) (lf 136904835915945) (lf 136904835915945)) (lf 3359067))) (node (node (node (lf 1220741) (lf 1134993976442454046) (lf 1220741) (lf 1220741)) (node (lf 127004935774371) (lf 918828887621337132) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 675618013592076302) (lf 14564270279) (lf 14564270279)) (lf 16174948529)) (node (node (lf 81605370723237347941498886) (lf 139646903238740) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 9371927873127721943092) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 747678906165018644) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 14020088513050675347516)) (node (node (lf 1252017190627065862) (lf 927843783054671900) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 33538930286613) (lf 1135026961187029076) (lf 33538930286613) (lf 33538930286613)) (node (lf 16913244364) (lf 846761396502233114) (lf 16913244364) (lf 16913244364)) (lf 3227943)) (node (node (lf 18144022454287) (lf 6862999530218191224862) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107373) (lf 990869992742436876) (lf 12685107373) (lf 12685107373)) (node (lf 1941707) (lf 120957419634726) (lf 1941707) (lf 1941707)) (lf 3391851))) (node (node (node (lf 335889) (lf 918829990421299246) (lf 335889) (lf 335889)) (node (lf 3825606697) (lf 9371756733043346669614) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 990879888481452046) (lf 13893198019) (lf 13893198019)) (lf 2056403)) (node (node (lf 2214731791) (lf 1135043454465704056) (lf 2214731791) (lf 2214731791)) (node (lf 34637770743823) (lf 981886979388637242) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080978823225868432) (lf 891794094777942036) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2040049)) (node (node (lf 5972893717) (lf 113255335444508) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 9372026979807314968678) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 843875) (lf 747685503234785312) (lf 843875) (lf 843875)) (lf 3211577)) (node (node (lf 4228112407) (lf 9150422816960100646942) (lf 4228112407) (lf 4228112407)) (node (lf 12685025441) (lf 7969687071156861091852) (lf 12685025441) (lf 12685025441)) (node (lf 1974509) (lf 990910677089189936) (lf 1974509) (lf 1974509)) (lf 3424633))) (node (node (node (lf 1384601) (lf 1116991672560844852) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 981880382318870574) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 7305793436785970806798) (lf 121509793849485) (lf 121509793849485)) (lf 2007221)) (node (node (lf 11879587985) (lf 1144001175226662940) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 9372062984415078187066) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564352151) (lf 6789122477532624715798) (lf 14564352151) (lf 14564352151)) (lf 3244301)) (node (node (lf 32437673631771) (lf 1135026961187029020) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515701) (lf 138003474464790) (lf 1515701) (lf 1515701)) (node (lf 131407277777063) (lf 882793492458749984) (lf 131407277777063) (lf 131407277777063)) (lf 3260741)) (node (node (lf 10805829785) (lf 9371873817837565493278) (lf 10805829785) (lf 10805829785)) (node (lf 46734143692867) (lf 7674638245168773726220) (lf 46734143692867) (lf 46734143692867)) (node (lf 7449927759) (lf 8560226102284798001212) (lf 7449927759) (lf 7449927759)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p27389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b2299c6b10a6514ae358852a8a631ac42984e3d8a6a38f205bc03d016d02ce01e80b2826700fc099412f807e04ba06ac04d01a9036602680d89c3700fc70d40d7809a035a068c04d01a1034e02680d2816b00f405a40b9807a02e2098c03f026104d601f813484630104118440d808610321cec6b307390e7e359839e87431acc1d04e2f8d4a38ba365c6ad0d953cf60268f3c9e37177c78d4f4581a2026404d85ce9e870a5c14a86651e8313ac27680309e7f17f42bc4f3d81ee12a479e43f787ee108a79ec09b01a53cee1978ed09e73152c2a18a1087f30fe4029850a87f3142c28383f90845305e60b8ce5035a361a79bc43f088a0fea79ac1a1035a2f82799c60d08ae12ea793cf0d0056045c126836e8ee31dc43bc8f268ddf1a943774f2d85023bce1e88f2c8fdb157477987ec9e6300f402083a71e5e3c2443983b710953cbe18c82d09e5b1814744c6a51d111ae635286b89e570c6414582ca8e8f1f3c3a346bb8d4a1aea712c2811c490ab615685ce9d131ae43fcce890ff11e4e3e787929e531d9c5f281a71a551d9e0d081ad17b51bbe37787669e4f200c7634f25835a205278cc6791e313c8e62a834118493c6601f8041064e3c623a6c7fb0e993c4678880689e430e1c1b34f1f8c12161278ec32f06cd3c6e33b85a10ad13c661c3835a9e2f17f42bb46f58fb21bd40344f158a0207c238ac7e70e293c2e0ba8f0a8fab1fbc3ea86568e5f1cbc38c479b8f361c3e3f4870e9e2728d41d68a3c9e231bf4379470b8eaa1ea43854139821204e2787c7610ea13c36027805106dd1f5e3f087d70cad1c0e3f387028e5f1f6439746fd8fd21bf21b5c15106d53c2e07f80849e130ec41d688489e0f040404247958f2a13e2782c069043e0f9437947358fb21cd20cec0f70109066e0ce802503353c0e1858f018c1e0bd277fc337066a117277ec7710ef21e9a719c6ab030638ca77dc7790ee13be618482f48f771f3c3dd47f98ff21d9c367c6a70d9e193c1c64ef7919a1faa77ac62305f60bc2779c7ef0f553bc607a80d29d730a4475c4eef852238ae35983c11c5539462ee80a51ca13a4e1978e929ddb132c25c4eeb888e0212774c7310def1bdc0344ee78e5e1d863ec87608f3b1e743b2c7a90ec91f063e085b89dcb17942308eca9d7f1acc3318335066e3afc29946eb8dd61fb2771c4c50c493b861978ea28ddf1bbc3f586b89dbf0a442e74e4f819e12ea3cfc7fb0f3d0e8e359819508ce393c3598297032a0e8a76ec07d0102080a3d8c4211c211bb637687b09c471acc7114edb822e066276cc297031a3ae270ec6b31c390e9635983a49daf05440f64ed58b8e3b4e35986d09d431acc7504ed182a20dba767c5d90d6d3b360a8850a9d9718342e74ec988c6117c01846b78d4e1adc74f8ec78d4e1a142fe86ce8af7157c2bd4ec58c2610842c34ab98cde2ae2761c26b04ca15aa3dec6ef0f7a16e235fc6bf0b721fac3fd87bc8f4b1bb43d24ec1813e064c75fc46500613af61458e2c88bb117422c80309d7700b40cc4eb98d660cbc1d2478f8f9e1e3a75bc6231d6b1fb43f787c89d67385c3e34e978bae3a5c311874d0ff61f1a735c5f11cd53ac62fb8eaf8d4e1b3a756c5e90b9d3aae33d85e70ad53aa60678ea785220bd2752c2fd0c493a8e0a883689d43064470c4e9f9d121fe274ec3691d37198c2864e99865e0f0474947b98fc21ee2171c28105c53a5e13e82fd05c51efe3df85b89d2b16e43d187cf0f813a4e2e385c307393a462e98e8f8d4a1ada746c4e902a21432745c79f1d131fec3f54e87870e1a8a37bc7c50ded3a16199866502360da21afc3f308450d561aa865d06bd3a0e274852c9d0303940fe4e7f822a044c3324e7d86520e7273dc32706d104b601f8327066604b273cc03f0cf204d273bc6630a0939d610582311ce719fc1ac4e719b0210b46c44e6f84ce09941644e6d84220a62735c6b30516173a734c61308ae173a6a8c25304b23542161c03d0586122c05a4e6780a209a40424e65822204b2731c25f06e9398608881710259397e14385f11cbb116c2e74e5b8c72137a72ac05308820212725c2bf01611cce05880b30be20b22058c03d01610f963f48732801f0f941ed8dc68003003c003800100d2104437887838fce1e0a719c3930caa1492710c44b0109386e087813296bf1ac47194b4f8c3612fa467c18b031e00c2466c7fb0ecd136e7258b4f0d62388450a8b5f119e233470d818b031e395426d8e150a4e0544283850d087e107401883310cca0da434c8e59870a147270ac6b11c29395e0f4836e9cab118426dc5471649135626a807d09b5394e0a881f29ca3130c22884729c9f198c2994e139c2614ca70dc6b10a8e386c5924e4d8d660a2c1df83a09c97150c5af4e278bba389a724c5ef07920b32723c4e3024a13e2722c1510a0d390e194835c9c831c643ec87069c7f1ac422d85309c7b1ab42f6845b0d96196c2984e3b8d4e0f4c0bf83af04fe0e4271cc32f0cc938de20580309c6b1ac42748e3388c214aa718c6b11c3538be33885db076e1ae2716c6b31c570cbc1ce4e298ffa1da63f787689c4f02941554e25864a0e32711c32f05220e72710c54b16bd387e22385aa9c3b0cbc1cf4e1b88c2386627485328f7f1fbc3df4e178ff61fe270ac4e90a55384e27784f10061384630a824b0b0d) (ReplayFast.packedGroup 6 0x2a437e87049fc3049c7f0813688ef11dc206472185a60352036c079084a01b439084d71b0610a42178d811afe0fcc206406da03235fc0368d5f9b0611de2408d8680db11dc22b90191afe146c036807300fe10945c48429086e36046c484fd07e610842b085e90b5619943068f330b9e026410a8483866600c223bd0191afe05b46818173194a04240bc8d6d00ca019c21284771b0610a421b8d811b120d7c2c085651abe356410383410276088439c871c88ef40646bf817902da01e421284770906137431c8e7107e60d7c80b86090b0a0da4108806d00e601fc32e856b06660c9c018828d0461406628d807900fe10942198427085e36246c08d832032406e31c84dca033108426585aa8e43109480c87211cb6360a390c425085210bc3908d80a03310946c48e7108661c8620e840d1afd1c6604480be830f04340c381370e321c8280bc4251712137426b85e30b9e18b430484231ce1405604780f101a51b3e70b88cd0d9d404e75790119c520e32807c093201b03f4059500b88c214ca804ceb71d1d401e0e181551ffa04347fdcffb0e0d3bae0218eea80271bdc034871b0eaa04ec0098410a00b13a42835003998632c41508bc4a0031e043464dfb9bf615646bc4fff8b5a3aba7fec08d0179376621a842f1bb13fee38c81369ff318141408e889fef3fd4564867316953fd6335866d15753fce7aa86ba9fe33d042834fef8cc6141a7f6c207043938e63598e389fd705cc09a4fe985160e827f3c2a106913f9607c80b89fc7184c12485869fc31c3c38b4fdf812206627eec09703313f6e09283469fb30cbc1b44fd7878238727eac6690d753f4e1dd8fd18cde3d1a7e7cf4307393f36125836e9f971f7c126802703313d161c08f449f9301e40974fc78c2610842c14fc5824a262a7e1c3ad0f853d161938f449f831a442c14fbf877e3de27dec66f0d753eee198824c9f7316c41c94fb7850e0b327dac28705e93ece33f86649f630a1c2e74faf830a0e4a7d6c3e906d13eae1cb86649f533b242e747618ea21d841be4f498cfe3d227d3c2cf091a15c27b7c6131edd3e9630c86d09f47176c7474fa18ce219bc55b4f618ce23d827cfc22f0ad53e7614b83a09f370a4473e4f9987723e5e33886ba8caf195c3f54ee99dd207f27cac08300fe14727c9c6691e2d3e462e682cc9f1f3e3c56283ab15f13e3e1dc83b315393e3603d807f04053e2e03c84de9f1305fc1c7432986520d627a9cf530da13e1e16085ce9f0b0ee47b54f83845e3e062f585709eff01e428e4f7d84fe0e427bdc61b0b9d3de6145839c9eef0ca4332433b8efa1e043eb84f906761a3a7bac09901b13dce1458e7c9ee3024c0584f6f884212d27b6c6130cb610842c186950a0939f61de8e7c87eb0fd42064f6b824a06d274fce9f0d713da630a8582841f083c1184f678d723bdc1c74f658df610127b1c40f09693d861dc86b89ebf19bc78b4f5d88061ddc0344f5b8d163d663c487da9e57179c7954f57812e03427aac6eb0fb938ce2288e329ea7171c1d04f5185220e727a7c325071d3d3604b80d89e971bcc3a183049e9308bc1ab4e8b9d161ae27a3c5db0d713d1633c83589e7f04ec797c7150dcd3cae33d85689e4f025c069430f822e065a186c30f061a0212790c32507293c5e2ec8e8e9e1703dc06b4e978202080a73ac589081e15da719c6a505020ecc35f4e25862e0c4c0424e138cd6144434547fb8de61d0c18347ef85020e523f4c2750b551f9e07a80d6896f171425b47e1809a3d123efc3331e4d1f662298e328fa70bf474b47cf8d62384a3e6c0411ce91cce01e87328f8b157c79f4767835e1d9a3e1c6ab1c4904e602381388f83157c78b47b78bca3cba3d9c5e51e5509ce1398f0a8f530cbc79043918d560e42093c037024d15de2af8576843f00e410f42218072088210ec0390439101601d8404880700ec20144078076101a055c0350155029e01a80a6815300d4054413b808e04ea09fc047027d04f6023813c826f011c09b412b806e04aa05dc045017502fe02280be817b011405e40c1808a030211bc049046d08e60248238846b012411a440980761022111c039044508ee024823a825300dc09444138096104a20ac04b0829104602584108af3157c2bc47458fde1d12392c7ef0e491e363f7878c8caf1fec32b47898ff61eda00bc7c5002d1dfe3e2877e8e831f143a047378f8a1cda380c7c50e011d4e3e287528e131f1438447878f8a1e22372c7d90dc91cfe3ec873e8e331f6438c47798fb21e1a3adc7790eb51d2e3bc874a8e531de439447998f661e623c8c7b30f211c9e3d987268f2f1f3c3e0478b8f9e1f323c0c7e10fbd1d663f087588efb1f843cb47778eee1e023aac7770f151d0e3d487548e771ea43a147398f521ce2371c7e90dc51bee3f4877c8df31f9c39d46578fa6195a2dcc7c30b7101a637d80688de71be403446f18de601a2373c6f100d1005e37380168dd31ba400b46e58dca005a371c6e3002d0e36355838c872b1aac1ca438f8d560e3a1c9c6ab07251af635286bc8a4b1aa429243f780a60fda778c04d1de13cce2658f329e070a1c781435f80a60d7a754c61b1d5138663588e189d071ac47414e7d8d6639f2730c03f1cc1399601f8e64858703f4161424d80a20932211c05308451b4635786d08a5f1ac4297452d8d62)) (q (ReplayFast.packedGroup 6 0x94015801b004609746e98f410cca15846e4867b020e45a46888063230204ea8c5d169004a008c00d802b1e8214328c4c1a722b146162b28dc88acf0ccc8b48d1100c6041c5c984ed0cca19dc33d85671b9204ec8c29187a1ee14328c2cb930cca46068c08dcea3070fa46b051819ba21c5c37d806706a2330c279840922ff11a429f517d8aae35828bdc1a717f603e48bcc48d016545d68ba8bfaa2d32e4c8bc8dc106c636d412b825122d145e65c9825b04c645a66cb91691ba545de011801b08863c1a8bac46922e703e40595171834235828b7c0d318dd45b6234846d22d702cc5fd51698ac6419a8b3c1c3037e344408b8d38a2cb13cc8b1c40d1b9145861f9843b0819457e24284d6a2bb03a423680a8a2b71a248ab5159811602a28abc3e91b8145562148410a2a7055c1319151826e0dec8a7c7650e39453604480dd01793b9e0fe8ee706f5452e5c981bb038641946375149811e03c40595147893212b46e583f1082121064228841010944560889114a07b012c81e51458036008c0425143803200840424e799cf204ba8a0ce7f025d44fe03c807d0a3944f602381531e7d39e673c8e7ea27712342064f5d80960fc47ae4e5b8896396a89cc1c721c944de1599054a0a3056c8284093812602542e750c984ca432289ac49f017944ce0e78ffca20b00dc8825131806e057c21a9104a25f079c832441387e215d4209512d811211b4055512b91e223d42a688fea25303c40585127807a03e404244a9895212bc2e750338892137a1e5c3cb2065449625884b30b9d448e17282e90b9d12f6212807d0ef612f423480b2a243042c1a08126a23f0a84055511d8092446e37991198eca0dd288bc25b06e944560b9812ea22709441038220800b1e1c37b8005082138860818e20a2230b9c126802701a9443e22584d908d21012886c03b08621bda5e0c44320450d461a881708ecf1d9c5e081a51789442e47f88ed07a223a2884c33f02ba049a883c15302710046008821ca20b1bdc3888128a20703c404780d0a1d743ac0fe5101808200f416750ff804a04ba3b1c6f70d121d8a87ec1730a390d661ac816706d10ae615c83ec82cf059c087812e8ec71d8c1bc422980fe08a409a50fb891202ca87cc08f01a943de0bc90f5887e1472879c16f026943c60da90ef8e4e1dba876c111026543ae3958715026d43a601280b2a1cf12b421150e582aa04da871c77f0e35438607587faa1bf031425d50dd9012202c042417182e204d286dc24104f1436622180fd090a137a1c7c7fd0ed20e3a824c0fd2091435e133824ca1ab112c31e810309b9434e33d86caa1a317dc3408eae9f3f19fc7cf479d86f61e7428b4e638de61d9473150cf8bd615a2866c4610975432e2818664a193082c11850c781f602c2862c2e11b69430e19a8295073943062b882710ad142fe2f4840b0ae142f62f882cea17705cc7324fc19f82199285cc0f31ead42de2a3854b135d42d6027804d03e542ce0c88ebf032242c41d24ebf8cc63afa858c5cd052a0a5c3e750af88b614aa855c60b1da5428e7de891aa1271b744925091a1264244274891ca123428c84890ab124d42b67478f559eaa1a2a849d091124e424c48e86d12157185c2a08918a15315dc345840f0a1e1412853d07f0c4142963698924a14742447698926a143103c26084b4a1371e243f55093865e426c8498532a13f1fcc3c58620a1374244493909b1232427630b86d0a13706442a488e89d7f14cc2338ebea13313a428250978842141284acea10322424e2e683a4a123150c2a3854b123a246447484e92109423e1248030a11b1ffc3c0868aa117116c70c508985160efc71650878cfe08bc1e28356a10b064480550838dba2482840cf590aed41fe3c087caa0fb165c351507b8d5e40a283cc27f071941de2c482fb0c45400680087fea0eb16247435073870239ea838c671075a1ae27cfc5eb1f3d41be3378e8e8237135426f80f7097d046608c811b0d2b1a54332506d805600940a28ff0a0d739fc82f506985c208d2833c11b02321992832c08f01e202c4059901501a2410e22b861b20851de607180a90dfe1de424f8410a0c71854178506189e6042409544918b761714249447f892211fc2e7505f82de04ba82ec2ed2085416e2ba8236a0b315d411c5057806a03a43734eeb82ea03cc77550558896137c319862d0b9d414e0d68128a0a3042c0d08128a09f19fc2b844bd89e60fc420144b7896e12f2826c6110da1412e08184dea093122426f504781fa1372822c5bb0b8a1252821c5f11f613c1601c858d1e094106041807b09b940fe35085aaa013174c804503d885a1bd281dc32706cd40e60a88e9b1da140de30a824b0b0940d62df85cd059140ce2f790198cfa1b2a738c47b0916173a02fc15f021204ea02ec05d00be1a241bc4d89823a02441cb819e80db10940368d891ce210dc21990191b0540c60ee8d02a05f109428e502d823a1992815c6130b0940a61938664a04f1a8428e5025822204ba23bc3650cc901b623b8d8500da109434d851ca04712042064d818216069c0944477886235fc2158d8107e610d46c1842508ed4086211859509b9407e04880b29abf02740cc406d80da36142188d7f085636041f98425081a01b46c284311afe10d46af501d8e2a04ea80ccd7f07e611da80bc089017a) (ReplayFast.packedGroup 6 0x330c083802d0ef204a4388877f0d3a11a434a8dc90862102234eccc300be2a9408c802d0ef243a4031810701b603f48988dcc893f046402f80691b2e330c016849f0d3a373c3bcc4f31b923744223913a8d3b1a1c03181071cb1127e034805f0d3a330c6cb8dc106aa0d0449741199986017c5528bfb0232403424f8dcf02be1de40318107084a112c8c291048ef32fec08c805f020e330c806849f1b9e057c094870d0e2a1de48a28145027634423bcc10702be04a43888aa500c6036c88685611b91127e5528063020e008c00d844d0ac237243bc8d1102a604a43868715205a021406d9105085e37343bb849ea05b054c8cb4779889a2a9403181070046006c0b6808501b61de48828427204314046e54779822e34e4045801b089a008c0b6808500ca056c6b08777232a03cc6e68c6f0a02372c1f88778a01b330c5c9900d02a6419c688500d97f6008c00d900d01b603940748d611b9a112c3bb8085201f008c00d906ca01b2fec08c805f020e330c5528063005a4414212900d08d2403c2189162a01f330c02f8bfb023240342348aa5020e018c882842502521c3438a802d1b9e458c2128b93085e37343bb90671ac2464c688500d820e04a43888701172602a40458d391dd7047c8164119954a017c0348d97198600dc0318107004600b408c8dcf02be13cc6e48dd1088e103423484811b9a03a421a86f70de21c4437e812701520d040448dc118de3bac2ad8d60954b011c203411980be01a46cb8cc3089a2e4c5528d1102da0462552c063020e054c55286871cb31a846e08341024e1c4c3b28378954b054c2268107154a049c1a08e591b812a9622681070e1a1c54091849fa2723582091c1770a39017e0348cc31726017c0918aa517f6069c69c8117023e0474688849f201a373c0bb8222a01b2e4c2798dd99b9215843324aa5804a008c07c80b30256373c2798dc90d2b12346e8412b889a462a091c123006e018c0838025005a35840d081ad1a722fec6e8811702563444023849f229644ec6e486951b9a10bc37b871b21c91a5607e8489201e1cca051c4f322ca12346e4405f80d2365c66180252042438c688805f1ac206840d68d3917f6374408f811d2296028c6e7812b0d2a10d42188dcd1b921204806469582a6011c2d0c0370a2b018c08382d18dee1c6c09b412b81b603b480f84891b99028e5c9869502a6041c28e919702f21c5c6e0870f068204aa02fccc32042438c68880691b2e2e4c6ec8d39023e047402f91450146373c111c6950a39028e0808dcd01b6054c023803700c6041c21a86f70e2204ac1a0915680bf330c034902121c6344402f8bfb1ba2054c0238d97006e018c083807902ee05d46e78dc106aa0d0409587110e6e088c03180a3014a1bdc88684351b92373424084df0a2a168455242c7858e1704168405f82a6365c0838023224e05dc0ba8dcf1b820d04095870d0e2a017a6ecd0e31a22054c03180250046069c5fd8dd1224e03e405880b3091245ec0bb8175053611a46e68dc91b9e37046ec834120c21c4439b877f043a005420150e38046045c69c81a1034e35845fd8169224d408603e84250882112c22684471b9637346e78dc902be127c6888117204245c469c449f889a373c0af84471b9211046e583f108963734212807d020e009487187830e2a455409b8499093e443a810c03700c600945c981171a72069c5fd912f016631bc23480e31eb93ece226851c80d301a4203c14f1a21050e0a180848233046428e40699986018c0838025003600b40a984071b9611042b28dc900d210c42178dcf1b9a1ddc6b091811caa465c38e873b1f6631bc256842301aa15cc2c082d3047636d27d9c1530862373c00d8107085e373422087771ac2460472a91970e361c2438b8061004a00ac5c9918d17f60b0c8108499094e12ac89985cf1a720acc08f811d1f6608c2810c441005a40828c6c08920a546062178dcd02a603dc07e8c6f17f6022482987172271414e0d680610dfa1c3c054840120a51dde0bb8101228901a62038dcb0aca37242208cc302a6011c01b8063004600ac034877700f2036c37386f50e2a1bfc8c691931ac2449c08080f317f63734637912d05364604118477782a6011c01b8063003600b472a91970e361ddc37b519782ee35848c9c107038e04da3bbc1771ac2110407680df1b9a31bc256902080d3101c6e585651b9211046618dcf00d213cc0a981070eee102480e877a8eef009423480b317f611b472d8dcc80d313cc0a98047006e018c083802301b61b9c03491050e2a1ddc2049195232635828cac079224e04045fd846d1b99464e0d68bfb2323452c09b518581d23732887c1bb22dd101e20384272309101e6618153006e101c6e78565221e37228c7c4891ba1443e1f8844d008e018c0838023003604ec38b871b0df61e1c37b841101b6126404281771ac203b46e68639221d4636226804700c6041c0bc914501b63cfa203c4072309438e0a9804700c6009422584471b9a372482b84bd17f5101e27983f100be438c203406380c637041318dd304b6365c0158563004a008c00d8b931e8245a28c5c177224d46061968e72a2d30ccc3324697856611fc059456783ca419212ec0250161018e0128023003600ac5c983330ace365c12e8dd323163d04332869721ee2e4c2b38d970666))) (q (q (ReplayFast.packedGroup 6 0x6f48038541030d050602f8dcd01ee000402f8dcd0232373c09cc00722f90466011801b02e6112404240a3805a2f046e8405f800e3584000810f1a22044469c81150226018c08380250016017c5fd81190076372405180f10ef1028e00080071ac203b40878d1102aa044469c81bd020e31bc09c8dcb1ff6028a09cc11900763724016843b081a046401d8dc9020e018c00081111a72043c68880071ac2044c08a800b00be1a545fd41198002044c08a800b000e3584076810f1a2205540888d39037a011c28a40a7887e0212051c08d2269002e21b800b1ba5017e01a80ed02aa06f402382d080172e4c2178dd8800f000408a811300462e4c0b7800b1b9a001c8a2912717f6017c21b842f1bb2374a02fc0f318de036c01a810f1a22011c0888d39022a044c0318b93094244cc38386f502ae37041a88664800f017c6e7843f1b9611146e483f1084a01f40058dcd0002043c688802522da0fa46e08157080a001c3bd405f8eee002e000816f021e344403180230036127c0808dcf010a05642258dd3000e1d74879833922b60df41bf8dc0800f00040878d11020e4072000c063020e0094011801b198600dc02f8dd3023200046e784390e3e045c69c80a3027205a40038dcd020245dc0428dc9087a13cc6e5804b1eba441423481a722d5001e38f813902d200046e78cc3000e13cc6e4800b009601146e58c6f087603cc8a2400b804a330c38f81171a7204e40008dcf000e13cc6e48dd122f6028c02f8dd30872046401b8063005a1bc437e800b00fa03e48b28bfb00d311a48ac400b9986041c012871f022e34e409c80011b9e001c2798dc91ba245ec08c805f1ba610e403180a3006e1bdc388812706721bc437e86e70df21c0c0b48023003600ac042917908762fec6e5808b014e0a6c1188d970682086c6e08dc7001631bc0f380d105a6416c034400b83aa44d2003c13901461c7c08b8d3900be374c0008dcf08720464661803700c600945c9800721c6069c03e8bfb1ba245cc897917908d231bc6e480450de21bec20440078e3e04e40b480a300be374c0008dcf087204646618063020e0094011801b220a04a40258045000e002c3888dcb18de1c043bf80f3010a10ec6e4915d22ea100a09cc0011b9e35841618cc30e3e045c69c8d610342028c02f8dd30002373c21c8119006e018c083802d02722fec04581410886050c37891050dfa39648b241438046006c0228c6f01ee050a0a0c0a300be374c0008dcf087204646618063020e3724279880f220904e6661871f022e34e46b081a10146017c6e980011b9e10e408c8063020e0094011801b01fa04e46e484f3220a012c0228dcb18de10f425680850282034a09cc0fd1549028e38f80011b9e330c016813909e637246e881451ac203b40728dcd17f6110c051414581b600940b4917722f21e6a09cc0db0e3e017c6e980011b9e10e408c8cc3020e008c00d8139010a438c0b58dc10d12145a09cc71f028a04e46e5871f022e34e402f8dd30002373c21c81191986018c01284431b920fc46c08bfb097a1e0c20a85751b6a0d8c6e086890f39360606d80e501ba36046b08c6f0e1a079c0698783093210420a2cb931b9a03b407480e31ac22fec8978c6e8273036c38f8025028a05348a2843d0832373406981388f3746145fd451782521e6c28b4aa5804a2a9272cc46901512a9624280b28ef345e46e847778aaa373238fc001004a008c00d802b1fe10b0e2ad8dcc8273038c63740018272373400085591ac104e609c8dcb087e017c012802d058603dc2568423206e0352161c0010272372c08c805f0586374a2d0c40d08d2121480b8bfa8587358463780df22ce0114016802519861d5421f80631ba20b0c21990231b910b0e01b8ee8827300046b0811900be374c661803700c604e46e684490586344408b816d1a72451406d80f7207a31bc383916709463ff2161c025198600046b081391b9a1d54224811900be374c03181070046006c0158b93038e168406d80e501be02145fd813718de05e438e87171b821cec387812706720d046cb82c304620acc25490f905a61ddc176871e8eef112473884d68b4300046b081c71986017c6e9842d009604642d04755835a2fec6e880fd21f51c7e6da857504751a7634990668273101c02f8dd3085a330c0008d6101da00dc0318107227900063bb8dcb0d3a3444023805f1ba6127c6e6843702ee0464661803700c62e4c24e8001088a37241f884110f061d5437390570e3e038c5fd813918de06ec8324001893a011c03180230036449c0428bfb01b603cc82b800118de1c0c0ee91348eef1a74688804700be374c24f8dcd086e05dc08c80630046006c21f9127010a2fec06d80f320ae31bc381808903ba128405e469da042045c69c805f1ba6127c6e681770232330c01b80630046006c016869d1b9211148719127010a2fec06d808b207a1bfc054846908191a7602581171a7210dc01b80630d3a2fec0d3808b01d23c448ae469d822e34e40bb803700c62e4c07c849d040644bc0dd8c6f01c640f43838ffc893f11243bb4119998605746e0815b230501a61b18db480bf330c011811900be056c0af8d610256373a02fc11900be01a46cb8cc3093e1a746e7844d0a3a008c095816d02f234446e08341020e049c38687152322358234ec11900be) (ReplayFast.packedGroup 6 0x2fc89081791a25005e00b84b31879005e69084071a3210c468f8177084e346c02984331a4610bc68e8061084a023400b8085025601045e98d0d034e02fc38687110e061c0420280a908d2135a05fc4071a3210c468f84331a4601942129121204e344a00bc10b080e34642188d1f084e346c2198d23085e3474032842504e209dc13582751a1a344c6878d110682081c00b8711024e069c5e9851d0b52412200bc08d00b601643a08709002e0fbc05f44b3880e34642138d1b0866348c2178d1d084a12b480d442985360c1a204c5bb0b8e0b22203c4091a3610b469184291a3a10ac68f8425080e396c34d8f7e880f102468d8429080e3472258c0f701a9101624c84ad080a30f224fc2751c41105604f809d0b9d1026204841488df06ec0e58c3d095a3c9a21bc10109bd08de31e87e8817f0184033842505b6023411b80bf0ae6126421144159a3a10d468f8425086e348c20a85591a01105634d812288270cac0184409a2c2101e2408d20880b075c05e4403834606b46798c8f1a42445468f8431085610d468c8d1b1a3a0fcc5e043f18c1a115c1bcc5e30b9d0d460c9803085ef05a478342ef8d663dda161c0f50fc10ace228846e84773ad43124239887a108a006c7030e2a02f4006813684530bdc2e382ee8447185c30c861114e908862af85f50f79087e22d85ed0a56196c365421b8bce434a0c3c6b10916024a0b5c4f10a5505162f4849480bf0cbc02f414181e63c9a09fc37f1cf504e6014802d09de065c29841298c3a1b8208cc65d06d1045607c80a3812202c2031c6cd0dc1017e1c3836880bb174c838400f8bbe15aa000c001080d002e8a78136800f022402e4001800e3584000800b1b8100060078dcf02b2041c09d871d0eca003c6e78159000201fc031837506f60ce43448dd304e2365c1a081351985003e0078dc102ae001c6b0800100fe01ec0418063020e080c0dd81370e3a1d941bd86870a39017606e80a8801f001c6b0800b801e00041348db504de365c10382771ba6002c0418063005a017438e873b0472416483485731b96439c637405d820e04ec09f815303a2330c0888d388017373400581531986055c6e080071ac201740888d39020e04fc0e8800e80bb00041378d9704d236d438e873922260ce487940158bd215aa005c047000201ec0318107004a017466181110226045469c800b002a017c05181370e361c5437b905700722fec05882291b2d028e000807b004a06ec0e7916e80bf005402e8cc30226045400581111a72011c000807b00c6041c0128b930932017c6e480a3026e1c6c38a87090dee001482b91330072372c5fd80b1016631bc6cb84b30962123c15985ce814704440e98d3880bf00540238063020e0464034401580ba330c08981150016000403d8063020e00945c980e901c62fec6379065016245240dd829b08d204dc38e87170e721bec02f8db504ca365c6e891791b92101400a821e80bf041c5c980e318de03a45fd805d198641940dd81370e361e1c38e87390e76000403d802501620a6c03f806300be12646e891791b92028c6e584b30d2e365c7f683390269028e1f8915480bf000403d80250162020c031802d21f20b4c143823b0e6615cc1388423027101760038d61000201ec0418063020e00b4051805f01d2038c5fd8c6f202a43e40dd82d3026e1c7438d873b0eca1e1c02e8db5047608d42b980150846372c24e915480bf028c023805f0e3600dc03186f70002020c01684370852374c6e585990845028e01b80470002018c051873702521bdc21b8dd304d609c413b8db51b2e37041038341044104a60038d61172603a40718bfb18de04a42b38d388253038c63780e917f6018405187370f0e001c6b0800100f6041c01281d3026e1c743b28dd122f23724094805d1b6904a6000807b004a02c414d8499172604a46cb82710d2e374c25984131b9504a60318207043d0176000808300c609a4132826b1b82365c6e9834106f2017434381231b9d028e38d805f820e04ea003c04700c6041c0aa80071a72047c08e8111198600dc02f8dcd01da002c79f40698e3604ea02fc0071a720444661811d023e05540238107004a071c3aa90e50e2e1c6c387812900be051401b800100fe01ec041806309e6373c6e8904109ae147424485a917f6374c07284330ded017e0aa80250eaa1c6c3c381c7006e011c000807f0106018c0168b930932017c63780df0b421bdc6e484310866373c1118dd280bf12b46e580a31b92109c8a34007820e06f4872871b0f0e017c63780071b9a01a40308141228e05160518dc8828303940a08bfa8287081c11a4141800201ec041918f09ad04e66e585751ba501a60038dcd008e055408381bd21ca1c6c02f8c6f0002020c031802d0146372401d86f7084e10cc6e58dd3095a108c2cd9040800f011c0aa8107037a439438d80070e2e1bf4000808300c600b40768dd10232372489d8bfb00d2103208cc03b085e1bda003c00100f6018c01281a10346330c5fd8dd1022604543bc80b31b92122401d8dcd01da001a02fc107037a439438d8155008e000403d8063004a037c0a181a10346330c5fd8dd1022604543bc80b31b92122401d8dcd000f002c37b4001800e358400081111a72017c6e681391b9e046407e8bfb03460504637810f1a22050e04680df02aa)) (q (ReplayFast.packedGroup 6 0x41e626385f91a3d3f8608481531fc13bc620a8ef097b306cc5ec50778c22160a7d8c5ef1f610e560c28394a0db19ec834c5e70ae1397602180410ae12f065e08e5c9d8305440f845ff8efe0914760449588b6125222ac55f0bfe11543cb50678b2a40da831d02d09e91d6e3ad87f6a0c3197c1f844b9882612e282dc093016d41660c18524a0a7184c2c146798b1219e2828c18502fe2602388c16720e5091e12387108cf319e41c086a2a09f19dc39550498cb61a8a81fc1a717d940ee0928882a05f186c25d502d8b120ff42b450278cba1a8a811c5e90151408622887969c6717643038e32a03b01440298586a02f17341654d398bea34e2806c3fd0ad9401e207857aa00317647fec45308e50bbe33f82ee9ff706442474fed841609327e7c5f50b161a0c2bc4fc58bd615b27d3c5e90ad13e262c586830d19299e2f4856c94c329847e38a66891f0cbc2474e7f9cfe04ca374c73b0dd1085e19882169f0713141594f7f9dd6065a7bbc55f0bfe1e5a28ac51506a93d7627486649eb317fc3de4f43805e102c3954f3f864605f41c947398cd61ce2771c5f91dc53c462db83929e0f186c23085ce9e0b02440cf4d198306346277bc46d19d93bd630d84b49de33bac0cf4ee3898a188276ac1b70e4e1d22761c183142538de119837106cd1ce62af86830e710e5627185fb05021aac2ea8d191c6e192c32986ab0f421e9c3eb8efb0b6a0e5275fc445081938de2298e369a1331840ee8d089d7716fc2e682ce9d3f010401e82c69d2b05fc0c2897e9cbb413c72e856a9d0300a4016819698e3072c6384e5d888e103272dc457092939662f18e5c9c9f104c0f742a9814a17741544e379d2a3462710ccdb182206b46bd4e1f8bba1e5a682cd0503ba31726eccc5703ba34026e9c1b31af5373e62f81dd1a0d372e0e381cb187930ee61d8cff03ba315261dc1c7039630ea6e4cc8b03ba30926dacbaf03ba2f426c0c5f91dc534e62c586228e5b19fc3964d238c2e3b4a247ced5074911f623e848f0b9d347e3c586249a33138c68c4d1b9a7a35cc0d18c08979f06bc0d88bce9a33114c29240b3812602ca687c0fb017133ce2fd86228e5b17a42b4872d0ad52f06113803097271cac3aa840c96fb00a475d443b8ad615bc21d83f30bd21032552cd691992068469d4a7582e604c248ac053083e00c2407c26904991f6630c8ed28fa703f405147cda1021a323e2c24b20c51f06166914904511e8e27185248f3b0b348a48fb48f37013c02681f08f0f45842b4877988821de23c1cfc5158d1dfe1788ef105f11dee2d5856a8ef343042d585688eab1cac04184470ea91dde761824c8eab08c42b5474b9c5a171c36847418d0617d42c585791eb21a3239cc6a909c61f5239bc56b1c3e15c2398d0b11d7e0e92396c2271c6d1cae2b890c104611c8630d8e4e8e3f0a441d245b988a616e43cb8efb0f461f6238cc091016d1c4630a82f120ee1612387c5890c45085e1478245042d14be296852f09e21c3623380308e1313bc232852a8e0b400486847018c2a40dc12585891de908163f585b304091bee2748e448dcb0a1c2f285ce8d2f009c01581988d2b1d2c3fb463d9d3e3aba319d0711dee3f0a316c32507563e222d4c325075241e22d0c58f1e09166e3598fce8b3317a47d340038856000a2bac6b31e850fbe33f83ee8a63055488b45178bf61f4a28ac2650f99004e0ac801285ef013c17b421f8a6a087a279c0e7223d12f6071912c8273119409c44b381ea444213bc277207d129e1c0903a88df037438c44318d0a1f12217c6850f8110a68488914800b03c40024413811e44a2203c0f121f1101633f8f8286bf10ec1af44038c36033c17c4401865a104a1ffc1ad19950fbe1178f83091a42f211bcefb0fee1aea102c8cd071904ee8b08582824f16b42d89012817f0c9c1bf9086817b09b41184015802a103205ac43501de1b9a034c0fd0171004e086813a800b023c80a861b01a1000e0258013000a000c03440a98cee15aa033c051211d01962f2864080c303ec051405b81ea3d5a00bc5c70b9a12fa003c0bf17a602d402d801719e6101c68c84311a3e109c68d84331a4610bc68e806500c2019c212851d00f205dc680846f1d021cac39687310e061bf43a981271a2202f426b84dd08d2187400380a9060a30f40438720817b101c68c84271a3610bc68e8061093212b461e80890179049e86a8421046d02fe2038d19085e347400b80bf19e502d600b8cf3080e34642188d1f085e347405a81771a02100c5e980bf811a348205ac05b080e3464218902f1a3d023607e8489203d016e2038d190866348c218869b1a3d005e2038d19002e323c2188d1f0866348c212869b21f9005e00b810b02fa101c68c842f1a3a0194030810101fa03dc6808bd31e5230f40df918d0e5a07f200bc4071a3210cc691842f1a3a109400b870d0e06406c2038d19084e346c2178d1d00c212b4202808d1879005e00b8d010342101c68c84271a3610cc691842f1a3a10945be8d21017e343402d8bd320921224316863309ae024c25391370169016e2038d190866348c00b8d01034202fc686827102160194093833920a20ffc20084271a3610bc68e806100b6016403384250116462482986ff0e0a1d3c3728405040a435426e82311a22187421440bf880e34642188d1f00ca) (ReplayFast.packedGroup 6 0x7a425f51e387a226ea8f0cfc7236242c484b51df87a60ec431e51838c0a460a8a5c1fb0369446688c871ca183116c4678e189c8b199c32e865b1d460dc4347850f1c893f8e20e84b49fa305f48454f67879e0e427adc42123623dbc7f1814f1d913b3632d850c9c6f0ecc0bf863d0c9e3d9a5afc53f16bd15e63f887810fe61eec34186670cba15e471b868c95eb19747514af38ba641ba578c45b0a652bbe7e386391edd2b9e0a8813e8ff3181414083d107661fe47e84ae1809601248a34ad5883a14324edc6831eb610c24a2c60f06221902447c6830ba6162c85647218ba63f3c84d8e8e844f26ec17e89a4818b1c845798227018a152c4ed4721818a276c390854b15e91c8606289db0dae1b54577872115c2174c83787f50dda2bc4288855d098e427456a488d812e0c3a390c1f712891a6604b819688073b7421b42738632452a11ec3e31a65089e3698af482eb089c1b340c5818a05d42a38af482eb4444860411b87f6110c08d40c595aa427457a8151111a223c06290391da21074199833102e9031684e8af502a2223444780c504d208f475186630666143420e81758062032c0f988cf02e90316447888d01fe427457a824d004e00ac19880c51d1a05d62a18ae6818b05441b4888f111a10640ba81f1018a0e14042417582a20da40ba808501e607cc0cf86b109d21bec33286990a3903fe0a8861b019e394c0f880ff0806091412087211fe23b34283809d0832198c17a827306d11c860bb8085087e112425b4403a0723b44201841d0526120a07fc0cf0c36040407f8720a1832bbc86085d323bd430684e8ad50da217148608e190a822b9a8efc6d315e543067d2909d0daa1b4c57991df012e07a406a807d00f243028efd09d15aa131c36a8af123be1fd43768ae10a2215740fa8ec0a3bf41bc57051dd804e00ac0cf478788421e1a8edc2b72191168e0b78e64881b168c20651d98aaa37928ebc63101253dee1488f7aa3ab060c7fe8559036d1db63c5876ca3a7114c3cb4edf8d663b7a7e8c66f1fa1397e3588e5e9ba706b46e94f438bd23d0a783c6b11e0d39663588e589ebb1ac47ae51478d0a451a843c5e3210d09de2268276867719b419d511d807244728dac3092369474687180f503e1473e1d583af14691e9e864856c8f431e843d387d71df616d41c951cd899612d28e5c3a914ad08be1e2822e8bdb14d42f69018a393179c72e51c78b2a15b280cc3c72031471626182b2a14f17d42c590a6a38717e42638620a38317d431051bf9432162c50f50a7a14e384a7f9cff30d1d418e8318e129b0317546c051bd8a862d52752c4c71d4946ee2638624a37313242ea8624a36f17dc31051a38d62185472f4fff8fba1f6c3758e171ffd3ea63068fa8a04317648104f498d561814140879687df1aac13f85d70f2d08be1f7822f23460a3485f83e71e913ec63568fb08f3b0a1c3ce51b5850e0b228d9c0cf06123ed630d8fb486170a1c307830b05e146c6210850ca35f0eac52e51ad9d02108a20dc41b0a0946ae2fb860313f13d262008f48a35301e48ca51a78b1610ba5e0c67f17814696093863c9f63186c7d851a3845e101424682c6a3430ebc1544347824a0eac1a3519f8dde0e328cec9150b0d41162dd90449df3186477c5045a08a125c22184dca33710741fd5199866e064c1cf5181889e46028b2d16521a1465e32d852aa32b051c0ff90e2a32700ac0cb519189d2463e299918f1d05091e1478246a31f116c29f518d876e18f28c5d0ed02660cdc1cf518988b614d470a4e1f88a2387a2bbc58b0aed461e20a819ea2e702448b9502d8f021df433584fb205a1a2a8c2c3d121a1460e1ea8eaea30305f429950fd8bda43f2877d0ef037145f6192868120270f443028281202545ee2748e38a2f310540cb438f82fe0f4c1c78eaea2ef44dc7515175819e186c390c7210b9a0bd28b8c32706fe0d9a8b7c6d10b8a38528b6c29305f145ae71b8f88a2cf072c63b51658ffa1da42d447bd8c0e11443de51638b8e0b328aec5e50595456e1228366a2b3198c24184650a653ffe7ff8e8e8a27102c1fd43738cd6144c1b9868ea2af0c24165470d8e121c342955155848a1dfa8a5c5e5059944b618c85e51e060a1c8964f598abe3d628a3c5fd0af53bce1d8827f0bb63bca89ec3d121f144ee71190c304991456844832f077a0dfc09f836702ce14523efc7df022e0e0c1b45139877a1d2a89bd1870a0d44d6192913385020e4a113c67f044e0d6a731c25f1cc53f461d986ba9f5f0ec47e847c3875a1f0a32bc3250cae41c23e2c28706121f123bdc8cd1f5d12ce11887550ef5099e13384b2a2630f3c319512f8f0e3a32241c331090544b680a82cca25317342328467220200c2890c1911d052f0672e8bc086970d2c332511f8a1a10fc1fb51178a7e38d233ec6b109d219f2889c041007e0d7233ec67d2051444630586d0a21f14dc1e551058b2a3f1a113c22d044e093287ec5350d9543ee30684cb0c8143e63028eae8973132c25c8e5aa1d319ec71c50e78bee174c31e50e58d62183c72f47399d8e1ce43fe50e383e207b486ac09701a91f0e11b87c29dbf183c76f46e58c1e1b92869c4450a39430628e83f8a16305247d94f7f882a3dfa848c6af0c32397a847c3990b9d396e2f184cb1cb5421e265908188ae124a1e1c3c31d79)))) (q (q (q (ReplayFast.packedGroup 6 0x4502397c5db23bd06f60de815521d507f639781fca2ef235c4a69219127e150c4a18e350d8214fc90c893f11ae25342a189430cb6152c4768e3123ca251c33b865d1e6607a48bb51e58cee25248f280c50b16235c4a685f7243224fc3338543128638d4360894b0ba6223c7478555213d479690c893f11ae253432d85430a96250c476846123ca38c290cc8d70a8e253246bc8d7128642742a0893e91af235c7d2842891af0b4c36a909d127e152446b88eca42f3f1c0624af18a7e2bc429c4e0b89461284705521182de080a902c3b10d71472e1af850ca32b05dc101512f81f2080a87fc6c90a7d43a687f80b0a1c3122403450d78db614e2858c0f3040542be3ee868aa13711042268504a0a3188c75a92029d87414476188fea12f09fc8cf509596022b2c55083b312752c0684a83b907562c0284ac991075a2532789cf131602472c5654f139e260edc1d88aa0a07709ac1264ea786223a9a7f3c3870dc13df686b83669b570cfc1a08daa9e7744fc786c44909b93b8681d88168f071e0c5a34b4b931e2b240928b4a969b2b2c4c8812516993b664c2898f0b16262a753c60f1d4d0f6e76c832f1dc20f6c7be81891dda3cec124832f1e1a3d0471c8151122a3b327d0c4490a390676224819c9efb3cec770826907ba44ea7b6cd5b1ad20a845f64f6b824a26127b2c02f0492108a776cb671cfb388c671c3dd1dc1337e40a83b511012d9e7708f3b02a22d9c00e8269049a01c41f48ecd0842438a5b3cee107ba38b42e08e5c87b705441cf83db03d92d96288868e965b120c3324ad78bb219a42c5909f1e2d2876334888e912713a4857483b89d214323adc60d00a6013422b8eec8de310fc22484b48a5f1c24467852e86e70ee47cc875b06910bbe177889306e61bc441b8b688de31bc42308ea10a96287c41bc4e921d11bc64c3854b0a8e27e21b9c89305de2b5c1b94593809e014c286437389d22d9466f854713f20dcc50a91b11f8e425c5b390b086e7337c5b2854713f238c447c8e3502fa13a435286b50d0a17f48bd867f165a272c1dc83730cee28721b9c7f50e4e1fc43c0877d0cfe272c333855f11f220ec41b85790b22164c29f8a0508d214440928373067613ec8a584e51eca1bc266fc54b16c92d9e7b6917a96cb28842a48b311c6205f44c581f709d2422471c8b6514a2199c33f9211158e1fd439381b5024a2d1a5b2c3bb077229447b98ac695af224c4c3c32f2129224e1778afb1122224c4c38af90a96151c4ee8ad709d21184718818f23ca251c0628b6516ce1fcc3dd8e8d081e10748a3848304663b425b3cfbd15c52d965738f8e96bb143c37d4af787c20b2a548c3310cc9261e1778afb0a96151c4ee84e915ae38c40c7889111261ac44c386750cca4814746498789d22b5c2308e3123ca462433d85e7225d0bbe4c38a91213a2bdc2a482ef0da62cba177d09d15ee15244b284e916ba3e641778aac96bb2bdc702909d0a9225940fb86d10b8e05f43fa8727213a2c6c4b285151c5a2ab41d38f6a96a715546c14af78da217cc2e38e051f4a2bda596cf9905de272a57bc8f9136e42747a68af7165a28148268a150abe23e40be86d50da639f433e8a1f13963e8487686830a221a941dc8f99024a1fc43fa8c2d0eb20cec39383bf07c219540dc89a11fce30a2596d09d13f2413450a82e109461b543698e7d0cfa287c4e586831f32426c2bd4af793f23d3457b84a30942281447c86d51cfa19f44e590ed0a22049466f8ce319c210f489f84dc95ef281447c8e7d139643b40928c2e9523261c4ee909d0a922b5a4c3cffb130e427456b49878daa12647d288d79d1a1bec21f851d227e4652053c053014d235646a8a0f0a962d6246ac5430a8a289233ec67d15ee485c5a988d711aa42cc4c34a4f8bde1b2a4c3ca1d0a96152490c8b668cfb261c90d8b6516ce485c5a985470a962cb450e84611c622d740be87fd0ed243847be8a4f1f622a443f783250cf943865b28b670a9628742a38b2d11ae235490e4ac384be438233ec67d15852d7690b8b5309d22d945b388d711aa118471891e516ba3b1c90ec3d101fe2a4290dc6e116cb2d940be921716a6381670c85c50da12d9690b8b5309d23e9454882811c0a2d9290bd2170a82486684e8b2c9efb0ebc7be52178a862d9a90ac35f0a15484e1d8827f07a23ee63028e889ec33ee47b0518d8bb64632908c5db07761ae2907c23306d92d963698ac316ca0c941d68671046e0e4a906c1ad1815482e2a3854b13f543be192812521de0e4a904cf5d1c32119c8ac50118cfe0f1c1939010a40f1ac43325205883a120a7b3c463019612fa377c6ef072511d61408f6688e311d42d78470a0230dfc1ab4e899d1248143249010a40b3abc3218e88a407174c35c513382fa44ca900c335052a0e928ffc32f0cfe0dfc1de8356a3fb0f741b351fb8ce604941a451f985e20c340a4838506d908160a7836e824f049c8d282050d7147360f6809703e141ee33f8041007e0d6a702c67f20f505d6193837f027e059c0ba47358ab2381210ec4572399002612c83030ea21cd437a8009043947de36b8a1ea3eb42742a08b1aa3e71fcc3c591c2a3e30ecc4b651ef84fa05fc1d78f66a3db083414c51eb82fe0e4a854c683215147a628e86fa828307940a04b238a922c8a8f3ce6d1cb1479630984212362) (ReplayFast.packedGroup 6 0xf4020801b071a09ec57b90bc803700cc154885d00ba1fac46687f30f16165c41788470be2174c2fb803d00360064020804307a6206c43182fb0c4a13042498ebb08b60f7c0cf8ed690c70c941d685f1006601cc038803d008201d403b82cb04f643741c9818302fa422c432482f8552174c2fb8033053620bc431885d076209fc7d78e890fe20f4c3c08771103621460198597003a010c2f48fd3209e21ac3408e44905f165c41482a90ba617dc020804305fa1dc464b87f30f1617a4387856c9053199c7e9480d807a010414583bf2179201e1e8882e8b2f0aa42e980330b2e201c42f888507a220bc31983a71aa9201e1548597100e01c403b861d09be1ad4019807300ea20343b8885b0a7e214486e480d8ee20aa42e985f70992165c4038f5f0fe61e2c312866f05f601c403b861d09be1ad441488730a7e2034428c12519a120a615485d3007a01041e8882f10520e9c16348078552174c019886311120f444178633074e444c43c45978b2e201a41cc3bf058d201e35a82a90c3a018a154c839055200cc0208043100e1dc478d85df0ada41ec43c88bb10c621442b88589116e38bc302857890533c2479648078ee2179440385d9055221d443e882910f60e247988ff890f70aa401e804110f521f643a88070066216c33885e50bb200f402087b306323cc442e82cb064a09ec8cf4875855221f2403c2a9100e1dc441c885110ea21f6019803d0082218c1e8887b8f66222243ad03f006621e4431907b116e3b1c3fe87691f8642244444839855222e2417c2811f71201e3b88807055220e401988791c5e1fac70b88bb10c61a04779918311123bb441748398cd219c443f48298ce221e2403c2a90dbe22e2154c8390dbe201c15486810d0a2344412c5df20f5201e01e80430ffa1da43758f5f104a421c40348258ee200cc42f88751f8638bc404c88521122132403c7fd0dd619bc01e80411f7a0e9c3db8fa30a8e213a154c03d00860aa4404880723062094843887a900f0aa4404880707a200f40218829210e3bb444248298376151c4148886901300cc01e804310be421c2a38860900f00cc01e804321f23abc42f8603210e2182154c7710d6a00cc01f8469055243e442d8809024a14fc672453d8066154443284e923c10aa67af87f30e8e1dc40198071007e00f400c887d23060f4429e881f01a2201c41181250772422440c827d014a0aa416e8bac8a7b21f41e884690ee21ad4019803f0036006484b853d16ce0544439880d033e04941dc81ed07c6336a84bc07300ee47a243ecf5f0fd61e7c234803300e601dc404887d10362d9c42e8d1923d2219243ec0330d6a15442a98865222e218241cc77110fa425c3f588cd1c2e00cc4348fc31122165c33e868123062d9c41c459780660074020804300ea1ea412686770b2e15ba7e1c3d11f85425e01988690cde450c84b8854a28700cc43480411de638bc44891ff10f9425e84488910ff22042721c03f008219fc1de8e42a0f7010402191c6a07f178c2f2884ca00305441b64fd38082010c2f485709e3317dc3114ef7912e0f6c41f48538082010c4294e5380863c6c46c4d55a22621d2674c0a5024a2f32668c03f007a010c5e68ef719d1325e71786b9076221ca414ceed1051231e2e986bc918b074c61c48c39aaa0d0c6b548b5995640fc69948a78bb61a942299001053a0882429c6771f0121065e28ca30346325a36cc16119a11a86341858b1c2500ce03a807300e201dc01945a98bb6425a019c0332432021400f8fa502a21b642d4851d0d42108c74688411162150446448418a86151c453483d8846143236cc033019e394c41e9219010a3bb48a191451082214c45a86d91c2a067a36cc6d90a7d22d6230819e90a7033c30d84df219a067a41ed219010a00f4021883d210e1ec41eb48418a3a1bec0cf43d78082010c2f483d6907b486404280330b52054400f851d0d42108c41e46a1a06e092c350836c907b054428688338cc620161c38ea28b53054428383f90cc63f321ebce5d0ada19dc2d54033a43202147d29143228a16a4429884110f61cbc41f87b1106638c471a81970d6a17f40be882f243a201401e803300860b4c1c48e23074e14fc4038fbd210e1fcc3fa88390f161c9c41885d3111e20f478c881f024a06d48a5855903f218841eb858f0b1a1bdc3ba488f8a22223a43dc5471051214e2d49219010a450c8a2885310f5222e33f83271eb9214e2a58fa510a6186c7188e350e5e05f47d288e522fe229472f8859032e205c7e983bb22f607dc3fa867f0e4e3b840da487ba43202147d2854b117d214e2a58549116120c62e986b68b533e9490c8085228a450c2d488310a862102418d219010a45148a185450b511cbe33d91c88b533e9446488310aa6229c397922310620f4c44587710b5221ea3b8c32706fe41ea2d4c8530f62230c3b885a891170f2490f472f9f4a23243d888c30bfa1a144188043118e22d446286692442222c39791a510a6101443d48b5918e3e9446487b1118617f434288311e3221ec45a8673234a488e445922183323ae28d2c3d3064a0eb48d251138cfe0c9c889521f850e17bc880521d8cd619cc41e8f19103d486e028804d0b9a171417c521980a60144027850d0cc60dba8f2c0f723c91c7e0c483370e3d479621e84ad09b1477e7f590eb8cfe)) (q (ReplayFast.packedGroup 6 0x7201fd1f31d1d007e03880770b7214f400d84dd003200f4021889b003b124436840198b7215bc29e872f006601040218019115e218445586710bb217ec2648f17003a1fcc427878b0c4216247e2401d8b7200cc00c88610a7a22ac2fd872f115e17642b786710d4a01c403b846909b200f40218075053609f41db82fd06422ffc6eb8b9508d61afa00cc019006614f443485f90ade1cbc43784c5003a211c2ec86a508a201c403b85b908d213640208e2f0fe61e3c3c584730c4a0a741508b8f0f2d007600d904d006614f400c8869098a17e4433872f006621bc56b885310d5006600e84c300e214f40198075003e0c8403b85b908d2136400c80d5007a00fc17e84a505420b7c5dd403f8bba09f4038853d006601d400f83210c0e114403b85b908d213642b7872f007e01045cb8cc71b362e541a283430f7e387c3e487f30c4a1ae446c401d803e14f43978855003a215a16fc03d17fe0b7460a401f85be128403880770a7a16e423484d90036006401980d5007a007c021904d08460d24236849d17710b7e29e838d0ade01c403b85b908d2136400c803301aa00fc25282df18620d0c1a08c7907ba31d216fc38d094a14f439788d90bb215bc33886a500e201dc2dc846909b21a3416e82df0e0a1ef43f58e8e8e0b15bc01f8b77172a0d0c1f08b9c8d1b14f439788d90bb201c403b85b908d213642b78633112220441dc83bf1be5129629e872f11b215bc33886a50c0e01c403b85b908d2136400c803301aa01045c78c631e2e1fcc81082df1b590e3603880770a7a16e423484d9003200cc06a8041098a007416b8b8f1722318c6d685d505ba0b7c6c087bd0f8d0b5e00c8071006616e406a856f007e00f402082d718620e341638cd707ce0cf4667438d87c2338416e8cc685af15bc1a1834105ae379401e8c070e5e0f8c40a81ad1add0b5e01e804107ba0f9c163401d8baa15bc35286711d1e13142ea860708a201c403b853d0b7211a426c801b003200cc06a801d00ea1fcc3f587930f161894310858905ae12945b8840f0f7a41dc16a824d18d50b5e26285d505ba0b5c5d087bc803716e42b7853d0e5e006c038807711ca237445886710ba61374263838d114a3c5c3f9878b0d1a470a1c6c72f003623942e9803310e217ec01e804100863a443f9878b0c4a0bec17e88590be20e32346c01b006621c402080430b1220642b688a50bd6360417e88588ba319c474845b9803600cc84e88710b722264140872f11ca15bc1d683250a7a23742e9881720e21fac466839302fa060c71888c88b73006c29e909d11ba1cbc47285d30ade19c401988710bf616e42e88859101a229478b84c904751746397801b11ca174c01988710bf638bc3f9878b0c4a188c2648589103222922dcc01b006621c417d82fd10b200f402088388b2f174c898456f8ade207c2cb854910ed165e00d909d110515be00d8883213a006c4418033003a007c03a8077209a093421190388a7b14f4019801d00ea177c4128e5d049a19748fe453d8dbe006c29e86d711c114f600d853d0dae00f402087b70036216439788e5076e006c039803f00ee22fc28e85111dc2336229ec6d711050d267058c81093a31fa171c6a90b710aa66628bfd035a358a00dc72f0ee2006c440834905c6165c0198071008201d415488570642174466f8d968553006c34688df0692165c46c82a90c0a00f402080430ade434440085eb0f1615b42c486230c4e175426090891146225c249853d1d751a360388597006601d43468853064115be00d856e8d1b0d24171803f008232bc2e88d97067e0e1c6ca45d1807a01045f8803f195e006c1f18f251aa50d26171801b0b2e2364154860505f60bf442b8e9f074e0efc40a889707a20a04192863d0d9e190c3ab868d06910b8e00d859711b20aa40198071007e0104021807505c60c841f083e706aa220442988df0d0219b42f5856d22021624145889707a218f419e87048adf0f44844889685c7006c2cb88d905520b8c17e88571d3e0efc44b853d10a6237a171c5970d9a1b8400d859711b20aa430282e30f8e19dc02080431cba15bc2e8870e85c7006c15486050e9a152c41f8ef7070e05441e8920f05c51a3609288bc8b2f1b7434683a70036165c88988808b2f006c34685970672337a346c2a90c3a006c019801d0082010c03a87710dba220472988df0bbe20942b686810cda15c412685890cba18f41b383710d1a1f6c70b91831ded18f619290128b2f006c2cb86dd007a01043db88568b2f006c36e88570b2e1b7c46f4597803600f4020853d0f66225a29ec681074e0aa400d9013064a0f1444043d78a52067a154c03300361cbc437401b80660074021807500ee0aa430e85970036203431e88471c86216c71787f10f0217a41eb904f10a2206c2a9853d10c118f62cb8829055217dc31e82fd2012208e2c488198082010c533463d8b2e006c406803316ce152c40c401b80361dc4417859710520aa42e985f70c7a21cc4248807074e217231ec5971fa619dc00d882f0552174c1ef884b112a165c7e982a90d02174c00d83df105217dc42e83a7240618f43f883d50f023914411485d808617a4020856d0b1200f416382fb20110f7e1d68806803700cc00d877110b50e3680b8492803700cc42e82a900ba1fac4668325075a165c41788470be2) (ReplayFast.packedGroup 6 0x42242e08295157619ec39586db07fa2b247fb886885170cdc0c4839e80d719ac5b240018782086c19c88370a6e01ac0004275994a06c45e340018da620dc1e086db00020ce45a5898f0dba19f4471918b043614dc13a8a55076a330c71182fd153109d61e090c30db619ec36e821b0bce1ab414540018782430c13a800085170a2c7df8e490cc60cdc40880ad08fe1234018856907f615f43bc400190ce0f0410d88370a6e1b6c36983391fee19ec36e85e71c5642247498e230b9a1cac1fe886310d22d1c4608977150a000442348698da61b74271851109ea1e643f2840d0a8a1a841ed8a2090cf0f0410d88370a6e19ec36e83390da6232c5ab89811c5642247498e230b9a29344238a8b00030ed417e800084eb0f0410d88370a6e0ce4035c3c107ce430c33d86dd0bce1ab471590891d26388c2e6872b0eaa3d0c05e801504ea0c840358e85108d21962ea84c90c51218e2a283db134d21863be902d0c9a13e242fcd1f10011dfe30a829104963ae43d8877f012e0be242ac0811f1510ae2ea84c92381004e023801308563cba429c4e9105d135e1488eb92436135a3bbc6770cc919d62f580a889d70c9c1ab443b806e056c07586e6881b1034826840d0a82151436b86d510a642743698b27164a27dc5948ae70ba60f6c3348e8f155603143f58325075a0a0446683930306258a206c5410a8a150c42a82d30cea286c5958ae715820f6c06281511686138c21d8b6110be2d8c356867b0bce21847518ed10cca0e0c3bb84eb0416084475585710e6e418420648618cc60cc489b877706d910ee0a883870cee3a8c1a4836d0cc609ac132843b0a19217e1d686730a223ef43f8877d1ed613e23d2c51120c51dbe1328fec8ceb215442f85430a8215144ff83db15ba21845738ab3064a0a0428f886307261dbc3d286750b5e14942718b1e90c72acc1d5896a8ceb0f6c56e8ae715660c9445983930ede3bec39387f720e22cdc4b5867503ea06d40928b1e8ceb1ab40a883db239a07b4021819f090613b47758ea30cea44da430c18312d5217e42a82d308c521768b08f2a90b7473424144cf899e437a42cce412299215e22584de88c7184c80e8ec508423f1c1248857105e197c40b84631ede12fc07b80990fc217a482a482f9f8e3b1413582490842184c80e882f0a0a46c40a7816d101a006425f485782a2216242ac5410a8a150c42a88570c2640743d889bd1d8a10840a8824910b33d9c40b850c90af15042a2854313fe22cc53e80c982a2384412586151f9a107c24180c922d9215654788d3143603fc595485384461b42374c0490dd2050a428c20103fe0212427c2fd19e5213635491d2909704c40158230909302dc05c80251f91211e2f486b30b9e39ac14b8f4300610dce338837289b302440cb41bd888613620cec0eb0379006600c819c814f0064053484580322cb2398c0190e6120fe00c92088a5f0064297483b803247e241cc019218120be00c8f5a905b00647d4482980324672117c019045d120e00c8482904b0064467470d80321c32411c01922b115d600c8574903f006448a472d80321cb240dc01921650bde00c82f680cf006403344018032100224fc019093d206600c8ff08b3700642cd481780323d02186c0190619205600c8e249023006477f480d80323b2222ec01908b91f3e00c87ce9013006473347c380323952018c0190061021600c80848f831acc358819a8f7b094c12f8c648f670a8c14f8bf48f270b34146828b032d03fe00c80fe8ee31864308824c8eaf055c09b43598cfe0d620dec10d037912e630684b886a302741a8474d8cbe0b5a397c6b31ef51c862ed920486f319a439043478ce60d1a085c10b06f1050e12881428e1f13ac8cd43298cfe0ca21abc67f06ad1c160f290b88de70a1c3e04359864e0d6212cc25922391afe34190a68d1b171482244b988ae12e2323c6a520410d1e19283468c0f19cc7ed45ff8ce21f0a2dcc5bf2251000e0ac80028adf17547c1453d850e3be227dc35323b513de1dd83b71275135e00c81950b8a11842ff44c5809a014c25b84c51166152442244c58a8e152c41644a580a6013c41d449d87d20db21a8c019052a0d421bcc1a922110d6e33f835a81af00642418ed081a73cf406b80d309ba135c04c860f06f111b62a38541142511ae12c82d902850e3601a80e90de50d7601a80dd0dcd0d261b68fbb06d10d162fc84c70b161a8483f8626865b19a43388ab885bf00dc01a8bc285af05cc8ef42cf84aa01de1bd914f027901d616e82db1b7d01ce6398c6d05b231f2038c5d704fa0bf41534043805200b40cf40418be20a3405682ca807f19fc196835c807b13ec32384f6806719bc74587a280331dc400c401f8b76171c167401d84f60b2a00dcc2919760b84662401980e201dc2dc853d00361374021803d0032007c00e889e803f007c00d86d5003215bc397803311be228433885d3104600fa019c01f00e201dc2dc853d0036137436a8019006601cc020804300ea0b5c16f8589068a217c263856d0a3a22742f585110642213417e8dda868b006c36a801f05ae208c16f42d780e201dc2dc853d09ba1cbc01980730082174c2eb886f10ae131c16b88bd0a3a14446d742df803e00642b7872f05be228c8e187c90dd638bc02e880885bf01c403b85b90a7a006c26e803d0086))) (q (q (ReplayFast.packedGroup 6 0x69c0d48c10972f17c41664b958be20a2416546e9840e1ba245acb97172a35ea457c1a31839167e45788b485c3352c67681a11b1d01d62cf808480e701d403982e11ba92f266768c1d034e352a1aec2e706d9003636c8d931ae6341c62f8bed04c600341ae4bc7982a06b46704bc38396071c6234b97972e30440d18d44972f06945cb4ba999de06b46104b4f969e35a2593cba9164d2ae655c8c34969f300c0d68cc8954b2d3c6be48bd954a187c45e43c3a1860a2c1e142e185c236da5ddc3271ce52ee6864820f06cd2ece0d48d32975b40d425d48b7951e0d0c19f8d9486b7011c45b432b86560d6a15dcf0d09250ab615d82ac919323246c748af9e6a32740d18bcc9083329c0d98be88e571cac42088af17b232525d4cbcf182606b466e4ba1835e06c45e54b9d82da0d225cbc1b117c12e565f681ab1a652e465eb81ad19252e3e4c68949075a24da5bbc4c9122d2dc66838d8703a234ca03ac07500e52d9e0d68c1896cb2fa40d58d2e96c723dc2c588fa96c3335c0d08d40969f358430f8d76965b16fc7c84b2b8b76458a594cb2b165232aa3eac66d0faa42ba595ce21036206bc5e64b299ba62fb2593cd7d195a06cc5f748bd9b26353c0d08cee82a722f40a94b238c3a21dc263894e95ef0ac47c34ab9835a2efa559c32706b52aae43e90db01092a3e6cb8dc10682330a533c5bf202d24567d2834891cb265c1d689a491c741342d548df806e056c77448ab9156327c650833d1945012e46f804b19ae0d046d348e1902a0fb246fc04b067e0cf465a48dd8ba6427c46948d990e207847918c4e91a719c4901427182c23b9a025cda1199e0d0c6f24049809601240228c6881df3cac2268270807700dc01d8035179103a607480ee916f012c45b415382a6322c0ab8ca091a3072c64440e981d603a2077c0e901de039c5f448a59ac6077c67e41c383862292467c0370076339a465d09d0ec703c40478762919335a430f8d9284e316ac1389068914703b445148c5a13a41348e548bd82b622f2461c10d22a522fe12d82631b3911be1ae870308dd1b6602386d89103220468583431a2522ae461833f0682355a440c33f0682343236cc045187110e613184388c4f057c36c415382ba056c0a98cfe8393013444041c39156070c0e481c5186d03a607480e501da2ffa074cbe301d23592071c80d169d03763138c5301ba2f8a06fc0df01c622fa460c4c9098e2792071c0e901c62eba45fcbe901ba316a06fc0e501da037c5dd48bd82c205546464629809a03c4042462781ca037c5d945ad8c5216b431348bb8ba619a482848b9903e0fea3b0c25f02ba1d841814105820a021245bc045188122ce07080e7175d1d8e7d280d4887310e43b148b185b20b7461347ed81fa137a3afc3f300611c4e2f586618cee15a20bbc7ed1f45042e35686b1021605dc29c8b8a8cb30f741b441778d621ab429c85591751043e33083688217042c35886ad07c614e45cf410b9162042c0f187c082171ac435786ad021e0fa40bb86e1021614e45c2410b8d0e1ac43568659021614e45bc46598d621ab429c8b9a82170cfc085815d0e261d941bb41778cc2043c0bb88b107d619641f4875f0b8616f432088b301f221ec1b348b38cc20e9c73986b10d5e172c2de86b30d5a0b34789815110dd043e08788b08cb31abc2e185bd0cb21ab445986410dc20fa428c86a29167197c84d48b18cc23eb2404c6b10d5a14e23afc5c90b8612d420c84bb02ee2024330875e908f0cfc7f041778cbe05a40bb8506901317242e190b109751d9e1f48ea28ebf03cc75188091da11d562a28b228b0f2fac0d58d30821f043c82f42578b0e095c13082531b75095e2c38db304ae37122c3c25504c6097c6dc4575867e0d0c6cf453182da029a1f2c0a7089a3da2008c25b0a621d743af871507ca004409b44b382a6446488343c39f3a00c21cdc32f0ae901be3aa83c105160e6c861867b0dba179c36d8e2b07863a642e6884700de0144029858709651d561e0821b073614d433d86b31fae38ac7758d5e873742241cd472b908206c43b3439b878238741e085e70cf6430c395875507ea1acc715839b0cc922be0d481ab178521067948840838733d469681c3189522ae0e088a5914a075c46248a59892077467842cf82ae0b3a0bdc07b0691051e0a3817a9147037c63c48a18b1642a244fc287113b17ac2e7489ba23e20621a5c67f069522662ed9212912f013400c420d841a08c20b1c263006e057481e415f82be058c0b28ca0912b025c04e82f4891b123480f444381fa110c8af48918896406a32bc6a50cad222627187a58cd61e92443c46508ce120a442c02b004a0a62441cec313c505ee0ff817a910303d4042487fa39a067a43ec04f00a20db243dc05104d6021243cc151069121ce0fb817f21e247aa3d9c7b310e515f689585510aa6258213ac27517ce35d40d98ca484eb15f40d7827490ef1324261896490eb04248a9432180fa020c19048739b4e0a8460642e3875e0b8a435c72710d521c66b68d5906823292437c5470a86152c4fa486b814a17748ea42e384fe1774171486994b20f544df4867879e297a431c60d219920de1d5863c902336946f1834119a91de629481988afb483466a439f87a217fa1c8c28107a20e4219bc32707020d6a000c515000220dc3698abf1c56) (ReplayFast.packedGroup 6 0x1b841e383c11fd6066c1158b9a809b003400c861d009a024c1f184490a3a3cec03f885502da17a42d5909d1d8a1b8435683c9078239a40cd85130385024e026801907c61124006861d0a3a44fc79d807f02e621542f485ab08ae184c84e86e10d5a0f04049819b0b3e2e6a026c04d00320f8c224800d0c3a147479d807f02da3f1c84e86e10d861ab436383c9078e0f040cd81c30952083439b40c188da21bc4ff404d80320f8c224800d0c3a147479d817302da3f1c84e86e10d860f040cd804d0b3e4364077404d83362d8c6c98de11a5206746a7400d801a006436a83e30d261a6c06086b109d238d416b804d02f62322060c69b0032146c00686d5098a0f8c349869f0d0e03045cd8137025e08ac0488697102e2ea2097d141025e059c15f40c187c6003434d88c900321b5426286930382305434b8ba909fe205c04b80c0826f2e6c09b88bc866b372c6ec418983120cd2313c15b0c4d1156354845487af027c1eb44cf8c1a133a387c5d7109d1a762e991c28a27026461b44ab82de44ba245c4590a250876306821c88bf117c387447b850e455a004c03900110df61e98e3685e719ac44742798bea2b5a117c67f045d05ee27486b102f62c8c71f8bbf179d05ee70381cd02d723fc027c54711e1013645e8bbf045500360068e350db6146c00c83e3009a3cf42578897009e05ac27f817a834307040e68b8282f71a4c30f8ba902f62e2c0e08b8482f71a4c71c86930d3e199423b832704f22bdc1e6416b809e013400684ad1c6a00641f1850d09da3f745b8404f809a003436a83e30d2638d400c804f09fe059c5cd8ba90b3e4194039cb7903422e2a027c019001a38d402684ad0daa0f8c286865f09da0b5c8328b9b1fba167a026c00d0a36187c36a83e30d2638d428c80190c3a0134060804f09fe14041be82d70d3a38e4332847705e601cc86c8fa70fd901ce0cd80730b3e152c49340c187c6373c0e681c71a490136006851b0c3e1b541f1869f0a321a1c00c861d02f6030407e87ed10b2122c23d80fd1c6a2e6c02686b3077e024c3e984ab1d363082026c48b08f603f40b58e9d09560134049417b9c6a1a4c02784ff0a020df4332869d08ee0bcc03989b30a8626f2060c00d1c6a1a7c24c813707c61b54349851b0c3e1a7c0bd80dd00322e6c060859f09fa2ea242ccfeb078a43a2026c87503422de2006c61d0b92187426a81010a32411c026851b0a32006430f86d5001a21643e08be2801b006436a869305ae003427f8e3903362f8a006c0190daa2f8c34f81530d26146c30f819b170e10ec54784fd08da00325f1c59f170d2f460e081cb18992efe3328eeb17d12ea621d819a8eab21bc3aa4b9b91fe2dd62a188f48127024c5ba4b8d98e2358a5bdc3310a5d00661ee8018917f07c43cd81170061172671a889309a9101e20982b5095103c61e48e4e811f023c0788629080e104c725905d04f10df62e185c9097d04de343817302ce3fac0978339020e2fac16b8b7f1736055c09b825f229e0df242cc69302e63fac0978353005a005416b84978b7a172424b401987c600621fac3f522c21432385cbc909422efa080c4490202137200cc0191dad187e34d8fb286b71c2c181417b98be32ac6838bed10b2441a026c0f71e1900665c6809703d2006484e8fa5209a05ec06a40198c3a1b0c5c68097009a006437086ad07820d6c274870910890d6e04b8271833e047475140198c3a1b0c5c681e9009a146434d80190d62062c2748e351c2a1c2438686650a1a108c2e282130b09006634381e903ca445404b81bb003223245bd819f077e0ef420988bd01d209c445f861f06b637ba5bdc10716f5006628d851903d2025c026861d003203dc82084df095a143432f84ed102e067c14a85e909512e361f18ec096cf3c5474647038a1a11be21f8422857f041c15f443b8d663eaa216cbd1054233e2060cc17169e2ea455c8b6704c2011416e842d09460304381843b179a334c0b0846e970f2e1c4b5854312c12e1e2a08547130122fe45f8df086b703ac45f42719ad2370c601835b01ca09c245fc25f04e11c1e16d8bf886b7095c86488be82c7320c2168c7e801b0d6c5d48b4f01ba305c130800d16ce2ae421682dd018211bc3838c0902c62f32006cd8d085a00325bdc2bf1dd52dd65f180b090eb2dd45bd8b8710ea2e3261bc2eb1cd92d9e5b38cea986b405488191490826115c7d84c319d623acc78c4c15982a352a614c5bb0b820bc20d0c1a117090bce30d801701c6084c1794c279992187c6774bb3984e2ecc65581a519392ece61381af1765309e66d8d7b03423512610ce4d1ee20e9260ccb9f034a2e1260acd3b0c3e353a609c87d1029301e0308b2897e3336c669833d196d1b0e3618bab8d261b8233ac6751b1d22f65a78ba90c3e232433acced035a307215fcb7f1756454c5cd422b917a0b82082c67504560afc0824bef87660ebc4d2412d825a0da25f5cb9905ad2efe61a8bbf034e31321d0ce4d1ee20e825b8cb710382071c67b4bc381ee3d5a3f4c44d0fd105ae048819b02d6065a259cdab09652ea65d48d9291672f0c68440dd91660372547cdcf038e2e4245bc8b7151d0cd60c6833500612fa60488397032d2f1e5e38d8297c717c415a85ce97b3273c4ca83b1137d2f3e2f48494916f22dc660833d195d22ce07588b29797)) (q (ReplayFast.packedGroup 6 0x3b922c2c62f0b0902de2f28eca812b104c05b8069012a12ea34bcb8b03462daa33acb911a0d19ce36881510c22245231acab918bd176643b895689872c542618b308b5716ac16c82dd176116ae3838bb6884f22c465f82db185d034e07b80d282c7058c21984271909161631a85ce83b707540ed8cf68ae3176c2b84449889a1124320457184fe1bba296c60d097d13f627e8d6901ce2fb227ec0eb01ca300a262c3cf0bfd11ee0a8824106d90c6e2a584c4862b0c5418d8084803b0f8400e446d90b60da2202c4050a8a15245904405941a15044fc421d8d36083e2f190fa8387107410e401d8daa1b7c00e41b9804e464a00ec693003a017c27f8e38803b007400681b90a96150c2c241b9803a11b434986db001a0e9c28783cd038614fc2ec81b91f7a1fc43be875909fa150c1078abd0a8e38d4556420f864a04948fd803d04320ff47c041b99f7a1fac46681b883871b6c1e6801d08da0f8c1ee800d041e25c455b8ae31f32152c3f58a05119a150c7e18b3b03862a02107c40508da003436d83cd003a0f8c1ee84fd0a86152c3fc820f157a272c0e18a5a841f0e9c00e846d001a3ef428783dd0d36101427e87f90a961fc43ac877d0fe61eec33786db079a17c428d8519064a04948fd803d09f208641fe84e1008211ec10789b688f721f40a88ea309060db422c83fb0466103c20f914709b51016236800d074e3ef43f588cd003a06e64a389350a963f0c2a38570803b11b434d8693001a0e9c2878b47080a3ef43f887eb0fea1df43ac88cd0e4e00741de8783037200f200ecb470cde262c36d83a715f614b400e83c514a2176c13f86ef0caa13d40dcc3fd1f4d007657d898b168e0e9c1e68783158e17c40dc832523f602841c98219003911b636d800d16d211b433a85aa88db003436d8b451312236c5b483e30d260f743398feb158a11b409291bd0a7e3d746728b7b08f519ce573888b143e15445aa446d801a2be45a2898916d20e9c28783cd158a0c943398125237a11b48d18e5f09b617cc342838f0386287a236caf9152611b4302828120261b3c32687948bb32c2c571854b0bb228144038a812366151c58d44058db614fc00683a70a1e2da45a38b15131619bc2ec86b90fe61fc43f5878f0efa1e7c2028b571a32138c57d84f9077a1e0a202c98b162a1ac471a82d709aa2cc472891c5098629441fe8ced080a1e0a33ac8db103646f22d5c54b143d1616573888b141915c6409892111f203fc4b2452d83063f445ab4513864a06d43918729119a1fdc7b044fd85de11f2262c5431419125610c80a888fb150c574447b95f20f4c50f446d95f20f44549442182a247421a5c58510790ba617487e6857f13242638b068477174c403422b8ba63adc46341378ba608ec463400d87c20032047c1d718b10036047800d0c3a08ac36481370dc1090e121836c84571a6c04742138a66119c4114105820a2e040eb8b6e820b07040e58b6c811f023c00681050c3a1b24370909d1e75041608290ff001905ce20980a303e50416047800d0c3a1b2437083e3213a04140b686d121a612443b18ec109fe44fc5788117014602441df819682d746fc51141058c3a023c00686c90dc2413484e83e302d61d8c0f88105087e13f40b98422820b04142864173805244fc57880b1077e3a020b5c61d001a1b2437086d109222314082c4e90a71023e1f1800d0d9214fc29c845b0d2613a435881730d3e14640478e3108763bac08283cd069605ac5df8e81032e005404b8491097505ae2528e31031e1cb2082c4a50d6238c477584e908763d7428d851902d6065c04b810482d7129471884e902d607a41b6850d0426107441c416b9e2a12da047c00d0d9214e434984e9011e05ac21d888b0799023e00686c90a7214fc0b9869f011e08ac15f8f4d23210afe00681730d9214e428d8519094a0412115c00d0d3e1a4c0b986c90a7e14e41df808f0d6208ac8c88eeb0d3108ae0b985190a3608a40288104841f11ec0578aaa811f17c422d86b10a361464845879b1d1a3c540478493081602a411288248387422c22d86b116ce07a482e836c834306845c081d9171106764218ae1106905ee17e8a3c82e7003436486930a7e121c240856882d700343648139a32214e2097c0ef17350136478854b12d5006608b8fde801b013400680190c3a0f8c8b786e10d861b1c1e483c7078204e471a84e90c3a44fc79d8feb025e14b479380a3092a3afc0b58fb300fe15c41078f5c82d7187479d88bd164623446c7412f9fd638d430e8f3b227e45bc74180a3092a230433a816a8127120c1b4404d833a05cc357809300320f8c026800d227e0b5c0bd819b025e22f47d9817902da3f620bdc22b0b3e3ecc832817a826f113409b419d82e6024c84e85450a9225820b9c09300320f8c026800d0c3a1b841e383c1033605cc7f5822b0b3e3ecc61a817b82da070a0b9c09301df15142a58980812703bc049844d001a187409bcfb300fe238a077c09300320f8c006861d0dc21b0c35686c707920f1c1e0819b089a18747d9913f1fd601fc2d580c10c263b1421090c90ae203bc2cf8f7108fa02e2077c8fb11fe239c47588ed22ca38448854093803201340068093213a0064006804d01261abc16b913f07c6413407788bd045604be0cd83bf014503be4788b63098e383a049c3e30c3a) (ReplayFast.packedGroup 6 0x6247df40bb8f362f72049d0ed01f61b6c00e8687101e008c04983dd07c228cc0dd8b4f162a057c12f84fd00ee19d40f483db23ba010c1e6829b017503ee40786e1078203ec70d811110fd03ee40786e10782008c04983dd14662ed205dcc17037622fc31a808705ba02ea049c7d307920efc782814d09da1b8400e8506804728cc56581711596067c51983e701f642ec60380230a3614646094023959628cc07d90bb1652067c60382bd055e02441f3880f0dc22e440168023012503ee5658a3314ae067c1f38acb01f60184157831315ea43b45b68505028e1f0c8138ea296db198c2768b8895eb067c03082bd07ce2b2c519880f0dc22bd43654acb87c2067e519819f15962ca45b688b495972b2c1ee8b94979f307c0d18d90972b2e540994acb833e28cc4078acb003a1b841ee83c1176b2ed42cf4acb94661c1a0cfca331596067c0b8cbb3026605c45cac1131d452b2e0cf880f159603c600e80f10dc12b2e1ee8b60833f2e54565819f177b1a7c1f6419f87b6067a5caca33101e1b84565821a96db39841f64acb87ba36247514a3397d62db45ca8a3307ce2b2c1ed8bb580862eb60a8846c94672e545b68beb15960f6c5f590d723ba28cc3cd8151239a205c89b46458f3605443224b9596da1b043568beb07b605440f68eeb1e0928ce5f58a3316d92d562aa8d6694cf07c40f7814d1e0906be0d78b548c4f2ed461581ad18a9057e313815f17791d7e53385f100822e543af84928ff310245d64645a39a2f622d2c6450b4a1fe25dfcd79177e350a5b6d0d7101e1b825a2cbcf1a01012e025855516da2d125f5c15117d52fe65f1850c97d7435c5f4c1ff04020fa45b54be3895a13725b5cea316c2198c5b54bbd9ae205740b08ca897432ef45d08c5c97bb02441ed8bd8833f02440cf802317b12ea65d48d7897b3477440c814d033d167628d8519010901d62ce8074974306b46194b6182a23fbc7514b5596c235da420cb55174221025e7cc8f035a2f4a5dfc1a3181d07ae0a881ea8aeb15d4659833d19992e6e16e8c6696ab335c5cd8b5496cb2efc5b28bc5834a06c45ee4bbf981a35040d18b5497632db46f34ba999b206b460741af975206940d78c9a975334bc0d48ca6973706b46064aa99bd236ac66d432d865a0bcc5988aa897231b2c594865d171302441ce819e9707386c7f58506970304d40998feb201d2dee2ab85551aed2dbe86191dc95632a6c55844dd887a13725b6ccd9068236a25b5c50d1f2a029a5b3c50b07f2141c2209048901f1b5484e81511f4a2d9c871880f00f613a489b867296cf427436a904d02a20fa433980831f2a0fe2407c79b02a247340f6904d07b63e948ee804304e2203c06b4b63a18a31ba0d3c1a719b52d566c786c91aed2d168ec8de6886f10f421b471f83221c7a1adc27f0d563d6205dc35b01752cc62c58e911d6a1a7254fc2fd026d29662fc8ea494770c948994a338d920fb23fcc3b30ff11db61e4821e8e471c8c1dc83b314b119162d28a33153d16961da83ab077228ea27bc64509ee0ee451a414b8cee169438984450d45024e0a580928b330a24112859888571db42154b1b9ad234ec0d18c02962b334c6b981ad18110ffe60283ff1ad52b2e0f68e1b0eb5295e8768b28812b18342098f3301290cde2af860110990ade3888336842f085c12282b71cae08a2322cacb076a295a292c61505e90b8e22982e3075e19142924a3387560ebc51947a18cd21a2a129c2530469194e34088368ca308cc25345258ca2192c32987a10a490d7634090f885f30914178835d05f11f5619287d4960f1ff43758fd495370ee41d98a9a87230f441c848039df6200c87c471f8e3e3b7c9008af886df203c1b74af988ce119490d80308f431aac3d04af7849645c245dc58b1175195e338865695c720948054ae18cee41f256dc6691eaa3f52457c2fb026d0c566c788af1a95087618a821c8eb7167c364872a862b1d6c18a4391a1f238a41c8435d812e03d40f4835d01a911b63cd846c8b57109c0d685aa910f14cc44392069187380c6a28de911863482059c6b10b7e171422d80b295af074c69681df19e12b1643e8092957b28444ec83ad138d2ae67de8a0484df09bc1b64037806e00d45e24aab84de08c20edc08100f213720e7c1db18fa34940e78d4683b7076c62681d118892a762df85c50c8123964728bd895270cc41b44447888e21ea547c36d06d221ec8134a5b8912042c23f4a4f8b82171c32041d383a6076468148e591ca0ea41db89e0946f18dc1f64a2f9fce0fb211dc3ad04751bbe33883250ddd245670d81ec91c703f40348f711ce1236e6ef85571ad1234660f855717d923261e887ee830f252c49c83a9121d02c60c380b08bb32c8c2ec48c5a32e293a460c99109ee244245ec45b08c21352458c3ab15b5223e5808aa107662b2a43bc61b113d21d6348866490b73e3c49a8989075a251a42cc0fd203d0afe15f84c2909f28dc1db8a9c90870cc43bb483d8cfe40a241ace090aae361a21cc16508710c86190904a9047475c863481b86fe0d621abd1ed053208541ab4813870a0e0c04247f9877628ba3fbc3b1076e24a23f6c3ad07620f4c4ca47378e6e27841ea8a6c8e6f0f4c8f14723924a46bc53647078e0e155c2ac8e0c8e0f36442aa8d8e8d8f134c26880848d870a2401846a98d62))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c62144798abe162c3ea446d88c240ba033c41f00cd020e0418ad7038e33d2223d04d1c0a42748d6443b9d6a3b8a203c1cd03c20b6e16d8c5687ff073456b408f811e07640e681e11891023e1ff808f1a590ffe0e081cb18950fde1bf8bba87cb149c21d41d3875a1bba008c155002105661d78158810707040e940818102020a0e2c593113500460e2801087870cfc3b041598f2221aa009c15900250dd661486f286df0f9c609434b980e2eca041c08307c900e601c86e886830ec42d4432b822e1362182cc1917150b6e61281b3175d0b461d783bb13c10b161bf84ea857b222c29b42b58cd22cc214cd1ed06560a62157c25f060a3c3c1ba4271876a273a134c36f06d109761dc83bb1329069e2438479034d00860138021004a0a344164249911e0924391400986820022128c3b9076626fa124c3d10e6e0ee443441fb899614fa058c0b100d106c660681a31a8106965df8587036206945ef41e5913e17ac3f0412d841a3ab203fc34900fe04b20f1d13f2329063644f90c883130f0c0c68030825704ac5b1408d85ba0b64046417b82a20f6c37d91dd031105e60fd81f905a105c670d8feb2009035e66b8c0d035a35da057c17b14dd014639f87508087434c249402380a2008c1f583e7063a0c44057815107b62eb41a491d110a6010a057c02300a20c641f581ef082605c2028c051015e13a437d8e8d1c6a38543848593087e108c233852f0906092476840af804602bc0a886df17d102be1ed815100a2078c3cd81ed03e2473402191dd0c8a398406b881702f209a4286843f0c5202ba0f1c3db02a207b4021846c8267160481d4101826a04cc03c825c815f0f741f48b28811b16ac62840659bd234f40d58c0880a3008c36e853f02a2008c05781ff0402078c2f180510c5609ac43d87c30892142a028c0af0046078c1f481ff040201940f2825100a20f8c36f808d0c5e1b1c132847b00461edc1ed80230bc604040c791e68203043c20a8270811b178c32081010c1202320f2c5e309964204223820e82570b645cd408da1a64852032c0af07c60fa4100802304a2079480f80a3012202342f18f0303c60144032826b02562d82032ca4f00ca1ccc73786091fd9078e057825103c61272133cdbd1b8e0b6c63b42518046093e36e81388263057409840af80461b740578138847f2dec6fd40af847e02bc7f586fa815f008c36e80af0a7d014e02983f3104902be057823f0a52062c01185e304a218e4249824f0aca1e6c3af8e8c849f02bc11f80230dba261c1e685a504a218e436f8b7b049e2ea2128c0230bc608fc0578529041e099c15780230bc6124c269820f21ca0942133c023041e178c11f80af0a52099c157c4810c8218241af8e8c84cf008c36e8987079a178c24984d109a60fb43cd8812815f008c36e853f047e14a401186df015e093c37d823e815f008c4c386b10dba0f3405782b521ca02dc128c15121c501d60228074847f008c10ac6dd0a71069e359908e82270f6c77841018bc62a7424940f19aa235741288d52816706b4648407585ba3d2a011c023022638542df8e83101e02cc0f181ff04020fa41f180750dc21b2c07890f51d9901d670a85c50e1238d427484a500ea1434297861f0a3216741fb823f069502ce01181131c2a3a0c0d386db0df642ec0808b29227e02ca080c02302261c2408041a78046044c70a84670e1213a4358880f0dc2129437d8693108905c61f583e103da386c39541138046044c85a91910d8220fa089c11303c607fc10083e902e21b6c5b5417182260fa410081e30046063c27486b1101e1b8425285070a7e1a4c2ce836d04ca42fc422413182ae323a03bc15700ed044e08986c10d8a069c011818f03160f9c3cd815108da3a341b681f10262107c133413189d21ac47ae850d03d608548924113834e05c40118191022613a440781bb0dc20f9c34384a5170604c428c851b0d36205459385a507fe098c0a883ff02a601dc5a241a7834e1b6c09881710046093e1f68243a1ee3a320d3c171101e1b845de813082e3008c40786c90dc2007437d4113804605c407c811302e2008c07c84e9101e45cc0f18115091a14d437085070d361c4a0cfca9b11622ac20b8c02309d205c42528ec12292104c84581e90a0e146428d869f003a23820b8c023101e1b848c48131227e407c08941318df6008a089c0b31c3104061ee8bac80470404011816f0262044c3b3410187b605445198171004606ec0ff820107d20fac1f186db1d460db443e8a930cba198c19981a70b3a093c132810103d6032c0f98f05058e16940cf410182e2054401181ff04020fa4751865d0cc6069c51986db07c60fac1ed81bb048604020d3ce87151e110428441018d0e1a6c08081a71185090e43e83db02a2010c5b0850d0a321674121842283d700c440b8ad4834f3e3c60a81a9184e33b203ac50b01e22d9c02980750d45067e66d8de9096634820c4c50b00a620620b8c023029b07fc10083e902a22daa07dc3e916c103c632d8506817730440d38d44812737a466981a91a79008e0498915012628cc4078bb30b3e03c40118a330126203c05d859f1766104c16280fd17c60f741e486e100e614148248407112102ee0f58093a1da28cc04980231652216424280fd01763c3422f80fd0fa61e6c07d8f0514ce05342768bf881f7) (ReplayFast.packedGroup 6 0xd460fd88030c1623fc097854711e238d429f84e9003a430c8cc83a303d600c4280848a83f7182c0fd88ed0cee45ec09741fb8c1623fc40188fd102e003c47c86850abe17dc1ae88e70bb61fcc13f83ef089e16ac475865703a61384290817d0a6623d2007c60b11fe003c47b880311fa205c3f58e171d8e182c0fd910b0c1623fc0978547052a23c2007c5951e3e182c47f81fb08520d74473880311fa226447685150bbe18242c190c9001e15b432d83f322c204bc8c783511cb107ee30588ff009e148c0fd885311ed148e47a81fb11ee182c47f854d0f6223c20fdc60b11fe17f4342860f100623f440b87f30f760c442a3812f11e211840fd8577085e103c2c4857b128a08cc61441fb8c16200c47f812f0a8e23c40fd8e3486bb0d7421482870bd620a21aed08911da200c47e88170fd6233470b87f30c1623fc7e183d111d60d7447c85d30c9243e432788c90a46222c47a435d8c1623fc40188fd102e1fac70b908911da0f441ae88189007182c47f804f104a182c09788531c6223dc0be806f0c1623fc342882d0852209447588ed22160a044018f20905b209430588ff1dde20b42a3812f0b0e23c471a8e310a6a06e433d85e7172520a630588ff0a8e20a2416c309105a0a1c7248c3505e920b630588ff0c36013a414c12f1e0e23c2388c7111e89209630588ff11162dd240cc6df11f5205e40b8fbd11e5205e40c88eb075a0edc40b88ec903302fc47383b10a2a23b240bd08911cd182e30583a70da623f440b90891036239c1db88ea8c17427447988f10da623f440c88e70bb63ef43f9878b0da2182c30c88f914b210a240cd089102f23b436b88f90da623f42e9909d11e2150447a8fa51116381421488eb02fa205614081d2852b486414a4401a4321002379d2190de5032690c80c88bc348642f044eba43213aa328d2190ca1161e90c8586902748644434213a432084a0c4d2190311167690c859c83d748640f5480fa4322142406d21915c5202e90c881281c748640714351a4320d423fbd21910891cc690c87308a5f486429747dba43220ea3ead219107103fe90c80fe845f48641174483a432120a3e7d219178116e690c85b88f874864412470da4321c321cdd21907351cb690c872c8e6b4864893449fa432127a2cdd2190b35121690c8816861b4864186445da43220321bcd21908b90b5690c87ce806348640184085a4320212131c5591bb508262ab873482cb381c2ac8d86816b19a42e98e8f0fe21e043f9878b0f76157c2fa858b06f228743418d391f121214131862102ca113c05a87970df20b541048234890b17d42c58485214218823dbd09d0f3627f482689f70f6e1b544fd47b78f360bcc4f9479b89a6008a3a8c7511ac91e260e38c588ef7217c86841278d02049a19bc27d066d16462c8858d0cf91d9e28a806e8a5b17e48dd42959c6206540c984610d6218342ef85cf0e5e0d4414a841d0ca22f0c296476189d21ac43bb46618bd219823afc681211a43423aac87f03d90a6619482988ea315645aa44018cfe100433247338b122982391c3bb0c85188e49b8023139a152c2a48ac9213a2aba131c25f04c6188a380c0f32421178635685e11059118e3d884628de71c041258e110c2a091c149841f1052120c0a78fcc8afb10d482b454f8afa44ac4c0854f12d51bbe00e913e83fb07f488346e9803a1472365c02308511b1e011898a8d87152c49d46b996562cb444f40218bca0082060c75501811a7e2ac85571bd91a5644580228b4b0074351450b9d862bb20c3c5a5030d0a9e2ed8f470d2a0a9a1fad16107ea1464285442f9ec610ba007c5951e3e432400746798cd21a0487344d38da23e94253c61102e911e61e783d5129910fe341847888530ddc49384290a862472214c43f0852246221fc3770a8e249a214c43f0852222c48983ad124a246c36d8923094e248471a88530a6a247c48b8b770baa1afa253d093087e0e9c21483ad1036244a21fc377124e202c25389210a8e152c48c88e908c2133c74686fb02a238c421f841d031e204c56244a7894e1e241bb89270a9623a42748e8d02a2103c26989230db60e1c549918f1d46400408e818f0466207c8a3891e89a70ddc49387890a8e469c48c8853123d129e3ed87eb2146249436d89231236420c1bb89270a8e24643508463123d0dde85286d50dae248c490904d213a247c15a8918856f162c46e400b82ae002c1bb427184e2134a105c4a704160ada32ec3b303063512275c28d0d85061e2758186894b19a485643ff9d8625342528aec81070ffc0414651901a3f8c018464b8dca3cf4781464987a23d243258eb08c8b1ec44f54033830a19bc19283ad0d7200cc3f585b70ef5190e2fd8a9e8c7316242c592168963025c25845879d02161a314c78b0c5116062c08274830306040c189e08c53174c8db461f922238bc49d45bf8cd2164a2d5c7f30f7619e43288430845717dc11545a995ce008a2c9d16b06f1102e205845e85c7060c171427187660eec51c425d84ba09c44d2425d804609722c3c029005e11943e7458183be2d12203c40704e915de2308ef486fb0ecc1be86430c920e3a284c1811d2a2baa275c7f712060eb44804189a1860622269cafd075e294a268c683090912ce4da83d1018912960c08882891b186c4d944858bea15da240cd050396)) (q (ReplayFast.packedGroup 6 0x1a2a412c1910ece25a2200c2331f9e258a1efc1910da625a21a8c19112d217dc41241918322259c40c827912c60d44826896a86a306444b3881904f2258c7c987f30f16175436685f7170e152c0078987127e0d442ea889907be241c05f892c85f316242c5903712c5064635a84690a7e11a430e84d502161b544b585d5170e152c741870909d2003c0c8818f0f8614ac49f84010b9a171449683df08520e1c17c48298db6259a412c6d312d520662348b22902f04bc07f8b869007151c4b347e18b1240dc76c43779f4a0dda0c4c28b03111e7e2a5800e815f02bc57d476d8ae610323b5c0230e7715145104733929a008c2a289e28e2303fc214438d8f3e233478884e320b107ce11a873b071903560f981ed01e6035234fc54312f519e67188e350d821b147bf464985de2ba231ac64914de18d43698a6c8c6b18d433c8a690ba6298c83782f30fe21e0434f8a6f0d02151c3998e128d3f18d433c8a6914c60bcc82680c48cf3192436b8a6e8c9319242a18a648c9313a4358854b135610a441e80228c6b18d4365864911162992324ca6b0daa150c537463594d61b54537854b135518b60f086348bdb11a405683c9103618b43b68b86881702b4205862d081616a42f680c08c5b008c3b680c088170f244b58541130214d422d88c4815b0f2c20583c90cf2192484486ad208604bc388869f0ed602b45768a8b14260f3c316881b157d02b6324854501591c4633c82150a8a282234fc7810d3e1e0433c86db16b21a842318b508d3f19e432486db11aa1a8420646798a6a38d2205c3cb0816192684486db0d5a410c8c4815108c618cc1f4913703da047c3aa463382a22d847ca83488b3305241b7440b8a9602b61e4881b21120f2410f819b10062e0405686ad0cf6086c2cc840a815b0f24056828d0eb60fac5cb440b890a102c3fb45a791de19244f843cb8b4e17bc36d83c92112194c1e58917127a25641e8868121a21ffc3c0823b0d42384c4aa858910ba414a1e5d0890b4e18cc15e83ca8ca7186c184879c8c671b6c31984611f62152c324c023138227bc4e98653135918ce01185430a9627a22d3c5a7162611847d88a731116257401189f1154e08ec092860b00022b4a305c28107560c9443945a78a3e443c4ae80230a8a27c228bc78b0f1e1754239862501420bec7db426f84ca09ba1d1c69f1ae215546b7438f8aaa317211dc23b162218cc36a86d3161a2c3c84e904d16060ad4584423b871e08ec57389e6847708ec5388517161a0e3c7cd8acf0c660f4c86888010f7645c4119824b1f9e2c221c7c517161a1a0411d8a710c6617dc55183a313ce25441c78acf052238b43bf8e2b074e2c2458785510b16234c10a857922f5145e36d85430a8e085488b8b02847718cc11d85890a2e2c3c2e985a7161a182c55183df159e19dc71c805f070e13fc351460b8c66145c58785d30a2a2b3c32488068b4f145c587823b0b12169c7cf8a3f1132145456745a78c66145c5878aa30e221f8433c45178ece169a11dc23b0a2e2b3c14083d10c66182c58786db161a4344400878b0e1e02fc51f460b8c6617dc2e986491d11145e28a823b8e222a8c3198517159e182c58686db04762c3a305c6330e22145c56785f70d02182a28bc633211228fc2eb82fd0a2e30c411986810f522c32388c3d50e211f861dc89508c672c2c31987110dae152c58847118746279a319cae70c6519261d989508c67279c33f83271eba151410a460b871e25422d3c595159e1b6c586868112a20e3c2fb86dd16150e3e55183250756008c1c789e68b2b222c2f385938a6e40621d1c02312a108b62d3822d0151085610a83a315be148c30584d3168108561d18adf0a46182c5a08b3f156a1b5c59d85d3042a18cc2c942158a460e8c56f860b16821b5c59d8215001a0f742ca8b61140116561d18adf0a46182c5a083cf0b273e9453f45238da625b45a082150a460f1c55a45238672165210ac52316821b5459e852316821b5c59d8215167e42748268b19056a2ce2291c2150746182c56f42158436148c5a08593042a02fc5244215874614e436d852316822cf456f82151676192455a87110ffa1da43f08a011c7625b23f0c523168219245738ab48e230e8c56f90d107a62b9c50046498672164a291c6d30a710e8e2918b410e960ef455a83c1167e1c4453f87e1168218141df8a4912da008c50083d50746192459e47e1874e1c4453f83c1077a0efc59f8a4921562cec2fd864905fa2cf445d904d16711c462918fa51681193e83c87f28c931b545a085938c92164a305cb3f0c1629fc388864f100d1c468f88b3e8c9f2cfc2ed864f1491182e30585928c9f164c05f8649804625b2305c54701fe2c62291c52312d9165601185938a962802291c54b0b522802290c1170061140e4ad86d312b9122e81c800e874719b4340918c86bb3bac3aa41fb8a0621d2027c5c70b8203dc3f0403d824a00f2007c60b11fe003c47c880311fa205c0fd88f70bee0d7447385db0fe61e2c02783518de610a2027c1fb11ee200c47e860b11fe003c47c835d11ce205c3f9878b0e1e16247e3804e83f7182c47f800f11f2200c47e88170fe21e043f987bb0d0a07ec47d86690b1613443d0840f0a1e39dc2c941fb8c16200c47e835d11ce176c0fd801d025e46440be835111da09fc0e9871111d5) (ReplayFast.packedGroup 6 0x14fa06fc41506ae0f5c2e7402787d60c440dd802700b6079c0b3911509020c640308209067207dc36c8db5006a0f9c31d863f187622cc06f84388413009c0f38167022239840dd86310c6e3f6410b41e7804e06ec18c831100c2016c1f583e1080d02664428216804f0fac04781bb06220c7c06887e7004e009404c860d0bc214fc72c8538826708245a98d8480a70b042748151070e0db45498e8d100a079c09986db06661c3429f80530cc10b9e2a3893e85830e1c37d847b0a36007428c880f061a0fb20d5c1ab1a990ae60a88e7b004508764a483b1131907460e8893b043a150c498421d83a20874361800e843b0ae4718821d126a11840c784cf1d1a054420e841910162b1210ec21d058219a40e8893b0572214c4998e91143a162c3f985550c510b0649c81d1057219ec27486b115221b0c0078e8d083a203210ec623043a1b6c49c421d8c4624bc35a82b903a224ec10e879e8573074449d85471259074684e86d30dae1b5449c893503a24134499421d927219bc15c846312660b0428d85191d9e1adc418892b0bb624d410e890085830544419850685730f6c49483d10e210ace4ad812913110ac627783fa84f3060c1c6425d88c6030212cc4f7118106c65e281b084a318dc41142178f8245e2109c02304b9081e0118250816303f4058404f8b96013a0f9c1e91119079e3318212810301f404041e586661f7a0eacb2d03c90746196862282f307dc0bc407581c201d20e2c331042d06fe001870a837b12140e241b38756144a0d1c14b219105be4f183ad144d05564e88867154103de1e983d50c6903b62ba881081cb091c13c81b3176e07745ea40bb83be078461e408b84a2003a039c5430a8e276471a89d480271a041e88b0721f100460018b8500220c145b98011171606fc35885cb0b861acc1f08ba305ea2e6416e89ab030626ca008c6b316e6172c2e183eb07c62e8c5cc82f5173e075416e838b1355000e009800320ca004403983dd021d01ce001801320ca104c00883c507c6386c03940138006104c00883c5004500460018011170a16a483240118006104c7f480130b52419461a86b117462dfc5cf813f0022074412840138006004c8328b9f0352059c5bc40138826008c0f382c506fe0ae2008c5090565000e0098003017634cc5c2855701d9000e0018023017605bc0098b8521d5000e05d8701002602ec0b38cf717c234cc45a808b06720d4c1a78d351a7a039400180f700222c6a07bc2e70fcd000e00980bb116a022c1a78d3d06a634d412d8b8502ce000c0764011854200446a340e5802602ec45a808b069e34f41a98d3506722e140b380e501db0b5c6a640e599ee34dc12d8be11a6603940aa8047006a000c0768d4b1e160b4c0a186f90dce109407b40ed840e096c21a81f304b20b4c3f38d3a80072f8469980e519ee055402380350932000c6a484ad1a962dc4076813c81ef2e14069408b8026022c7f580ba811734cc2ab8d4c802702ec0b3840107c6022c5e783dd00262342045c40107c602ec34b82d6802710041f083df08020f8c05d869706ea011c68d8157021a2dc43ab871b0e2e1bf420f808b03461c542be831501ee0f0401a871d0e862c6c27e8f6d09e6004c18384691b1a18748f240f781ee0d4c27d90c9004613f414d82b105823cf488680ab0b0a12a46c584690379107e12d825f078213ec58d40ed886a1c6c38a86f70afa03b45f64401817622d40b390f31cf60fa445a43dfa2e202ec1ef88b51c360f741b643dfa1e602ea1e0cd5b03462fda1bacbd70346341a0d5cc1f0356380217cc2f917ad0d46226887a85f306ac69042b38302284205dc59f05660f8c05d8bcb03562f32159cc9d17c206cc05d83e30b3d08461088132853b112c266808484f332440ee8c2e848f345c0ee8c76844308840e381cb17aa419461f42219a062f9c0ee906518b104ee0b382d70a0d04a609d8279044204a209dc279044204ec40c835106ea0f044bb89910d4a11442fc85d508d23d7c17c87f30b121e3c3c58677056611cc31283fd219e244417e829d08523ddc4c282470a7e14ba1e0c279170d0dd62a3813a86a304ec2a4800e84f308848bf827885f3175421d8f5e84f309e411082f90daa263217cc27902762064234861d09aa0be436a897285f31a9422885f90baa3d7c5d287f30f1e1e2c3cb856f08e61884312829d07fa16242a0916f12fa1c4c4844279844204ec40c85d522de09e435f8541209a25e213cc97504f241344b742218da6064636d81911006263a0c8c1910d5a04ec40c85d508d219ec10d85470a6e25dc27486bf152226147ae85490426003c3e1841f1d19064636484690c3a13541e483c10da61b6c09d881908a217e42ea8ba5174e0f846ee85470c3a2534488827f05fa1efc21487c90fc2188209dc19112d220a40c8896910321754234835107be25ac412893f0442241c2f782f908520f4486888010f1e1e2c33d86250c420bec2c4858b079215a44b183fd08e20284595813a85f3088448383df12d606444b488190baa11a417c91b70f961ee41e483090f8a10041ba422187be209449f896b0d4e0d4440c85d504fe1dec21482f90d1646dc4b087c708a608844b180c90a9d1dee1e882fd0ef51a2e1ef8825127e25ac34088190baa0be48db87cb0f8e1e0470b90d107a6003c4af866b16ba))) (q (q (ReplayFast.packedGroup 6 0x1b2436086c502e604842648155014a177414d86d308d2000403786db035e30345fa8bff075e02bc57282010a221afc60d80c51eba0d34040812310810626364812109920554052829b0da611a4000806f07d6343c4208b65181a44541d78c1b0a222b920b9c12109920554052829b0da611a4000806f02e606240ff86c9035e08346068bff075e0fac572884116ca144488a8c1a841b1b243628121014a0a6c3698469000201bc36d84d5117a21547d0820d18022fec28883af15c9083635683212096448c30d843d097d07fe0ff8c1d1c6a13520ffc0691a1e37720c4c219024213240aa80a5053611a436d829f202206240ff8fe50e3201a408082e083ff1b6c6088c1d07c621547d088d08313008c14d86c9035e1ecc0c4885503ea155c09a8fa1175106be7f2871900d221240d741898f66100c5f24173843204842648155014a177414d86d308d20004356817303120a7c2f3906d07fa11c43c887d10c4217cc82d81b50b26008a0dac3ff03362f843648bda8313132405285dd10ca1f243c687451ffa11cc57685b7234105ce2c48eaa82ab05541e3812108d20af410d4155824207fc26486d3000201bc0b98023024213242ea86d3000201bc36d86ad079217bc10081551412274428886bf024a0eac50d81890cf6284c73f8cd919ae214c79d415580de000409086d30bde080401184c90baa07dc0bf8545036a2aec55f85110d7e1574560867b0f561f143b4815514be1fbc1918f5c836b04842a2817f03ee17bc1e484c90da601bc1d581b50aba15242888b1f042a11844298fb116862a142c5842b08e906d61d5832502fe1ebc3d587690e4a44d48f581b50b6616dc0928517150908067fa802309922b9455089e30a2204940fb855d0cf621843d641ff8da60484000806f14a20f242f78afb08d22d1c28880bf00461e0c5638a210c160eac0fb817f152a06d43298729057e1ed42ae4173804628f45258a35134e473c288812503ee05fc0da855d0e4a1eaa0a2c023158e28840bf90ee82431b4c090817304360af409081730436051403786db0d6a2a9c28183ab154e08ec2888023024a14dc4f881f702e2328c0f18cd882e7048411d81450d6a0e9c1e383c90a062a9c5208023024a0c9413f887313e104860a28121079205cc10d86dd045e07fc2f6876a83ff102c4c5412182e601bc09081ff00460c544bb851109c61aac03786dd131610fc2a0898508c625aa0ffc06f0402473c0ff42018a8a003a0ffc54503133fd450489d109c61444192812504f21e52090c67b0a3e000435683c7024225dc5258183075e25dc1fb8ae7033628240fb906b1a55048636e83c700de2b9c28884e30cd60fdc09084f90f321f942a2840d0d4228820b9c173231226020b9c1730db601bc28880010dba46245ab85ed149a09fc1d78189078e2b9c2858a13033607dc6a181e31a55062655f8023064a04944398a1282e74624291414580022b4c0a2918915d90516000814500021cca0a2c54515ce278a037c6db0da601bc4c7817300de152c007814500de1b6c40184e902a2214c89b863282e705cc037879e82e705148c4806f0db61b7433e86d301fe06444ac41458da61b6c037898f0a861b6c037897c81f71cac24481ae80df1b6c037862301ab0f1c40d406f8db61b4c19c802311aa0ce403786db0da6035407d81450a962bfa0a2c6db0dba1b4c06a80fb03ee0ce401183ab0cfa152c2a48b351c6a1b2429a8b1721da2d2c2648ca30806335a07dc17d0672008c35689df144a0eac90584e9105e285c33c86850c360e444dc40d58db60ce401186d301aa2894718920a81ab152c2a48e311669032e0a68ed6802b06240a680fb0d2608042ce815101960fa41f183eb041a09945498015008217c420491b50592172c0298ef11d0a07ac06a4015840205440b98189029a03ec34985190d361b6c06583e907c607fc0a287d5002a14e424b914106aa0c540c38aa8828b053410080fb0b3a054406586df0db600a4016845903d641040a280530a7106260a6820101f616740a880cb0dbe1b6c1f18ebd0312430c145898702e600a422c853903d641040a2420d82a21272065c0cb07d20ae2065c14d0dbe1b6c34383e907c605441f581ff040206ec029853b06860fd422f8189041a042c73c80cb1bd634946fa884719c9032e8ba842908c60bd45dd900102322a4c742876f019622dc3fc824f05ba061c616420d90ae40cc106434389aa17646938ddd00ee37ba196c953025225ea065c0cb03d50ca600784291c5a11e218ac02303a10c367398329023a177c10b41db8c3a076a03bc25f00ed0bd65dd81d085b70cc48ad42c19fde0da214cced30ee23c72002c229000a0bc2128c287059a16f435c424f9b56368c1a18de8841b412421b8504841337240e581c71845079e2f1849281bf430c0dc402787d60c6401383e1069618fc085870704a2445445a40278dba14e410481e707d6093c35880270046261c0c583e107ce037a013c6b104121b740f3802707d60c4418c831d058214a402d83e107ce18c431b863f082a43342e78299041a084c06b855905b622ac25089c2858308240f383eb049f0f843954209863e0c647b88d0f0c62296a0f3c24f1012079a06fc31106320fac51b863101bd079e1f591150222009c18c83e10c6218ec31b86dd0c7e08fc20a82130e5a) (ReplayFast.packedGroup 6 0xdd60008b0086d300045a64363800247da1aec00116bd0d5e000919086ab000474a435380023ce21a7c00114b90d3600089fc869700044dd43438002263219bc00114a50ca60008b3286470004511432180022bf217ac00112fd0ba6000890e85c700044a542e1800225d2166c00113050b260008968858f00044c442bf8002284215ec001140d0ab60008a26855700044c842a580022782151c00114310a7e0008a96851b000450f428b800229ea13cc001165d09de0008b3684e700045b4426780022d6a132c0010799098e00089ce849f000429f423b800228b2117c0011489087e00089a4838300045a4416f800214ea07ac6b1050e2be415682f081a300040b789d08137020c0b380d107ee026a068c0d1039a076469540d19aea070469f409b8342023c0dd906501360004368874b213a0ba45958186813738740009095030e068404781bb20ca020c0b3872b043e074404d85c10b8e1734146828705120b0c16a80f707da0b1c1c3836306c22e3c11791770ac60eb4192902b12ea25fc39c8982813700040c381a1011e06ec832808302ce1cac10f8273047603d4184831301a20ca404d824f095e1b842ce8132849f000444e8186847700040c385eb059908be2e385cd050e013c86584b4843f023c0dd90150106059c395804d8376013210dc001145d08363f4827707d9080664981a919ed07fe30c86111519071e1278bf080231f0400841b58032305a0d7c6310c6e10520c8c94f025225920c4c18903222ff414f8bf283230a941518d98831336946e382a11815060e26a870682e71d442ab826282e3177419b40fb81f62eca0acd03118b101362a4804c82ab17342e2846708ca45542418af909e219920a6c5890b1640dc4e4414589d2135c295406f8772003a031c06f1446003c2e98063144a1edc7d284c70a8226e450787231c0a222c4d1817d0c46422440a89de80c718740378062825700c424288b8824735fc0e58c7a8167071c05941219a2a071c6b6411d83be19d2039c55900e5044e7d2863481ab04ac13340b9971a02be0f081cd18a502b600086e081031d3457840738aae321a034c0010a7100fe20a87790b9d00063b3803f0102000403986c90c3a00342e48706800300042a5806880e70f8c01f406980020354034802310de035401f80690046066c5c08081001a0f2400086ad07c61b243ad8707106a238c2a1807307a21232040c0d500d2008c00080810dba0c6a040c0810d9200fa040c0010a8e152c06a806900461b7471a89f8807f00042a1803f01aa01bc0008069004602b405780230d021ab42a58547138a27cc41b8081136102be2a589d6815b085401fc0010a9600fc06a806f00021a0435686dd00d2008c4e589dd141a20dc4db854713f2020630d8678807f035401f808100de000428886db0a8e0354057861d0cd61b3435680b90b161a844ed875f0fc61eec268840f023a175c056821f0226169c4f28999117a21da056c6cd10de02b44ce411d80de1a843f187bb09a2103c3c5858b00021afc2608d3905b2044c43789e91366115c30d842e8227000436686db043e169c2bb89e48173035436d80010d9a029410f85a70c8a2792057c61d00de035400086cd0d5a11a42ea84c90d7e152c0348023014a161c33d85e709d205c43328a91102604745c984d90f260fac1848317108209d481984df083612ca052c25d14150206011806980d203540e840698ece02bc0008081085201bc34080a50c7a0ea400086dd00d21b3434f85430a8e24240568960814b0294057c6dd015e02042148535017245dc4a390fd07920f8c1f0890305fa003446d40b980021814037868107a20a0431e8eaf074e1ff471e876902fa3c82057c6dd00d200043668957017224141e580ae817301a44ab806f010210a40008767127a0f448b28595125502be2a3894e8103000403480810a96003c2a380ff129d020600086cd2312205a034c67b0ece01a405785e708d2000436686db0102187405c81908103044c00086dd0101044e03480af0bce11a436d86dd01731e1c74640af80021b3409786db0d5a05340a8835d019502960008543128502062a3896480d3003c01fc54b000300fc369897700021b6c03780d503a219b403481210322175435684c90d7e26142f3867b0c261ec42148081001e214c08980ca8103175426486bf130a253423c839510a62602034c03f0da61b744c5403f8dba048436980010d5a05542ee80a501022bec1d7827f00d21b1436480af01722d5c0da815903060b8c011874917b617cc15591870432044401f40b98242055404080010da62bec13f83af014a2d1c4458144815f00043698afb04fe0ebc09080a5053611a45a3884907ee0512034c15500021b4c0408afb075e0a6c0908469015e45247f2871900d202e46a28dfd0306130c71a8b5681731b4c1e38023011e2882057c15500021b4c0408afb075e04840528c11078e0f8c0118bed03ee2882040c1550536048423480a5099205cc04080b900d213540008e35015e38d4369800117c216a41ff40b9983a36c47f280b90e3201ec03c82e110960d4c10d408180de04840aa817305361b4c23480010db61b2404084d510aa438429b8fa109921774718885302fa048c57286bf0189048e05283af04fe303c71385571da902be2d4819a8103048423485370312)) (q (ReplayFast.packedGroup 6 0xbe467b400b82ae0384005915106720cfc12f90f319910386083810d0212417c64e4093839e06a202bc003039e0fac25580f901260e8402b80e10353348403b8dd081c3000c10082d10352313464e8d3b01c20b741e141a98716043415283b9001501661f481e30581015e6fa8ce50352351a02ac6f90e7e1d743b9837b07b21a1c159402b866600ac23182688013015402b8059054200220f4c1e905c1025e04b811721861942194c9e313a2269c338820a86431244127431b849e14aa158d0d305610c2e85b8a7c86030c6c39d8b5685ff152c1ca42fb873638b2156c1d3055908be0c4822e85cf135c76f420b876215c20e9d09d00de0f34105878b1f4a0d2c0e9828d05ce1c3c10f80bf04c6427403784c70b5a1b5419187bb057a1b4470286111e9a43b4151800f1f9e0494119842685cf074c36a904d02d5094e84e806e84171f8c0e9828d057a1b5482683230d420a8a0e9c61d06c501be17f80c103a601bc17f861d22f619dc056406f80de1b7c4fc406f93e6074c28a89f913f6144412989ff00de1fc43be868105ce384c2c4820b0d1e0dc40e989c3065e42241b3800f2192177c806803c80df0d34105806f03a50b9e1a6820b03a61f74375806f9f7a0b9c03789c284a742ac0e9423588d2093a105c34d0cde27ca0e9c9f306023e94169834d13aa20ac41389ff03a627ec36f820b070e27e48d589c305b6174c5798325075a1fcc3f580250f761e2c46680c115f21bcc274853313ee05f42af86850726195c142828309ca139c37187850e7a08d42188253045508d62c6858f082208d48a341d3869a275435286810a8627d435882fb13f2419c4fb855f0bfa177c1858589128a192c4cd85db04fe3ebc44584e90fe6270c3cb918103a50c2e34082fb13f20d342a189f50a2219bc70989db15b63ffc119888b06161fb217dc511069a174c17982fb09490c061a689d5135e0bfc4ff83d10bfe082c4e142ff801e1b5c1e489f885f7162481b89f685cf0d347d18f731335082e2a1888b13e905d644586df06360e0428a802520e6222c193867f001e066c1ac806904160e9c00e85a5000600444638ae103f616ac0ba80e3141615344fb42e3803a3e52170c0971db50aee22282ba83af075c62681d918f9075e0f081d71a8d0b365e88d3303ae317a159c6cd01590a9e2628428853f003c2a282f484e3162c8268962826f131c09b41c38386235c4a641c385ce09c42a1894309d21ac48bb860d1c6238d412785e3038610543fb4271854e2504171894704e2174c2a38949053e24fa153c685018a151c231893e84e3150c4a180cb80a61e7a03fc0cb075a01fc062904d06ea09c449f86810ba6250414fc5110c721292138c0cb075a01fc062904d0a8e0dd2065c2e3064a01fc1668339030e1a1c82682ab0f8a10a48c287fd0ed2232406585470591032e0be885301960d54007407f8672061c1d3858b053e09c41ba82a706e20cf419f82b31f4a45bc03f42b38d5e162c159816f00fe0a1c184861908fe094203fc573067210a403f8e1b02a20b8c007819b079e0d5464c42b38b1615cc30e909d05660b24848807f05c20d1417d86d102a205241f6912f16550a9e14f827106ea1a0c2c585f50cda1f343a0840f04660a9c17a909d05921524746800e854f1514245407f869201fc1b6826f04d632e214fc3ad05e62502138c687043b1b3409f41ffa11207020f2c1e50c3a16a41d981c1211204fc05f8623213a07fc2a4832883ff174c898854915b107962d481c121120a7c2e9861d076618d40f283d71531079630e83b3213a152453c41c180ba18740e083b30a96295484e85491485070602e85a91219017602e813f8c3a02b202ec5d700ba0f7c3688623053e0edc46987f303fe1e2c84e8a79238618742c8852d05fe0c04826886d150615045448e0503ca04fc37d8549076504fe26388d30fea1bb430e850f001a29d479d855d19ae152409288de80bb0a6c30e82fd00ba04fc28a8271043904fe31183a9076e04fa02ed04d02ea017413e85fb05fa175c30e8623027e19c446982a70fe608643c5870f0a5a46e40e0909d15b107062c4909d160a17a42b6856b0e960d7c32d800d0a0904fe190834300460ecc2478d230e960f8c1f08f4d0171017609f81750c46070417e85d700ba1fcc3c5909d0a5a2c7209fc27d0c3a04fc1a181750c46008c192812510e60eca09fc27d05fa19bc15386430432131c1fb837f027e059c55943f78c3a188c2cb83b3213a008c4b343f585020f4430286ce87bf129c36843d78bee0df21e6c541057d0ece031867c86bb0ecc007408181023d341d2423d86ba2b3411e8ad30a86099c568435d847a2b4c2a6855315a2274c44580231279099e274835c847b08f44e98549213a2b3211ec93d047a1a54568423da13a1504566402d930201a4193837f04ce145457683b31d46284c0cd83ff03ee08f46a24025805a00940a78ac48797183428e8fb3153a1bc2000d115000107760ee878881030a447ba40018002020210ec0010439092600082488427000410942b380020aca1e4c0010f6d0f1e0008baa878b00045f74271800209c20c3c001030d0606000818084b3000412c43c180024252168c00105a1067e000819e8273000409c43af80022af21cac00111c90e460008736871b000442d42278002089a0b5c00102d5) (ReplayFast.packedGroup 6 0x1b7c03241a38c5e01920c9c62b00c906463078064830b183403241838c1201920bfc5e500c905e62f1806482b7177c0324157899601920a3c6d700c905163208064826f1b5c017c48f0fb200bc691813700ca1b543a583a7077e0e5c0a2805d1455051682686d10d9a05141568549051505162e981450d7a088c3f887810b7d051615a8549136904de3ec802f0a2a1b2a08fc2ad026e01ba017c02f07c21d2a017c14500ca047c169909d0da241342e38147065e0e741d28081001a0f7478e904d213a0b4c039904105323f2c0178239213101ce09982dd00e60e3c62d414785a6019408f86d503fe44e417e802321120ba448382b51215047e08f82d3028a06ec1978d23010202e20a2c3e30e95047e08f814500ca174c36a80630cd24274747864f00dd051689c909d00ca174c2fd8023062a19c436a85d120121fcc3c5852d04e2259a08fc6cd055a3fec84e913900460b242a082f48037109c00d411b8e3e0b9a086c1df03b904264c38144820f005476040eb9656075206bc161158502b630f82aa810b008c1244065815a01948fa8084815b01945a385430109029e00a801e810b02140568065140a0bbc032888b156e029c2a58b471f4a131454040ad80ca16a44b84085842a0196032801515ce019405686d1209a3e9484e80a71d820f6c0a880291196474404280d6815b019457380ad07b60192056c38d01d6019402980ac81d703ac0538fbd0fd6041c1fa854700ca042454380ff164104262a180ea820f01941ed847c81d701943638ae700cb03ac084810700ca15144458b5681d7042408380eb00ca029c563898b0f0607dc0bf81b28213152c083c0eb014e19bc0838fbd0e420eb44d080bf1395041e0328a2101d6029c3f588cd020e1a1434084db0cfa0e1c0ba89cb1f8626dc70890370496185416d80250882207c14987da820f1fac70b8065144203ac2a1913d141a26dc3588065144203ac053866f0a8e222c274806f1396402c71a83ad064a05f42b889a101f3410c12740eb80ca0bbc180406580ca03ac2a286491f4a03ac2a480a707be427455684c514ed01961c48d2300c903ae0758a0d014e19bc7d28e05111626dc0be89cb05de0eb411b913481d7147c84e840481bf05f41054033830a00cc1d683250b6216bc1c98efd0f45035e42783ad076228c2014cfa5213a054476081ed21c612c403d802907ba19ca053c0a7051a16a416340a78a961524139909d04f1024e7118e3103260654230872f0c3638d427483e1185209140188651083a121c08d406585de1012014c01f0da2186484e80df209a1b3403280931e9a016c15686a5047e1b5410683b30cd200a42638a15136e268413e85db1e8e1fcc24d8f76805308fc6bb8c791bfe228c02284a31bf24454280835f08de335c68e8df7119e00a40ad810903fa10cc06b8179218e09846e640938daa08fc06f8ec10da2186484e8075a27e4352032c6d10c32427406f80651e9a016c0374065a13a1b4430c8421213a08fc82686d5041a143c1f6837100ca1564552867d164a09e434186691fe501963688619213a007c8d481bb047e413436a820d01be37346ff8d771be603ac130911521a6335c4678df702b610cc03288ad00ea237c63c876301ad019613080eb037607043cd858b11523ba202dc0931aea078462b401f80ca037c84e801f0ec6016c826874b1d820cac740870280cb037c00f805b0a0e045c3a5909d0ec63b0426c405b8cc613b42748f791e09007e368909d16560c5c00f84e900b601a4346818280b71b4430c8b2b003e198c7bc84e9213a037c18b90d509fe07c40cd401fa09a42743688b2b003e00a418b85c50b76016c237850d02da0dbc15d909d02ce093c594806480b71b4484e904d0a0a016c26e835f0641007e82680df0da2186459583e70626007c2e2822501f22e742428313062e0dbc0538f370a42143207cc48501be141c28281170062105c2cc40df9dae444436880df013617cc30c86170d9a0ab47a989dd136e0a041ae86cd055a2ae436682ad00de413450a855f0fe6191c4f6908b0809037e04d86cd055a1b4430b80df013601bc82680f90d9a0ab42e987f30f16470c2c58e050207150450540df81be19a407cc6d50765037e3668e91055902162e385bb16560b2c1ee826f0691016602c909d07d63e942104065832245bc2a0832c80b7009c1f587070a0a040c26e405987ce009c02c80ad00a601a202cc05b010a051c032826d00b102165738b8080cb016c1f5814700b22eec3838147004e02b4081849f010a409c0d1836a80b7009c056805307d6146c28c836f00b209b40e481ef16de40947a280bc80b30b140e88135038d009e18e8311004e01641f3846310f101661f5802706221082013c63f07c2009c007831108520c641f58059222204cc23c851500c9016601386df07c2003c18c8311063a0c7c1f5809b0216445402d81af01be0f9c318830d03a202f402c81c7022e05b42988069049e00c41bc82b081c3045c08f810f023245a2049c1cd22cd019611f825907aa04ca02cc33518760cfc1044057885a33f2005cedd1f1a0f8c005816905ee080c39a80f30272059c0eb800f037e2f240378555096e14040d5400b9dba002c36a81e3209a42741fc400b8272002c741812e80170f8c09c83eb0006073c1f480590d0e015c03280930016)))) (q (q (q (ReplayFast.packedGroup 6 0x17f434280410c36001403b86710a0a005c286850f02da1bc417280c702ee225c40581f505c60fb2020c61b0082141425f850d096a05b4378889704821f6a020c61b081e10642bd82330fb500e607a86850bfa157c2a1808b000a01dc33886cd0d4a00e41d789d9064a404c4d98309050e1aec3f987f10f761f5c27080c10c363ed417880cd04660904122857b081e1414286816d029e225c32840398a8e01bc718817d0a8e01bc35880f50bfa022c00280770ce21b340078f990fe61fc43fa87bb0efa1c9c0ce80391c6a275c02081251f0a19542ab84f88083022c0028077001e3e643fa87270fe21d64103817d0a8e01bc4eb824f0c0e47ec7c28371043215640128197004222bc0204039800a01dc0078f990fea1c9c3f588cd1c2e1fc43ac87f30f76022c103854700de1184358829b0d0a157c33886a5064a44f41c987d704f60a1414180b701f2410c4d88347024a47ec27384e51f0a05848a580390b4210c207cc54700de1184270831a81eb150c045800500ee19c450580c50d620c942a3806f1c6238d40be820b073e267c07c89b481530c2430d8e31112a065a045c6cd011603040028077001e3e643f88781011642243668543133a0cbc2318a0b015223542df8095042a2e040348ce9037e27a2054c00500ee003c7cc908901161fcc3dd87a9070e2e0403482332192071c2188677003a41d2045d089000a01dc0078f990fe21e043f987bb0a8e01bc07a808b0bfa1a1410784e9000a0cbc8bd85bf00c61ea43498233200e1412045c0051f32214c3fa8727011602a4398817d041e1c8c2ac8f85140503d62a3806f012603d2080c24f021103d62a3806f08c2056c39740a990a6267a045c853136901de03b8005011601dc0079089042501de03b86230cee02a44df917b0a86271a054c0770c4600140d480a9132a150c4e3827f0ba61af43f58547119a13a43b0806f1e7e402a054c0a9050e17ac2a189c71e0e02d62a3806e815300144d481a90ba6201c4df80a9138213243219089132902a600289a90352174c40389bf0bd242243d4899521920bf40548589045501de34080051faa1fcc3f8878b0f0201dc4df8013135202d42e985f7029a18842aa87a0816b151c0378543138e118405a81d5139102d6002854700de150c4e380271faa1fc43c087f30f7619a42fe84e91c6a42a42c481d7049d01de0028fd50fe21e043f987bb0a8e01bc3348077135218142a189c709d220bc4e488a1041d01de002854700de207441086a50c361dfc4e480b50a86083c4e3406b800a0bcc341815b0f4901560ad856c800b0ab400283230d0201dc02a8eaf06a6151c358888b00de38c423080f5054a0e4430d8101035e009c17f889500d600940cb4101800a074c09f40f5800a074c09f81010559015602a82a5055a03d4080c2390a8e083c03740f580aa0a9419787ff0f0220043dd8005064603d43bf82a31f9e08cc1b383710a2a3e24336826281eb015415288010f1601dc002834b2112087c11385d70e1e18942c4816b1f8e131c037405580aa08e2069c28701e9015600787fd0ed20ab4069888b04c60c94464834b000a0c8c340866d0ffe1a9c1d583930b6a09fc14287d7043e1f141518055057903d635881af032207f40f8817f041a051480a81550ac6088a02ac3ab064a1ffc3ac88010f760d1c8fd84e709ca0dc401c80251f9e0152069c17d01a60e240c0800e81a70d5c15f4077855a181430185fd069601bc3d882a280ab1ac416d8af9035d00161c3800f04920e2411c805500ee098c1d584e902020d2c08c801d0a0e08e41248389070e015403b8263001e0eac080834b02320074012830905b60a1c358813506ce001407a82291852409c30d81f300060b2c2b2824f0922052c069413584720d943b04119804a0c2435886b909b20d5a080c24904720ab431e86850a8e08dc1514077911608e202ac2391116092400783c5057a06a41c3838904721a1c1318265024a015403b81f90202332c647813d059e1c7465e876521920dec12d8cb0820307d435890ed026a040416b8e3103b606942ad81b080ef0e1c358868700ee046473f40779996323c65183eb00ee330a02ac2bd001e098c0928249071209941e2821f070e386c0a4805519460fac76e8f8d0e6a2ee48014055870e098c0928249078a332c15681a903a607d40fc824b06620d940f78cd5197a02f41e88255196201540a1424b8ec208e2124c239054a08fe197876084730d4c156423790a601ba035c23907ba08dc10f827f04c60c941b8806b0fba1da41c9817d055a151c0378e3106a501ae156868100d60af211bc23704730e1c191423784c60ab48be834b050e098c33682ad06e20f9c3e2825105460014119874102fe08dc7838543057d046e09f8156805f187401740a78c3a029a014c61d0051024e30e809280ab187402a40658236019200fc61d003d08de8968064844b0f2c03241e783ce0192111d15d00c9086e30e83c6841f0a540324027804e0192106c64b00c900860108064812b0254032420990c60192101ca9d00c90806527806483ff3a9c03241fd9e0201920f8c6a900c902de05b806483df187410d41dd889201920ebc20f00c905ae30e816a83ab2bbc03241cfa20a01920e4c4b900c907068728064837f396c03241b39cb201920d7c6e500c906ae1f880648353) (ReplayFast.packedGroup 6 0x540a3401b802a051c0e88013000a070c00a803d054e074400980050386005400d803d0a9619c4192803904ca244406f809a807b051c01680048073009c069401b802a004c002801b028e00b62a582aa80570f4c093401b802a051c0e88013000a070c2a583eb0ce20054192801b098a10a40158911041607641a0402b832205fc1f1879c8037074400980050386152c1d682a708b600540d4898f00263e3435881d103220704132812d07d243cc4bb81e30a222ec200ac1c303a20c940098005002a0094338854b0036165c214802b009a1ac4718904302fa082c488402b92ba099c0944025802600140158025055500ae84e854905910096009854b0009006e0e881c3002600142cb8376802b07440e18013000a00542a58597085215147d28980802b0a7c009c01304ca00540a881ed239a05ec1f0800d0036009401581eb0eaa0a240f8402582a207b48e6817b003a01d4083401b82fe041c0a880ff0192030c0e28191037a07740d7880b021d004e00d802300b2004a00dc023030e0c5400d83c100b2070c1d680250046061c18a801b0782070c1d6807f0686014c014c54305e9009600a81c3064a0fb40d4837106860544083866d0d0247340f6817b02fa143c34787dd0ed223242a38429019e0b2200dc0a7028d004e0098147002a00a2009c015020e05440f783ed03da47340d48385070605ec44b8225002a05440f691cd02f607bc0d483ed0486008c5c3400f80ba0cda002c0390026282401c8013003614544f180bf134e09fc00285db004a286c2af837f064e19fc83787f30fe21df43c0803d005a1154271806f00d628940d485f5109a27c42f4822d001e066c034865d07c6196400e85a50e0e052414e403d9116006a012c0390026006c3b6888b1425006e00980390036286c12e8039002627445048025001e004c01c81a9144a144400286711f320ee409287f10efa00f427c83fd0c9a195456d83730b12086402a4025802600e400d8a1b10a601bc00289d10ba617443f9878b0d3a14b42c49037137a0bf44d3908913c600940be8356804b00e400989d1064a0e2400d8a1b000a0ca440a87c51379006e01c801313a2006c06880051f2e1fac46689e3064a018c01280411c6205f4194839304f607c2020c00f00c613a4020806f004a009c01c801313a2006c06880051f2e1fac46689e30abe19c403b89f11c66034c4de40778072004c22d81c10a6628ec4de404180de00e400989d1003603440028f970fd6278c1928063134e0ca42ed918106b500960098039004a010451240258072004c00d80d113c6018c00289d10ce206a41c385f524061fcc3f587f50f1623343938a0900ee0a6c045817d1e9e44d44de83d9004a1dd4054800f0ea601bc08f81250d3a09848a58302811713a400281a9070e1ac4718806f0d3a162433b8777108638642d283330b7101de01c801313a2018c00d80d1000a06a433892030fe617d44f183250abe269c19483ef02fa113c70c401b80c600e4009832f00361d84512401b8072004c03180412112269c00289d11c5e056c03289bd0c02003c3988195004e1fc43be86b122f613a409d820f0af2282406c85890a22049401e801b07fa1e9a031c55f0072004c5098063035228943418a09000a00e400989d10d4a1444271833b0fe238bc7de89a721120342031c013007200145098041144a0e1c4e885d10fe21df43f9878b0f1e1fac2fa867100c6162433b86a30a1e282427184f507fa198486789f1134e46e426488a680c700e400989d10072004c00286710bea174c50985d10fe61e2c31087f10efa003c2aa8e4714110106002803900260bcc5044039828e010401c8063111641344e4406384a600140a386d500c619a474887f30f1600e42e9852d0d3a162403b8541138e282c57b89b280ef0bf42a089c71f3e267201cc005028e1b540318669213a01bc82680391d221fcc3c5869d0b16040a01ccfa5209a051c84e806f0bf2131c36a8063000a174c09b803900ee031440a817d1c0901de0a38041a13a01bc36a8063056a001201cc137000a044c4da83ad056d004e009888b0071004e01c85150026150c4ec4013800a010404585431366004c4038077141d022e1ae8004808300141ae808b035200e41bf8099014a00948b882db0081029600285431faa283a04cc03915ee150c50540418fe61eec11986cd0bfa1a142bd840f0182038c22e82eb019a1214020408b807200140ba821c80731b342a180390ae6029401c8853016901de2e981a88073022c01c839501ea1a142fe800500ee19c435d87f30fd61eec3c58e171d8e151c03780b70d62118406384e91c6205f407c89970c6a04d408c85c1013104d63f887810fe61e2c3dd87470bfa16ec0c2870f114201c42c4849500c5046631a85cf0232103c2bd82d902b617a48dc823c823312fc5e184b481f3001433883252026082c4c940c7800a01dc04580f500720e542fe86710d76151c03780b7018e11843f987bb0d0a13a402040c7800a19c435d87f30f761a142fe828f0526031c230828f05260b5400b84e903e6143205bc0f5000a01dc338808b00720e5435d854700de1fcc3dd87f10d0a17f42af85430d4a27644ce83252026176c13f87d713661e5c270861b089e01041478293018e02dc25a40c7881e10742bd8483006208cc10240b78982)) (q (ReplayFast.packedGroup 6 0x6a401780a10032003c2e986bd0fea1c9c0fb81b6805f1ea43598ce300be059c016811707320014006832f0026002c09b803710ea1a4413581fb007600e4020802f0a4e15fc7e54041800a12dc01c8527018100ee02f917b03d100de359801d070e0cbc8248776805f093c243803e805b338c000402b955602f41f6401380260f8c71682970b9a3a4c70e832f21860fa47c680e106ce166c89d881f025615842c140119efa0fb2005ce2307c63e6c73e90891d72002c01581ff03d201a4008402b801604dc09f8eb91c46003473e80051f36017c1f18e1b005307a400c80690071002e35984e900160cbc3bb400b801601940bc8100802300340028015082643b408e400fa112004411f800e804b003400a8167080d0046343800b0a9604dc0dd820f008100360088013000a0034016401387b6004a006c00d028d004600883db00260046002854b001a051c0128011130a26040068541039e25aa008c029005602b43f98007001a00940138011085204bc7548b868023004401280690f7624444c7868313020034013860102e215044ae896b03ae39d40e4402b801a056c01489110bb600444c786830cd200944c0867f1d1e1fc43be8781111225da014d089017e001a012c00d005225ac2748025210a083a014c4990052093c22d80251d4201340024029801a38d44b588930a9200148908e83031e062c384815b0f9e001a008c1a9001b0034573800d002214540e140118712000e0018000801b001c844800d005610a42fd81d1002200a446987f30f161d1c003802f12220bf438780710b12086401b90232372257201bc00b000d00ae003802f005600ec002803701dd00ee75483e100b100de04980068057001c017800d12d615044c08987006d003600680068053001c01782ab001b152c0064011800e4224003802f04b20044003802f027e032c0144011800e00bc12c813f03a20edc2a180cb121100361ed8004801700bc09f4003800e222c0cd400186ae01a400180010056002c0b380050b3e419416640038006001c1ab800509a603ba001c13700160d5c0028069059a000c07740018016001408286af06ae030408584ad02161304357865f06ae001407785050022055c0068305000203ea008c16f002100ae1ab8005001601a45b840259116001a00fcf57022e140400d86990dde38b200dc5c70b9a3dd402784b4802b00940868c3f0396340a009cae7000d002600483b9076a08ea004ca2907760d3a003c01f07c6007c1f5801300361f040038187002a002438285670d710056009801b1d0206e40cd87c1022e0cac27585b9005500260038187003e0fac00d85a3002a0fa400980050076067c7da909d010a0024072403b802600de2a48004800f007c00d8013000a001c0a080370176091a01bc01b003e004c0cd84e91dba00dc36a844703c6141201bc0130036007c0cd84e90f820c3c04e83eb1dba001c0a08e81006e11dc01d852503fa108c10d85048077004c00d819b003e13a43e0800703723e34187809d06560fac04f802b046200dc23b8667000a00ec02080f70aa608ba020c54904ed00ee00a8013000a1aec2a4854b0fd6291c56e8a7d119a47ba01bc01b003e05041f58013000a035411485490615001e00f83e907d6006c2d180130372066c230800703e605a4195909d09d220bc74b846d041212ec25b8f8d049a17cc59585011772035401b804b069d00de31a801b003e168c00a83e9002600142e9837d0096297a003d09d0026007c1f4801b033611841b680070013038426c40078026006c3e081b9003e0fa41f58f8d007600142d1803703be02ec6898c8f000e2f4c688870505da04c407382d3031a343444080091cc500ee2d18005048e159c07980eb046200ce0c480ed0043152c51a401f80820084009801b002a00cc0c3801f007501060a3803b8042004c00d8015000a00cc2a583c080671f04002805b0d3207cc83281110b0100ae595889c80430084009801b033600ac0f98040805700ac00a83e1006601241548013000a006c01d82650536037402982df18b201b45f38ca5008a02241ee8d6d02ba097c37a86ff00a9014e0e58c2f035a2eda024c013000a0f8402480b90056037400d819b002a00cc01d85270042099414d8e810f8207840e68025175e0c3c043805306c20d9404687bd06061d3c37e8055846a02aa029c005004a045c27581cd03c21ddc1f083dd027e189c006853d174207943448c610bd60b2c2b186648093006c0f9801303360084020c00d200900ee60b803903be07cc33a4033a1da006a010c3dd0026006c01080e10d3100860108015002600140fb8032804306a400a83dd004e09940bf802b0536004c00d8e8103361f040028e1b022e07cc187821709d603740fe80b9013e00840c181a303260b2c3b7825700720c1c3a786fd0292010428090d3009200ec0f081cb178e048c25e8be6807700ec313816301ae1fec0ae8c24808342641af803d83ce093a01cc62d182d00ce01281588057004c00d87c120ca0cac05080050442009608681cd03c230e200dc013000a006c01281a120ca023a012c0150036009409c859e804b004c00d8e1b0106001200dc0130015005600980050386074419280150352006c01c80250ce20eb4019897d00562602019c1c303a2009401c8013000a00cc2a889768073) (ReplayFast.packedGroup 4 0x441f5811503120082005c6b30016004c197800f218638747168e93052e0f6c002801700be1ea4008c387022e004424280671f81005e0098019002a003c71682970b9a3874861832f0026002c08b80170256006c1f38010802f003c8618e2d052e387408b803107e6005a00dc00b002642240078e1d2186045c716829707da0064057848500b600c428a85cd07f6140420b880b001203f4012400980e600240064017801e38b400c8017026e006c00f813f004e1584100401f801e0bea00dc00f0026110c01240198376003c7498e1d00163d345e18097001e38b42e08e93001606ec35982c3002604dc0f78e1d178605147ab80db2186422428a802b0376440c00d81cd03be0844452805719f233ec078830700a211aa007c013001604dc35983bd19c60034002802d0732003c00c801522063d347ab80791cca047409f81ab049d00666718167005a003400280130052002c0099089065e338c0168399001e04dc09f83dd00320f841de83672192059c0068399000a00bc377816d0dd2007c1a88fa1088a00e4101803c805f003400281f7005e06cc127803917861c1a017c15f000a06140d1808101d20e8c0b988d900e60aba00cc0a30e32025403e807b00f206cc1b386e9030642647b2824c801f00b40be8ce3000a00341d3800b00be))) (q (q (ReplayFast.packedGroup 3 0x14c6528c170982093c2a4854b034e0da453e8a470e46068a009c167001642243e9800d182e04dc08d824e8013004c0348009001e004c844800b0a52052400b824f026617a40214017814601f437481328013003c0dd8515001a059c0089089001609d488180610146016c05c913f0011004e00581648023003c0dd800b001a059c0088109036900461488117026e1acc12780110bd200fa008c13f0321003e00781170376002c1f181670022066400e908900261f4c0994013801a0f8c0058c170cee0f92008c00d032a02440348c16801f422428a87a921920e1c197800b026e1acc7a890c31c5a3a4c14b8e1b01da) (ReplayFast.packedGroup 2 0x1b46818871008e446a007c1bb0d6600240068515002a41940058e6107ba09d2004c00907c6422428a832f00120fa41b390c90b4604541f5800b026e00ca004c1bb001e430c08b8e2d052e00c4005908900123a4c5be80b1001a059c13a400f8022002400785152112002c09b8167002606ec5e187d3001a)) (q (ReplayFast.packedGroup 1 0x4004800b07d23f62005c00900be04dc09f81bb0d6600240068515002a419400582212112009c007836d219243b4090803502a60aa405980e704be) (ReplayFast.packedGroup 0 0x34003881b00120014000800280130f7415c4007800e008c00280018376))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27389 : (runProg 6 (evenMask 217) (s27389,get4 s27389 0) p27389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h91 h95 h96 h106 h107 h112 h114 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z792 96),(R Z5013 u106 106),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1723,Z6824,Z1723,Z1723⟩,⟨(R u53 Z2819 53),(R Z7759 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4306,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R Z5273 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z7010,Z1961,Z1961⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z378 68),(R Z4752 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1198,Z5586,Z1198,Z1198⟩,⟨(R u107 Z2224 107),Z7192,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3376⟩,⟨⟨Z603,(R Z4882 u78 78),Z603,Z603⟩,⟨(R u91 Z1424 91),Z6236,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2649,(R Z7454 u95 95),Z2649,Z2649⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u50 50),Z5053,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u107 Z1808 107),(R Z6879 u46 46),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2880 u64 64)⟩,⟨⟨Z228,Z4502,Z228,Z228⟩,⟨Z1088,Z5339,Z1088,Z1088⟩,⟨(R u47 Z1986 47),Z7071,(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z3098⟩,⟨⟨Z440,(R Z4780 u78 78),Z440,Z440⟩,⟨Z1231,Z5728,Z1231,Z1231⟩,⟨(R u47 Z2306 47),(R Z7253 u46 46),(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3445⟩,⟨⟨Z653,Z4917,Z653,Z653⟩,⟨(R Z1497 u95 95),(R Z6577 u95 95),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u114 Z2703 114),Z7516,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4118,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z948 91),Z5137,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z6910,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2908⟩,⟨⟨Z306,(R Z4588 u106 106),Z306,Z306⟩,⟨Z1120,Z5411,Z1120,Z1120⟩,⟨Z2030,Z7107,Z2030,Z2030⟩,(R u128 Z3196 128)⟩,⟨⟨Z520,(R (R Z4816 u78 78) u106 106),Z520,Z520⟩,⟨Z1302,(R Z5767 u106 106),Z1302,Z1302⟩,⟨(R u48 (R u47 Z2403 47) 48),Z7356,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,Z3503⟩,⟨⟨(R u47 Z709 47),Z4940,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u96 Z1530 96),Z6732,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u117 Z2741 117),Z7633,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4210,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z5224,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z6944,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z340 4),Z4726,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1146,(R Z5546 u106 106),Z1146,Z1146⟩,⟨Z2083,(R Z7139 u95 95),Z2083,Z2083⟩,(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨(R u4 Z563 4),(R Z4851 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1370 91),Z5867,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u114 Z2600 114),Z7424,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3583⟩,⟨⟨(R u47 Z725 47),Z4977,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6775 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u117 Z2781 117),(R Z7683 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3982 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),(R Z5020 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u50 50),(R Z6835 u46 46),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u117 Z2833 117),(R (R Z7787 u46 46) u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4382 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),Z5289,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,(R Z7023 u46 46),Z1965,Z1965⟩,Z3072⟩,⟨⟨(R u1 Z389 1),(R Z4760 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),(R Z5667 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u107 Z2239 107) u123 123),Z7200,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3386⟩,⟨⟨Z637,(R Z4899 u78 78),Z637,Z637⟩,⟨Z1447,(R Z6316 u95 95),Z1447,Z1447⟩,⟨Z2666,(R Z7459 u95 95),Z2666,Z2666⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,Z5057,Z901,Z901⟩,⟨(R u4 Z1825 4),Z6889,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2885 u64 64)⟩,⟨⟨Z250,Z4535,Z250,Z250⟩,⟨Z1100,(R Z5363 u106 106),Z1100,Z1100⟩,⟨Z2007,Z7077,Z2007,Z2007⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z462,(R Z4785 u78 78),Z462,Z462⟩,⟨(R u121 Z1268 121),Z5745,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2330,(R Z7288 u46 46),Z2330,Z2330⟩,Z3458⟩,⟨⟨Z658,Z4921,Z658,Z658⟩,⟨Z1505,(R Z6660 u46 46),Z1505,Z1505⟩,⟨Z2710,Z7526,Z2710,Z2710⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4126,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z958 91),(R Z5149 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z6917,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2918 57)⟩,⟨⟨Z321,Z4646,Z321,Z321⟩,⟨Z1124,Z5416,Z1124,Z1124⟩,⟨(R u48 Z2044 48),(R Z7114 u46 46),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z4823 u78 78),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1313,(R Z5786 u106 106),Z1313,Z1313⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z7379 u46 46),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,Z3533⟩,⟨⟨Z713,Z4947,Z713,Z713⟩,⟨(R u96 Z1541 96),Z6740,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u117 Z2749 117),Z7644,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4238,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),Z5231,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6964,Z1924,Z1924⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z347 4),(R Z4734 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1165,Z5562,Z1165,Z1165⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7148 u46 46),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3325⟩,⟨⟨(R u68 Z577 68),(R Z4857 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z5871,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7430 u46 46),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3591⟩,⟨⟨Z742,Z4994,Z742,Z742⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6787,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7693 u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4034 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5034,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),(R Z6844 u46 46),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z206 65),Z4406,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),Z5307,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,(R Z7044 u95 95),Z1970,Z1970⟩,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z418 65),(R Z4767 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),(R Z5671 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2254 48),Z7228,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3417⟩,⟨⟨Z641,(R Z4903 u78 78),Z641,Z641⟩,⟨Z1471,Z6379,Z1471,Z1471⟩,⟨Z2674,(R Z7479 u46 46),Z2674,Z2674⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4090,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z911,Z5084,Z911,Z911⟩,⟨(R u4 Z1833 4),Z6895,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u128 Z2894 128)⟩,⟨⟨(R Z275 u78 78),Z4550,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1107,Z5371,Z1107,Z1107⟩,⟨Z2016,Z7085,Z2016,Z2016⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z490 u106 106),(R Z4791 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5749,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2346,Z7302,Z2346,Z2346⟩,Z3472⟩,⟨⟨Z666,(R Z4927 u106 106),Z666,Z666⟩,⟨Z1509,Z6718,Z1509,Z1509⟩,⟨(R u53 Z2725 53),(R Z7553 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4150 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z5189,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6933,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2926 57)⟩,⟨⟨Z328,Z4698,Z328,Z328⟩,⟨Z1128,Z5524,Z1128,Z1128⟩,⟨Z2068,Z7123,Z2068,Z2068⟩,(R (R (R Z3263 u95 95) u111 111) u123 123)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z4839 u78 78) u106 106),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1330,Z5831,Z1330,Z1330⟩,⟨(R u47 Z2417 47),Z7398,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3547⟩,⟨⟨Z717,Z4951,Z717,Z717⟩,⟨Z1568,Z6749,Z1568,Z1568⟩,⟨Z2753,(R Z7648 u46 46),Z2753,Z2753⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4250,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z5248 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1946 u46 46),(R Z6973 u95 95),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z361 68),(R Z4740 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1177 u95 95),Z5578,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2128 121),Z7173,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩,⟨⟨(R u68 Z586 68),(R (R Z4864 u78 78) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,Z6077,Z1394,Z1394⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7439,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3596⟩,⟨⟨(R (R Z756 u95 95) u111 111),Z5001,(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u1 Z1663 1),Z6794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2789 117),(R Z7728 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4050,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5049,Z864,Z864⟩,⟨(R u107 Z1796 107),(R Z6865 u46 46),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z213 65),Z4418,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1070,Z5311,Z1070,Z1070⟩,⟨Z1977,(R Z7059 u95 95),Z1977,Z1977⟩,Z3094⟩,⟨⟨(R u65 Z427 65),(R Z4773 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1223 96),(R Z5709 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u107 Z2276 107),Z7249,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3425⟩,⟨⟨(R Z647 u78 78),Z4909,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1481,(R Z6480 u46 46),Z1481,Z1481⟩,⟨(R u114 Z2696 114),(R Z7503 u95 95),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4106,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u27 27),Z5112,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),Z6902,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u128 Z2902 128)⟩,⟨⟨(R Z280 u78 78),(R Z4574 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1114,(R Z5379 u106 106),Z1114,Z1114⟩,⟨Z2026,Z7093,Z2026,Z2026⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z515 u43 43),(R Z4797 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1288,(R Z5763 u106 106),Z1288,Z1288⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z7333,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3495⟩,⟨⟨(R Z677 u46 46),Z4934,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1519,Z6724,Z1519,Z1519⟩,⟨(R u53 Z2736 53),Z7576,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4186,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),Z5194,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z6937 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2931 121)⟩,⟨⟨Z333,Z4714,Z333,Z333⟩,⟨Z1134,Z5539,Z1134,Z1134⟩,⟨Z2079,Z7132,Z2079,Z2079⟩,(R u128 Z3301 128)⟩,⟨⟨(R u4 Z555 4),(R Z4846 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,Z5836,Z1337,Z1337⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z7402 u95 95),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3566⟩,⟨⟨(R u47 Z721 47),Z4971,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R (R Z1578 u27 27) u32 32),Z6764,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u53 Z2761 53),Z7662,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4274 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1018,Z5265,Z1018,Z1018⟩,⟨Z1952,Z6995,Z1952,Z1952⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z371 68),(R Z4747 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1181 u95 95),Z5582,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2159 u46 46),Z7188,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3357⟩,⟨⟨(R u68 Z592 68),(R Z4878 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1418 u27 27),(R Z6156 u46 46),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2635,Z7448,Z2635,Z2635⟩,Z3620⟩,⟨⟨(R u48 Z771 48),Z5008,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u65 Z1700 65),(R Z6809 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2809 53),Z7748,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z5016 u106 106),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1734,(R Z6825 u46 46),Z1734,Z1734⟩,⟨(R u53 Z2820 53),(R Z7764 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4310,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),(R Z5274 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1962,Z7014,Z1962,Z1962⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z379 68),(R Z4754 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R Z5653 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2230 107),(R Z7193 u95 95),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3382⟩,⟨⟨Z609,(R Z4896 u78 78),Z609,Z609⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6260 u95 95),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z7455 u95 95),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z890 u50 50),Z5054,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1814,Z6884,Z1814,Z1814⟩,(R Z2881 u64 64)⟩,⟨⟨Z242,Z4506,Z242,Z242⟩,⟨Z1090,(R Z5353 u106 106),Z1090,Z1090⟩,⟨(R u47 Z1995 47),Z7072,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R Z3102 u123 123)⟩,⟨⟨Z453,(R Z4781 u78 78),Z453,Z453⟩,⟨Z1235,Z5731,Z1235,Z1235⟩,⟨(R u47 Z2310 47),Z7255,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3451⟩,⟨⟨Z654,Z4918,Z654,Z654⟩,⟨Z1498,(R (R Z6588 u46 46) u95 95),Z1498,Z1498⟩,⟨(R u114 Z2704 114),(R Z7518 u46 46),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4119,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z952 91),Z5145,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),Z6912,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2914 57)⟩,⟨⟨Z315,Z4630,Z315,Z315⟩,⟨Z1121,Z5412,Z1121,Z1121⟩,⟨(R u48 Z2032 48),Z7108,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u91 Z522 91),(R Z4818 u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1305,(R Z5782 u106 106),Z1305,Z1305⟩,⟨(R u48 (R u47 Z2404 47) 48),Z7357,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,Z3505⟩,⟨⟨Z710,Z4941,Z710,Z710⟩,⟨Z1535,Z6733,Z1535,Z1535⟩,⟨(R u117 Z2743 117),(R Z7639 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4214 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R Z5225 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6953,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z341 4),Z4728,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1151,(R Z5547 u106 106),Z1151,Z1151⟩,⟨(R u57 Z2089 57),(R Z7140 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u4 Z564 4),(R Z4854 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1375 91),Z5868,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u114 Z2601 114),(R Z7425 u95 95),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3585⟩,⟨⟨Z732,Z4978,Z732,Z732⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6781,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u117 Z2782 117),(R Z7688 u95 95),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3984 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z5031,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1744 114),(R Z6839 u95 95),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u117 Z2834 117),Z7797,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4390,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),Z5291,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z7038,Z1966,Z1966⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4763 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5668 u106 106),Z1212,Z1212⟩,⟨(R (R (R u107 Z2240 107) u111 111) u123 123),Z7204,(R (R (R u107 Z2240 107) u111 111) u123 123),(R (R (R u107 Z2240 107) u111 111) u123 123)⟩,Z3388⟩,⟨⟨Z638,(R Z4900 u78 78),Z638,Z638⟩,⟨Z1450,(R Z6336 u46 46),Z1450,Z1450⟩,⟨Z2671,(R Z7464 u46 46),Z2671,Z2671⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z903 114),Z5070,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1827 4),Z6890,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u128 Z2890 128)⟩,⟨⟨Z251,Z4538,Z251,Z251⟩,⟨Z1101,Z5368,Z1101,Z1101⟩,⟨Z2009,(R Z7078 u46 46),Z2009,Z2009⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z464,(R Z4787 u78 78),Z464,Z464⟩,⟨(R u121 Z1270 121),Z5746,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2342 u111 111),Z7297,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3469⟩,⟨⟨Z660,Z4923,Z660,Z660⟩,⟨Z1506,(R Z6696 u46 46),Z1506,Z1506⟩,⟨Z2717,(R Z7527 u46 46),Z2717,Z2717⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4134,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z961 91),(R Z5156 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),(R Z6923 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2920 57)⟩,⟨⟨Z322,Z4648,Z322,Z322⟩,⟨Z1125,Z5417,Z1125,Z1125⟩,⟨Z2059,Z7118,Z2059,Z2059⟩,Z3209⟩,⟨⟨(R u91 Z531 91),(R Z4824 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1319,(R Z5787 u106 106),Z1319,Z1319⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z7384 u46 46),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,Z3534⟩,⟨⟨(R u47 Z714 47),Z4948,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1544,Z6742,Z1544,Z1544⟩,⟨(R u117 Z2750 117),Z7645,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4242,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),Z5232,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z6965,Z1931,Z1931⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z351 4),(R Z4735 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1167,Z5564,Z1167,Z1167⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7154 u46 46),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3331⟩,⟨⟨(R u68 Z580 68),(R Z4858 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6016 u46 46),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7434,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3593⟩,⟨⟨(R Z752 u95 95),Z4997,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6788,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7701 u46 46) u95 95),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4036 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5035,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6846,Z1788,Z1788⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z207 65),Z4408,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),Z5308,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z7049 u46 46),Z1973,Z1973⟩,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z421 65),(R Z4768 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1219 96),Z5686,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2258,Z7238,Z2258,Z2258⟩,Z3418⟩,⟨⟨Z644,Z4904,Z644,Z644⟩,⟨Z1472,Z6456,Z1472,Z1472⟩,⟨Z2675,(R Z7484 u46 46),Z2675,Z2675⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4102,Z35,Z35⟩,⟨Z917,Z5086,Z917,Z917⟩,⟨(R u4 Z1834 4),Z6896,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2897⟩,⟨⟨(R Z276 u78 78),Z4552,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1108,Z5372,Z1108,Z1108⟩,⟨Z2022,(R Z7086 u95 95),Z2022,Z2022⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4794 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5750,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2347 u111 111),(R Z7303 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3489⟩,⟨⟨Z669,Z4929,Z669,Z669⟩,⟨Z1510,Z6719,Z1510,Z1510⟩,⟨(R u53 Z2729 53),Z7567,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4158,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z5190,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z6934,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2927 57)⟩,⟨⟨Z329,Z4708,Z329,Z329⟩,⟨Z1129,Z5531,Z1129,Z1129⟩,⟨Z2072,(R Z7124 u46 46),Z2072,Z2072⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u4 Z548 4),(R Z4841 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,Z5832,Z1331,Z1331⟩,⟨(R u47 Z2421 47),Z7399,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3548⟩,⟨⟨(R u47 Z718 47),Z4967,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1569,Z6754,Z1569,Z1569⟩,⟨(R u53 Z2755 53),Z7650,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4258,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),Z5257,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),(R Z6978 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4741 u78 78) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,Z5579,Z1178,Z1178⟩,⟨Z2151,Z7178,Z2151,Z2151⟩,Z3352⟩,⟨⟨(R u68 Z587 68),(R (R Z4865 u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,(R Z6088 u46 46),Z1410,Z1410⟩,⟨Z2613,(R Z7440 u46 46),Z2613,Z2613⟩,Z3609⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R Z5002 u106 106),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u65 Z1689 65),(R Z6797 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2806,(R Z7735 u95 95),Z2806,Z2806⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z869,Z5050,Z869,Z869⟩,⟨(R u107 Z1799 107),Z6869,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z214 65),Z4470,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1076,Z5329,Z1076,Z1076⟩,⟨(R u47 Z1979 47),Z7062,(R u47 Z1979 47),(R u47 Z1979 47)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4774 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R Z5713 u106 106),Z1224,Z1224⟩,⟨(R u107 Z2278 107),Z7250,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3427⟩,⟨⟨(R Z648 u78 78),Z4910,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1490,(R Z6520 u46 46),Z1490,Z1490⟩,⟨Z2699,Z7506,Z2699,Z2699⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4107,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z942 u27 27),Z5113,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),Z6906,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 Z2903 128)⟩,⟨⟨Z302,(R Z4578 u106 106),Z302,Z302⟩,⟨Z1117,(R Z5381 u106 106),Z1117,Z1117⟩,⟨(R Z2027 u111 111),Z7095,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4798 u78 78),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1291,(R Z5764 u106 106),Z1291,Z1291⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z7339 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3498⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨Z1520,Z6725,Z1520,Z1520⟩,⟨(R u117 Z2737 117),Z7586,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4190,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z984 4),Z5204,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),Z6940,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2933 121)⟩,⟨⟨Z334,Z4716,Z334,Z334⟩,⟨Z1135,Z5540,Z1135,Z1135⟩,⟨(R Z2080 u112 112),(R Z7133 u46 46),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u4 Z557 4),(R Z4847 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5837,Z1338,Z1338⟩,⟨(R u48 Z2472 48),(R Z7407 u46 46),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3570⟩,⟨⟨Z722,Z4974,Z722,Z722⟩,⟨(R u96 Z1644 96),Z6769,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2762 53),Z7673,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4282,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨Z1954,(R Z7001 u95 95),Z1954,Z1954⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u68 Z372 68),(R Z4748 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,Z5583,Z1182,Z1182⟩,⟨(R Z2162 u46 46),Z7189,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3359⟩,⟨⟨Z595,(R Z4879 u78 78),Z595,Z595⟩,⟨(R (R Z1419 u27 27) u32 32),Z6176,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2639,(R Z7449 u46 46),Z2639,Z2639⟩,Z3632⟩,⟨⟨(R u48 Z773 48),Z5009,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1706 u113 113),Z6819,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2810 53),Z7754,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3899,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z5017 u106 106),Z811,Z811⟩,⟨(R Z1735 u50 50),Z6829,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u53 Z2821 53),(R Z7782 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4374,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),(R Z5276 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1963,Z7020,Z1963,Z1963⟩,(R u57 Z3010 57)⟩,⟨⟨Z384,(R Z4756 u78 78),Z384,Z384⟩,⟨(R Z1207 u32 32),Z5660,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R u107 Z2236 107) u111 111) u123 123),Z7197,(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R u107 Z2236 107) u111 111) u123 123)⟩,Z3384⟩,⟨⟨Z615,(R Z4897 u78 78),Z615,Z615⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6280 u46 46),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7456 u95 95),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4074,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z897 114),Z5055,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1818,Z6886,Z1818,Z1818⟩,(R Z2883 u64 64)⟩,⟨⟨Z248,Z4510,Z248,Z248⟩,⟨Z1093,Z5360,Z1093,Z1093⟩,⟨Z2000,(R Z7073 u95 95),Z2000,Z2000⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z459,(R Z4782 u78 78),Z459,Z459⟩,⟨(R u57 Z1242 57),Z5743,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R (R Z7261 u46 46) u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3452⟩,⟨⟨Z655,Z4919,Z655,Z655⟩,⟨(R Z1499 u95 95),(R Z6657 u46 46),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u114 Z2706 114),(R Z7522 u95 95),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4120,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z954 91),Z5146,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),(R Z6913 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2916 57)⟩,⟨⟨Z316,Z4638,Z316,Z316⟩,⟨Z1122,Z5413,Z1122,Z1122⟩,⟨Z2033,(R Z7109 u95 95),Z2033,Z2033⟩,(R u128 Z3198 128)⟩,⟨⟨(R u107 Z523 107),(R Z4821 u78 78),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1308,(R Z5784 u106 106),Z1308,Z1308⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z7358 u46 46),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,Z3528⟩,⟨⟨Z711,(R Z4942 u106 106),Z711,Z711⟩,⟨(R u96 Z1537 96),Z6738,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u117 Z2744 117),Z7641,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4222,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),Z5227,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z6960,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩,⟨⟨(R u4 Z345 4),Z4730,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1158,(R Z5550 u106 106),Z1158,Z1158⟩,⟨(R u57 Z2091 57),(R (R Z7141 u46 46) u95 95),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3321⟩,⟨⟨(R u4 Z566 4),(R Z4855 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),Z5869,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u114 Z2602 114),Z7428,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3586⟩,⟨⟨Z733,Z4991,Z733,Z733⟩,⟨(R u96 Z1649 96),Z6783,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2783 117),Z7691,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3994 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5032,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z6842,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2835 117),(R Z7833 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4402,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),Z5304,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z7042,Z1968,Z1968⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4765 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),(R Z5669 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z7205,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,Z3412⟩,⟨⟨Z639,(R Z4901 u78 78),Z639,Z639⟩,⟨Z1469,Z6344,Z1469,Z1469⟩,⟨Z2672,(R Z7470 u46 46),Z2672,Z2672⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z905 114),Z5071,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1828 4),Z6891,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2891⟩,⟨⟨Z264,Z4539,Z264,Z264⟩,⟨Z1104,Z5369,Z1104,Z1104⟩,⟨Z2010,Z7080,Z2010,Z2010⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z487 u78 78),(R Z4788 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),Z5747,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2344 u111 111),(R Z7298 u95 95),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3470⟩,⟨⟨Z663,Z4925,Z663,Z663⟩,⟨Z1507,Z6713,Z1507,Z1507⟩,⟨(R u53 Z2721 53),(R Z7533 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4142,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z966,Z5171,Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z6928 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2921 57)⟩,⟨⟨Z323,Z4694,Z323,Z323⟩,⟨Z1126,Z5521,Z1126,Z1126⟩,⟨Z2060,(R Z7119 u95 95),Z2060,Z2060⟩,Z3211⟩,⟨⟨(R u107 Z532 107),(R Z4825 u78 78),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1322,(R Z5788 u106 106),Z1322,Z1322⟩,⟨(R u47 Z2415 47),(R Z7388 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3536⟩,⟨⟨(R u47 Z715 47),Z4949,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R Z1551 u78 78),(R Z6744 u46 46),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u117 Z2751 117),Z7646,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4243,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),Z5233,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z6967 u46 46),Z1937,Z1937⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z352 4),(R Z4737 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1174,Z5565,Z1174,Z1174⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7159 u46 46),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3337⟩,⟨⟨(R u68 Z581 68),(R (R Z4860 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z6040,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7435 u95 95),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3594⟩,⟨⟨(R (R Z754 u95 95) u111 111),Z4998,(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z6789 u46 46),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u117 Z2787 117),Z7718,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5047,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),(R Z6850 u95 95),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z208 65),Z4410,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),Z5309,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z7053,Z1974,Z1974⟩,Z3092⟩,⟨⟨(R u65 Z422 65),(R Z4770 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1221,Z5704,Z1221,Z1221⟩,⟨(R u48 Z2259 48),(R Z7239 u95 95),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3422⟩,⟨⟨Z645,Z4905,Z645,Z645⟩,⟨Z1473,Z6469,Z1473,Z1473⟩,⟨(R u114 Z2693 114),Z7501,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4103,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),Z5087,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R Z6897 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 Z2899 128)⟩,⟨⟨Z277,(R Z4558 u106 106),Z277,Z277⟩,⟨Z1110,(R Z5374 u106 106),Z1110,Z1110⟩,⟨(R Z2024 u111 111),Z7089,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3158⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4795 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),Z5751,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2382,(R Z7316 u46 46),Z2382,Z2382⟩,Z3491⟩,⟨⟨(R Z675 u46 46),Z4932,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1517,Z6720,Z1517,Z1517⟩,⟨(R u53 Z2732 53),Z7568,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3764⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4174,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),Z5191,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z6935,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2928 57)⟩,⟨⟨Z330,Z4710,Z330,Z330⟩,⟨Z1130,Z5537,Z1130,Z1130⟩,⟨(R Z2077 u112 112),(R Z7128 u95 95),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u4 Z551 4),(R Z4844 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,Z5833,Z1335,Z1335⟩,⟨(R u48 (R u47 Z2459 47) 48),Z7400,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3550⟩,⟨⟨Z719,Z4968,Z719,Z719⟩,⟨Z1573,(R Z6755 u95 95),Z1573,Z1573⟩,⟨(R u53 Z2756 53),(R (R Z7656 u46 46) u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4266,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),Z5263,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1950 u46 46),Z6986,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z366 68),(R Z4743 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1179 u95 95),Z5580,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2157 u46 46),(R Z7179 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3353⟩,⟨⟨(R u68 Z589 68),(R (R Z4866 u78 78) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6112,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2623,(R Z7444 u95 95),Z2623,Z2623⟩,Z3610⟩,⟨⟨Z758,Z5004,Z758,Z758⟩,⟨(R u65 Z1694 65),Z6800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2807 53),(R (R Z7737 u46 46) u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4057,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5051,Z885,Z885⟩,⟨(R u107 Z1802 107),(R Z6870 u46 46),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2859⟩,⟨⟨(R u65 Z218 65),(R Z4474 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1079,Z5336,Z1079,Z1079⟩,⟨(R u47 Z1982 47),(R Z7064 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z430 65),(R Z4776 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1226 96),(R Z5714 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z7251,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3428⟩,⟨⟨(R Z649 u78 78),Z4913,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1495 u95 95),Z6545,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2700,Z7510,Z2700,Z2700⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4110,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z945 91),Z5114,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1851 68),Z6907,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2904⟩,⟨⟨Z303,(R Z4582 u106 106),Z303,Z303⟩,⟨Z1118,Z5393,Z1118,Z1118⟩,⟨(R Z2028 u111 111),Z7097,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4814 u78 78),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1299,(R Z5765 u106 106),Z1299,Z1299⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7349 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3500⟩,⟨⟨Z706,Z4936,Z706,Z706⟩,⟨(R u96 Z1527 96),Z6726,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u117 Z2739 117),(R Z7588 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4198,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),Z5206,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z6941,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z335 4),Z4718,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1137,Z5541,Z1137,Z1137⟩,⟨(R Z2081 u112 112),Z7135,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u4 Z560 4),(R Z4848 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,Z5863,Z1339,Z1339⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7411,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3581⟩,⟨⟨(R u47 Z723 47),Z4975,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6773,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2763 53),(R Z7674 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4298,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),Z5267,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,(R (R Z7005 u46 46) u95 95),Z1957,Z1957⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z373 68),(R Z4749 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1186,Z5584,Z1186,Z1186⟩,⟨(R u107 Z2217 107),Z7190,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3373⟩,⟨⟨Z599,(R Z4880 u78 78),Z599,Z599⟩,⟨(R Z1420 u32 32),Z6196,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2645,Z7451,Z2645,Z2645⟩,Z3633⟩,⟨⟨(R Z779 u32 32),Z5010,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1712,(R Z6820 u95 95),Z1712,Z1712⟩,⟨(R u53 Z2817 53),(R Z7755 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3974 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R Z5019 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u50 50),Z6833,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u53 Z2822 53),(R (R Z7783 u46 46) u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z175,Z4378,Z175,Z175⟩,⟨(R u117 Z1053 117),Z5288,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1964,Z7022,Z1964,Z1964⟩,Z3052⟩,⟨⟨Z387,(R Z4757 u78 78),Z387,Z387⟩,⟨(R Z1208 u32 32),Z5662,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R u107 Z2238 107) u111 111) u123 123),(R Z7198 u46 46),(R (R (R u107 Z2238 107) u111 111) u123 123),(R (R (R u107 Z2238 107) u111 111) u123 123)⟩,Z3385⟩,⟨⟨Z621,(R Z4898 u78 78),Z621,Z621⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6308,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R Z7457 u46 46) u95 95),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4077,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z899 114),Z5056,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1822 4),Z6888,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2884 u64 64)⟩,⟨⟨Z249,Z4522,Z249,Z249⟩,⟨Z1098,Z5362,Z1098,Z1098⟩,⟨Z2004,Z7076,Z2004,Z2004⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z461,(R Z4783 u78 78),Z461,Z461⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5744,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2328,(R Z7279 u46 46),Z2328,Z2328⟩,Z3456⟩,⟨⟨Z657,Z4920,Z657,Z657⟩,⟨Z1500,(R Z6659 u46 46),Z1500,Z1500⟩,⟨(R u114 Z2707 114),Z7525,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4122,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z956,Z5147,Z956,Z956⟩,⟨(R u68 Z1860 68),Z6915,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2917 57)⟩,⟨⟨Z317,Z4642,Z317,Z317⟩,⟨Z1123,Z5414,Z1123,Z1123⟩,⟨(R u48 Z2038 48),Z7112,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u107 Z526 107),(R Z4822 u78 78),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1311,(R Z5785 u106 106),Z1311,Z1311⟩,⟨(R u48 (R u47 Z2409 47) 48),(R (R Z7366 u46 46) u95 95),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,Z3531⟩,⟨⟨(R u47 Z712 47),Z4944,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u96 Z1539 96),(R Z6739 u95 95),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u117 Z2745 117),(R Z7643 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4234,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),Z5230,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z6961,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2946⟩,⟨⟨(R u4 Z346 4),(R Z4733 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1161,Z5561,Z1161,Z1161⟩,⟨(R u57 Z2093 57),Z7146,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3323⟩,⟨⟨(R u68 Z574 68),(R Z4856 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z5870,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R u114 Z2606 114),Z7429,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3589⟩,⟨⟨Z736,(R Z4992 u106 106),Z736,Z736⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6784 u95 95),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7692,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4011 u78 78) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5033,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6843,Z1765,Z1765⟩,⟨(R u117 Z2836 117),(R Z7838 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4404,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),Z5306,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,Z7043,Z1969,Z1969⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4766 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1216 96),(R Z5670 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2242,Z7217,Z2242,Z2242⟩,Z3413⟩,⟨⟨Z640,(R Z4902 u78 78),Z640,Z640⟩,⟨Z1470,Z6377,Z1470,Z1470⟩,⟨Z2673,(R Z7475 u46 46),Z2673,Z2673⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4082 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z908 114),Z5074,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1831 4),(R Z6892 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u128 Z2893 128)⟩,⟨⟨Z270,Z4546,Z270,Z270⟩,⟨Z1105,Z5370,Z1105,Z1105⟩,⟨Z2013,Z7083,Z2013,Z2013⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4789 u78 78) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5748,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2345 u111 111),Z7301,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3471⟩,⟨⟨Z664,Z4926,Z664,Z664⟩,⟨Z1508,Z6716,Z1508,Z1508⟩,⟨(R u53 Z2724 53),Z7552,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4146,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,Z5187,Z970,Z970⟩,⟨Z1871,Z6932,Z1871,Z1871⟩,(R u57 Z2922 57)⟩,⟨⟨Z327,Z4696,Z327,Z327⟩,⟨Z1127,(R Z5522 u106 106),Z1127,Z1127⟩,⟨Z2066,Z7122,Z2066,Z2066⟩,(R Z3233 u64 64)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4838 u78 78),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1326,Z5828,Z1326,Z1326⟩,⟨(R u47 Z2416 47),(R Z7393 u46 46),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3546⟩,⟨⟨Z716,Z4950,Z716,Z716⟩,⟨Z1567,Z6746,Z1567,Z1567⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7647,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4246,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),Z5234,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),Z6972,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z353 4),(R Z4739 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1176 u95 95),Z5577,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2126 121),(R Z7168 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341⟩,⟨⟨(R u68 Z583 68),(R (R Z4863 u78 78) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z6044,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7438,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3595⟩,⟨⟨(R (R Z755 u95 95) u111 111),Z4999,(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨Z1659,Z6791,Z1659,Z1659⟩,⟨(R u117 Z2788 117),(R Z7719 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z859 u113 113),Z5048,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u107 Z1793 107),(R (R Z6852 u46 46) u95 95),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z212 65),Z4414,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),Z5310,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z7058,Z1975,Z1975⟩,Z3093⟩,⟨⟨(R u65 Z424 65),(R Z4772 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),Z5706,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2266 u43 43),(R Z7248 u95 95),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3424⟩,⟨⟨(R Z646 u78 78),Z4907,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1479,Z6471,Z1479,Z1479⟩,⟨(R u114 Z2694 114),Z7502,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4105,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,Z5111,Z940,Z940⟩,⟨(R u4 Z1837 4),Z6901,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u128 Z2900 128)⟩,⟨⟨(R Z279 u78 78),(R Z4570 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1113,(R Z5378 u106 106),Z1113,Z1113⟩,⟨(R Z2025 u111 111),(R Z7091 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z514 u27 27),(R Z4796 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1280 121),Z5752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z7328 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3493⟩,⟨⟨(R Z676 u46 46),Z4933,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1518,(R Z6722 u95 95),Z1518,Z1518⟩,⟨(R u53 Z2735 53),(R Z7574 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4182,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),Z5192,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z6936,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2929 57)⟩,⟨⟨Z332,Z4712,Z332,Z332⟩,⟨Z1132,Z5538,Z1132,Z1132⟩,⟨(R Z2078 u112 112),Z7131,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u4 Z554 4),(R Z4845 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,Z5834,Z1336,Z1336⟩,⟨(R u48 (R u47 Z2461 47) 48),Z7401,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3563⟩,⟨⟨(R u47 Z720 47),(R Z4969 u106 106),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z6760 u46 46),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u53 Z2757 53),Z7661,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4270,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),Z5264,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1951,(R Z6992 u95 95),Z1951,Z1951⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u68 Z367 68),(R Z4746 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1180 u95 95),Z5581,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2158 u46 46),(R Z7184 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3355⟩,⟨⟨(R u68 Z590 68),(R (R Z4867 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1417 u27 27) u32 32),Z6145,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2634,Z7447,Z2634,Z2634⟩,Z3613⟩,⟨⟨(R u48 Z762 48),Z5007,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u65 Z1698 65),(R Z6802 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2808 53),Z7742,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u50 50),Z5052,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u107 Z1805 107),(R Z6874 u46 46),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2878⟩,⟨⟨(R u65 Z219 65),Z4498,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1087,Z5338,Z1087,Z1087⟩,⟨Z1984,Z7068,Z1984,Z1984⟩,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z431 65),(R Z4779 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),(R Z5716 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2295,Z7252,Z2295,Z2295⟩,Z3430⟩,⟨⟨(R Z650 u78 78),Z4916,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1496 u95 95),(R Z6556 u46 46),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2701,(R Z7513 u95 95),Z2701,Z2701⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4114,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z947,(R Z5128 u106 106),Z947,Z947⟩,⟨(R u68 Z1853 68),(R Z6908 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2905 128)⟩,⟨⟨Z304,(R Z4586 u106 106),Z304,Z304⟩,⟨Z1119,Z5396,Z1119,Z1119⟩,⟨(R Z2029 u111 111),(R Z7098 u95 95),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4815 u78 78),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1300,(R Z5766 u106 106),Z1300,Z1300⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z7353 u95 95),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3501⟩,⟨⟨Z707,Z4938,Z707,Z707⟩,⟨(R u96 Z1528 96),(R Z6727 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u117 Z2740 117),(R (R Z7601 u46 46) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4206,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),Z5207,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z6942 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z339 4),Z4722,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1143,(R Z5543 u106 106),Z1143,Z1143⟩,⟨(R Z2082 u112 112),(R Z7138 u95 95),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4849 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,Z5865,Z1340,Z1340⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7414 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3582⟩,⟨⟨(R u47 Z724 47),Z4976,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u96 Z1646 96),Z6774,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7678 u46 46),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4302,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R Z5269 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z7009,Z1959,Z1959⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u68 Z377 68),(R Z4750 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1195,Z5585,Z1195,Z1195⟩,⟨(R u107 Z2219 107),Z7191,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3375⟩,⟨⟨Z602,(R Z4881 u78 78),Z602,Z602⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6220 u46 46),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2646,(R Z7453 u95 95),Z2646,Z2646⟩,Z3637⟩,⟨⟨(R u96 Z790 96),Z5011,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1714,Z6823,Z1714,Z1714⟩,⟨(R u53 Z2818 53),Z7757,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27389 ok27389)
