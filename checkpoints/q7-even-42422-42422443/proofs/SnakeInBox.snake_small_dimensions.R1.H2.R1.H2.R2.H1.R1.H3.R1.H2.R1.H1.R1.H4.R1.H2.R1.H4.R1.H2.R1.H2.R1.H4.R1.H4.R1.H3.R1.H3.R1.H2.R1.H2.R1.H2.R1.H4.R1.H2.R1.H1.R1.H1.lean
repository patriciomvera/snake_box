import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s33717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 990879885126238240) (lf 90117)) (node (lf 15369412773) (lf 1035953267681312868) (lf 15369412773) (lf 15369412773)) (node (lf 14027399367) (lf 9372081008709192351820) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960348811304) (lf 140754334285892) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1646761) (lf 3449251) (lf 140749300006960) (lf 1646761)) (node (lf 34637770711055) (lf 9298140893534214635566) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 9371981935014948159574) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 675618013457858574) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1144013270325116980) (lf 1153030369009254462) (lf 12013707411)) (node (lf 1098979476296204436) (lf 102260219002934) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509769) (lf 140754333843470) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249001689) (lf 6789122476433113088020) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832328853) (lf 9060384846) (lf 14832328853) (lf 14832328853)) (node (lf 4228358201) (lf 981886979388637242) (lf 4228358201) (lf 4228358201)) (node (lf 6510321745) (lf 1022438072698765348) (lf 6510321745) (lf 6510321745)) (node (lf 3227913) (lf 972859988790181910) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3244369) (lf 8117459193125526880288) (lf 1597575)) (node (lf 2751782949) (lf 1144046255808168048) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1144034160575987790) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 140752723869788) (lf 2056429) (lf 2056429))) (node (node (lf 7453250302387237781643) (lf 8926167047) (lf 1153040263674527792) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 7896044232040197341236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 8855464099248444571744) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011597390000) (lf 6493974567954688507918) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 810731505810817156) (lf 126452897726518) (lf 8117540278809540624454) (lf 810731505810817156)) (node (lf 12416622761) (lf 138546787237942) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 140752723279892) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007707) (lf 8117396136133673811988) (lf 1007707) (lf 1007707))) (node (node (lf 2214780943) (lf 117656670355540) (lf 2214780943) (lf 2214780943)) (node (lf 97322144410151951708749891) (lf 9371927876426256826426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345441489) (lf 140754334040102) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293461) (lf 140747555536918) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3490145) (lf 855774093315112996) (lf 1613957)) (node (lf 828759099802173604) (lf 7896044228741662457902) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 121510062301381) (lf 1026938369496236116) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 720652910220017676) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 1026916381478387758) (lf 882806689014251576) (lf 783705509597364358)) (node (lf 16174686377) (lf 1026919677798498356) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610133) (lf 1022399588180606988) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023603) (lf 1153012773601722382) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 1008908580038639674) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 1135026961187029046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 1022407285701640218) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 7305604289999667413014) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1318945) (lf 139647037456468) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 981896874993238092) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 1022421581366280248) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 936833390257602586) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3309929) (lf 1153030367398641702) (lf 598057)) (node (lf 11879669901) (lf 1035923578652573742) (lf 11879669901) (lf 11879669901)) (node (lf 5302181903) (lf 1144039658134208596) (lf 5302181903) (lf 5302181903)) (node (lf 8523751535) (lf 140746884087820) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 98964972666932) (lf 990899676335603772) (lf 10805715087)) (node (lf 33538930286613) (lf 8265123228703135580212) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1022398488803180558) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 7674701296663068655630) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 112159112200268) (lf 1269787) (lf 1269787)) (node (lf 1040447) (lf 7896125300132025040954) (lf 1040447) (lf 1040447)) (node (lf 794711) (lf 1022421579755667488) (lf 794711) (lf 794711)) (node (lf 141304358904033) (lf 1153009475603660822) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12013854883) (lf 1026943869269082208) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 8486466156383682871372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 65427989127239) (lf 17181728828) (lf 65427989127239) (lf 65427989127239)) (node (lf 3408183) (lf 7231916398394055458848) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 7305766425083811184672) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1144039658604183652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 126450682986574) (lf 14564335817) (lf 14564335817)) (node (lf 1007725) (lf 140752723689542) (lf 1007725) (lf 1007725))) (node (node (lf 1812045835) (lf 3391869) (lf 8117423173124600873008) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 9298167915131978907694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556881) (lf 8486511200076538052698) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 7674521152677973508110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 102263641554998) (lf 8117540274411494113342) (lf 14161207443)) (node (lf 31339772698647) (lf 1144016568389681206) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 1022407285298987028) (lf 15101272265) (lf 15101272265)) (node (lf 17248985273) (lf 8117288049742616723476) (lf 17248985273) (lf 17248985273))) (node (node (lf 14832377997) (lf 123154228576334) (lf 14832377997) (lf 14832377997)) (node (lf 4228325409) (lf 1080966172667183162) (lf 4228325409) (lf 4228325409)) (node (lf 6510223393) (lf 1022413883576811558) (lf 6510223393) (lf 6510223393)) (node (lf 3178765) (lf 7305766419586253045782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3473749) (lf 1153035864554209312) (lf 1335443)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 1144037459110920270) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056431) (lf 6493893502061884063756) (lf 2056431) (lf 2056431))) (node (node (lf 1207006482449645572) (lf 95666571755566) (lf 855785088431390776) (lf 1207006482449645572)) (node (lf 8781505959783715618958) (lf 9371783757939645825076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 9371981940512506298464) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 7231844330904412749838) (lf 974899) (lf 974899))) (node (node (lf 5838921751) (lf 138547525812278) (lf 1153042464845299792) (lf 5838921751)) (node (lf 34638710399003) (lf 123151745450038) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020317460381850) (lf 1022408384944848918) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056411) (lf 972858889278554132) (lf 2056411) (lf 2056411))) (node (node (lf 270351) (lf 123154228576340) (lf 270351) (lf 270351)) (node (lf 13624729795) (lf 9298167921729048674362) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214430691536) (lf 96765278126128) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3424613) (lf 792724797909237798) (lf 319495)) (node (lf 3959775243) (lf 9371783754641110941742) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 1008926169741606996) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 1153009474932572172) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 1080959577141149742) (lf 8117540271112959230008) (lf 1187857)) (node (lf 3691421747) (lf 1144013269854961716) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 1022408384273760268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 7674638246268285353998) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 1035930177802911802) (lf 5972959257) (lf 5972959257)) (node (lf 8389107765) (lf 1080987063388209206) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 1022421579353014298) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 1153006177068728342) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 1035945571099918422) (lf 6509830161) (lf 6509830161)) (node (lf 1026932878448541828) (lf 1080976068271784012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 1022438074040942648) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 1153035864151556122) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253511) (lf 3375473) (lf 7010591507102250238000) (lf 1253511)) (node (lf 15906250893) (lf 981880382318870574) (lf 15906250893) (lf 15906250893)) (node (lf 62128917192783) (lf 1144046255204073556) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 1153029266142167052) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 1008905281503756340) (lf 990900775847247932) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 9371927873127721943092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068102) (lf 1022407284896333838) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800679) (lf 8117459183229922230286) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404369013426299748362) (lf 963882476215304199) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4228341807) (lf 8855355991966666555450) (lf 4228341807) (lf 4228341807)) (node (lf 6107619407) (lf 1022435873407041568) (lf 6107619407) (lf 6107619407)) (node (lf 17248952545) (lf 7305658333195195957270) (lf 17248952545) (lf 17248952545))) (node (node (lf 55528894275619) (lf 1035951068658057312) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 8265123241897275113548) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1022431477373730878) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 792721502327144480) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 1153025968949411872) (lf 548899)) (node (lf 127005338443943) (lf 1135033558256893957) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 981902372551442510) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 124808529248336) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3506557) (lf 1153029268558086192) (lf 10403029131)) (node (lf 105015240155303) (lf 9298194936729743179822) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069898653896) (lf 9298185953719744233562) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347153) (lf 1153003977508569102) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 8926167094) (lf 140750239891518) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1008918473160097846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241869907) (lf 124804502355988) (lf 6241869907) (lf 6241869907)) (node (lf 140753999134904) (lf 738671706776043540) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 120957017735316) (lf 131950321729614) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094042145) (lf 8486466146488078221370) (lf 4094042145) (lf 4094042145)) (node (lf 53332287299617) (lf 1022421580158320678) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 1153029266813255702) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1153042461624074272) (lf 1089541)) (node (lf 7046832169) (lf 8043591159733843034158) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 1080990361923141710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 5903624713299868942348) (lf 1859755) (lf 1859755))) (node (node (lf 13758472331) (lf 95666437734446) (lf 140749836877880) (lf 13758472331)) (node (lf 7583703081) (lf 8043699249423435006004) (lf 7583703081) (lf 7583703081)) (node (lf 14698569875) (lf 9298194966416557129828) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 8117288046444081840142) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 918836587625283642) (lf 140752253157468) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 1008923970718318646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057755) (lf 1022421579084578838) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 1153025968144105492) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 221207) (lf 126450682986501) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 8855473085556978401338) (lf 1613893) (lf 1613893)) (node (lf 1153045214162190496) (lf 1022425978875985968) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178789) (lf 720660609754202138) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3359079) (lf 7010591501604692099110) (lf 1368199)) (node (lf 1532075) (lf 8043699246124900122670) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 1135026961187029076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 7674638245168773726220) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 1144009971924451374) (lf 882809985133166652) (lf 5435957263)) (node (lf 12148170915) (lf 1026919677798547508) (lf 12148170915) (lf 12148170915)) (node (lf 5973401623) (lf 1022421578413490188) (lf 5973401623) (lf 5973401623)) (node (lf 8389566549) (lf 7674674275065304383502) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 1080989262411497526) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1022435873004388378) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 720658407778156566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2617548835) (lf 1008926172224684122) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 981896874993287244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260036) (lf 124807723647036) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244337) (lf 7674584212968361459744) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253509) (lf 3482023) (lf 1153022671488221232) (lf 1253509)) (node (lf 1062946280492531852) (lf 1135002771931168814) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192781) (lf 9298140915524447191126) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 5534689832924518449166) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 1026919680147488820) (lf 140751447654460) (lf 14027202705)) (node (lf 101716973625493) (lf 9371954894725486215220) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 1022421578547707918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798647) (lf 1153040261392826382) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 1035940071326973957) (lf 14698111115) (lf 14698111115)) (node (lf 69823216672815) (lf 963872580610670650) (lf 69823216672815) (lf 69823216672815)) (node (lf 745551) (lf 140754333990944) (lf 745551) (lf 745551)) (node (lf 3227907) (lf 1153018271696814102) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 1135030260326170720) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 9298140910026889052236) (lf 7047028807) (lf 7047028807)) (node (lf 1071983720075411622) (lf 124807321288766) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473723) (lf 7674674284960909033504) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 8117450185926272122912) (lf 1335429)) (node (lf 1035920284480454790) (lf 1144040758115811430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 1144031961552699470) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 124809066119256) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3408255) (lf 7969930285327948841008) (lf 11476787339)) (node (lf 131404458762415) (lf 1144013269854765108) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069898621072) (lf 9371981937213971415130) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153054011731837104) (lf 7305604285601620901902) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 83418980840614172431630340) (lf 123154362794038) (lf 990899677141106756) (lf 83418980840614172431630340)) (node (lf 3825655849) (lf 119852807864374) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439179) (lf 1022431474555158548) (lf 121510733439179) (lf 121510733439179)) (node (lf 140753864687800) (lf 1153018271562596372) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 2214813719) (lf 139646433083397) (lf 2214813719) (lf 2214813719)) (node (lf 1441185969645944864) (lf 8265123232001670463546) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123709890961569) (lf 1022435873809694758) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 1153035863883120662) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3473755) (lf 8117360116132747804708) (lf 565253)) (node (lf 12416524455) (lf 1026916379263418414) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301387) (lf 1144046255204073550) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 7010438364923710062604) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 963865986829303854) (lf 1153025970560024632) (lf 1171471)) (node (lf 11879702673) (lf 98961684283444) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 9372081023002843512934) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 1153011674090078222) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 102263641767994) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078634) (lf 1144031961552699446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555767885) (lf 1022435872735952918) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852565098911132447113276) (lf 5903651740395191353366) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228046863) (lf 138547525812308) (lf 4228046863) (lf 4228046863)) (node (lf 97926090784102505085681668) (lf 9372026955618059157562) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811075) (lf 124806381764656) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 8117360110635189665818) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3539303) (lf 7305766428382346068006) (lf 204817)) (node (lf 11745452171) (lf 963865983540903982) (lf 11745452171) (lf 11745452171)) (node (lf 5436465223) (lf 1080987063388209236) (lf 5436465223) (lf 5436465223)) (node (lf 2072813) (lf 7674674273965792755724) (lf 2072813) (lf 2072813))) (node (node (lf 3288604689) (lf 837768495797583924) (lf 990896377800671292) (lf 3288604689)) (node (lf 837768498751226002) (lf 8265105214304626065460) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7986667543) (lf 1022435872064864268) (lf 7986667543) (lf 7986667543)) (node (lf 7852433461) (lf 990869989521588238) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 1144016568389681159) (lf 14563877013) (lf 14563877013)) (node (lf 516151) (lf 1135039055815114806) (lf 516151) (lf 516151)) (node (lf 8523620443) (lf 1022408385615937568) (lf 8523620443) (lf 8523620443)) (node (lf 17249067261) (lf 7674566193072293806102) (lf 17249067261) (lf 17249067261))) (node (node (lf 11208532131) (lf 1080983766262743130) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1144026463994544204) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074083391570215076) (lf 124809065988156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 1153012774809681952) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3424627) (lf 936845484885508144) (lf 1384593)) (node (lf 1433647) (lf 9371909855430677545006) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 9371954913417183887446) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 5903633721598635327502) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 1080962875676033076) (lf 140752253059132) (lf 5570207763)) (node (lf 1098979476296319140) (lf 9372026952319524274228) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103971162662587912732344344) (lf 1022435872199081998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023639) (lf 6789077440436839301140) (lf 2023639) (lf 2023639))) (node (node (lf 10805797013) (lf 1144026464464650316) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044462) (lf 1080966172667134010) (lf 139650796044462) (lf 139650796044462)) (node (lf 1040471) (lf 1022424878559035428) (lf 1040471) (lf 1040471)) (node (lf 3547567) (lf 8117396137233185439766) (lf 3547567) (lf 3547567))) (node (node (lf 12148056227) (lf 1144037459110920199) (lf 12148056227) (lf 12148056227)) (node (lf 5973352521) (lf 9298167931624653324364) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 1022435875822960708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375425) (lf 855771894291857440) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 87967910035488) (lf 90119)) (node (lf 8412526037914533249156) (lf 1080989263820882020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 117653516222542) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960214593576) (lf 1022431477910601798) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7231979457584931782704) (lf 7379454317793767374980)) (node (lf 61027123585063) (lf 9371927869829187059758) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085556937) (lf 9298239994716249522262) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 7010438366023221690382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1144013269854748679) (lf 7969930293024530235454) (lf 14161191059)) (node (lf 31339772796951) (lf 981886979388424246) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272279) (lf 1022399588717477908) (lf 15101272279) (lf 15101272279)) (node (lf 17249001657) (lf 7231844334202947633172) (lf 17249001657) (lf 17249001657))) (node (node (lf 14832328845) (lf 117656804573262) (lf 14832328845) (lf 14832328845)) (node (lf 4228358193) (lf 1008908577555513402) (lf 4228358193) (lf 4228358193)) (node (lf 6510321697) (lf 124805576458276) (lf 6510321697) (lf 6510321697)) (node (lf 3260681) (lf 990874387568099350) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3342673) (lf 1153030366995988512) (lf 1204363)) (node (lf 3288670247) (lf 1144052852273938437) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 1026943867054456910) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 17181728872) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 126452897726469) (lf 990888682024828976) (lf 1155085)) (node (lf 8781505959783715651750) (lf 8043618184630142189620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 9298185957018279116896) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 6789122473134578204686) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 131950321729590) (lf 1153042464174211142) (lf 1237015)) (node (lf 12416622745) (lf 139646433083446) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241050) (lf 1022401787874983958) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1007675) (lf 828743702276407316) (lf 1007675) (lf 1007675))) (node (node (lf 4228128791) (lf 117656804573268) (lf 4228128791) (lf 4228128791)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1022418282294476848) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326229) (lf 6125039693076896153626) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3514795) (lf 990882084149493796) (lf 1105927)) (node (lf 1400875) (lf 8043618181331607306286) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1080981565829988436) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 7231844329804901122060) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174434898054) (lf 1035923578652311557) (lf 1153029269094957112) (lf 79174434898054)) (node (lf 16174686353) (lf 1035926877187457076) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 1022401787203895308) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 792711603769704462) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 1008908580172857402) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 1144034160575987766) (lf 4094124085) (lf 4094124085)) (node (lf 139103322218715) (lf 1022408385213284378) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606910172) (lf 7674539171474529533974) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270361) (lf 981902375571374166) (lf 270361) (lf 270361)) (node (lf 918844288368394372) (lf 1008918473160114252) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747)) (node (lf 3309867) (lf 140747823611930) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 1153035864956862502) (lf 79791760605869320014184452)) (node (lf 11476967565) (lf 1080959575597367342) (lf 11476967565) (lf 11476967565)) (node (lf 1712209) (lf 1080990361923141716) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 7231979437793722482700) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 98961684070407) (lf 107759119401020) (lf 11879456911)) (node (lf 31339638464533) (lf 8486484157588052852788) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1022399588314824718) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 8117423154432903200782) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107389979) (lf 112159246417996) (lf 6107389979) (lf 6107389979)) (node (lf 34638576148527) (lf 8043699252721969889338) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620431) (lf 1022424878290599968) (lf 8523620431) (lf 8523620431)) (node (lf 17249050865) (lf 6125057705276382412822) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013887651) (lf 1026943867054456839) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 8855401037858544992332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 17181925436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 7674638256163890004000) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 7674701306558673305632) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1144039658738401380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211819716) (lf 131948912214094) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 893003) (lf 140754334302278) (lf 893003) (lf 893003))) (node (node (lf 2885787659) (lf 3416479) (lf 1153025970023153712) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 9371954891426951331886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579089) (lf 8855446081551400173658) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 7969669057857863204878) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013756563) (lf 112159112134710) (lf 1153040264614051902) (lf 12013756563)) (node (lf 65424767508503) (lf 112155421147190) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272217) (lf 1022408384810631188) (lf 15101272217) (lf 15101272217)) (node (lf 16443449529) (lf 720657311219318804) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832279693) (lf 123154362794062) (lf 14832279693) (lf 14832279693)) (node (lf 4228259873) (lf 1135009369000935482) (lf 4228259873) (lf 4228259873)) (node (lf 53332555800657) (lf 1022418281623388198) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 7674701301061115166742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3490133) (lf 8117540257918819696672) (lf 1597587)) (node (lf 3825541157) (lf 810743594062610478) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 1080989262411497550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 7010402336126691033100) (lf 1958091) (lf 1958091))) (node (node (lf 1207006482650996740) (lf 837765197128482862) (lf 936849882932019256) (lf 1207006482650996740)) (node (lf 8781505959233624260750) (lf 918833285265195060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 9298240000213807661152) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 7305631307199385174030) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 139646903238710) (lf 140751447851088) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 126450682986550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 1022413882503069718) (lf 1810525) (lf 1810525)) (node (lf 2056379) (lf 990873288056471572) (lf 2056379) (lf 2056379))) (node (node (lf 516129) (lf 123154362794068) (lf 516129) (lf 516129)) (node (lf 14161600707) (lf 9371954898024021098554) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 138000520937520) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162395) (lf 7305631313796454940698) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3457381) (lf 8117360117232259432486) (lf 581639)) (node (lf 10994520702000933650442) (lf 918829986730311726) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793800333) (lf 1026940568519524436) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517101) (lf 738667308729532428) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 1135002772535476270) (lf 990893080071340088) (lf 1140973581)) (node (lf 3959857203) (lf 963869282075836468) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1022413881831981068) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8117360104038119899150) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1035930177937129530) (lf 5973155865) (lf 5973155865)) (node (lf 1423205656064114740) (lf 1135030259721961526) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 139103322218701) (lf 1022424877887946778) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304358953151) (lf 6125039690877872898070) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15100813465) (lf 1135024762768031830) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878649892996) (lf 1135019264605536332) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 124806918635576) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 1153042461221421082) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384583) (lf 3408241) (lf 7674674293757002055728) (lf 1384583)) (node (lf 15906152589) (lf 1008901980485746734) (lf 15906152589) (lf 15906152589)) (node (lf 62127843434513) (lf 1144052852273938516) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 1153035863212032012) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 1008905281637974068) (lf 140750776483900) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 8412724202890844700724) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 1022408384407977998) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800663) (lf 1153030365788028942) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 963882479503720524) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 9298077849736501100602) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523571287) (lf 1022438072430329888) (lf 8523571287) (lf 8523571287)) (node (lf 1157564759124345056) (lf 792716001816215574) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 55528894308389) (lf 1080987064797626464) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 8412697194487219961932) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 1022435875420307518) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 1153018272367902752) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1135033558861054054) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 1008923970718318670) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 140752723771472) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3539325) (lf 7674737344151785357360) (lf 11476770955)) (node (lf 97318524477583) (lf 9372080992216517935150) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229187940496) (lf 9371972930014716657754) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303419347121) (lf 5903651735997144842254) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46732801155093) (lf 117656804573238) (lf 891820485338775620) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1035940071326974006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869851) (lf 1022421578950361108) (lf 6241869851) (lf 6241869851)) (node (lf 1153056760913395896) (lf 792714902304587796) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 120957017735308) (lf 131950455947342) (lf 120957017735308) (lf 120957017735308)) (node (lf 3825606689) (lf 8855401027962940342330) (lf 3825606689) (lf 3825606689)) (node (lf 12986944727638820388896) (lf 1022424878693253158) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326221) (lf 8117459187627968741398) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3342681) (lf 140748226625568) (lf 106501)) (node (lf 7046897705) (lf 8264952088618760306734) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 1135033558256894030) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056395) (lf 6051198665889813790732) (lf 2056395) (lf 2056395))) (node (node (lf 1187981) (lf 95666571952174) (lf 7674701319752812838968) (lf 1187981)) (node (lf 7583703057) (lf 8265060178308352278580) (lf 7583703057) (lf 7583703057)) (node (lf 981902380672499858) (lf 9371981942711529554020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056437) (lf 720654012684435470) (lf 2056437) (lf 2056437))) (node (node (lf 117657945956486) (lf 102263507501114) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124557991190806554) (lf 1026938369496236086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294605) (lf 1022424877619511318) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020088513050675347516) (lf 8117450179329202356244) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228079631) (lf 126452763508820) (lf 4228079631) (lf 4228079631)) (node (lf 55530505150531) (lf 9298194943326812946490) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746396616225063072) (lf 1022431476434206768) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195173) (lf 1153009475872096282) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3408231) (lf 855775192826740774) (lf 1630343)) (node (lf 1400971) (lf 8265060175009817395246) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132620) (lf 1144034160575987796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 8117360102938608271372) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 98964972421172) (lf 891817184522125372) (lf 2214731789)) (node (lf 12148170899) (lf 1080962874132299828) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1022424876948422668) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1153022669206519822) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 1135009369739460666) (lf 14563877015) (lf 14563877015)) (node (lf 516155) (lf 1144039658134208566) (lf 516155) (lf 516155)) (node (lf 1135030266232520908) (lf 1022438072027676698) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1153061709118619838) (lf 7010483406417541988374) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2885984291) (lf 1008926172358901850) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1008918473160163404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 124807857881148) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309873) (lf 738678306798600224) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3539313) (lf 855780690384879664) (lf 1384581)) (node (lf 129754184630412) (lf 1144009971320127534) (lf 129754184630412) (lf 129754184630412)) (node (lf 53331750395921) (lf 9371927891819419615318) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 5903624714399380570126) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 1035926877187244037) (lf 990910671452045372) (lf 1204243)) (node (lf 134702591025317) (lf 8486529193584326639668) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 1022424877082640398) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 1153042460416114702) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 1080976069681348684) (lf 14698373275) (lf 14698373275)) (node (lf 8523341879) (lf 981886979388588090) (lf 8523341879) (lf 8523341879)) (node (lf 1040475) (lf 1022408385884373028) (lf 1040475) (lf 1040475)) (node (lf 3260675) (lf 828744798835245078) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927599102173188) (lf 1135030259721961479) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416069) (lf 9371927886321861476428) (lf 5436416069) (lf 5436416069)) (node (lf 1108012517094375590) (lf 140752723623998) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522875) (lf 8117396142730743578656) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 882793494874718240) (lf 1138823)) (node (lf 1035923583082487942) (lf 1144040758250029158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504387) (lf 1008926169741606990) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 140752723837016) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3441023) (lf 8117504237917893689392) (lf 13624270987)) (node (lf 131403519221903) (lf 7527109350565335220276) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 9298239996915272777818) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919390896) (lf 8117261024846317568014) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981059645284720644) (lf 125353251864630) (lf 1153042464039993412) (lf 10182981059645284720644)) (node (lf 3825655833) (lf 123151745400886) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 1022435872601735188) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 7231952420594004721684) (lf 2056315) (lf 2056315))) (node (node (lf 2214813711) (lf 139646903238734) (lf 2214813711) (lf 2214813711)) (node (lf 1441185969377509408) (lf 8486484160886587736122) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 141302345474257) (lf 1022438072832983078) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195157) (lf 8117540252421261557782) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3490139) (lf 1153018272636338212) (lf 1155205)) (node (lf 11879653541) (lf 1080959575597170734) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 1144052852273938510) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 7305586270103599759372) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 981880385204600878) (lf 7674728341350577111096) (lf 3154255887)) (node (lf 16174686383) (lf 963869282075787316) (lf 16174686383) (lf 16174686383)) (node (lf 51133264076869) (lf 9372081028500401651824) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056439) (lf 747675607495917582) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 963872583764852794) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078618) (lf 1008926169741606966) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 1022438071759241238) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088509751603462204) (lf 6493947550754970746902) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 188431) (lf 139646433132549) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 9372080998813587701818) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811043) (lf 140752723509296) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 1153018271965249562) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3211625) (lf 7674701309857208188966) (lf 335889)) (node (lf 12550758563) (lf 981880382318821422) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 1135030259721961556) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941709) (lf 855760899175579660) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 918833288956182580) (lf 104460584468540) (lf 5436088337)) (node (lf 1482805) (lf 8412679166894570913844) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1022438071088152588) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072821) (lf 140747018305550) (lf 2072821) (lf 2072821))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 8523341879) (lf 1144046255204073526) (lf 8523341879) (lf 8523341879)) (node (lf 794715) (lf 1022413883174158368) (lf 794715) (lf 794715)) (node (lf 141304359002337) (lf 7969714098252183502870) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11476967587) (lf 1135026961925505114) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 8043744298613848326220) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 124809334456380) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 6789194540624220913696) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646737) (lf 3473779) (lf 972874282441343024) (lf 1646737)) (node (lf 34637904994343) (lf 8265123225404600696878) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 8486529212276024311894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 6124994650483552600078) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 1135006071070359604) (lf 17180721212) (lf 1812127763)) (node (lf 1098979476296319124) (lf 9372080995515052818484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691760790363645214744) (lf 1022438071222370318) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783975) (lf 7010438369321756573716) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797005) (lf 1144026463994478599) (lf 10805797005) (lf 10805797005)) (node (lf 17047216314) (lf 1135009369000886330) (lf 17047216314) (lf 17047216314)) (node (lf 1040463) (lf 1022425978070679588) (lf 1040463) (lf 1040463)) (node (lf 3383707) (lf 855766396733718550) (lf 3383707) (lf 3383707))) (node (node (lf 15369281699) (lf 1144037459715145824) (lf 15369281699) (lf 15369281699)) (node (lf 7047094345) (lf 9371954907919625748556) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 1022438074846249028) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408193) (lf 882793492458733600) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155655) (lf 3359043) (lf 140748226265120) (lf 155655)) (node (lf 1368103) (lf 1135032459349426276) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 119852807913550) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 3219847) (lf 7674701315354766327856) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 8412724199592309817390) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132505178579145) (lf 9372026971011221946454) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 7231799294908138962958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 1144013270459334708) (lf 8117504245614475083838) (lf 10403111059)) (node (lf 34638441930791) (lf 1008908577555300406) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 1022401787740766228) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 7674566191972782178324) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805747853) (lf 119855693643854) (lf 10805747853) (lf 10805747853)) (node (lf 4228358177) (lf 1026922976333430842) (lf 4228358177) (lf 4228358177)) (node (lf 6510288977) (lf 140752723410980) (lf 6510288977) (lf 6510288977)) (node (lf 3293449) (lf 140747555176470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3375445) (lf 8117504229121800667168) (lf 1335435)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1080987063388209230) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 17181925480) (lf 1941675) (lf 1941675))) (node (node (lf 1206973497100812292) (lf 131950321729543) (lf 1153042462697816112) (lf 1206973497100812292)) (node (lf 8781442908838841073806) (lf 8264979113515059462196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 9371972933313251541088) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 720654009731645454) (lf 958515) (lf 958515))) (node (node (lf 3691192343) (lf 131950455947318) (lf 8117540284307098763344) (lf 3691192343)) (node (lf 101716906541208) (lf 117653516222518) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020867820175514) (lf 1022405086409916438) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2072827) (lf 855765297222090772) (lf 2072827) (lf 2072827))) (node (node (lf 270359) (lf 119855693643860) (lf 270359) (lf 270359)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441441) (lf 96763667513392) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162391) (lf 6493974574551758274586) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3375461) (lf 1153025969217847332) (lf 122887)) (node (lf 3959808043) (lf 8264979110216524578862) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1135024762163740756) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 7674566187574735667212) (lf 7315693645) (lf 7315693645))) (node (node (lf 95667176464518) (lf 1035923580733145134) (lf 7969930289725995352120) (lf 95667176464518)) (node (lf 1080961229026295952) (lf 1080962874132250676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400632900) (lf 1022405085738827788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056403) (lf 7010555459613533536270) (lf 2056403) (lf 2056403))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 1026943867054456886) (lf 8389107771) (lf 8389107771)) (node (lf 15101305051) (lf 1022413882771505178) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054703836) (lf 8117261029244364079126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270353) (lf 1008923973335646294) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 1026932871938031692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 8117423161029972967450) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1106053) (lf 3457387) (lf 1153042462026727462) (lf 1106053)) (node (lf 11879620749) (lf 1135002771931119662) (lf 11879620749) (lf 11879620749)) (node (lf 53331750412365) (lf 1135033558256894036) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 8117423153333391573004) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 98965106884660) (lf 140750642249788) (lf 14026940559)) (node (lf 33538661720085) (lf 8855419039062914973748) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1022401787338113038) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 1153025967741452302) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738707987) (lf 963882476215304197) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341815) (lf 8265060181606887161914) (lf 4228341815) (lf 4228341815)) (node (lf 794703) (lf 1022425977802244128) (lf 794703) (lf 794703)) (node (lf 17249050849) (lf 747680005542428694) (lf 17249050849) (lf 17249050849))) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575462789254) (lf 9298122895628379537484) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563847118798886) (lf 1022424880303865918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 7969786161343779700768) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 7969849211738563002400) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1080990361923141637) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 138546787287118) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1022435876628267088) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3441021) (lf 7674728336952530599984) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 9298185929530488422446) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353737) (lf 9298167939321234718810) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 8117243010447808053262) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161240211) (lf 8926117942) (lf 990896378606223422) (lf 14161240211)) (node (lf 34638307581975) (lf 963882476215304246) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 1022413882368851988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248755897) (lf 1153009475469443092) (lf 17248755897) (lf 17248755897))) (node (node (lf 87971266199692) (lf 126450682937349) (lf 87971266199692) (lf 87971266199692)) (node (lf 4094107697) (lf 1144016568389894202) (lf 4094107697) (lf 4094107697)) (node (lf 53332555800609) (lf 124805710315558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 8117423158830949711894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3178841) (lf 1153040262600785952) (lf 1597603)) (node (lf 7046766629) (lf 810743595673223214) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 1135032458745249870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958059) (lf 7674485122781442850828) (lf 1958059) (lf 1958059))) (node (node (lf 1155211) (lf 837765197262700590) (lf 990893079265771576) (lf 1155211)) (node (lf 1450033) (lf 918833285667848244) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 9372026976508780085344) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 7674566188674247294990) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 139647037456438) (lf 1153042465382170712) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 139646433132598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 1022418280549646358) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 140747420958740) (lf 2072701) (lf 2072701))) (node (node (lf 1812127759) (lf 125353251864660) (lf 1812127759) (lf 1812127759)) (node (lf 14161633475) (lf 8855464078357723643962) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214430691488) (lf 1022421580829409328) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3359011) (lf 7674566195271317061658) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1171591) (lf 3506533) (lf 792724800862027814) (lf 1171591)) (node (lf 1433771) (lf 918829987132964910) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898132676) (lf 1035947767908483156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 792710504258076684) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 1135002772669693998) (lf 1153042463234687032) (lf 2214731791)) (node (lf 3959873587) (lf 981883680853753908) (lf 3959873587) (lf 3959873587)) (node (lf 5973401671) (lf 1022418279878557708) (lf 5973401671) (lf 5973401671)) (node (lf 9224480056518695862450) (lf 1153018271159943182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 1080966174076698682) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1144037459110920246) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1022425977399590938) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887615) (lf 6493974572352735019030) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100813457) (lf 1135024762902249558) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1144026463994495052) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 104460248924220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522863) (lf 140747823972378) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646727) (lf 3441009) (lf 8117396151526836600880) (lf 1646727)) (node (lf 96768433094796) (lf 1026916379263664174) (lf 96768433094796) (lf 96768433094796)) (node (lf 53331750395977) (lf 8265123247394833252438) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735119) (lf 1153042460281896972) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 1026919680013271092) (lf 990906273405468732) (lf 11879587985)) (node (lf 101716973740197) (lf 8855446060660679245876) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 1022413881966198798) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800631) (lf 8117504219226196017166) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698111123) (lf 1008918475777507404) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 9371864826031473524794) (lf 8523341883) (lf 8523341883)) (node (lf 745559) (lf 124805308022816) (lf 745559) (lf 745559)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 10773132748219717271556) (lf 1080987064931844192) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416071) (lf 8486484170782192386124) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720846534) (lf 1022438074443595838) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391803) (lf 828750296393383968) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 7674728328156437577760) (lf 1138821)) (node (lf 783718705347707014) (lf 1135033558995271782) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980291) (lf 1080981565829988430) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 990910671921840216) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3359103) (lf 8117459201921619902512) (lf 13624254603)) (node (lf 131403519221927) (lf 98961281433652) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080978823225868432) (lf 8855473103149164445786) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419117745) (lf 6493947546356924235790) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182836929063844724740) (lf 119855693643830) (lf 8117504248913009967172) (lf 10182836929063844724740)) (node (lf 1515577) (lf 1144026463994478646) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 1022424877485293588) (lf 6107586587) (lf 6107586587)) (node (lf 135256306548920) (lf 7010555462912068419604) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 120956615032972) (lf 138547391594574) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441185969646010416) (lf 9298122885732774887482) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 123709890961617) (lf 1022425978204897318) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 1153030366324899862) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3359067) (lf 7010510435711887654948) (lf 172037)) (node (lf 11342766245) (lf 837765192095285294) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 1144040757645852750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056363) (lf 7231790286609372577804) (lf 2056363) (lf 2056363))) (node (node (lf 13758505101) (lf 95666437783598) (lf 8117423177522647384120) (lf 13758505101)) (node (lf 11216124826914795094032) (lf 8855355988668131672116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369429) (lf 9372026978707803340900) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 1153009475066789902) (lf 2007267) (lf 2007267))) (node (node (lf 117657878806662) (lf 102263641718842) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 1035945568885194806) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605909) (lf 1022425977131155478) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675216444) (lf 8117504222524730900500) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221199) (lf 131950321729620) (lf 221199) (lf 221199)) (node (lf 46734412161093) (lf 9371981919621785370682) (lf 46734412161093) (lf 46734412161093)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 792718200839471130) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204807) (lf 3424615) (lf 140748628918310) (lf 204807)) (node (lf 11745452195) (lf 9298077843139431333934) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 1026943867054456916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941733) (lf 1153018271025725452) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 98965106638900) (lf 936853181466918972) (lf 3288473613)) (node (lf 12550824099) (lf 1135006070466052148) (lf 12550824099) (lf 12550824099)) (node (lf 7986667591) (lf 1022425976460066828) (lf 7986667591) (lf 7986667591)) (node (lf 7852564565) (lf 855761998687207438) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1144016568389681157) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1135033558256894006) (lf 8523341883) (lf 8523341883)) (node (lf 6510305367) (lf 124804905369626) (lf 6510305367) (lf 6510305367)) (node (lf 1153061709118554302) (lf 7231844335302459260950) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3422904355) (lf 1035947767908483077) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821732469624815622) (lf 1080976068271833164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062975421309026468) (lf 138001997414460) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375413) (lf 1153011675298037792) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3359091) (lf 882802288551755824) (lf 1646725)) (node (lf 129753781928076) (lf 8043744282121173909550) (lf 129753781928076) (lf 129753781928076)) (node (lf 62127843418129) (lf 8855446079352376918102) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 1153002877996924942) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 1035926879402246196) (lf 140751984590908) (lf 1543675923)) (node (lf 134702591025301) (lf 9298185932829023305780) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 140747018665998) (lf 2089207) (lf 2089207))) (node (node (lf 120409073868947) (lf 1135019265209892940) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 1008908577555464250) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523538511) (lf 1022418281489170468) (lf 8523538511) (lf 8523538511)) (node (lf 3416479) (lf 7010591492808599076886) (lf 3416479) (lf 3416479))) (node (node (lf 11342749859) (lf 1135030260460388448) (lf 11342749859) (lf 11342749859)) (node (lf 5973286981) (lf 8412724216084984234060) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 1022425980218163268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309885) (lf 828750299346173984) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1153029267484344352) (lf 1204359)) (node (lf 1035923583015338118) (lf 1135039056419192944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 1080983764853276750) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 120953259188316) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 3473791) (lf 1153035865627951152) (lf 11476885643)) (node (lf 105015105904783) (lf 837768491972378676) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 9372026973210245202010) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 1153006176531857422) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147925139) (lf 126450682740741) (lf 8117504250012521594950) (lf 12147925139)) (node (lf 3825639465) (lf 125351037091894) (lf 3825639465) (lf 3825639465)) (node (lf 121510733373595) (lf 1022438071625023508) (lf 121510733373595) (lf 121510733373595)) (node (lf 1024123) (lf 7674674278363839266836) (lf 1024123) (lf 1024123))) (node (node (lf 4228128795) (lf 139646433083399) (lf 4228128795) (lf 4228128795)) (node (lf 1597507) (lf 8855419042361449857082) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 124805710676006) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227925) (lf 1153040261929697302) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3539291) (lf 7231952429390097743908) (lf 1220741)) (node (lf 12416524453) (lf 1144009971319881774) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849541) (lf 981902372551442516) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 1153003977374351372) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301985295) (lf 981880385338818606) (lf 7969876246530466807864) (lf 5301985295)) (node (lf 132503030849705) (lf 981883680853704756) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076821) (lf 1022395190134030348) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 7010510423617259749390) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 963872583899070522) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998013082) (lf 1035947767908483126) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057741) (lf 124804636934166) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345131228) (lf 693636810013884438) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 516119) (lf 139646903238740) (lf 516119) (lf 516119)) (node (lf 112713432342723) (lf 112155823816780) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876195) (lf 140754334122032) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 7674674281662374150170) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598033) (lf 3228009) (lf 8117423167627042734118) (lf 598033)) (node (lf 12550758539) (lf 1008901980485697582) (lf 12550758539) (lf 12550758539)) (node (lf 7449747535) (lf 1144037459110920276) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 990868890009960460) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 918833289090400308) (lf 140750239547452) (lf 5436219409)) (node (lf 31339638579221) (lf 9298122882434240004148) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 124803965845516) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 7231979438893234110478) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 112159112151116) (lf 14563942553) (lf 14563942553)) (node (lf 516143) (lf 1144052852273938486) (lf 516143) (lf 516143)) (node (lf 6510272591) (lf 1022418281220735008) (lf 6510272591) (lf 6510272591)) (node (lf 17249067249) (lf 8117288050842128351254) (lf 17249067249) (lf 17249067249))) (node (node (lf 12013838499) (lf 1144034161046044762) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8265105227498765598796) (lf 127008023044291) (lf 127008023044291)) (node (lf 65428391796839) (lf 15234564156) (lf 65428391796839) (lf 65428391796839)) (node (lf 3522869) (lf 792721499374354464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384601) (lf 3539315) (lf 990888681219260464) (lf 1384601)) (node (lf 26941189316623) (lf 8412697177994545545262) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 8855473100950141190230) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718383) (lf 6493929531958414721038) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 1135006071204577332) (lf 8117450202418946539582) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 918836583665713206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 124804100063246) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 7969669061156398088212) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832378011) (lf 1144026464598868044) (lf 14832378011) (lf 14832378011)) (node (lf 139650796044462) (lf 1144016568389845050) (lf 139650796044462) (lf 139650796044462)) (node (lf 1843297) (lf 1022431475628900388) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 891795194289553430) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436579) (lf 1035953265466703877) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 9298185946023162839116) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 124807723941956) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440961) (lf 936836688792485920) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 7231979448788838760480) (lf 548871)) (node (lf 56628540203047) (lf 1135032459483644004) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 123151745450062) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 124807858159686) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 3375485) (lf 7969849220534656024624) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 8855446057362144362542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353741) (lf 9372081014206750490710) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 7305586271203111387150) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 102263507337270) (lf 1153035866567475262) (lf 12013723795)) (node (lf 34638441930775) (lf 1080966172666970166) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 1022405086275698708) (lf 14564384921) (lf 14564384921)) (node (lf 17248985305) (lf 7969714097152671875092) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832378005) (lf 119855827861582) (lf 14832378005) (lf 14832378005)) (node (lf 4228325425) (lf 1035930175722389562) (lf 4228325425) (lf 4228325425)) (node (lf 6510288929) (lf 140754334023716) (lf 6510288929) (lf 6510288929)) (node (lf 3326217) (lf 7231979443291280621590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3424597) (lf 936836690403262496) (lf 1597579)) (node (lf 7046766631) (lf 1144052852273938439) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 1135030259721961550) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958115) (lf 5903597691702104670220) (lf 1958115) (lf 1958115))) (node (node (lf 9887797105876965343236) (lf 95666437537838) (lf 140749300367408) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 8412553066105004310580) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 9298194964217533874272) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 7010483402019495477262) (lf 974931) (lf 974931))) (node (node (lf 3691175955) (lf 138547391594550) (lf 1153040265822011472) (lf 3691175955)) (node (lf 1531963) (lf 119852807913526) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1022407285433204758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 882786895388966932) (lf 2089211) (lf 2089211))) (node (node (lf 4228128783) (lf 119855827861588) (lf 4228128783) (lf 4228128783)) (node (lf 14161584323) (lf 8855446063959214129210) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 124806381404208) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211543) (lf 720660606801412122) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3391845) (lf 1153042461892509732) (lf 188423)) (node (lf 3959775267) (lf 8486340039101441851438) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301325) (lf 1144031961552699476) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 8117288045344570212364) (lf 8389501005) (lf 8389501005))) (node (node (lf 95667109314694) (lf 1035923580867362862) (lf 8117504242315940200504) (lf 95667109314694)) (node (lf 1466419) (lf 1135006070466002996) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1022407284762116108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7305703364793423233038) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 1026922978682372154) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 1035951066443415606) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853197) (lf 124804905009178) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 693636812966674454) (lf 2089087) (lf 2089087))) (node (node (lf 794657) (lf 1026938371845161046) (lf 794657) (lf 794657)) (node (lf 1026930679425286276) (lf 1035940071326990412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930430971941) (lf 1022431476971077688) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408175) (lf 1153025968546758682) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187975) (lf 3285391) (lf 828759092486406192) (lf 1187975)) (node (lf 15906250917) (lf 1144009971320078382) (lf 15906250917) (lf 15906250917)) (node (lf 62127843434573) (lf 1144040757645852756) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 1153025967607234572) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 981883683739484212) (lf 972886377069330492) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 9298140896832749518900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 1022405085873045518) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1153029266276384782) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707979) (lf 963882479369502796) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705591) (lf 8486421110491804434490) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040481) (lf 1022431475360464928) (lf 1040481) (lf 1040481)) (node (lf 141304224686305) (lf 7010510428015306260502) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1351717) (lf 1035951066443415557) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 9371909871923351961676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563297027211302) (lf 936853182742134846) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 8117360113933724549152) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 8117423164328507850784) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1080990363466727526) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 139646433132622) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 1022438075651555408) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3473789) (lf 8117450194722365145136) (lf 9597722763)) (node (lf 105015240155307) (lf 9371972905825460846638) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353681) (lf 9371954915616207143002) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 675618016410648590) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 9060335670) (lf 1153042463637340222) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 981896874993221686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 1022418280415428628) (lf 1794139) (lf 1794139)) (node (lf 140753999134936) (lf 6789140490831622602772) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 990879889287708812) (lf 126452897726542) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094107681) (lf 8265105217603160948794) (lf 4094107681) (lf 4094107681)) (node (lf 53332555735073) (lf 137999849848870) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260685) (lf 1153025968278323222) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 990879885931806752) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 7896017207143898185774) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 1144039658134208590) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 1152999579327774732) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 918829990421299246) (lf 101162049568824) (lf 13758472331)) (node (lf 7583703087) (lf 7896125296833490157620) (lf 7583703087) (lf 7583703087)) (node (lf 14698569923) (lf 9372081019704308629600) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 7969714093854136991758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83573018345606) (lf 918836587491065914) (lf 140751984722008) (lf 83573018345606)) (node (lf 94905178124558541550600218) (lf 981902372551442486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 124804636573718) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 8117423157731438084116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4228079639) (lf 125351037140999) (lf 4228079639) (lf 4228079639)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214430625952) (lf 1022424879364341808) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3457315) (lf 8117288053041151606810) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1237127) (lf 3539301) (lf 828753594928267302) (lf 1237127)) (node (lf 1400995) (lf 7896125293534955274286) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 1080983764853276756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974509) (lf 7231916387398939181068) (lf 1974509) (lf 1974509))) (node (node (lf 3288473615) (lf 1144009971790233646) (lf 140749837238328) (lf 3288473615)) (node (lf 12550840499) (lf 1008905279020630068) (lf 12550840499) (lf 12550840499)) (node (lf 7986683991) (lf 124803965485068) (lf 7986683991) (lf 7986683991)) (node (lf 8389566565) (lf 7010591488410552565774) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 1080966174210916410) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 1035953265466703926) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 1022431474957811738) (lf 16980386013) (lf 16980386013)) (node (lf 1153061709118619886) (lf 6789122477532624715798) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 123156108083344) (lf 1144031962157006934) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687948871) (lf 963882476215369804) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 124807320944700) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211569) (lf 6125057710773940551712) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187973) (lf 3457393) (lf 828759095439196208) (lf 1187973)) (node (lf 129754184630436) (lf 1080959575597416494) (lf 129754184630436) (lf 129754184630436)) (node (lf 62127843418185) (lf 8855419057754612645974) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 140746884448268) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 114356189265980) (lf 14027071633)) (node (lf 101716973740181) (lf 9298167918430513791028) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 124804099702798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1153035863346249742) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 1026932874152804428) (lf 12550627467) (lf 12550627467)) (node (lf 4228309039) (lf 102260219166778) (lf 4228309039) (lf 4228309039)) (node (lf 8523571279) (lf 140752723378208) (lf 8523571279) (lf 8523571279)) (node (lf 3195139) (lf 8117360108436166410262) (lf 3195139) (lf 3195139))) (node (node (lf 10773348921001831055364) (lf 1135030259721961477) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 8855419052257054507084) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365720846502) (lf 1130524465500487742) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440955) (lf 7010591498306157215776) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 7969876233336327274528) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1144040757645852677) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 1135024762163740750) (lf 14698520779) (lf 14698520779)) (node (lf 811051) (lf 1022438076188426328) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3383707) (lf 1153030368069730352) (lf 10403045515)) (node (lf 105015240155279) (lf 1008905279020384308) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080987069898653840) (lf 9298194960918998990938) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1153054011731837136) (lf 7010456380421731205134) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981044251920580612) (lf 123154228576310) (lf 1153035866970128452) (lf 10182981044251920580612)) (node (lf 3825655861) (lf 5637783606) (lf 3825655861) (lf 3825655861)) (node (lf 104576584816600607743361050) (lf 1022425976996937748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140753998905528) (lf 8117360107336654782484) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 120957017686156) (lf 138547525812302) (lf 120957017686156) (lf 120957017686156)) (node (lf 1441185969646010400) (lf 9371909862027747311674) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 141302345474265) (lf 1022431475763118118) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211535) (lf 8117504223624242528278) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3440987) (lf 792723698397610020) (lf 303109)) (node (lf 11879653543) (lf 981880382318624814) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 1135039055815114830) (lf 114912724082885) (lf 114912724082885)) (node (lf 1663147) (lf 5903633720499123699724) (lf 1663147) (lf 1663147))) (node (node (lf 1679501) (lf 95666572001326) (lf 855785091249979448) (lf 1679501)) (node (lf 11879702697) (lf 9371864822732938641460) (lf 11879702697) (lf 11879702697)) (node (lf 51132995624981) (lf 9372081021903331885156) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007251) (lf 6125057700878335901710) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 102263507550266) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 1080981565829988406) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 1022431474689376278) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050138345532) (lf 1153042460818767892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 516123) (lf 138547391594580) (lf 516123) (lf 516123)) (node (lf 55531042086981) (lf 9298239979323086733370) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 1022438073504071728) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 7010555466210603302938) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598023) (lf 3457383) (lf 7231979452087373643814) (lf 598023)) (node (lf 12550791339) (lf 9371864819434403758126) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 1035951066443415636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 7231952416195958210572) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 837768495663366196) (lf 972881979022753852) (lf 5435957261)) (node (lf 12550824083) (lf 1144013269855010868) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 1022431474018287628) (lf 5839052823) (lf 5839052823)) (node (lf 7852564533) (lf 936826793187835918) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 1144040757645852726) (lf 4228309039) (lf 4228309039)) (node (lf 6510305359) (lf 1022407286104293408) (lf 6510305359) (lf 6510305359)) (node (lf 1148555360443678910) (lf 7305631311597431685142) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 87650737709102135901454371) (lf 1035947770123173978) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821735768226848774) (lf 1135019264605585484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099004218327990436) (lf 124808529051708) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391797) (lf 747685506053357600) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253521) (lf 3391859) (lf 891809487940714544) (lf 1253521)) (node (lf 129754184581260) (lf 9298122879135705120814) (lf 129754184581260) (lf 129754184581260)) (node (lf 62128917192777) (lf 9298167937122211463254) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 5682272792713718054926) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 1080962875541815348) (lf 120953259130940) (lf 1812111379)) (node (lf 828761849185206420) (lf 9371972909123995729972) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348821) (lf 1022431474152505358) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 5903633724897170210836) (lf 2023655) (lf 2023655))) (node (node (lf 981886983751221386) (lf 1135019265344110668) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819316910) (lf 1035930175722340410) (lf 12819316910) (lf 12819316910)) (node (lf 712783) (lf 124805576097828) (lf 712783) (lf 712783)) (node (lf 3514795) (lf 7674674279463350894614) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063587) (lf 1144037459580928096) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028805) (lf 8855446073854818779212) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 1022431477776384068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 1153022670414479392) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 7674737335355692335136) (lf 1335431)) (node (lf 1384489) (lf 1144046255673950320) (lf 1384489) (lf 1384489)) (node (lf 981896882577490058) (lf 1135026961187029070) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941731) (lf 124809334554716) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 3539327) (lf 8117540266714912718896) (lf 13624369291)) (node (lf 105015105872015) (lf 837768492375031860) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 9372081016405773746266) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731607728) (lf 6125039686479826386958) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12147957909) (lf 126452763508790) (lf 1153035867104346182) (lf 12147957909)) (node (lf 11511025036863824265240) (lf 131948912164918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 120410684874907) (lf 124804502716436) (lf 120410684874907) (lf 120410684874907)) (node (lf 1040507) (lf 7969822183543728963604) (lf 1040507) (lf 1040507))) (node (node (lf 270363) (lf 139647037456462) (lf 270363) (lf 270363)) (node (lf 4765294659) (lf 9298140900131284402234) (lf 4765294659) (lf 4765294659)) (node (lf 141302345474209) (lf 140752723427366) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277077) (lf 1153042460952985622) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3318163) (lf 1153022670682914852) (lf 1351813)) (node (lf 12416589993) (lf 837765193437495342) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 1008923970718318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 6493974566855176880140) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 1008901983103090734) (lf 8117450199120411656248) (lf 81605370723237347941498886)) (node (lf 132503030849681) (lf 1008905279020580916) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972254741) (lf 1022398488668962828) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 8117315068041846112270) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 981886982274367546) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 1080983764853276726) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718556749) (lf 1022405086678351898) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606975724) (lf 7010456384819777716246) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 516111) (lf 139646433132551) (lf 516111) (lf 516111)) (node (lf 125907840311491) (lf 963882476215320652) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 124806918275128) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 855768595756974106) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335897) (lf 3260777) (lf 1153025969352065062) (lf 335897)) (node (lf 11879669925) (lf 1026916379263615022) (lf 11879669925) (lf 11879669925)) (node (lf 5436465167) (lf 1080989262411497556) (lf 5436465167) (lf 5436465167)) (node (lf 7584211047) (lf 76972793757708) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 98964972617780) (lf 972885277557686332) (lf 9731956877)) (node (lf 33538930286629) (lf 9371909858729212428340) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 140752723214348) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007221) (lf 7305766415188206534670) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 112159246368844) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 918836583800078394) (lf 8523341871) (lf 8523341871)) (node (lf 8523620439) (lf 124805307662368) (lf 8523620439) (lf 8523620439)) (node (lf 17249067233) (lf 720658410730946582) (lf 17249067233) (lf 17249067233))) (node (node (lf 11476983971) (lf 1144034161180262490) (lf 11476983971) (lf 11476983971)) (node (lf 963880284776317062) (lf 8412679180088710447180) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029942616103) (lf 16845176892) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 7010555469509138186272) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646745) (lf 3252619) (lf 96764003057712) (lf 1646745)) (node (lf 34637904994319) (lf 8855419035764380090414) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 9298194958719975735382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 6789077437138304417806) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1144013269854748677) (lf 1153029269497610302) (lf 10403094675)) (node (lf 1098977826827436180) (lf 102259816349750) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691792317210304249880) (lf 140752723230734) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577781975) (lf 6493974571253223391252) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094669) (lf 8926167118) (lf 10403094669) (lf 10403094669)) (node (lf 17047216302) (lf 963872580610719802) (lf 17047216302) (lf 17047216302)) (node (lf 6510321753) (lf 1022435873675477028) (lf 6510321753) (lf 6510321753)) (node (lf 3211529) (lf 936831191234347030) (lf 3211529) (lf 3211529))) (node (node (lf 12148088997) (lf 1035953267547095140) (lf 12148088997) (lf 12148088997)) (node (lf 13490512069) (lf 9372026965513663807564) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 140752723673156) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473729) (lf 972865486348320800) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p33717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14dc29a8bd28aab48d42aa85570ab2306291ad235185215a463c52358ad615bc6094c6d983615d4636522d98e615746104e258abe158c6084bd79c4a2f5c5fc853318b52f5e296852f17ad38966468bf10a723142705c48f010535c64ed8d711451380637486f116b9377e189889b0fc722043f14dd58aa6065a6d0c6d710f3220443c86ae8faf222c3eb479591061e526c7c37b0545252e46c894b193d361e42b87f09297321c2b48c3a91fb14cc600478b910a1e2a46cc8d90ad648b246ccc710aea307a38dc15d0d7703b404146b391b248d436186bb0c521acc34c86970e2248f411f80f10e36252c041919100a617bc47e8a149ae315bc4cb471b8e36252e01f80411c4a361c2e48e008e3703c435986bb0e2208fc156923d0106464431486c30d7617bc02986cf0c861acc38883150e4e1c6c39588fd1296286c1a28355072a210439948fd9c4a36842f18e0a91b348d436186bb0c521acc91e8d710d321a5c2e887110ba608fc07880410106464447e872b1bc60d241a2820111b123f631486c30d7617bc029872b142a254c6c78343040223f26c7cddf1b1e178c6ea4d71a46a18a49208d71248b08fc34c52358d7618a4359869708121c3a6b8d23d0c6a18a491a869d1ae22814503808301d609ca6b8c72b1bc636f41a28391128e25146b8924381de020a91ad23d0e56490c6f18345128e251491a5243a47a28145039234a4831aec3598710a47f02cc1394aa786920d14553523d8d761acc387815f0e2148ee03181ef24731ecc3bf47838f06045c433879ea35b018c8d68830a46f1e0443f8820a46b0b0c04151878e4e461a3dac87f0f6948ce5048a0b010548c60728082a27f44fc1ca522f82be020a916c56f182d48ae15d92298cee0a9a913c4a907560f7a907c7290a4a148c315920ea44b482c2938639096212bc1299223849e00ba910c0ef039e01fc24c521f85ae0b548f051ed8e4e19f48f647f38fe6200c41e521d8e4e1bec33c8750a43703b40e7521982be08fc90bc0f10105485640187f2a4271f9442bc87110ad46f6391836723791fae44a87eb0d531c7c3a486a90655484624b8886a41f1afc3ab51718e460d3c8de51418e460d4c0b19141065a18648b8514186a645028e2c5b72389483607180c2a41718bc3638526a41317dc34348658e56219419f913b05aa0b5c8f247ab91061eaa89bd1ad00c52196395863704b6097489b47e9907e1fa230dc8650c35481e33a874ea40b1bf43a751e38e561b2c16a82d723c614a2444c72b0a8a05cc29285230c6e1b2c1a047758eea2222901c4670d111dee367877b110e1cca900c2570c7147fe395825706ea19f419c86c10ead47f632d91f8a3f709448fcc0b704e520d644b8834a3ef19d43aa48419112222c3fd47778eee2102278c105026913ae27886bf09d547d6337871f0dda0dc43a451f38e3e1cc48f8c7cd23df1c7c37486670e91179e2db85e68e77191c368873aa3db0dd43a851eb846a174a8f4c5bf0b86085a431c77b10c6186a41dc7771075479e3958744a3cb10748f1c41b005d478620c8415005d477e36691dd813e0eb4086802ea37f196c8df51db8b82170c01751d9911e206e438881aa3af2224445886aa3ab44f443451d38cb63f5a8e8c661239f1c7c3a451cd8b7a19547eb51cb816e09c23e6d1b311291de63bc87cca3930e3418848558bca1f263e4888110a9471e1228286a38b0f3c2f351c388c61a228e0c0e9058946fe05b8274a37b0b3419551bb82a604ba8dcc0c7018a025c07080e31fbe3db40cc8fb6a36f09141578286a36b20d48d9c897110d1f2e43887caa363085433d8218a35f03f409051ad90ce1e0a8d5c3a307c10c0601f823503b2080a17bc2f70d720c028d4c051046e0a4410a51a78952148a081c10302021b328d2c2cf0671468e36086cb09d146868d08fdb04663fa28d0c22f04623fd28cfc03d02ae020a8cec5bf0bd218e28cdc6df05f546560299194a3333f5c31c872902ed465e11b823504dd462e8c5901b07e6409a809d01307da0fac80a5013a03e0fcc809519587520f7a8c5c3fb07ee40527ebc72b04a218e27e9c24d23153f3e7e78fd704423f4a7e7c227045a3f3a8c9c29106ed464602882390105463e1bb867d06f54636126865b082e18e28c5c67b0549462681986832051461e395837aa30b16fc39386fb0d99460e17986dd04054606192917f8dbe0bfa8bec17905fd45ee0c282fe8f6722143d95177846a45da8bcc15b039d45de02881d9043145d602882370435000600580030002018c1e8877d101b220c40651738906020a8b8c6ad0a2d45be128827503060cfa8b6d1690e7245ae443877b0fd621d419586170d5d45a6303860d0d5e0cac43c88810fdd459e03b850c892f225c3f54491892201ec24b516588ca103c2185135a26a14a272dd0d11cb6109486a5163862e0e5a8b0c2cf05fd457e41a84a1076e1dec41284c4a2bb1c9432c86db0e7d456e2de85d0a2b31b6c8a8c7250a924542400c7791001455e203870ea2ab058c19951538db61c948a8c6590e89453e39b860d065545361df802ea2971cac128833ea29322643f6c88b0fd9451e165832aa28b094419e514387460ffc36e83c6a2831c840b1832ea27f1fe489ec897112944ee29386cb067d44e629c84c4a26f149c89ac4af096200ba899c3a907cd) (ReplayFast.packedGroup 6 0x200c3ee482b908620aa40ec8431039186e438861a83af21c40eb482790e221ba3ecc8810fb1208e44088269017220442447f78fee202a40ac7f7106520163fb88228feb1fdc40a424b907e092a3e9c83f10c11f0e41f87f48f8320fc3e947bb907e1f023dcc83f0f711dbe442876e8edb220c3b647af91061eea357c87d0d5d1eb643d86ae8f0f21d435743a1900a0e82125c7c30495075e3d781d68f0b1eb40eb40638f0e018a3bfc78500c51df63bf80628ee71df403140138ee6004a3b8c77100251dbe3b78012a53f0edc32286d50866028c13a81e70b9d0cae391832a86671c8c199432d8e460cb2198c72306611cc638e87308e731c7439c47378e3a1cda28bc7210a2d17362da85cc8b9f16d42e7529b80a64a7a906c04d253546ee02791baa3f7013490650c38b7e430a4a4c65b23f51c9632689488d671c94359522780a6489a8a2c72b228948ae126922aa3ef1c9c8fb52078e4e481a902c727240946c602891b0a3d716f48f551af807a46ba8d5c053235513c602784f0a34f1ca48d351a58e56469210ac0510429085e02882168433014410c421d80a208721f1c05307c50f9e02983e687c3014c1f043df80a60f7a1f2c05307c944ce02991328ea71c9c3a947518e4e1d423aac7270ea91d3e393874e8eaf1c9c3ab421b80a2086a292c7290a49148e394852286831cac1a045298e5214a2290c7290a41149e39485268e831c943a041e58b8607921d7c5c1075d031e02680c68beb16fc2fa4131809e04c209ac04f026904ce0278132818b013406240c1809a0302061c04d0185048601e8120825f013c09745d38b7a174a2ebc5bd0bad17ce2df85f28be316fc2f845ef8b7e17ba2f6c5bf0bd9080e01f8202878b01041e243c380820f0a1e4c04107910f1e02083c6879701041e543398e560ce219dc72b06750cf6395833c867f1cac19f45d58b7a17522ecc5bd0bb11d1639287448e871c943a1473f8e4a1cfa39ec7250e794a8e02692a2a50700fc94152bb8c92495a937c64f24dd482e394920aa3d301448f451438082450a95cc1c71fd51db63b68012a56f037495b428da4d20a3295bc3ed246d026e0608099013618e295ac063022a1e6c3bf52b387c617041d586cca56318c412e825b0d9a4abe25584ad005d4aae31892aaa55b37ac6f28d13249f051401c924ea55718bc05091daa553412483383091ed54a9e80290b107264202952c02b0046107a951c0e525354a8612680e501d60a948bb8270a53f0ea41f0529d8d6a1af4387529b8136030a94cc04d00a20a92942c6dd0b7a174c388823d25094a5e36e870e8e331c6494ac05309d54a4e772827d20bd4a4694885630abe305a948cc270aea31da2e8c6dd22ae174238cc6f909d613b41d583e08e2f1c5c3588718a51f16cc928c50924a14a360a981510e254a2628384eea50b1c3c388815f06494a0e035801f040549fe7d78f5d035a3ac22f2c5b70cd61bc410385e48fd71c743f547c98f920a1a92fc6cf0c8616d438e88450faa221c2e782eb09861ce282bc6cf0c861cce38e8732a0a316fc93f503586b60d5448349958dea47b2032d26f00c9252601d8041090e115a032c9950082495c359806524c225226c3c7e31119252635e85bf06ee497c6c3927b1be523160e38d6e912b00f401f8d111aee0b8c6df4749807600fc13a4065932a010492b86b320a240d4930874700ca0064039927b042a0de493f905f0e92230445588c50c861b3c3bdc34523e11d263a483451292081c48347498cde1c7482b86ed040e1d244ff88950c861dea92ec03d007e4a1a82bc91b0d9e4a1281ad25d00ca01cc00c821524fe010492b92831b0f01940398019042a00fc020892b119e282450c837912ae0d5c2da866b0de2081c82b9035068a09142e491711b0e179292ed25d25114a2e01e803f250e234a944c03d007e2404943c6df22c141464ca804124ae019400c8073042a49fc828807105b601cc19286d306924a1c46088a7118a190c1ad91f0a50f0d24369835f250a0c5c85852859236247c32191f0a0a301940398019042a49fc03882db064a1acc930928312560de44678a1906ae4142941c6f506ee497a940c24522e11cd638e8734a28f09148a3527f8dee430a93ec205055a0a1a8d9c6730d311fae39991b30fd549e693c90daa4f70d7c1aa88aaa4f31724868527786c247c293ac89310020e528f8c71d23e21cca927c4bf249d136e26d86cca4e70b643665051840e0c5c8285271a42649b2937c03b007e0aec1268270a4db0b2418b8310a4d718b434e52698f961fc242ac66b0de2081c42a828aa4cf127426447c5912e1f12932c2211b3949069208062a4c7018c92080aaa4c300ec01f825104e9497e33a8750a07f19dc15d8698932b249c4ca804124ae40fc50250c38ce617ba81fc6df11f601c401f804100e60c5c19290cf207e172486149958d662654512925d8dea481a92dc4970ff126564ca85630aea27c44e592598df2140c38752578b7a1b742e8484b90e2212a3c0c87f0f02018a91bc47f246e018a91cc063247207b292ac84911022232929c291042d1e9644187a4a4a3142c04146bb82b61aea43bc88b10ee1aba3c1c78300c5493e9248117249b20bc3cdc8850f35492e29b8bfaa4930fd427f524780c60294920c78b0efd48d62989234a47b312429f8be8a46b)) (q (ReplayFast.packedGroup 6 0x4afc33f857d038e4fac23b80c908f20b149f9902888ef4afc0e393eb0aca19fc2be847708e24fdc8144477a57e19fc9f592f7038e4814316861d08ee4fe4814858120614fe695f857d27ef03b416293f380fa073a23bc67f08ee03b40c493f1858a08ec13a44778cfe40a42c28477205a4fc4162821f047e08ec11b8ff720663f547ec81d100924fcc0a18f0d27eb062c13a53f3806e1df444087b31c9207bc05b85f7178d4fc60718eb5036a06ec7d98f6127df04148dd53ed83de07b42fb831704194fae0e392050c5a187484e8feb0b0242949f4c18904e54f9e1f88780a7cb15f42c392211fd54f8e20084eaa7c303c424c93df81020b12420d16310824f7631f86d327b70d2439953d98c4618dc13753d78cb211263718744887710ec2248638a7ab051407a84d302554f4e32d8454a7a3042c36647d18f3a1f429e7c1dd04054f362ca850ca797045400480a4a7931b742e947b98f721e429e3c7b50f1a02929e2c0f7022d4f0e52e857b15154f063cd81168f431ee43d053bf8caa18e413185d2a77b021c05f53bb811e037c06146a9a27a125c35453b9a39e45268a4832aa76f08ec10153b585920c5c17353b38da214ec39a53b181da45e29d7c54d25e532266448c570a623132644c53b0a6a32229d6c4a909d931fe5c8834518fd4eae30291cea75319bc12287eaa74f0fe470853a59c0a36642f18e18a74712f408b53a18f721dfa9cfc77f0fa6180a9cec4a3093e314a9cdc24505114e6604780c091170ffc445539783a207b29cac2e51afa35fc6ab8d790b22493a9c9cd1f05ca360a9c8c6cf23e54e3e020803b08a14e36167914aa717053c099538981c203129c3c1150f361e9a9c2c7d905d14dbe1ac936ea7070b2499a538188ca2f8a9bfc84122c54df612b91a4a6f719149a65379814a1e3c3cf537785960d0c196537580ee0b129b9c3ab09654dc62088432a6db44dc9b6536f82521bcc9b2536d906213ea9b5c75922b94da63238736a6cf04140985365862e0b24189536382520c4a9b0cb7908ca2da29afc34710b94d763688734a6b71b8c39f53598c1a0cc29abc24d04e54d5612682a6a6a7034c055535182c60cc29a7c67d06ea1d5a9a6c3b70b9d4d2e10082fea6930b3c9849332956b2ad42328ac4a68f0b3c95891a4a2c70d248b1534584a2196c7eb86c9067d4b4637292d0a6874ac419f53418dfe1b3297dc6dd25f54cfe37a8752a67b023c0174c7d8de21bcc63e533b829a04ba99cc2010ba54cde37f85eea4271bc410385e524260c4299ac5b70de221e2999c2cf06754cc63698734a65f04d4278810706754cb63c38886a657081c82f53298c6e09ca993c2cd06594c960a98132a6471f7435753218472086a8efc74d0e96477c7eb522580ee126a8aac2cf05f5221691291550ebe221298fc14f025d4c7610085d6a637194c1e3531982e6219298bc41725e54c560b9930ea627127c262531184a20ce2987c4170a8e149a986c2cf0d994c2e1a992eca6130cfc12b837ea60f196c05b8456a60b22643ba8730a607190c3678730a603026406352ff84a2469297ec1f904dd2cfe20b8b3ea5f71bdc2f952f9874e0f0a97bc6fb0cf21d3a979c65b016e114a8f5c803104117ce2f685f30c3a19ec8f592f304291f363e68732a5eb20ac44852f383b2174a978c2cb068e4bb2977c3a307bd4bb639992c9a4220cb22a5c54b25914bae33c86fb080617b2974c1cd0b654b9e0cc8f8ea04740a4811845b1d694b960ab8324a5c71c3c36f8324a5c30ee43fb80628783194c1e0915aa5bf025c06052dd820a4b6e0a8812ea5b3196439f52d7847e0c9212ac2a70552095410c52d584ae0ce2969c097018d44d63229134a5a3080417c52cfa36a1ce289cc3b709ee127c36a9138a59b093431c52cb8a9e1d02964c6570e794b1e04b91faa58b025c06152c38cfa4b0637a874ea44b48945a452bf8cfa481295ec6550c714ade2e592a1898a4a26415884ca4c714f4929c6470e6148962b28b1ea30703940624b3f8a821482442c88522aa1bf43a7862b163e15c42b28b3f169245be25485450a4145b675a81a31d2145a6015812ea2ab2d6c2bd8b1ea29f0414097514789d613a4256812ea27712a42905135876e172a59bc6430e7122164428b36912f038c062488b87460f8a442c577163d220e02592b6910300cc931487f8e52489243ec72b22dd21ee38e916c90eb1c748a7409b809a026a438c2b9254121be39491348c1318248b445d18b7a174242ac5b710a9219e11e918290c31cac89d485f8e46455242ec723228d214602892528d7708fc35d48498df24a22423c15106490cbe391832e8b9716d42e54115806a04520f7c03703dd07c601b81f083db00dc0f643b980720ee21ddc039077502a601980a8814b00cc05240a78066029a055c033015504ae023812a823300d408c40bf808a02fa105c04904150836024820c84130124104411b806a046a0f9c03703e5083e024820e822f00d408b43d380960f4a1eac04b07a90f4602583d087af012c1eb481991162062421c88b108d1e1e44b87868743225c1d04785912e1e1241fc89710a11f7e44b87de8027219c009480990ce20223dbc8670f6d1e3e433878e9067219c42f477190fe1dc2408c87f10b9201e43f88068f7f21fc3df479d90fe1e72401c87f10211f9e40187e68fbb) (ReplayFast.packedGroup 6 0x17941039270a903110420283c4a8ff0c24692547d8b16359a450c03d114151ee20283c6a8f316f42df8c6118d217dc63354739aea17246e1546f8b7a16fc4f489e50bee27b28fcc0eb23f14fb60af8083047e08f4138535981d6124a99cc57b182546b635e86c7009e014c27989c50aea262a680c23d040531b611393ec935f1d1c2aa8c6c914303fc04891da8dc3223c4438827092e4d6434245eb81e212622f4c6e10e890eee0b8816d005d04663729338800b011c0028e9080af46b427c40558caa456a002c5eb00963bac00291431dcd00166808e75135e012c77585e909c23bc426580491d8212fc450800511c601541dd85c506023ae42e48ef480ab013c2c385851d6a3bbc0a780ef0106464411a8ed305c63ae2002c4bf0996001c002805500ae0b6c08c879f0f46202440a83b909f210842be85870b0a3ad4777946b81de124a680c5eb0dbe46ba4f1c3a3078d26be0258eeb0bd2138477884cb0bd6012476083db08020ffc8bb8ef51dde3b9c75c85850b920eec25f84bb1cea3bcc8d781870dca16c44f143bb800e015402b84f90776202441845e98bd601247608ef51a023bc44d7807f010204c401480fd0bd208624d7cd011de23bd409a85eb00963bac01580fd07c617a673a804b1dd6012476085e90d621b7c8a186dd28d63b9c75c84bf0b9226ba680c04b1dd601247608ef50bd6054c09880fd0dbe450c38586dd1cea3b9c76983011d720b8c2e488ee8bd70124760804b1dd6340467f946f02a6138420181310056502c2f583e2a8df51bc75a814f00923b040258eeb1a0233fca3985eb28ef502c097547380923b040258eeb1a0233fc98f802b0052041c10c84e701020f8aa37c04b1dd6340467f946f09ce51cc0258eeb19fe51bc68080491d8217aca05813509cf139427386cca8df0124760947700963bac0f0946f043151de11b82391d9a0e4c769547380923b04a39947582a21c5aa39c13100521c5ca38c239043151be2f5870ea35f05348d7546d85024122a35c3010bdd0b5616a825b067151a623884691495519e32983bf0bb1519632d8274a8c703a40788450a8c31c0c38486cca8bf039c229486582e6151c432545d81c24b7a8f1c6cb23c5516e31b825b04ba21baa1bc3b7286d516637691cea8af105c29054558052080a350c6730d2d1a7e350861d0d3d514e32684870d2d51460a78130a89f46d428b45f9845a17e2a26cfe320160e1c7f8544b82a204caa24c88f104e1a128f1c529083a478aa23c4a909d151163ba8732a88719541395441a42a227c8e7543f86b6473a3e7c23101aa029415a878b0f9d50f6309832aa87719d490247ad8c361eb2991d3b505924c8aa1cc84b107150de2e5842b286b20744265157a2ae0f2aa19c4ed0fc6048c189543182523d22a17d25b072950b60ec8214a857105c20d83c4a85304a47b05427840219541375425908621aaa11c15d284303bc0e7541fa27a473aa0ec2d3023a0beaa0dc27704e607e4129802ea8331afc38a54178da60d1c39954158bc644c2a09c4a9261d4ce632a9338a68f1cac9a35411a3aa1a12a07c53b0da21cc2a06c1312817042408386cca8134ff43b95407897e03d408c54058c3a18ac228445788ae188c227540385a20c92a00c2d504b60cfa9f2c3eb073e045c9f283b8a7ff178c10553fd8f5e082413c80c0a7f300cc06b8772a7db034c019804701ea1e0a9bac6250c6e114a971c2f102414ae637285d88f531fd43d44a598cf21d5a3fbc77f0f820ad22fcc049006e07442fc820b0f5e1ec43b985fb03dd11de1dc87f70f2510ee961856508760abc23b8a588b031024040807f25c510ee2c084770cfe15f421d842108e24b0c95c9375205242742c391271faa14329bac57d09214ae603d8081058a3fac84e8587081242823dfc0f1093510ee2c084770cfe1efc0e3843aa3f3111c24d443b8afa3fac074843b2052161481692c320670b147ecc08100fa143221dc0e91ade1c9c7ec8eb527c219f43aa828f0876126c03f813303763d823dfc5810cfe15f43df81c908f23fac724902901963ad47ecd2b927c11efe2c0847723f21efc0e38eb5036a06ec7d984f11ec13f5603e93748f7f160433f857d25721efc724858927c239aa3dfc0e30cfe4ae4162823f046e08ec10f858101561e349fc90331faa3f647fb87b50f7e07449f653f981c619fc95c82c500fa020423b857d0b12161c9f0850d224d4ae633e82970ea947e695c85818dea1d3c30e862d0b0203b4073827294b3158452c45818afa1604897c15d039d44ae162823f0e2d160689591f90b024b0c062817d1dde06d47e4512ba3f24b0c33f912b0e2e1a0c9fc823f0589160689785850b0244b298bc547262d44be893857f225144ae8958585225d4fee30e862b08a54fe6850858521394b3632d92cca7e701fc0e753e58fee1e8a8fcc57d14cb19fc91044778cfe15f49f2922127ca11dc15782ad240a18b430e92bf23f2159413980b70312292c89487430a7a29928fcc477055e0ab4902862d0c3a4afc234847123f2292a9f5c4970ff20e5a2fcc0370bf217dc91d53e5a7ca11dc0e39188a7cb11dc15982af0dfa19fc2be84910842071c9f2849901ca03ac75a8e49010e029c3c487950aca4ef29f2c401081213a435b870e88ef4afc33f857d08ee4f849f290a10812126407792b888ef))) (q (q (ReplayFast.packedGroup 6 0x48d61d383c897af48d45eb48fd91fa327a5ebcbd7247a14ec29e8bd0a46b48d45eb47b981ee130c9f240a981521ee49cb47bb81ee0b8c08a420d8f760832956c07d01020f1c0158120a49b00b401483c700fe048291dc07b00f20f1c8d6c02d0405459e07b8145097a371608b924d09f1368e03d91669b131264249864d08a935d61ff92ee9a1f23e41c48dce9a17342c2f18d1690871734421885298db31b46d383931b7d31b61c783911b4523e61c783851b8123762c393a48f63025c8ed422b8c6253d20e4c22b0cb21ad439f87590ec61d9431887490e8a1b242de85c10aa215241e481c90f6209d4a6b88dd03020bc408f811d229608ec2df917711f20dec6ba8d0e91f353e4313863106f631b48ed81c711f1343e6e0838f1b9d31b6026806705560b1247cc62f0c62006c05080e3010614144d748dd83821b242df86b5031a0bec386832322ee453c46e8d0f23b605bc1bd8c6d1aea071c47c4d0f81e605ac1bd8c6d1a1e35d60e38b4d069e2eaa687c1c71a1d31b6a738d131be233446f28deb1b2234c41fb84bf18d9343e95688f986aa0d6c58248dd80da019c24d94ab23591ec62de85c10792072431887490d8e1b2435a8183016602b40c5826505fe1ec4a7188dd23b6043c687823f108d23762de85c1079201b447288f111f223ac46e94cd2919343e6c481410b7a17041e4804f23b603cc08a879f0f6e360c687838f29da4e5c6bb4d0f9a1e35d26c4d4eb1a21343e6e59473045a07ca3d8c2650b7e170c441823f04321ec2441d4d11aea36fc1728d0e8f63362413294d1297a360c4418d1f1a2a342c6878d090b9201240e8823f0e1a07bc16294e70f621ecc13c87af0efa4ffc06d8d1727da3462441c883299a102491d82e51a8e37446e28dd8a47735e46a08d7f1b8b161ca514883a9a2070491d82e51a8235d407b870d2729072631887490d7a1b1c36485bd0b861ad4139826f030602b40c594e3297a0724a4c820325061c54a588d89010201f48ed94cd0a1a03cc08784e129524eeca5994af1106533c17094a71bad220ea5881c11b46372c6e38dc50d06162444154af828204543cf94af226e52de0668cf683931b2435a82db05f60c5438694e12962539c6c494e5039236bc6a58d9301b203dc02494b69b130fa4a6692648393539ca5e94e5039235446a18d45097e012406c94c0839303dc1c88d891b6a0124a5181c9296d08ae32c86b50e8a18c4115818904e608ac07686590d6a1d1439f876529f61b240c394f2a9f718c40c494f584ea535c13947c38d06359a1a5cd07028a35a2115cd5f0cb21ad439f87630eca18c43a487450b7a16fc2e185c10e5a15441e48d63007253d43c8878b0f8608ac0c0818b1a7e09d41398cc50476535c16d82f1023a0d2c6ae83291ac221446ac8049044a35b41fb94fb0efa04f4692804f29764aaaa7dc0c901960b1414b8ce6a9f31af435a8714845753d43c6879d0b7a17041e486310d921ad4683822b030609d413994d705b60bec3868d692916051408d54f58b7a17041e48d6329fa08ac0c194fa8457341c2de85c10792358c6af86c90d6a34fc0c680f729f2355c17f82e5045635743868d6d291653d2115cd5f05ca18c42df85c3028608ac08a879f0f6e53a48cb8d58a9f3357c13294e31ab63564024822329f252641c68d5ca9f3341c69f80f70b7a17041e48d630d921ad416d82fb0e1a35b46b483f7028a52dc06e94f8a9fb062ca7dccc529ee53e62488d66a9ef109406b80aaa9eb172456854f3a2f20beaa78c2e102860452a77c5c91aed53b61c78d8ca9d70e3c68754cb821e476a932d4c91bfa0fcc7084d83a99649946c154e985ca4e5a91dd4bd1bba35dc6888dd11b1a375ca6594c90282172402481d101b648eaa73c1490282346aa72c3911a19538e31885bf0b86465e8cb8218a9c352f42df85c31bba369c6df8d471a22374411880d9047a52640a080f707ee0b6c08a879f226e012410c8d8ca9bf1e7c08b54dd81be4e628d6d1ad13f5536e06994d981120292a6bc5bd0b864edaa6ac0dd019e33daa69c2e515a15346a688d1105be3422a68c2e105c635daa67cd8d05c2342aa66c59b23f1532e11682271ae54e869d081f2a9930fec1fb8df6a473074491c54c78bc6374aa60d4c10ef9531606980db19ad530e3c0877d0f1a4f2e3cd93caa9831e6c08d54bf88960f22a5ec03500723452a5dc0e329730a5c16254a78b7e37746d38dd30d06529aa57c0db028200d43cf913707f652baa5bc035256952d61789498a92b38442c88e18a7db014c31885bf0b82166c20083e323f209d4139803f047a03c49f69495010552ce024804519d552c6a588db904463672a58c231044e3622a57cdb907223772a56d4ab1ad216146b354ab8b12161c706488388b200d42df94a71ab236240a08882a95316fc68f8d191a1a342c3418d17294f11642f18c30a94b345c2698d02a94703dc92754a19c1e1a0c6db549f88b21334601549d9a2612fc6f2549b87da1df2a4cc5bd0b8634023eac4970fa9525e2e48d62a92b0544a49c6bd0d8e16fc2e083e109dd52462618ad0a8fb16346b5947d1ad116362c685910b1e385a2c6ce0f0b1a3832a47c6190a2d4ade32283b7256d523623883b71bed522e6b184bf1ad15226161869ca90f16f42e083c6a90b1f4c3bf54838fda0caa938c6f106ae) (ReplayFast.packedGroup 6 0x6242f3412d8192015c00e8017025a020c0a78fdd019a034c25a412d825a41dca72907b2a7a1f4c26683028fa701fc06494e520f63c4c0798023080a41d40618ec3019a543a181d07f20f60ff483c80db01ae3f74726818929f641f2096c0c900ae539483d8f13004600ac3d28303025a53442009079018655023d2c4bf097a41d483e83ff2a0a09dc22085e7a7823932181d53d1e2603cc08b80c900ae41fca72907b07fa54f400e801700561e8c40a830320ea0ffc041814f1fba548427f4303819241fca72907b07fa3c4c01583031fba54b4a8f43038f46205402b80c929ca41eca9e814f29a2100483c85852491015e83f94e520f60ff4a9e8f1300c203cc0158f6b008e015c83a84bf0f060c0c26584d320ee0f7c20090790bb7035c06884b59c9a4eec761430387fa042202bcf6b008e41fca72907b07fa54f4789803500c212d41818fdd0bb6015ca9a45db87fa176c25a80470bcd176e25a8047006a0184202907901b6176a2f3c4bd20fa0ff401a80610056541c13b84411c9a41e406985db8b22130689b883109f912d601584cb09a641dc1ff83de860741fca72907b07fa54f478980f3060639340c4907d097a0422181c5db20ee0ffc7b5804720fe539483d83fd2a7a3c4c01a806101e600ac181906702b6534406480e10efa1e0c761878b2a890c0e83b83ff07fa00d403080f3005636a46d28109098212d4a8383c70b8a0c0c25e90790617110483e4303808e035c9fc877f0f4a1f4c09585ff0c060c0c184830b0cbe179a2edcf6b008e41fca72907b07fa54f4789806101e600ac2ed93d50f4e1e943cd8117097a41f40c48e4d27f241e420284412a0d176e789907f2a7a539483d8f6b008e0ff401a80610052176c9548e4d27763b0ca85907908b603441eb87f500c5542e0158405088b11141e152a9805241fc7b594e520f654f478992a9042a542c06b80cb20f23b0ca8a829f02b641cc1839066aa17011caa383fd00c203cc0118783097a41f4aa4950ca5533dac023907f29ca41ec1fe953d1e2600d403080f3255254e4a8a832520f20b6c06b92b48bb7176c2f1950aaa9306b40be8fb4aa8f0ff401a806101e600ac03d80c901ce03849f387831c9a3b0c3c69545aa0e021caa1c421014d015e06d859100ad55060688ec2aa7f19fc2485535a0f2008ca848ec32a63039406154e5a9ca3f74a9a94e52a5754ac7ee5513a10253fe383870128155396a9f90772a623dac023907f2a2641e41fd815d2a7a018426b845929ca101c83a839f07a220349fc8e4d036253faa72c01d002e5392a9fd5311ed6057400e80170806539604180e129c954c60ae801d002e54c483b840309c2020c0e6850caa6304147da907f2a2641e40ae953d1e2600d4030801d002e00aca989075080e4e540418e4d019202249f3878d014e54ee21083c2aa63012c0828fb507f600d403095311c9a022406b9241294d54c60828fb52a761ee4a98553d9e2604e40a281431ed641eca9e9066aa271024a89553d9b4e36aca88c7052a2154ee2119530aa73053c0ad92a8aa6f008c0615535834a3daa13bc4bf2a0e112c83a426d84da189413b553388463934a98c18920f954be025878284c7098c31c552d81b6050403080f3004612fc3c180452a1954ae082819f1f6954a683d951989c20f7aa89c15d01de53429e0c0d720f11ea609587a907a90186030951320cd219e0148214821313ec9e0882e80c341fc01480610212087c11390490dee0862084c21f20fe089c8248219236217b2030c21f005241fc116903700c21b7436f820280c3087c014907f044e412410c86f7042a08b481b88671b4e36ac08180610406546c32a824d07fe541413980b529a10186789821f005241fc113904904321bdc116903710ce369c6d582db05e612b4030951920f501860848f6b00c2017c079952700f60ffc200907520f212fca0387a3102a13fc2c8950faa1e3f72a93c02b07bd548e0d68ec290cf0c8c10f8017005236ac83f822d044e40dc82488670406546c10c82150caa0934a919504aa4b132c1ef552384e610fc8ce55218b22547e83c840107bd547622594f51c99546e02a8202aa331c34840551783323f72084c21f2a26419c0a881090649545600e8017080a490aa89c23320fd5446385940aaa1f073c2be924e821341fca8781091b4e36ac1168233206e419c37b82f2aa1f087c014907f044e542aa86c0c31d85542e10c9048aa1306840cd8f6b020a3ed2a83c4bf078641d21cec02b073a04c426583d0aa0b0e8c1ff83c2aa07101c2865501810e023472694ff82f63ed2a53c0d7294d53ee2c584f9105e1e2c3cd94fb1e26459c08b8fb5001205ec72680d729fb109c05354fb830a05e47268fb501ae109ca7ac089014d5386410881f10061e2ca7083ed07a153ce0ae80e1039d53b611c8324a9d7192434c54e583763b0a8fbc75d23ed538e07e8130a9c3002c05353e780964f9aa68c017003a020aa67c1dd05b1533600a801b01050bce17982ed0d9953061f6845908f54f2e3c593caa95f10a4053546b881251aa2f3c87710a6179a17ac2ed04050bbe09082ef05ea1b329e2c1412789024e04980950c711e0e01a8782a953021ca53c425014d52263279488a91b054c9b353958076039c04152ef8812168424d523d86860d4442e513f8dda0d6c18b913f239d)) (q (ReplayFast.packedGroup 6 0x9ca421c63d0bee210c2f255478e2e55162d1869e8f9b1f348e74e0b891a382a9afd41724224d7a2f2c5f70bc94fb630f93eca6871cac9a153058c7e4c12a96c63f2a59018606b80608213051408440a9844202a2177c15705dd4efe2de93bea5631cac95852b380a64aca8dcc04d237146f637691bc900f0fbc40350778da241da81bc63f206d53a633c9544a8b31984a2c43b987fa0ee2921c04f2485538e06a80a6a9530344a545407844253a2922c64f2489343e18a8d0ea7ff050408b45bb827e501a2dcc22727fd0e862dc83a083af16ec0eb47858b761e1217ac23d05e905360a694e2a8d7168ca35539784424e5a115c61f04554b8e0ab92e2a77b032c9de4851846e21422a5c7650a9550b611a942c800b011400249e387fe278aa20c407290d296637d8a58a63b1b9498e46b388024a6a310c6210d6546ae1ff91aaa37b0d9ca2091bcaa8b1bec2f6553386860abca99554186920abc93a93dca60b4c14a2c53f985a64fe2a9ed1e1243e05ac19f552d8f9a51622f4c63b2a5a316431e86410c7e31545e98c5b0aa217a2a9ccc072a6b15bc6244dc5828a3712911c0b70b7a105c43f84550c7205b40b883bf244554ce1a8942f247954be15d9356aa5b545c98d8c5caa57545c62e5529a42a224c39a531b8dea4c6aa92c4970655519e3728201237e519c129824f005e0b4c08e82feaa47105c2a38524aa4354142f6551f8ec64572a8ec7f306615466302860d2771545e2bd8c06a45f08fc917551590ee1f8418845db8786176c1e35513810201fc10a802902615446023813f0f01543e11385c903a207baa86c0e52589542e28184eaa74703dc0a293a2aa13193c34d4807899a161427e43b9829613fa003c039100e1e0400383b8aa0f038c96f550180420f0aa7ec61d0c5a09baa7dc6f909e5539604f809d0c715386077849aa7f30b4401753d18c9a18e29e0c647082214dc2155243829e490a98dc75d240d4c36395930ca627154422452a9a2963f5c924c16f02d6476a83dc0e3013541de29f9312a0eb103c2155049a3ae1a2281bc2af0d0d152e36d854a9e271adc35f87129c9b10041f042a9855230642b88c72855315dc2b68c2085430aa431682a0851319941444dab8b6e197c4314da98db61d02328c6510bd1369e0fd81e48f774c6c229444f889e114c32989e28f4b223c42585ce888b038496243038c7e505a096c25301410186a60845929c1015e6d38dab025a3dac02b951320f5015e0308057099a41da0f8c7a3102a13fa02bc02b00ae0204a92806183e241dc1818da9025a3dac07e8f13006a04147da805701020184079802b088a41ec95490750f7608d4824804902121e94a8384bd0efa108483e878b2a391eee9549075088a41ec0f89077060636a40968f6b01fa3c4c01a81051f6a015c0408061005640dc92487a52a0e12f4210907d08963934a7a878d0f3a1e043dd804920ce08e48245249888a41ec0f89077060636a40968f6b01fa492478952a9825a3dac222907b01fa3c4c25f81f120ee0c0c6d4924981e60422620c5c9188111160f89077025a3dac02b808100565462181c12d1ed6015c040802b20fe0ff4a9441f183e20fc483f41f1825a3dac07e8f1300ae0c0c824823920ce08d481b82e31b5204147da808100c200ac3dd87990f3e20343db924907a200441cf844503e1492602b807900461184a86430380ae01e401183032a19111683a85c5078d0c0e230812d1ed6012c6d480fd1e2600d402b807d00f20184079844500220f44407880d0f361dcc06680d11fba41e408b830320f61dbe2d181ce888b11141eb85e320fd11160968f6b020a3ed4046804b1b5203f4789803500ae020403080f30056203c406876f0ee60e7c06880cb20ea41e42228e4c9b5304b47b580fd1e26369c6d58145028641eca889066901352142ff412d80ae00ac040812d09960f7c09684d720ed043608693d08617109c13bc087101104b613b812c8607015c040802b097e12f4a83830b20e909de181907b027e09dc7ee805700fa01e404080f3005641fc1fe8109097a541c0e7854d20f90c0e13b8fdd0606168c02b8da580fa01e40e748098196029a181d079060604e409e813f1e26419c83d8dab1b4e12d22edc6530ba50c0e181812d9e2603fc7da805700f204b2181c5db006a011c03088090f1a0c0c3c0480984ee3f7402b80790046030c76181ad2a023ed40bd817d1c9a53f483e430387f641fa13bc05700f2008c13b405780ae03fc07e8fb51ed60c0ca8b47d38812020a2f3c40301050c0e02b81550606534407f8fb501fa3dac0709522896b1c1438581028607015c07e8f6b00f603fc7da812d804606b4a86405780c203cc00e80171e2641fca9e94e520f60ff402b812d0606053c25a907901de54540419075080212fca979076896b015c181814f29ca41ec78984b5097e41d42f3804b008a41dc76183ff01c253422f3cf1300ae04147da830329ca41ec25a84bd20fa54f483f83fd00c204b401a877d0f160624a6c8e4c896b015c181814f025a41fca72907b07fa54f4789806101e6007400b8783022e012c0228003000e1e7c83b8ec30f1e2024070808307fe41d4a53953307710c0ea95805684ef5424a86412d80ae539483d8f13005604b425f84bd20ea41f41818fdd01b6034c83c8e4d080a09da181c14f2a2a) (q (ReplayFast.packedGroup 6 0x21e2217c75f085e15142a78c9f0ebe56acb0581190d011eb694485ce8d03300465b8a23144e1c8c2be95e716b917f626493710222028c0c6442f8eca10ba273c3b70daa16d420885330c82212c40d861b226a1a04215442f8ebe3004ad5960b0bfa327c3d68119196e0d4c36f8a29144a36b45148a25085e0adc15c925109ce321c5ae8723059a3c52273c7290dbe1be425491a7227613b40b8956109d218bc9fc84e69e2b1b542da849f0de621dc3f09362885f0edc36a960f085d1eb63af95ab2c1656b460085fd193e1b7c5148a2515260d443d68dad862a5074aad87c9883a106c9fc802f03f20be23d6c1191526300465b83b71b5a3f54332824516ba1f2465c86f70f5a321c28184a9234e13b40b6812e8f5b091433282cd0daa16d43208723093e1bcc3d6840f187536b6394837d1b5a3c548419069023a48d4b06c70305dd17f616d960d082214cc25086411446289c36a83b702c6568c41c88371096206c411913526e210ac26484c50bfa17ec23a81452985583608c8cb6ab5b56ac3af960b0afa0ab4157960d2b5a15142a78c9f18020934a138cb716ba58465118a270e46579e16681632bcd56b63b2875f055e583415695ab2c163004320824d284e32dc36a83b72b5a327c21786232c220d4cb0756119452289418a955a885f0934320827304de028c0f38c3b0b9e119c207884d103a10bab07c24d284e32dc36a861d0c4644ec643849f049a509c65b85b50e462d7416686f32a2a08146c755ad82c6568cad6883904da206c0519370ac1b1d94549560b8eca2eeab04c111098d581e1c48fe6865f0d44122832eac0b12fc8155603816e4dd48fe5601869e4c9aaffc6732a1150d6a1a9370abfb12a43665483906a125c8a053718a664dc2a1ec395287a1fec3069482a87b0e543ff87fb104e1fb4a1e8686abf7066c1cc55f78cc657da3edc81d0fb557e61e38456a627195c9895003871a0e4c8014e599cb2108c72b55f788ce1a12afac2ad055e47f41268a48aa3b5474ad147ef8fde145c30a8878abe70decabe55f186a241ca04fc54d016e42f404f542f848a0abca17832aaabb0b44aae55ef8cf21bec2f755ed81fe0482af5c723106e20f443c92150c2e0ccaaf4c4070785568e29995a2abcf0edc31e86d50b6a128429984110a2e20e441b884b1036208c43c85cb0856131426486f30bfa0fec23a95e5828a1302864c65b0a9a02dc8df87490326065410081f90b4e04749d78457082a478403683c6a17b072c08f95b89e3f42f478f90c8abc7104c28b409f8cb618b49fd94650e92578a04ec65b0036027404f94652bc707fc8b955e19d6606ec7af555d849e5572aefc6230c6e09d2227c45707fe113aaeec03f007609b2aedc17701fe065aaecc483078d2ff6320863d17f9575e0158176a6971b949a555d587220e0c80754398a6650e2ae9c37f228957461c8906cab9f0d5c1cc55cd881e10caae5c17f04e957267d281b11e99571e0fc8274ab571d7cad54f5582fe0bc41364ea99d5206ec7aa4eaf9eb606ec75755c59d4a06ec7a843a5874a107a85ed0c9097a130c85e55c39d6206ec7ae55c1871e56fe0d281a91d0156f6add95bc9e3f3c6c25d8f1eab7b3d3c0dd8ea2ab7706940d48e7eab731534adbc0b7032d56d676581bb1edd39ce77b81bb1ce538de71381bb1c6d56ce097807725bd480e3319202ab6306947b7545b9d8a06847b651e3a8b6478c19f55af8a4614943658637067d194e3728652ab3f567c34455ad8a66079c10095acab571d94ad555ada87232daad5ca29144a552cad4cc9f2b4f15c461d54398daa0edca1c95a38942568aad2c6f909d94a7e425881b253d568e2088516ab4342a483483911fdd3c8e2618f22a87350e42e7559f88ce30eaaced2db025e047c17d559b88be3b8aac6c317276a56341ca5599874a0f22acbc407078d453637b85ee8ca7194c8ad914d0ba556560fe802eab270e941e15309a6120cea843c063100a11ea78ad0891e2a41a425e870d210d56465ae831705920e543fe87d9266a4ed465c81e72b1f1b7497d85d30bae0ffc1d18653078556363eb87fa90130fec404558b8a9e1d12ac4c1590241561e02983dd005d56162fb8cb8907f20fc434558380fe45a204fc09f0122114a864d0c91e4212fc85f55818942145aabfc3ad096555f615191fb055555ee8d191bb09e555e622b845300824782030c42700c145360fe914caaef427c78b84bf211d51661ad9458aaeb218c434527d8c9e1a723f2c245059a081c18882870f961f92861c6730d3649f486152fd849e4bf2ab9d57306aa0d3c5965573971a0d6c58055718cf617baab7c66b055e1f22ab6d2d3018e026419f556b8dda44f424b91cf0c2645c22e6c6430d9e1732ab4c4170a49479636582d323ca14a2ab3c5452ac555961cb8199061d40de3329036aac755841dd85230a4a12c420e802eaac312bc20d8520a7a7105c05b93d2a3a7105c8e9555f875653a2aaec1f903c945ce2449172aab7556c3658520aab7149429086b7095e0be40fc83baaaa7554c39955598c9e555e128826e8f93081c3e485e4aaab0d1412290572aa748448b847558ebe1d52aa8c3450e66221c24b83550dda45c430987ccaa4b221c3099524aa9f09343278638a4130abc904554d8cd617dc81b554b8a8a4c62aa4c4a9167d4ede32d9465276e) (ReplayFast.packedGroup 6 0xb3c8d28119271a324c89a85f7269a32640f386f70cf617bc17c916105223d5226ccb4304a22a0cac882af072a0c5c574840d86fe469216ec57116f9092ea4e8dea83ab0b7421786d10c7e567c398889310021d7c0ea824b081a2db44ab895b161229244bd8395062e13624bdc95b12ae0d2426cc09d1551103612581d5085e1b4431f959f0e62224c40084d9081a0e52408c1a91db11036217875f081a0c5c2b88b2289b310bc3af8349081b1284368863f0e62221c41a888f104e136440881610a2e103430891c2902345149c6914b06fe0a644808ab7120a487c9a2440d89421032125c1d50ebe0ab426c824a8f23079c9da44d98ae2136230ac4a102c2103628b9323081a4ebc5e644d992922f32263c6f70bd9092eafa8b6c83ab0b7421786d12b3e18fc39888931002221c41a875f0c2a581c368863f0e62221c41a95a302c22234250888f104e206c425871d05620acc0ea913509b21e4434286630496131a26cc7d9161213645d793b505924cd40f3958f17691e462338887106a568c0b0888f10961b444bd824b84960c5c591424b91262004443883524e60e5a0eac2ad082220d4ad184a10c7e1b4438e8683278210c41db83b501460224a6c878d0f2220442ff8dab0486092c0ea933528862d4a30ac42f0da218fcacf8731110e20d4ad1816105ba223c3af8349153237b4413881b0c7e1a249e08663076e18526f6c42f0ebe567c1a4846716fa119c368863f0e62221c41a95a302c2131a54cc3490da218fc3988887106a568c0b084110942223c413881b10961c7415882b312f64f0421883b7076a536404484d90f1a1e444088a990bfe1a1433184c69533221c4468dab0486092c19f81d5059e4cd454c497b8d06119c89a8615898e13665548119175d131e98482cf15910b76217863f0da2567c398888f104e0abc3328689206e0fec13c888d104612843ed88931002221c3af857d2bce0b742a68b6d12f6131c1ca8399028e08cc06d8781104215c423d44c78692563455b42dd88c6128441a86d10e3a37b41ca8399038216ac27a8503098a0ec416e930716d90b762508463038216ac27a84c72ba6128441a81612c12523428b837f062e0b747c68615167213643c34ded88c60d24b058b6d12b60de4554865b1bde42246f6809f20f6566c5be560b8942574cb04c1610a2e0dfc20692ff275e2adaaf3c42f0c7e1b44acf8731111e209c15786650d12118c81b83fb04f2223441188931002221c41a875f08ea579c2cf96070da21cc444388352b460584250888d1046223c40d83492c122aa408c8baf0bfb0edc2fe560982c209e4ae955fb8d721b0438a55e7ab46058421786d109421f6c3af95fb2bcd581e9398398abf715f40e085a507360dfc1199145221225640a5856d0981579e2d5819109ea5822acfc42f0ebe1b44295853f0a6a567caf38e1d2b55579e31f8ba116862a0c5f995ad0e66224c40095e393ba277c4a4809d055a2ba4ad7c317072956b64ee89df06920274574559f84f2567c1bf88892b572db44ab895b0ffd567e33282af04f218fc5d08b432b221ccc4478893104e200434483950732118c18a8317038216ac57487070a16140c167941d026255b4ae0559186922ba4ac6c37f25fd5456207861aa87b0d143688535287a1cd2340c49f0d0121ee379887aa88f0c5c174543d910e450624b8835068a45022fac05100a617d29cdc63704e10cbe1578665065e57ec9cd5433a906221a9a8c733110e125c41a91418a6a4502991c4a12bc54bee0b9938ca513581c8445273833e568a88ccafd08ce2bfa841c6fd288d175632a85d4a0d315140b991a69c3b1514700c1732b5d36b61c38393201d2cfe07b81148fb700d401c84c88c67067c1cb442f8ed21d7c3b28a29144a1f6c2178633193e1ffe20b854d0cb64f4c9798483167e558cab083c70d6e07ec2e946338ebe1d94ad343bd890655841e3409d816e42f436f854d049a43248fe91bf013a0adc15c81f922e6020c9798457077a18cc31791dd23c24fe4366870328391f6e3b28cba885f1d94217875f15f61ffc3ed484f892e4d423ffc75f0a8a327cad5960b0afa2d7425083430db230043919611196e195436e8b5d0ba6456c0f3950525f632e42db8e0126451f6e3af8afb16ba0c5cad5960b069e41a464f8c011b5a09e41a182cb0db2190439187db2b1a0e54a1e87ff0ffa1fec41387d90fda0ba49bb9171022605843098617234e1a246438475093e1bcc2fc95148fb71d7c57d8b5d062e56acb05834f20d2327c6008dad06860b2c36c8641109e420c65b86dd0caa30ec3318467081e38743ed849d0d4e127c3428c8710da140c37c9432a10756ac3af960b16ba0d3c64f908306f64432427c75f109e32dc32a86dd0ebe28a451285d303f6558a427c75f16ba0c5cad5960b069e30046d6834305961b6439185b5210644d4422884f092e1f749bb82e902c212dc8d387870de6321a841ca29144a17dc65c86f70cf617bc1099562a0d31d7cad5960b18022bec3f9c35302c6568c3f993769c3b1b7457d83430db230043918b5d069e56443ed8e1d0762456a70ece1d15f53c56015802d24e538765ae86dd2232174c70e950503ce4c8c97d86f119711f6e320868322b6174c1d881e708561f6c9da4dad8c822a4c1578665247a1fc4413959e9447119c83a46818de6))))) (q (q (q (ReplayFast.packedGroup 6 0x1984a965323826a13c49914d898c9a3622b05c5472c15597631f8730a70b01a4090519f847e467a996c5b5265a4c0a0bac2d702ea0cea8add385111917ce8ad95050be54d062549340acab1adc2905245847a53f492253058cc24c12a47c2452ca90ccea478332a7571c7443b8879113222349d555eb86ca0b340b195ea8fab1f5417553b986d619bc12293b8acb75894315913aacb33fe4b2bc1a91da95956338840f10c5594e3168272a8af151ca2b56518c92456ab27c64f04e14eae9d58730ac9b05c420e8528ac97193c1395649882e44ea9e9c54727a554a61a39528ac8f06440cb809102ed59161b4935eac870384061564197f2309c2338caaac6758cc559563f82e6452ab1ec53f24a558ee0ee86ccac7344ec3159204ac6f18dc20d841d0e9200bab1ac54927ad58ce5768467157d58c637e86ccac5f579cb16d18f240958ae2bd8bc28ba717642e95629895214a2b13c03f007a0bfa609c4671825589637e8756a8b7516c7ef56238d821d5aa90c6732a42456a3f9c7f315e1584eb098aa506922ea2b10cf37225a12fc88d561f859e05cc984561daa325542b0dc66f239d58660b99522a67315e499c541fa83e221ab0bc7290cee4632b0ac5350e61306eb0a857b0ae6306ab0acc8f0ae230a2a94d52910b9584e1a2834315dd584676d81a92009480633b9200aa9f19dcaa7560f89da13ac25583e0ac1702dc0c95609836a3b6ab03c7270cfa4802afac4170a8e44eaaf3c6fd0ea54f7e03d93deabc71c9c33e918cabb33b6c0dd8f84a71f127c3044d8980ea010401d806f1b124e3aad6c2cf2ac956ae7718f8d0342403aacfc69508a1566e15d9595849a47f2ac8c2cf04a24aa48df81f92a79563e41a949c8fbf1f7c3fc5581838e0e62a72c10d29ca05daab8c24d237d55961ba92d490e7101c1e547c586a221ac43488730fda1f14400832ea8330abca0c549d82c6568aa0cc6650d111766020803f0bb14d8e2de93628ba756542e95363a61a0b3c9a185d302de07f495753558dfa13a29a8c1c706b20e5a9a2c1b1062502763b4809ca64712c49874ffb890e45aa720ce411ffa10947fd5307849a4d54abe93bb24cf0764138521f82ae04828f2c17304ae256a8b5c417275d1f763ee8892a28319dc1bf50c986fe4c4252bc0d729851ffe156869a885f09e41bf41d58a7e14d45f9409d83aa1d7c2178bff0ffe0272217c42f0a7e07543af842f013a295c5dc86d1068a1cd4443849716b60d141a7960110f605842a291a7190941ee22995d908a91ffe50f8a210ffd18261a2871d069e0b34379860922d61cca6e6c6ab1b5718bc366487b859a1b4443d4a57813a1d7c0ea8a5699030ff42604a57943e2884aa5409d83aa10bc3af86d1193a14d404e8af906921cd44438a5722822ee252bc42f0da21d7c0ea8c9d0a6a027457c83490e6a223452b8bff0fb22d6c9da81e704a246fa04ec1d50ebe295c5ff842f193a14d43688b5b013a2ee41a28735110e125cb00917102c2090c864409d8ebe075452b8bff143e288497f809d06fd295e217875f03aa327436885350c8e1cc444388352b4605844498801143e28848a09273036e15b45dc8c8514ae2be48b18b5a94af1be436f82cf2562256a355c2d123c91a069fc86cc83ab07541a986808c2f185c355832a8d03075421783450da218fc3998887092e224c400888f0f960cbc6d58545064e1d7c1bd8a5720f6499c0b091a70d02373464082cb243e18fc3998893100222343f187d9062e4ed48b181c3038a55942fc910c9903075421783450da218fc3998887092e224c400888f0f960cbc52b875f24ce05842a291a70d023734165921f0da218fc3998893100222343f187d90e3a0c5c8b182e9033212dcab28313266a081437386f32ae232026e6c901120a1ffc55b4681885e1b4431f81d5068a1ccc446875f0e3a09348648dcd162a2f9c1668680a4cf0d14b00921f925624b43ff8b14a0f71d7c0ea832706f636ac2a2842f068a14fc86c4a578a8a10bc368863f03aa0d143998887092e1d7c51e88cf11a20b34b0081610ffe469c52b8a790a7e21ee24f887a9db30d149a84dab885e1d7c0ea83450da218fc39988931002221c76c834f092e45c4121832706f6580483d834f068a058c0cf8dab072d470e32d80b7276a0e540f382ad04e141ee0b0907b21b2167c0cf8ff8a0f714fc29a90c917e53b668a08b428c23140c37c93ac83ab18443af81d506b22c22308c61103a92226944906c8c230d34444875f0c21185629a95808c230d34217863f0da24bfc8a281611db214d42508731111e221c41388352b46145c991861115920d2430a84630b36169c344838b20013b661ac8b429bdf1b7438a4ded8d6e50624bdc1991ed9256e167833e89b30fec3c041d58ebe075426c8ba12b561d7c0ea84d917421ca44ad8957085e1b4431f959f0e62223441185452ac2558c4bd837b21b125ee2e18029004a256c4ab86d106922aa436f93f9023207e45d782f905fe0edc381811124ce0bba26cce1d12f6075421786d10c7e567c398889310021d7c5f98b4309b256b4af14dab96860c5c5744a998de64d8a4bdc1d52b3e10bc368863f0e62224c400888d0fb2223c40d884b0ebe38745a184d912f62ba41a48317276a0e540f382ad29fa09b49ec91cd0146324c89a83b70d0610d24bdc2510dbe) (ReplayFast.packedGroup 6 0x18b434c53478dbe589c9a35231881248c2b7fc65527915bf61a28736adf71bd43af874eadf33bcc7cf81a120615bde7778461223d53ee029804f095253eab7ac6fd09525bd2b78c06d00d214324a1c9430a7624e299dc6790df617d2834c6f70be940860d0902108b640923eec7dd05d5287e376835b24d9216699d88592de241a450f56f5809e014c27956f3932626440174a1f943e159c2bd8c24ade3216499d8a1f2ddf15e42bd8c14aaf71b04abd4a1f82e6287c51091e2a67721645dc89ed8af62de242cc9ed10b247265d3856516f121664f6874716f215dc5c988592d3d27b68e4856502e64cec37e96290c561d3c3af89eb13da478a99dd1c90aee159463a875f0dea1d3c31581732c5214942a28c74a393264c4c8817323c5471e2c2900a90b302745c4485387220e2c86e477981fa4cea2f3c0530bcd19a633882cd069e1bcc103866910a621643f687790fce4a048e491c6addb05cc8a2473d8a721cf2b12d6290c565892b75d0e11e5612fc879428b838e5b8a142c28b0c260a12934c66b24d11fae33787eaadd314dc92955e588020f8a377c2cb0da64eaa334c6ef0cd11a0636f87290c5e10743404dab8e5236ac2944dcd8dbe1ca425486fd1b9a58a22e9c4af0962188c2e9460b81ae579221ac0af08a910b621a860b08595b4eb698886adcf57ac92a937aa2931b3caa847eb8fd65b9c3529148adcf473c35187eaadcb18fc399526986c64a041039269050d471676a8ff903423dea334c66923895b8e1ac9162aa830d5caa056e1812200ba9c8c643272157f639495fcaa4b0d54a8c96552a4a1cca916c6df007e00f417e52118aaa48b22e9c41d0ba5440e2c49102a1bf4844b434f299e52130c86f4221809208828e5c65b239554be327952ea91f1c8ca4756df868a2e32b6ec6970d3203c424956db8ae2327ab6cc565184141de04e874e962741dc58956d78a6a4c0a97ac34506aa1f3283bc3b72bd64bd483b56d58ac62dcab69d13d23e95b462b9857918795b3e321940ead934c0c4468823111e206c25083b72782161426252078ec2481ab46c07b27e557d624f95f4a4f312841db85330991410693c9040a70f03d409c9386abeb13dc2625435876e50d49bd51d98c7a14fc1db91d92bd521562fb8854a3af475c9295485a7be514e0788494a3b3476451153a9859a4cd2901c163174946d62fb968c8bfb12842fe516b8dda58725dac34527512e6e32d8b9a976705845d24bb18c7e503a5d2d5a3236a57aa5cdc09f2b211ffe23187fe9723153405b945296ef1934900424183fe09025b3c7470139291e36e86750dea1742300d4850c01150e2a78da88a8315045d9854324062ed22a1ca47174a150c5d84a478aca2dda2a0c54117225b245d28a4716ce57d45cd855716ed1506b64856117490ef62a0916b27a6519c1de56c9ad922e442bb8b76ad93291c5b395491761480e2bd8b7697635b245cd4b8788060f8a523cb872bd6223c4138b770af615945d28a470aee2e42523cbb5170e0274b4592bf1762291c1579202ad9b1be438a54eb88c64c5a2e8c64929d64a5c2e8869724334864388523f8c9e48fa8ebd1d728315b2e04b8176ad9315c45bb56c79b465ab243bc2c90db221dab62c6ed287d5a163af85032d095b0e18b9540a4731bd43ab4221844248e2b60c133025e1be4a0556bf880e010402680e3245d5af680e902d097e3c32b5dc2d706815ae689a83b728695a2627a84bf2d115ade35c90c8ad6b04840c656b387ea0fe49e056a9a482536ab4bc64d2d5158f607a8782a69b0d149a65427849a0aeca13461b8822186a9a6c7ed0eea45c43068732a48b0b0492252018e5648028c6c6d526993626394918c8e4b1c946c453418e524d029bdc6d526f557ae368963ca26b1b5489a4bfd8c7e2ff22a1c75b0a850bd60ee82f490c315240b9833f0d725a5c4305409809250228efc72b23bd1cf6322969c8a87150cb58873d2bd61ac4315874ead63187431196af8e9e1afc2904bef8a6a14fc5f7530785764c1ab56c40909255aae25085350665514e24393fb28a55aa6243869cad4f1d3c8c78752ad4b04a47c7569380fe5a4ab51c1df04395a86250849f18e55a7e902862b22dd5a761db9074ad37223c40d9074ad3301dc249507588ca41d2b4bc6230e895a5629c8c00ad2701dc24a5691a4224a02b47c63f25d95a3632f8684a8ef02dc13651a38e4e1bf436684f32346054ca3b568b8ec250eab44c42b08c616c2199c36506655a1e122832aa407190490156858b621bf427584012c1d4b261a292c90e695a0e15d8378ad030aec15247438a9e1d0ab3fc2bb2a1159f61a182e6acf70e8c1e2503f8c9e40fab3cc7290b7e19ec8c655158c8e5452b3bc3b10b9d59d60948e828e8318ac22a46e38dc61d02b39c46908e22f12b38c47115554d6e32c935aacdf093433b82bb054559b633b82a4ac3b0b341b3961cacd7093415256698c4618ac34c426784be099c31c566785e2065ab32c0ff2b11598e33985f08bdb1bfc33983db0bd9510e057841908a518d631a82a68dcb0944a2145d38dca174ab2ad5190f99183e250860ea68316fc9a055ebacaa1cf29c2c6730dfe17b23f7c01d27090cce166872102c657ac3f78332a83f193c34c53ab8656484439c460f8a6a4eac303860f283e1cc2b30c18b04d9597e29f9304aa5b)) (q (ReplayFast.packedGroup 6 0x476c2df82f922ee0bec43886310c3e2a4c05692ab04e60a5c3bc8dc11b220c2469852498b7e1ad40f886c905f245dc17d922d0c4e18c430f80ff23b6025c9c99249064e06043a2837b05562a4a924c1f10d9248b435a82fb01fe476c2df82f922ee49229d7d47f1ab14e4e0f886c9245a1ad417d80ff23b616fc17c9177068a492604b86270c6249245248a5786f60aaa50cc2f905f645dc3bc93a690e316fc2e18279043a21c41bc8d91040e4e4c6e78345039232e2438c6c9229616fc2e18279043a295c13c85bf10e2081c50c9248a74f34bc1848d8ca72715041038a4886c71bc433583630fc94aa635e86b528821c3a925c07f01020c92685cd0b1a3d32d665a8e02a2cb32cc6b247d38fa60ff41fd8e0c8fa74e9c70c41f18b7a07c42e083c90fa6367e31891be997716f42e09480996b38442f18d96996735642f18d6c977310841e44a29996a388a3e9c1f128821f4c94e4a0b80fe521a3e9c1f1290e07c420287d30b7a18bc2e093af07911f4e11e81c92932079c0f883b10d32189c30f85bf0ed60c8c3e98a0b0f4a28a465c8b5d1772101434d82bb1526081c1ab8a5786fe36423d2c6430d9e1e949814a0b8c5e16f42e0852b290e0f2420292f28fa716f411e81c9293207c434c85bf141632cc65b8bb92e560ffc3e98ddc94430fdc1fe8df88d3316fc2e194708b1b0f846fa45819bea17246bd41f18d7a1ad42c0870f14ae52d452b81f10ec61a642c08a210c62187c2c6869504dd163631785bd0c3e5d3c0bf818b030a11349058bd72e1e35ac2c68ca494e70c9411f826e94af07c43b1858114421b242de86b514ae0bfc539974d1b3e32ec6bc8d1505ca2bec704c901068a4aa265dc5c91975367e65b834915ed32ee6bf84bf1a1129ce2de8c6b18c22b5c1a494ef1ba1295e2c081f10ec62884317861f0b7e45dca4c82db1c121a5413282bb24ca114452b8c67165a29cc5ec82072e96365a52bc62f0c3e11448b28a571976345252bd4bd1976364c6fc8df70092089c0a28a569977367c36483b7219232ea8b2ccd319b212fc65f4e098c3e07c43188273014616043b18d9f007e1a648fe8e0922ca3172704c6310c4e187c0f8869b04e603ac2c086991c11459663589c117b2492c3219303111e206c8b24e09ae9a5c9c1c891792915367e2de8cb718c25cacba64cbb98022f645b683452e991a660f88769253a1606386815f144207c435e86270c3e16fc2e185c10d6a1a5c34c873f0b0208fc078821929a25334032802f0bce286c65acd9f0bc63822510ce230e1a32ec65a807f064a01d40368a211c3237f46ee93f505e24e4a9fac3250c621b2430f91812e8209d265dc1f100f208fc6dc8ddd072235b4b9c9178996b37f470c81f1144216fc2e182191b3a32d4318861f1bba1d2465d81572727347c25f8c6b2e2a5b7a65dcbb9064932d631386310b7e0134b4088709773187c31887490c4e020c16195092e6a09ba510ce230ec607c2438c92d1436081c46847d3a98e36320f8c8710392526416d82f10fa637f468f8e230ed61c342be8e1907ea051425f81f102351f4e43881c9007e16fc3e99709144237841a2972b0bee286cb8a8540944316f42df95848fa721c401f94990b7a08f40e4939328f20bc431786310c3e288465a8cbb2e2a0edc5dc8bff06460d148fe80b708a25d34a3187d2a7275c246ff487190e24e4cb839722a72707246fe88710c62187c3b5870d2e6238649fa8ddd0d921ad417f93931a3e12fc56b57318c5e16f430f85c11bfa386470f84bb138226f4635971f18a614dc5ec80b720f5522ea458d069b0b388c6ff85c91b0921c643897510b7a388c6ff8d850b924a74652815f2e615d4643885bf0b8608fc10c86bd0d921b0c2de86b5253a142428192b31c4637fc6c28d9f1c12178c2e48cb2951f525c6b648718d7a189c2de861f0b7e17047118dff1b0a36ec2e48a09196a32cc34182af253a384c547815f0b0221c48c88d9f0bc60f84704574f8c62187c13a574d9bb2374425f8d10ae4f5c9c6da574b9b261094664574982a2534496d574787223742ba2ccd3084e37daba1c34317752aa61a4834515515d0601d80ad023a476a8b2d165181d4aa6313862f0d92187c55489052551355669e81991aa95cfe318861f04e1348e6918ce5034234fab9ec0ad04e95cee0ae8712ae73189c30f86990b4e1a6ab9bc5a328455cd601f86310c3e09cc0ff80eb01050f8e2df85c109c20f8a6b9cd730b92364ab99c53b0a7a2f62b98d21b11895cbe30f863104dd492e295971f24955cb62029486ae5716f45058a090c4e18bc364861f068a4aa45d75275a4ea415aa4bd4971aad5616ac28cb6a4975cac298924aae57323c29e8bf2886b18bc30f8434ae3f170c2e0971eae530b2c1a382e6ae4f343425f8daeae4b187c35a81890e895c8e0e4876aae430274635571f8776482ab8ec17d067d5c6e3418dbaae331af431786c70d6a1c4438a97190ed6165c290809d188e303c2b48c52ae331af435a87110e2a140c3b5571798da357c6ae838d1ab55286a508e1e8f8735b43e18d5aae2b189c31786c90c3e4aa2b89c6bd0d6a1c42b88c09d18d15c3e6c085c91bf55c3631785bd0c3e1704202970b88a60f22b54cd6319a6352c06981412d511ec608287b0ae131dacb83c09d28f15c1604e876aae07102424c57018c4a) (q (ReplayFast.packedGroup 6 0x352c9dd858c841300443d980350d32364c0248209054636bc11183671ac605043a8827904fa33cca6e876306ce1a646c982a31b5e088c0249265006a5aa23b1c2a31b5e1a646c98035009200443d9820904460d9c6b181410ea209f4679827925a51d466fb94cd24ca1fda2c6c19b19e50d9e00887b30d32364c104879b0f1618bc30f836719a605ec6a59725031237ec226920b274649245eb4367814653640558d4b2e8a05f46fd42a380221ecc34c8d9304121e2c1b38cf30546334c217c08701490a8e13282a287c70b9408a43678d32364c00887b3041202ec02680110f1600fca4c826505b6334c9e594d90272352c3d88d32854700443d986990176364a104cdf701ba035c6d78cd304ca02ee6e894071af1004634c80111b260a8c6998139299200d402483670efa09e406480bb018a33ca008cd93054634cc09c94c9006a01241b3877d019204441048cd307c600446fb43e38d92037406d8daf1ac608fc132815b230100461048cd305460d9c6998d930f7a203c1f18409080237e46fa8dfd09a616e42f1801107a90f8e01d8d93054634cc09c94c9006a01243d383670efa044435e86c70d921b0c2df86b507c637e4a4992b31bea4f541868de5297a36bc06c80cf1ac633cc026808f02f6532a1f1cd93054634cc09c94c9006a01243d383670efa2e1c0af80f5027204ac1868de5297a36bc06c876f1ac50d9e2df85c107d237f41f8858c8413364c1518d330272532402480350d7a1b2436185bf0d6a0d9c104807f02be056c6fc8d6301a61df41f794931a1d0d9e064877d24ca039407794c68413364c1518d33027253240248035041236bc06a877d034a358c0e78dff0b4e4992104c2a31a6608240dd8cf284130a8c6998209297a3792104cd93054634cc09c94c900921ef401a830d041207440d78d791a9600fc510950d27ea1df2151c79702a20a8c6f2836707c636bc217876319a61d4467982970182008c097476387c636bc11f815102221b2413291808ea31e5c1b383e31b5e1d441f481511b26012401a80cb026614146fc814529a11d46217823f2e9110be2df85c100f6038c07880e919e637dc66993bd08b616321f1c1511b26012401a86270c6216fc2e082ad04460f8c152812f004610bc3a8807b01c203941f08d631bee37d40a0949a8ea305443188627055a0f8c1529537025d10be06480c287c70f8c06480d5019e334c9cc8cf287c7364c1518de502a200d43138dfd07c651fc0a28df90e1a04cc902837e86cf05446c98049006a09e41b38daf044609f4679812f0046030406480e101ca358c0a092650ef90d9e13c82a31bca10bc11f8d93006a1af4313874f26364e4c38682c51bfa37e4064814528fd0a8e6c982a316ae09ec6798daf01c608fc13c834d06ae0d7c16291f70ec50a8e1a686bd0c4e18c430f83671b5e0a8c3a88df7299a1d5c0f8869b06b628eaa66c6831bf91d466ff8d9306ce36bc1118151009200d46fe83e30ea21df406480d91ac6169c0e74751828a1c346fc4367869a05446c98049006a1af43138631047e0d9c0f88751272637f4192870d044e1d743aa8df9028a1df406494cd058a37dc155950d2776486cb54436786ce37faa68d4c90ef90d9e11f834d02a2364c02487bd006a16fc9c98dfd064a1c341138df9028a1df406494cd1bee534497f8df50bc6083c1b38540a9a31004a68812ea99b1b2435a80db01ae358c669826522f553261138dfca98f33cc0d08d62970f132c2df85c109a2135c6fc8b871be952f60dd8cf329030a5c44b547f8092089c3be4a21847a37f451094c907e203c42f38df4a75f37fca3f83150d7a1ad49d78714a8ff0c5435e86b528f3057438a53f581ae37da9d7c5a524354e4e6fe83e387d228841f883e31be90bee36486b505f6535a95ac0f5256949266fc85a51bfd370614b93989b7f0e4c6d74d0fa56637d2636c35b14692d5e2df85c304f20a0410e8d92965b187c35a958a947b033406c8cec943318c430f973c925b23e46878dbe920b28640cc819b19c51ffe0268051055507c60f883590ec707243ff8763147a0aec6e04871813a2cb23ffc6270b7e07c41a686310ec628f415191772e5d1d8e1ae81f1920a16fc4388b570b7a2d4c9c985f716b61da43b18b4d16ba4924438892b125a5c544388b5d0b7a2d4c32186cf0e62224c40088910eee1af40f886b50b7e2d5c38a84f50bee2d6c58483451b9e1ffc1bc82bb18d94e9e20183e0a49324ac49692488fff189c30f85930ffe0e629c9c871272607245ae539390e224ac4968ddd068a5c5458452498a5614c4b8f8b42a45b16fc2e18237043138260ae921a9be74ebc6ae4dc183e25c62301c2b30c0534c635e86b528821c5250ccd25035a339a482c1f12e25225601e85c30b82025c07f802e90e321c46e781f11b7e24141bd8a19112a5c5250cc1f1143236fc48289012e2928663648dbf0b7e1ad450c4905809e01449d3487183e216f44388d31003a01a494189050242220a698c871039234c45128afb06865c545dd4d3186923822549cd291a7a178c69a48718b7e1ad40f886c905f245dc43886270c622a4c02688d1054a072415d9718952707c436486b505f648b443886310c3e492419f8a930e5a0d14ba08a492a5e09cca0e92ab171a0a5cb828df2952721c492481c903e21b2491686b5283a) (ReplayFast.packedGroup 6 0x381c02587a719ba00cc3be878b290e0f2403d8421014e09dc04280c319f91e9e00880b90f0716f42e094be8b7334640c08d4e8b172e1c00844ff998e52d4666447d809e1e9a05cc0112e5a02e21f1c0d901a6332a151c04b0092365205ccac30021025e06d94b68123004404b8091290e4eecb864091812211f42cf80110546025e048847d0172004404b859f1a95025e67d809719c21af436383e30b4e169467b8b8719f213a45ab8cf487c7282c0e785bd0b8201ec5304097ae5a1e0a048c47d01720044673972d1ada02446ab822d006e16fc2e18d6707f6025ca208d6907c6356c3e18c0901ba13fc3da95111a4a51c46ac939705b646ba27fc0dd0ede34fc3c688210b1613fc6b5458b8b7a1704a5f83c9198a108404494e289ff51046b485bd0b82162c5dc848087c7359c1f180d7198a023c8fd43e38122355c05d8d5903a2038c04b94411ad21dbc6b68d6707f608b401b804d008218c436485c30b820f8c662808f005e03f4692813f28120c341848d611aba0a5c11f82c5067e1d741bd43e39ab2012469f8d6d1ace0fec6ab822d006e16f42e0808907c61df43c5954307910f8e69f80891ab251046b4813f1a4a33cc21091af05b602a204bcd6d1ace0fec68383e3198a035c27f8097028605146ae96bf1ad1025e0488d57017635640e880491ada08b401b80410b7a17043be878b012e34fc5dc94f4812f02ec6ac80e3009a025c3d88d2528120c341118d6089ff0f8c048973e87c7341c1f1814519690f8e02685c10b860104047802f01e6341c6b38d6d0122355c2de84ff01ba356c05d8d5903a2537413c83e3022a1e643d785b914bd0f8e6838d5705ca357a06fcd611aae02ec6ac81d101e6023c06f8d071a4a0c349fe8d5f0f320f8a27fc5c10b7a0f246b680911aae08b401b8d6707f6343c89b8831089651046b58d0707f635a42c584bd09fd343e2de804b14bd32d6a208d6898131af435a84f50e2902466988d6d2e5a359c2de85c1047a5264a5a82db1a0e51046b48145158652fc01a83fb0c62187c662827301ae4f2ca3f80911ab12b0e3178d1494c30f14317861f01de517a23ed2a900210a8e07093f3290d02e600885bf017246aca438405054502e600885bd017211f452fc9e31ac911f6008972d1a6a004205fc78f014902e600880bf08fa5cb405c8783830a061c68740b9ae5a38441f883cd0c4e02e431885bf0f0637a452f922d196a365c155828114c1297e6f48e110172189c31885bd0c3e16fc34d8db3054e09fc52f8a610bee298a3c1cd190d9216fc2e186b50f06214465a8c091b8e0bec6be82fd05c62b0a604c5bf131e03b468c80410b7a170435d84071c1a0f2460484bd1c1e15348bc4783806a384402280b91b6653541188d31288238340a287810f1a34cc3ca87831a6e03cc96d4d338b7a170425e83c91c1e1084225827719ad1e5609c963c8f13053c0e7447dae5a359a05fc01107da34cc6b18d6b08c603442de85c1290e0f24210844b198a021c05387890f261e5440280bf08fa09e433f93df0f85358e00884631a6b16f42e08d350792343c2a68d4bad1a521a69ac62f03123452699c62f08c600442958d15a5e633ca687c62f0b7a187c2e0970a99e716f42e083c899a7190c36791f09913388cb8d8e12970f16f44f14b57897a527a4d7ce25135d2cb659684cd09a234d2596ce0509ae34e23cbc14f26cd1d46027810502210a8e22f84611c0500461518d630ea20a8c6b180111a2a1dbc0d48cf286cf132c27e42a386ce37ec3cb80111a2a18bc36386310d92187c0c281790a5211546a58dd1165a0cfc151974516ae144c1a28b6296af2fc40b18b6a85470a8c3cb4a3b8d7a1b1c510c04f00a613ba44acc89194e31942968c96901f013499e47bd8d2a1efa3d3c0fd23b51e5e0e4862f0c3e0d9c3cb84551bf61b1c2908bd68f2f0d9c6fd87971a96144c31786c70a42004468a86310d92187c35a81851ac6374419f87450b062e641a28c8c8f2f004468a879702fe334a3cbc62f0d8e0d9c2908dfb0c3e1ad405184550e8a2f5a3b7c04d11291d8e2df85c12bc90d9e0088d1506ce004468a81810ea3067c6a54367830e358a104c78b29b104462e185c100765b8205dc23701230a4c8f440118022370c1048d631b7e08246b180911a9603dc0088dc3028602ec08a879f0f6e044417d8d790b7e170c1c48de510a24e5c6c942098022370c9d78daf0022370c1c68dd0817700446e182e11ba1024600881110d921ad404880bb05fa08aa05dc09100220444318861f05f609ca048c09102f6358a048c0111b860e3c6e84011812200446b197471b5d00460488daf01760824008878b02f6334c06a80a5010e543467942a38b4e37fa048c0bb00221e6c1518cd3007602441328d791ba20b940bd8d630282045407980f523b6013c69942a385460d9c10480110ea2358c0a093ca8ea31af435a815b2436168c2c6c5a70e1d0a8e10480f10176032c9628cf284470a5c96f40bb86ce088c6b180110f16352c05d8cd30b1a36bc0ad80f704121e6c08a8145054637e22c6c0d529b10d9e16d94991af20b946e842a38b46486a111cd4b0176334c008878b29b502ee6a582230176374407b80110f36045416d82e5293235e205dc15b041203ac01d80110f66051409c8df91a6610248c892431b2608f405d42239ac6)))) (q (q (ReplayFast.packedGroup 6 0x2d3c58987a8817318c430f826f0b7a16fca5a83011be64594595405b801a025c000805b02f6060c6838d6b098602e46ad80cf2776339a05cc0971abe341c006800107621b242de86b504ca355c17f80de80b7003404b86c70d92043c1f184f90d8e1b24087805b001a00ec02c862f0d6a0624b9285270172034406785810b460834132922d22f60f340d68d52879b00041d885bf112a2f5c210843523b6014c6858053000203d426193e511ca374c1728d7a841b06b46a240b987c606c4672405b801a00ec00086c70d92170c2e086b50172099402d83cd021e162c8bd820d19f233846778ce9097e0b9447280ad005d0836364800d0172016c1e6858b03121ad42de826522f600040688581041a386468d8d7f1bb2385c2e482e5292116060d68d4e841b00342de8265000213fc3b1820d1a3a3424a528d1f09763102106c001076216f425f820d1c0e374c6bd858129a5083607a820c8b17025c27cc9051a7d0f362de826500020ec435a80970d9205ec6b48d071aae357c17f84bf01bf0b945478ad080b70034132809700b2016c06486c70d920f8c087817b25be0a5c06f40b9812e02e46ad8d691a0e037407a8d6707a23594106c4d3041902e6006862f0d8e1b240c4817b2e4a149c08783e301720f3467c84d309f10f3626580d1019e36cc6da876309a636c205cc05d079a13e406880cf1b6613fc05c44f999da33d42c594d4879b1b1c02e86bd079a13bc05c80cf19c203d41068cf887c700ec2e185c1101d083602e8001097e042205cc001076236d468697271b6e03d46e28c450a6230f2006c6310c3e09cc2ff80b909fe1d8c27c83e30196025c0648001076216f42df85b9001a48b48bc8d2519ce35a46b68d5922ca359418684d31ac231ec14b949725be52d40c6400d8b7213e41f180cb012e032400680bb22f2339a006c5b90bfe02e427f876309f2025c02c805d00b6032400087b322f235a46ac91651aca0e7c26983d50f52204c006820c8f6716e427c8097019245e469245b9817253e227fc6bd0d8e13fc27740b98b720f8c06b80971ace057427c80b88b73032427c912f0b711e9e00083b10b9235cca3983091a4d16e620484f907c6035404b80c91ab6126434a8d6e89f30f8c06a80cb01ae025c00083b10c5e187c2df84f90f4e16e42d187630b2a34946738d5b1aca35ac05d84d70852459422a8be08b73035c04b85b88f4f16e435e86c707a213ca2dccd670b4a384a27cc6bd0d8e13b41f180d50196025c00085b90bfe1e9c3d984f91a4a167459687831a751ece00085bf1ad233e46da859d01762cb470b93a508522f823d3c001076218bc30f84550b3a166c6b744f98afa0354065809700b2017400085bd0b7e1e9c6738d5b1aca02ec1cf84d322ca0f545f08c7b101a0edc41684f88f4f00042d3859d165a1e0c71045ff87c6032c06b8d370bfe33da3c1c42909762f3a2ffc0c903624b146a745b98b7e17041f3458b8ec613fe20094928903134408443e3998203240d881bb19864b1465e40b98192073a04bc0d3019a025ca628cbd01723304a868199198502e606980970172531466e80cd197a02ec66483d119aa178c240804d0f620f8a240c0010b7a16fc01f89ff0b92331a1f1c0d3012e330c04b80d30172033465e94c507c6067466843e3852e460a04bc0db07c602e404b8dd7019237041c28de887c7170c05c80cd0b7e0f8c240885119e213fc3a8819d19c913fe67881a319c5120606683e307a233d400080b919fa099467485c900ba016c67585e30bfe216c3d9950e87c7023c8fd80b887a316fc2e08e4c86cf0a5c0604277873e0f4205cca3d27760f8a02fc3f1226d00466e3838f1bad0006008944129f2000402f8e19044e1a646cc4091a96209946c1405f8002017c11394f9012202e434c94f8817302e4a588d290332350c0d081a319d6088c6c840b98d3252c434c8d8d070a364431886c90b7e170c42892dd067e350c1bb819b052e33aa02fc4810002017c02d94f9002202e465d87d3012218c430f94951a3e09dca4c82db1bba13fc66e8273279620bc1c28df10b160d9ca25458b9a7a35540d08cfd0447038c11144ff812253e400082771bba09941c88db889030004a7c94b504ef1a646c14001a9f2004405c80910082000413b94b5030235440cc8d39143211f213bc0010b1638140488011017232ec70680db1c3216f42e094e71a3600d49f3878d07921084225827719b100060008011017232eca558090800300442de85c11772004405c8cbb012216f42e087c30172004465d87d329f21e9c2c58001054602440a4831514161e0c27f88210efa018c3c5880529ea120468b81811a99120665d8a5f296a521c2dc818100f60204240845b1a82339433f86831a8a02ec1628d4304f217e252fcd191a0a120422d868319c24b1c6864821854602440a4831509fe018c40288208f071e0c0084a0b8172004465d87d329f2162c1518091029216f42e080350efa018c3c5880504ee52fc410c0111976335ca608cd484ef4d4c0484001854602440a48315002232ec02085bd0b82521c1e4806d0896531427f877d00c61e2c402847b1c06335ca7a8d4f014e09dc0008cf709a61ec469b44ff806a00dc01984ff197d0a8e34c82a28f8752fca6247a7802216f44f18091002202e465d8e1101b605243e985bd0b82) (ReplayFast.packedGroup 6 0x226c3f1866f06e201cc00a8019042a1bb41cd86430626081c50f439b8da20a4e1a487cc8227044c149431380824aec82889fe852700542b988bb11ce19bc1a488d3227d044e37686d10dbe044c1ad925d127e183c163962682271b441e8403185921ea200ac5d5002a00f401d8031007e010408982db049a49bc98e925d052640d421a8927143a28144a886ed28b2198431e82cd113a226c44f884b104e1f8c40094652bba0bdc4ba82ad062a463489a868907360c4418985fb08ea04ec11044358226497493786df0baa005436885d7086a2534aa88922886b044c00a925d206a010498e824d0baa10d4443913d28b2241c48d8345097300f401f95dd05ee0ab418a9274886b1b4401d803f2dca57ac1a29465125d0f4637683452c39044e21a83d100e201cc192882d1026227444d88991096209c3f185d911be0054376863d0cc2175436a85b50e3e09e401d803f00820c5c50f887711ee12e4089903d0b96395c2fc82e501aa44fa47bc63d007a00fc0208f0f1e36172447288d3855a5772409c01528b217661498926886b10d429585d507a21b5400a86432606221c89e926f0bb251644698349102649dc48f4813802a204c4859679122a15bc48648138baa476448645d98baa005447b892306921bb41ad82c92ad6183c42c89d8886b49bc1e885d90c86175436a8015007600fc020824d122e10d448883490cb6115c399827108aa118c44782ad082e209c40986610d11204e4098014922f17641e885d500e200f40208073076e5b9c29f8f33122e23dc1718325217d245e2ea85d92bd6221c89e803d00820f441db853f1e665b9c00a807100e6516419288d305c642fa488c015086a25cc9ee8887227a5164485481393b215bc40948e58cc21a1a21ac0150076010446d865b08aa105c21a45d991be17649378293143a249c37b867b002a1bb41ad91d111361f8c50f82050bdd17662ec8293142517662ec88df852623ea2ecd26f07a217540388073064a0a4c01e8041143a249c2fb831721963c8c86043d18bb20f4447645d987a2176446f82931409237e00a93dd110e44f4a2c891a912b0b349d54795808e1e522eac895007e01042ea89ac914b1bdc38748959222225446f88a5126d237e149925d136e23841a49056914b005493789b50c7a452414989b6912b221c89e801512221bb4a1f80150cda25fa42dc35b260920b693782931439204e93789908f5316d46d045d9a4de280a2ebc63b0c8618fc2ec8a028b7318fc39b4581836239e200bc359108100562dc85810bae26943d48995126e058c00b801502ee01c40978911257e50c44d047a98b02175c4d2875f0ab626a22ebc5810bae20b41a989368baf16043d48759136e1d744da807100de19f4b7d89a9038e073c00b803f00822444097884111c21b7c2b089a10952162ca2b92ef12c2175c23889ad0f873f4481385c920291ea6038806f0b0219f4b7d89a9038e073c00b9205122204bca1489a08b0319f4038806f007a010403a87c32df6073c3d48813132a48144a0850d0b01204e33e96fb0dea1d743ac882d1282204c4a8482d86ea5bb2409c071002e14ec9a7812f129a071c5d888910eee158449d84a90b16515c27a892f08e2164a3d4c67d0f8609e4961875d0eb220b4b7d88130a761d74038806f039e00ec020807524720d3442d850d068a071c2b087a90a8e126c720896690b701c400b812f0eba01bc254858b28ae13d497784a928ae14ec0188041068a071c9d9918b0aca224444987771002164c1cb8399045e037442d88a512460c6c3fb485b88e22572409c071002e04bc3ac875d00de073c01f8041143a071c40984a90b16515c38392ef12ea175c2388a05076e4052416c67d2df627ac4f8863f0da20d143998887092e0d141a9807100de073c01e803b122e4c9c0b0818c90431b449c748138ac2272a3e1c7c32585203e36886088f871d7c3e189d10ae226223e1c5650ab626123d9c37522891ea601e80410bff4064b028f088b730a4c2dc8901144a01c4037803f008201cc03a85ff0baa48ca2ffc92b069200ec01f831706b249d4156826c8b7326f42dc809d052649bc3b545b98b724d6c51245b9937a0f44504824d24ba255c1a2803f008246fc87283b712f1162e37e93ac8b03071cb5e43d18dba0f4227cc6d5256d10d646f856f11cd0f4632a85d8879b125c1a9832c86db18fc8f9432986da0b2c1a396548527093432c8748841b014402686370c560aaa087c5790af6260a07dc5730af6261a06fc3ff2cf502ee14982c480bb0d841a98a4880b74bdc1f240598c8a50da006c09700021b1c36485bd0d6a003402c8d25031206140bd8d3b1a06043c69784c307c6338c0678d2b1a7a0994693917b0b92534a02cc00d012e032400083b10c5e1b1c31886c90c3e1ad402d818502fe062c69f8d6b0e8a149c6af833f00b201746b3844d01a2108c67383e3023a02ec5b583291b82358205dcd5f069202e655885351559017604b800d00b6061402c817f1a7e24142de826500020ec40c28a8f0d9205fc318833f1abe187c35a818b0e8a16fc05d83e307a2459408e854115e60d1c6584059801a016c0bf8097030a34fc07d86310316187c35a87451ad6016402e80010b7a16fc6ad80cf01ba339c6b383e307a204746b2839f017212ecb9794b5060237cc8fe8cb316aa)) (q (ReplayFast.packedGroup 6 0x280e00a936293ff0054aa549f7802a559a4f8c0152b211f2600a87c893d70054ac34653802a194a4f0c01522e5277600a95628d57005435549db802a382a4ecc0152ab5274600a953c93970054a3349bd802a4fe24dbc015245d26d600a922290cb005443243bb802a0eea4d9c015283526b600a93429353005495749a5802a477a4d0c0152561266e00a92aa932300548ee4989802a4a3a4c2c01524a11c6e00a871a8d77005435d487f802a21fa4bfc01523c125f600a91da90df00544374979802a4642017c015005d020e00a8082807f25e401f909b084a423a01fc429007d25e67298e510846393a4bad31b06fe05eca9749738cea45024b7c6cf166d259e393963092c34c8438b495d8ed216a24abc4af09520f9a10bc67d0cf2085a4a8c0150812485a4a6d16d0372069c7b049458daa5b224a0c64723ad23b632788ec927f40fca16493b859e4d1a49bc15524351bbe1a386ee92671b2cabd4221806e0882497c57d242124ae3a39076924f1b44b5548e78d9e239a470c63d11c1248e3219148923f1b4cb94491b8daa49e248bc6452d712456322943492231914a1c490d8dbe45f2003c139000d242e07b94f084ef0fac13b4907859e0be21b3c0e306cd240636f915491f71b7c98648f78dbe4ab21b4c6df28390cbe1b4832e91db19dc98348e98dbe5672473c71d2659238632f920891bf0b2cb3e48db8e3a545246bc6d32a51234e3119636919f1924a9044e78e42139a465cdad25110d5e1ab956e91830d6cab541158ed2551a01dc6411445001e07a811480071094003878d014e000c005803a917722ec80881bf1d6922ee0d581a91dc922d63ba87ed0596505c306832a91635b4c92948af8dd65492455c6db23cd229e7cf81ad1de51fae0cd8e8c8f7b1ef4298852d13711ef64d3853b13b51d1636d874488cb1f943de897d133e27ec23287eb0a72270243bc539076e44523ded3170f7920b60d381b91eb11fae026804f0fd5204e7239025084a40623f2c5670fc91fae7cb8eed00d2019c02981cf20411f962bd898a89df1be427747bd81f61ef23e6c06900ce073a3dec9fb0f53277c2ab899e8e9314b44e0473d820a56ca17ec6df05f91cc6070917881334a8c06280c30932124c04c867727a11c9611e82f128aa4b8a38fc6bf0e1d1aa638187090219183e20487bc8bf70fcc1fd91128bb300d40198e308baf09fc13e905c8bab3b2c75f827b1dc50be636f82f88163196c12980b104e112e60a888470dbe5b0217fc6df05a60bfa1b5c47108ce2dd2189c01522e64bca039c01500e501d600a921880e748bc38840718c924f22037d1051cca109487e40418da214d49678614807b009c20c944328f6115201dc039084a0fcc97040198c3a18b413a4015862612e401e803b00e201bc020807300ea4c74919801906d600f44ab8015119e5554495436ba4ba00ea00cc36b007a289401d8041263a006425c8a1c80330dac00a88cb055e19fc00a806f00e60b141b58a0506d6249c039801500320854465803d144a57bc50985f7040e41322e5c461212510d6369965c807700ec1894065834e06e47a6403b807a00ec25c890080770dac01e803b086a289201dc04106d600f400a803b097207c446789bd0baa25e4326806513361da42e589f7110e155c24b89dd247a105c4ab8fd70d1611422eac349007a01cc038806f00ea010495d92330c861b4c1b5853f0e72193c447806510361da44fb873d133512e61b584358eba183a1b8c24524d10dae00a806f00e65774a8f82c4807b00540378073007a0dc2089c6db0eca4b2a01fc427211900f6089951f2bba193c15680650e921a5401e825112a100f6a8f84350cde044c00a803d003200fc039836b097223ec17b8215124e0c5482886ed0fca284a25cc435048a0dac337811305960d0c91e93b90fe21b9c37487cb2186284a089c1130cfe0c4a21ac0150af622c21cdc36b0bb10c4e00a839a8227175c01e803f06261b7c8b0831300824c7432784350c8e044c00a85d5097222ac4a2866f06be1b3c3e686ed120d12e621a8647002a49ec020931d002a1d2425c82430fd623022eac345126d0c4e21a8647022617ec354871f176a193c189874904a20d2446b431382261c7c35484350c8e1ccc44383130ba91c7e36988e08d53044c00a88b48bf70d54327801506be49844554435822617ec2eb8961086a00541af88b4886b010421a8643257626b221ac8e1007600fc36986a9086a22643ba87310a56577c39246a9802a1ba445a897f13664d7c2b785bf0ce624dc8e989a48cdb19cc263460f8c9e01922fdc015007e01042eb864f257217ec457896f06be497425c8345125d17ee01f80410c9e1cb401d95dd2bbe567c03245d9848a1faa2ebc113136910d600a961b239e19b44584113886a044c3688015114e0d7c33780730032085402092bb20a2246c48f86430dd2334c97a83492516241a2eac01524f61cb433785d5048a0d1435445d59266193c2b180650ed225022e5c04125761cb432780650ed2172c1a49057276627822e5c8ed2d9e23a221ac92302270054089839b80de01cc1b8c2c52bb9044e08986d1002a0f44455831384a2193c3a4411382261b448fa88990eea57ac189839b06e2236a1cdc0410e5a00ec20b864d08a2019434a95dc86e31b7c01e803f07a245844974313a3ea) (q (ReplayFast.packedGroup 6 0x1e547ac4d738092011473d4d63a9ae08ecb1d951a9a7b011c69e4d5b808a49026abd5c12b75355676781a31cfd35460228e8c9a9f03843c44d4d9a9a3edc0dc8f3a9a9b06cc0d68f6c9a973fac76681a11ee135167f581991ee1350e0d28e7c929b2534772901103423e3a6a0ce9f03763d2a69ec0451cf134de06b80cb1ddd34d60a1814102723d3a699ce6b085e3bba698d4f7014a021c7734d2b8cfa539223ccfeb21020e3c838446b88f211d42358bc29a5334a46988d2a9a1f343c7564d3181ae03447134d2b9c8a032c7564d2981a6036c0668e2c9a4f41ac1c490849a333ecc75a81ad1ec1345e7f18fe91e9a0fec3ca4d1583763d62687c82d2015343677781a11f31342e73981a9034a39c2684c14702763be2682cea103763d32681c1cb039a020a67ecfbb03623dc24f5c2d105a626f44f583ae99ef0ab467b45f58cf617d267ccfc9205206647cc4cf7a54e0e441c68ff699db05046764a878cfe51a45438a5287ff014c1ff8082996332c48bb917e99eb1c9c098874b281533be0288cee99e70114743412b81ea04aa678cfa103423bd2677c9bd005e07648bf4ced828a04e47ad41498276052477e405f8096017a675c38d1ff933a6a7f813099cb0e8c0174ce39e161e547af4ce18caa495a66ec18304e533660ae950299ab156cb6c47b988461ee2668c1c90aa533368c384b889b308cc26c4581846e085223bc19f001f003c0da8580801f3a4c0dd8f388013493c25f8009001e11da665d1792e76073a664c1bb1da1330e6618cc91cda108c7344cc9884a109c88d4cc79d9a3eec0d68f709987445c735842922510fce22f84591dd5000e1f9800299831c8c12286652aea506265fc20702523d9a2e8c6dd0ba1282e3ae8a0a997b16f495e4cbb8c6e18b4b574a3d809a28f265ac03529850f4e1f5839f08b652a41e987f50f2532ce26980f5021122be16583430da622ba42ec35106862172658c1e10431048e091927f0332068474d4c7ba02a10a47224b358dda1ba43758b3498831b548af95a295ef1b5436c8af6950f2a1c2338a5c983330249b08ba698130dac5b2846916bd2f867dd8fc90d063f325dcc1bd1e912ed637c870e973716242c391268fff189430e87fe86231bb41884b878aca158460c49af8ace4ce2497c0fb055115562aa89af125e323a14ec29d254618e25b5c6d3068e45aa5abc4a912cd2d569f59376969f50ccb7e466ba7163e3a146c2070cd60dbc12282cd051a217a195c2cb06860caa340c41b0d012cde03b83249657128420883b726f62cac4268585103a10aa595c3b725424dea460c35b0dda0d1416688c12a32221cb7e4b1380fe4892579cf99084a38f2561c24f1b4d2ab61d383c6951f08fc11e826c87b708dcba4917507b6544a530c0f529e1297e06594d8916b0d1c45a4477a94e109423b4a1780a207644ee4a118b7a1b743664a0d82b2540a4fec23b05f101d6204807481bf037c91a887309d1279e20896e90a6e513a352c6a52dc926c61a289b090bb0e6492d885c93ab4e3412882cf2696195410095ca936318fc39b888f110e224c3e5849710020cba4c6c6490d3525c61ac95808c371c8430d43c181e20f0424c496f882a0eba48ec7010cad10b6019803908591946323865091e75a4c2d548db847a0c92461c48f25d121d61a28355239e22643f687750e6a1a9443a436d86c20db2451c46712811f761a8942e8fb7190c556896e8fab123c161869e8d5b1d7c961465782065622328c0330072104429b84328c2f1b54421442d88e210b22a5c54b13aa185c8ac8a108a97185c5088651136214b429989e70a9625c2328c617142219444b885510cae1d12328c6510faa23ca328c61714221ab44fe86510a9e279c2ab898c8d5b185c508931312e200cc01b86ac8fab185c50889b109421b643ed8829103600cc01c841108661904a8f8a0c8d5b24544d8467189421f6a30bc8a3006e00e401a861713ce19c44b889b10da214ec3d289fd139623cc1a493b3111a208c3ec87db0d5a0baa338c61713ce2634323853d15e6206c447940f1361185e45186170a8219c41a488f3271a27fc504816113aa25c45d289b08ce319c44b886170a82228c01989ff016e15344ea8a611cb919c645186170a822b0c4fe811911e61b4c4c686470e66223c40d8af30a6e2caa30bca5f068a2b0c4fe87dd11861f544798351048a263433888a3151e185c50b888f11b6247250bcac313fa228c50b4a8f868a2b0c4fe87d511e6228c90a8893142f1ccc323891d939625c23eac345006e00d4369923d05961f523eec037006a24742a08345142e23cc36982cb0fba2a3a50bc91d0a820d1456189fd006600dc01a8201142e392c0c58f109587190c82b8aada4aa2b0a50bc8a3006e272c1008971155a410a48ec8a3123a23cc1679565142e2c4c595c9ff13a92c4e2b7898c923b00dc3698349151e22343ec93b512392a3e1a486d30072000439a87332dca191c50689712c2e2a3a579c03300725732561c03700721b3c2e74aad8a7e26c2547c9d514c314d44d84a5f8da226c2523c23d097111f6a0382e50f6e1e7c0034015802a11f251ec01524611ec600a87b0944b0054b8a4a23802a5c7a50ec0151b991a0600a86808bcf00542f34a13802a4c62505c015148d174600a85d0877b00541de4a09802a2e6a502c01523c5) (ReplayFast.packedGroup 6 0x21ca6ffc0111bfb1bd43884de5834a3d2267bc50919ed350e6a195c89ba3102422b4dcf884e108c7214d4b937a45fa678ca9f19e2352c3418d0c9b9b2844acb4dc382be14326c1c0cd01a638ba6becda32e0514be29e852f1501294e5448a7b0a6e294a6bccee703423e426b1d55f0965348e06b80dd01a238a2686cd0d2051195e38584b505de195c25983210042261212ad21d04a924164828d229a8b196c1394d3d9f423dc43418f989a6b1a0c88842718cb6093c13847418c3a1d0268cceb31f6206b47af4d178e22040c1774adb80224dac2a98ada99f33b0c7da81ad1ed533de039806b058933d67778fc9035a3e62671cf7f1dae06b47e048a7914e3f2a23cccf708f1175654f8be1033233e42ea86831f412ff65fe8fb31ec206bc8084cc99caa39bc3418e6a97fb2ff47e381a31e912ff60ce92e695b72f5c3f5d129214a1a0c89845d79a32175c74e81a11e910a2615782888baf066c0cc8e9081c7038c03945d59a8a3eea091ce0302461fac93f416d8bae17540b69088953f46247f54a0d9eba06e4758491d9fbe06bc7d247bb83520694747441988ae009c20c87ba8f87483429445cb8b963b22235c61f0c5e11321c3c3871fb90a0630f862f08a905b6140904a802305b405b801085c73d7c0d88fb084c30d1454f401182da1c34008817f030a4eec0a68e18802305b43af8da315b6060c0b0870d0e021d6433f92ef0e0e2834393874d0f8633846da834d2de23f649dd891d08d60ab4132826104d2470470882f71a6a47fc0088df91b8653941dd82e303c911ae675846b1aae338a54dca9b08e22a9256dc16d0ebe1c346da93bb264a3862506d6f11fb219fc91c862b0cfa47046da8d271af22a1c506818302e6276460c8dcd1b71283633f91450a5230643658dcd233636e248ec153026233d401483692a3600423e1c8731c164efa0b6c75f0e4e1c04383816d02b22834286806d08121f0c32d84510c5e577c20c8415123a040c0fc802e8f8719fc6d18fd91b9e48e40b681590a1a01b43ac870d15b652e47089325039e2ff40c080ff024255744ee8bd70f852ff60b681591b4619fc7ec8adb039e4c946e7923929721c3470c4adb8cfe368c7ec8dcf247205b40ac850d081201b43ac87070e1a1c9c6fe8dfb19ea24740e78bfd030227645eb8adb19d635f434195b097fb33ac6c88d832b9105b66d1867f2e0605b23e1cd572b850f967f39001071a3fca0b6c67f1b463f6438387010e1a05b46da818d07ca0b148ff957105f637fa1f2c67f1b463f646e7816d1b6a063498b865b0e0e1c043938dfd129253920b6cdd10e1a1c043ac8db5031a065c2a9948d0a3614740b8816d02e6058433f8da31fb2373c91c8707258a1f0c20183e52bde369c70882db1aae33ac6948d09231634f48d08d171b0632d471f47c399c219fc6e79239069a1d6439383af1c4a1f0c156822b1ac61b34171c2c717fa3794171838f19923dda5fec67f183236e41a18bfc9c4b33846fe826d0d9a36344de8377049a4a626e8c70d0eb236d40c681970aa6523428e81730cfe368c7ec8dcf0e4e510443996ff023232f49628267049a33ac60c8db9150e54ccae08dd09c33355c0074e1185220b126e7c67d058a37da47ccdcf11f23582706c67f06a63062679c04719e5338e68b8adb19c6130c80d8fe10d064052705c4072b25380e0918f449bff19f4393865b2bc653925fecbfd0cfe30646dc8bf5065a1b5c24b92ed0ff256bc1864dc3aac236ba444c88911960e2c85a4d7997ae154c6bc8ada842f076410b4d919b2236843418d43834a350a6dacda3225d364eb8184509af3232c6da90c695b7364c81247c385ee0bec13342e38f86407c1718f5909ae2b6a2ebc5d70ba933ae6bc8cea9b67370c6d94c2384c209a431c4bf5ace6308cb39846717e935f66be90af072241ba6fec61f0c6209ca6fdc623265137de30e96529a6b4bac6fb4d099a1234d26fcc40307c933d60a98cf487a700048b28ce71ace35941e98cc49bef1c9caf794e9232a46726fac65b08a537ce33e82a484ab19f412a4df18d0643da186cb4b08d22c82135cf7321520c34827426384d6098a6f4c623273537967bf81bb1dad374e1578a869ba30abc42e4dcd855e0d0caf84dc39b8642cc1c290aa9b6b36d44444d27a89a37346934db58d0636d26e6c393071642ca171c2e31e09371e31f94491b8d0b8e7f882e31fa100464418db90022359a6e3c6d32dc9371601a8039006638d26c6d51b279e36326e1c389071e43526dfc1a303423b82679c04b19e534d669a8ef7027a3c024bdcdbf033a25ea6dfcfb703463cea6dcc67f2c6611a4b384db587160e4c85b4db3a0163fc41c08ffc9b6300d401b80331c6536be01395d69b5b0cd43664da7abde46140f082d89b43067c0d28f469b3306c47ac45fb87da17ea68acd151d59365e2e08f149b2b06bc7d34d91833e36426c9cfe70d0640ba671cce31a2d35ce0238d729b071a0c8018d829aff06a473b4d799afe42ac1c8906a99c7462c8d08ce31af133ae7f18ceb1fe120b6744882d1f1536460d28f429a2f345c7824d43833e3cea684c1411a111e060d48d42801700e43c0878d085252bc00592e09b1b170c3664d179dfe1a0c7854ce388c6338c3418d169b073f6c3418ff49aff0e3c1c990789afb400c1c7907e9af705bc0174d79a316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2802720c323064238f271fd5fb05f11c7e35b871e9c7b122c24280829c6b01fcb4c4e33849e00ba718d031070a443a716ce2d07060e047ed4e2dab420e347ef4e299faa4b5a713c57f0b063ffa712c57f0b0640b270cd0310b0e44b2708d0f30b0e400252ac68b14a927ae36f84a913d5382e311862b0d39232e9c291769113232c4448ff299af0004214842319ad0a0600083b1016e0a0204cc0e50131295634886388a5f14bc528853114a9035606a81a303423b8a06acf8d034e3a32069c0d31fce035472340d381b2034c7294e0788121a7a6e8c4071ba10fde00083f707d6381a701c353116a1fecb7149e5935627941db896c994332841db8bf69bff01344824de5a246505483249958eb2265215ec2bd057e020a618c2c10586020a58fc55b0aca3072531ca63163e2b149388c309b9f188c315869a9b431b4c5674d99a7f61a6a6c9c3512d0d28061908082851b02f414644539452280220ac41508a5038e02680e285370a6c44b4297852e33224a6c37b129923de47b8c8c882b1054afc428f851e0a6431c4cc99992570a6bfc63f209216e26bec1b51d4d35e6949827b04fe3b026a6c1bd037e3a4269acd351a9a06bc0d98e909a9b3a740dc8f489a6b3b947c781ad1f8d33c66a68cf093d727ac9a0447788ee3aac7ab81ad1f5511de23b8e9903423d0223bc19b03323a1a007c477001e06946bf4d23984e15ec6574371855e0dc2525c0af1c410b8e52582e28caf195c3418d98815f288c5eb400381ae000a01ec0af0079251629b894491db00944764d05ab7e571230bd3210c2d310611b8e1088ef058423b4b878ace2e1a495c5331881052637e892a825704e4095414182820522307c5a10c1d33de0a7921a943b5bd450e47b1809a1ec22fec6450bf933d625e9688934b0cd44d249b58caa26d2194c6d306511f2636f87c893e3196c4f849d18c6e2742679d031033e3f2a678cec51cfa06bc74a4065a8b6019473e81a31d4133260d281a91d19331e69a910698f72f5c7104bc7a06206947cf4bc597f614fc62e4b3b9836159c66a48f78ae2309a472cb1b0ae22cea02ec35d00b91eee3dd8a6b14e214c453447bd8f7a26ac4fa853513a513ce97c950509e5204e07784988f771eec296853b15011eee53d853515111e4e8e891d511c91e063c08812884f3964213842921751e066e78c7a8caf3e947d886831f590ade15c82b70105185ea16821d05a20be22fdc33506f512d60a08f208967108c2138e431cae0e24731418f831e067c0d28f44831f3ebc0d88f5c814f029c7d981b11ec1029e0cf8de48023004433f80a702b2063c259817f09691186230911c896b4b0c3dd93df0a1912ce00880a709664b0431387270c5a187413a85fb096a4b8a2fdd2c10dea060431687810e2112ce33f8011014e063c25992c10c56187496186f502b24f7c2fd850d08a61d0424482c519ee1b7447b44b3a58218b430e92c30f25063e053818f03161c9c05386f500224b04313818f030a4eec315867f02fe12cc30b85251afa195c23c4617814e05340088cf0814f4c9405340eb96f60d0c56340a7802203ac33f80a70c2e060c3dd8011258619fc05380eb01d240ca525c1a9034a3a423ddc0e90f75185e05380b700224b0c07586170cfe17ea075c0a71496102433f80eb016e1252525c011014e4eec6788617814e039c008867f0c2e292c11f92c30589292e00880a701ce44bc2d1817b277633cc67e86831dea06ec7d046178cfe004405380e7225e05ec3dd861687e70fccb7b47bb8dea4b0c9608cf70c5a1e0635c833f2d4d185e05380e7225e168c0bd801125864e2467995d9198e0e3434190ce8967368c07585ae884b1eecaf042e39ec206ec75a42179b420b8a053c0110e4e19fc37a92c10c5a189c05386df2d4e23ec167833f021a085c3c083a702e612ca10bccc900224b0430e87270dea189c0538cf50dbe5a9c31682cf258655b494381e7042e4bdc6fc867f04e64f7ca2987931a1a4b0430e925725864bdc1f98617084a35e40d28af2884b3924212901c8c2f2f145858a4b177a185c5e34cf5880e4be443982f3279133ce7cc81bb1ddd336687184251cbd332600880a712022b6e99f92c306ed085e39381532819029e0c780110cfe4b040538781080e085c9618fd52b721432402c63f20925b923c0c62b0c3a1d0422885951af917563c08d04842f18ac30e82171b4633646c942178b32168c9fd40a780224b04316818f0cfe4b0c30e80a7100a4bdc6fc933f291a3f5413a823b042e1bd470182230baa1e4c96b8d092b7a57046948cf32026571471b8e7305c232d41128d40953f104402048058022063c960862d0c3a4b0c33f85fb0f2703b49f845fba7be3f54a2985af0a1917562ca8490831f00446fb92c0814f063400892c10c56063c35b86dd10e614a4961867f014e03b423dc2c504760062230c4611dd9029e00892c3271251ac97b8df915b633245f0857d0b3202243f580a7036a3bba0c7c011267e11ec0c793252902175a0c7c47b031e17ec2ca8011264a17522fdc01125861bd433f96f11b4617ec9ef80728bf7004433f84911fb211ec6ff8a9f108e364223dc0112582187497b8df925861bd433f946b271236d42be8599039a4c9467b87eb19922f840448e0319ea029e6648d23084e029c3c988050bf60fcc23d4e03a50a) (ReplayFast.packedGroup 6 0x2431886c9067e351c0c6826522fe0724b09485184ca06323cad4ad253a002431786c70c621b2419f818d0a525cbc6c7875923fa154a004d4f912fa0024a5a809182fe5d3a004c57d06964a740048a73143225f43b2875f03e2065c11f862f0d8e148400080390b7e170c3a88265001a13fc69f876305460fdc596879518fe0d841258851012213049d24a739432065c004834b12fa15f4000803907621af436386c30b7a16fc2e186b50ea2003427f876305460fdc596972f047a363416d947101221df4260879b1a36001c69c4a1980121af435a8cec938f00042de896b13460edc4e3497da9f2333ca5a8a19002a37fc539811d12f933b62cd870e999f4a74004859b03210f8e676800080130024a7c435b925a0d6c6b04009801252d41f1974e920b52d4ba743e3801205fc539811d07c61de44824a73a96a055c318861f14e500262be800107621af436386c30b7a1ad46898d2100124a743af81f12e9e08f46c68323032e06342a2914f09da333c1bd8385049700041d8824b2da1333e36386bd09da2894029857b165a260a004c7d3000237646eb8ccf00123442689cd13030616aa6bbd24f1a391e560068001076237746888d771a5e393c11687949a7f1b2451280692301344e94e875f0ed200042be86310d920cfc6a38d8f22fe5cbc6898d691a0e528c69f4d139bd60e146894deb847e52ec423800e9b1f189c31885bf0b860994a388d8e9acf00046ec924f1a21351e0008dd91a22528c6a34d218fa600046b48d671a42341a6c7cd8f03e20de46368d128697539c1a54d218012331266dc0011c2e383c68e800919b5337e0008e1b07ea000470d8e131a42002466f4d4980020ec4a454d13800237ac68994a31a9134b60cc8d3a893701b4033849a92f725ec6ae813d1a4925ee09d81471a59080e6fb826d1bf64734101491d92f624747a64e058e56094434986389b2b38147468d951ea13a360d1819d1e7938167fc8f7b03323efa6f8c44726b137a6183907c99db0fac1fa8e0490cf219c09746ff9ef606b47df43079be243b213dc27b1d85017e113805e84d70c1c1358f7b0612414a21fc62524d50c1e1358307060a3d920efc1df24cd0e9621f83a4896b1bfc0a384b48dff3fcc0a18f088d6357fc10e427f89da137c36589ac84f709ec13f43e1a0a641cc13e8ed484e313ac27686ff07c105060a0827086b70d6c6d944df8d621adc27644dba24a3cd425f911488c3137c26d445f88c2116422f8ee899cb0b7c1104b078b0a3f92138cced1d1a04fc77b40b19bd2196c058827119ca11421add573013a0d541ad9119160d3b1e22f84591d8d3d261328c4103c93d1e283850501053d161df9404808b011c0228e809bbf0d6c3768ddf2d893aee04e8ad684ff09fc75d4f3383923cca636c35518d93d0e11c91b09e830fe427e4ab5956a58ca79ccded09d93cce12886591bee37ec31c4ec3a8da3b0a55ac57d1b722ad2794c40510252cde03c8b369e4f1004a704f23855e573a5acc30d16b13c867908bbf08e23052790c46927013c6e32a92849e2b133426b8f809dc32e847708b429e233c442b7856b18293c4660e857518dd3c3e04e8c529e1705844f340318de600c2780c2bb0cee5a5a77fc67b098d3bf604e8bd89df71b7c55847678ece5c4277ccc412bdd1c4e36f8712842308448a64289848a0d44144471394021c4a636c35f18d93bbe4c2870e9ddb439c2688f7c9dc34a045414ed78da21b3c5c24ecf89a213347c94ec9862e550275fc6c10e2536863688da09bdf1bdc6f74eb38de60b3443c4eb18cee0aec93e4ead8c4618ac34b4cd999b243ba755c6c10e213a6e35b86bf0e21331e663908a9d333e9c0d88f509d1f38b47d481bd1e7139ee98d92c32255392673d84908aff15fc7244e8d828233b47834e8984121df2743c4bf2a0a405251ac35d06a60d6451a4b139626508273fc22f046242ba73dd5e327c139ce03f80770931398e79a90c705c243b25cdd5d521120e147f347ab8f562e6c73147ab973640b20b4c7ab02d10236044808d1c5d39c6077917892c7258c4dc89630a7225da6ccc64d1b31258e29d853d12c539be09f81451df539ae3a2876a9cd31894316869a9cc716148144e2d836206dc7a943879c5a3fe41c38fec9cbf1c0c3848e5982a25032429c85321020e148454e57ac1a0404a304e538d2a1daa450c0970ede228467d842f19b51aae355919a9c9f393cb754a0d983258cc1a39640935f26bc63c85771851035606a8a0d2b553946369885a9c9f3ca425d84bd1e4d392e1e583c9010246b2724d09f0b0e3f9a722c40508a90f061e0849090ff1b4456b426984d221fa721ce430b0e15fc8074e43a212160c8064e31ae665a546354ad18da21b3c3698ad09c4f101420083ae83ef07dc17c4e2585022f5a476d15311d938661a98b089c23389c7084bc5838e3fe2476c555142623b24a6c6d12dc923b670c88ed0aaa1dac4a690f906f638c24a6ce250ed625345e289af18f12f1687a8bc5016e065c0a684d11f092f162bc8bc4929b390cb0593172a1a13c44a64e2598ee15e46574e1991da1dac7128e1891db155450988ec9a4707ec03848ed970e23b45c78579175523b65c3855511da2e1c1a28d2291db2774012837b11da031c7228bab1c8f15ec5ba4e4586a65962721c345170614fc5b24a018646)) (q (ReplayFast.packedGroup 6 0x69479f428183563a3a134c269036e06ac0df8e9284d309a46be8fa884d3067c0d48e9684971ae475f422b8b021ac2112c0791df1084627a857e819714b406540738e5201ca0f8c75b0ecd07260cf8e2c802b199400a4095812a0e920c5c67b042103ce36a85fc81c71b7c50140cb8daa2caa057c54d062501ce2a389b4808714bc529403987de32ca00ac351236d003626f8bb48017053ca10400981e210244db40018012000400585a50085002e021800b001a0004313862f0d8e140c29092c1125d002e00086c90012002c0c481870b3200e49d880088003003400487cd253a003451d8053009e002400083b10b3e169c2358014808700343e68008802b2cb44e3400d802a0024b9b800c802b53e400a80091ce2003200ac00d00121af435a858c801b00240398043001a005449b82fa802b01cc0068015144600041d8846b0c3e1d145128bd70d920be400083b10b7a376c6e48e1f1b025c3c16f8aa715e9010e03980150c3e1d140068a2300020ec42358042801b01cc00a8a23001a1c3400083b108d6187c3a28c7a80e7189c30f8009001a169428481cd0d7a1ad4039869d258207c42818015144632247884015801200340ae85990029003600694f8812f15ec55d856b1579010e5eb8ddb1b920e346db4039a33608aa006c00902b6003401c8a251446010c90d800d0072289451180430012056c35e86c70ebe07c404b974f296a0dec0ca914f06c213b41254097847e00240ad86c904ca06148c0404380020ec4235861f0e8a189c34d804317ae385c70794a10b0a02ba021c61f0c6215f43af82730c3e0024318818502f6363c137403980020ec4006846b0c3e1d1452585a9001b00240ad800d0b3e005690d800a801b00240ad800b243600242be81870312337a005c61f001218c49f440098012038c04b800b00ce003434a85a12e05003607180150d92003417c826500160144029804f009a355c1e9400d81c600540058051044a014c1fb80010072010c027800d12f61df43cd87ef00a6014402786c90b7a16fc17d82fd1106235447888f50f4e2a4c6e58ddd14c2347a005c009002a038c0008039076218bc364861f019607240ac80f30e8a002c17c8265047611544a892651446064c5eb876f1ad6387c6e48cfb114234a40a382331ab5002e004809701c618c4a6b828101e6187c3a28a230196005400083b108d6002a079c1c9002a038c364818103160a8c17c8369047603cc4cd4225844a08cc1138d8a844b372c1128d9c81e7038c31886c9067e005407994bb04d103ce0718015012e1d7415d968301e607c2151c1c9031608aa0e4c009012e0054071863105f60724140d1bf0c1d072600a80e305f6220c0658001076218c430f85bf0b8649940e48745144606440cb8e250ea2465c6c084b51b36003411041c98392005407182fb1b3d07260e480cb0aa61b2435a86c70d7a170c2e083bb1b5509a64968d611aba0e046af40cb8012025c00a80e30a1614242cb85a10ed21d7c06540f398da23e2065ca2500020ec423582b706ee0d6a04bc6bd0d6a1c4400ac0e300121af435a870d02be08fc06594b5002a03c434c80750bce00041d885bd0b7e36142294015812e0024386801501e60024386861f0d6a1cfc3138015012e00041d8846b019652d4071862f2e9e05fc1348c7a81e735bc313861f0d2e388c7098e210b1e51ba04bc0970197038c364828122fe09940cb80e30b861b24140917f04ca16fca38861f0d6a0024386823f00020ec435e862f0196518c228807500020ec4317861f08a216540af85e7118a16fc51489e88197005430f86b500121c3439f80e30d920a048bf8265019603cc6e140cb80da032a00ac0090e1a038c35a86bd0a120052140c00901c6057c96b41119be60dda071c00901c61c34b8b40f38aa653ec06540e38fa635ba065c5c30b82154c1dd818c815f316400085bd194102460e38c58802b038c6b781a919fd002600494f880172f5c6b58dc9071e376a004c00b296a02440578193015e002c004861f0e8a482c7128d6b1aa602b400a8d2c815f002c04bc18b1209002e000834b0222111c46e80971ad2341c6a48d6b1ada0fd405787510d321ec46628d5919ce52cc11380cb001502be0008d6907ea13fc69287631966359204bc8dd032e237430f8009069604442238745012e000401c83b10d7a1b1c36185bd0b7e170c35a875109fe1d8c15183e30b7608f46c6826505b651c414094b101e61df43cd80ae8b77002408888dd253a5cbc34a8281092102be2dd8963015d16ee0008e171a3a16ec69d48dd92fa23744f280011ad20fd46a48d07088e04440c1869504564fb41918d65229e32cc69249e59ade23760e4929d088e04440c180090d9216fc2e1897d01e208fc7298695058a08ac9f69565064651c48a784ff165a28644f288dd18fd286650c8c77068a2e3a50ccd111ace03d4697497d92fa111a4f2c5871bb11f4e3e98dba888f111c0c847d3872237823cac06d00ce124a223c18d0392044422380090d921af436386b51b56154a088c00900020ec43e9879508d651f450c80f319b6335c5e984bb0986346a079c0010b7a2794511861f02221d140798bd71aee385a50cc1910f2b52b43ca497d8c62187c66e47958f2a002400083b10c5e16f430f85c30b82060c22889e5077633423cad4ad0f2a) (q (ReplayFast.packedGroup 6 0x1ec46238c7317ce2ecc05347b1a73a04a42b6852b17e6314c368965d014e22340c187b087ab15cc1ea46a38d462ce42b68b428d4715cc35147b190462bcc262477b869607f42a285030de631bc2b88c148d431a84637857319091a862bc86a08de715b437946a18ada3272334c34f0f610a362a2834b03fa140c2cb86a125ee004496188850cd21dec5378b8918160a34631477b98fa249c2b88b788cd32e746378c1d192a19a453f46a1869607f428193250a8a15342cb852b0ef61a8431f88d506f622c41ac88d891ab235462948d991b223742b68be691b32e843d88c72916318fc58483f716851a861bd83610d411dee1bd8f1118d2327446e8bfe8d4715e459746a1a02206947c744358da21b3c62f434b812a0a0628185450695072614081c886974c6c154c2a906960f6e2b982a884c30d2413043d38ef2512c8cd409583fa4c6c04a42399b0e49b204ac54f047202542a295a8812b08e42a2854f012a15cc5a040958ae6153c2a281fd04720f4c04a843487a70d843b4862106f6193c47c83d3114a19b482891b311b2137c38b87d507b510d63b488d92d6e49621e9cc9706f22a044b0932a812b1cac15d858d2a5e55640c1934922961ae4a9782bb0cee4eec04a966b2ca20c0214ec349156108e60fe87690c4215142a6852b053a0f4c1bd864f11f2017435184350da222c4350848d04721dea350c6d10ed21a843bdc8c1161e2cf4323877a91632d8c58188b114851a8e5f98c5316862e843518a8291f31d6c75843d3853a07f43b4862107a616c41bd875b8b1a4a8c91543d383fa15142b987690b62123411c8895055108e631088a50cda414438b8239042a12e401684df07bd0a760fe87690b620f4c33b862111f2193c15d829d0eb6556247cd2d50d7223c6360870e912b1be4b07947510e90f4e3b4837f21920f4c32782512192451412582f5030609d2351c6470da20d1412288948be707e417c4435964e23045c0436f8dba19542f941fd8a8a153c0fe843506de31445b3854f0a8a15343518c710aee307a450c9b114d10dbe21a81fd0e8e15141b78c4f013a15142a686a30ecf31bc379c57718390dbe0fe875f03fa10d42a686a30a8a4b0c3b386d10dea14ac1b788a12d4d0dbe5ed8b0f14a204a4379836f2cba22343f1870f26ca3bea450c6d10dea22844518a3714ea0d6409486f32bd647644468a7d13aa1f8c9b28a3091432c646088a5b06ba04a437995eb111a1f8c38793650dbe2af23b3cc3d0aee301221ac1fd0ece10d43a3854d1142027435148a18a9e15b42b88c16886b15343af86a308691d9e0fe875f0ece07f244cc57118151d9e2a686a3086a1d9c2b8856d177d1d9e5d281610ece029a43ad147080239348b4960e8d471bd497b85b12d0a5a4c09791470056393221ac56d0ae2300a0fec54f0a8a07f421a8c9f0af6307a21ac1fd0a8a10d43b1843503fa151429588990cc21a8cb2e8887227a21d244cc52b07a9220e0b58d7a87ab21d444c87752cba1b441ea4875a8b2213e2bd8b188ec715ec60e47518af63012351c6a30da221d45c043d5964e0f5442d86cf13aa312a21ac1fd0a8a3c3c0fe84350a8a2e841a2835318a615345f995eb110e125c1bd8b432022067c993443583fa1514787854503fa314c2a68bf32bd622343f185b1086a5a4c3a88882886b15145a18c7326de2ba49a484f10ec507f62b988a10a9e5c840fe88a10a9a14ac04e884e83fb22842a7972111420274b88854d1dfa14ac438856d05f61be421a9349093a06040b786cf250e21fc0fe8c60886b0d6475d8435034a2102427cbd90c8e2352020c1630da20b2c1a387390082221c30c884e91bb480c5848359174a067c80848d587ee2e32450c5730a9a2284462c571179922862a795a710f6191c2088ba52bd605840cf888f014e40b440d877919ea3c32441c6f90e5609fc98486b9251a183a43fc6f91352160243dc571181d10d61ac8ad7086a1b4c420888d033e1f8c4f386a726c9127636f82cf0b0226b424e8f0a8fa7079c48847b1868a21ea3d3cf151dd91dbe54082af19351d9ea258716869715ec1a54763aa1a0b8a3adc93f2cd51d46a86914f05c51d2e951800e8003000470244618002118239fc0011cb11b360008e488d93000472f46c78002308a361c00114a91af600094608d6b000472b428f80020a3a358c00128191aa60008d1684c70004131469d800234aa34dc00119d11a660008ccc853b000414e465780022d5a31cc001148d12e600084b88c630004354462f80022dda133c00104cd026600080988c4f00044b3461f800257f2307c0012d8117f600091a28b87000490045c18002585a2dfc0012c0d16f60008d888b770004af1458d8002553a2c0c00111f5024e0008092821b000408642f380020bca177c00105dd15fe000940a8a5f0004966452d8002269204dc0010135040e000810289ff00047eb44b580024662235c0010c71114e00086cc87ab313c5668e51164d0e7e1cf83d4888f520c5c64435acba10d443f43f7868a2d3a1fac6250c5a1a5a1f7c0010e4e1d2c6d643e38cee59fa1e9c6c1252d0e96013802d083621ba1c0c0350fed0d6e0d38f74869715e4608431399de557217eceaf035206947454217842e003ca5d8d431b22195a17dc09d188d0b7e2eb948117f90a8e74c819f034a3cf20e4c1c91d1e) (ReplayFast.packedGroup 6 0x7ec05b83bf030204840ab924d2b1201fc22b85eb0d671a5438b43ff815e00941289401077e196c1e084b512920b548df81d903f600b443280b70a9a0ffcadc91af02424934ac48457090e01fc44183df266e1aca441cfd506ea13ac15443ff84a246fc05782d5129208ec43281cd039627841ff8375058a1d063b08b9087ff07340e58251237e252411d80b70a9a115c1ff83bf025e542c15443c184a246fc05781fb005a02dc32d862b0782153483d43c18c5602bca00894905aa09448df81fb005a08ec43280b707824bcca02817d2476565c3a082990cea0b123a0c299058a1a343d58c1a8783252414c8251237e08ec078868f058902be05783bf85ae05ac8a540af816e09449db89d1239a46fc4a4823b0cb61cac0579145051e25cc45840af816e09449db80af13a247348df89490476196c395816f117a00bcacd828f077e4b5422886b9078102be4e891cd04a246fc4a4823b016e02bc2a681cb0e82064c1df8882917b05ac0b788b1005e1a3c7a248b193a23f54162812101da518c0c683bf1af51cee29f873a8c93123ca4445d180da54021edc6490ed24a12018d31b006221f41ed40cd8ada0332018d31b0da21c7443e87f10ed231cc0ea96a117e62ba432383490e7222340188c9927062d0a018c6d103aa2fcc3238739111a277c574871d0ce61bdc2e88c9300622d0a223c44718a522ae5668127164d21f628186f90ed2496435b8a2110fa1ec244ac37f12e60a9243ec5030ed2496438b887d047e1b7c42384de90fb140c3b4871702b61a7c246848f12f2414444a4879980215ec5e548618c8e2b4439c48578a06182a404c8b311a215bc45e47f18ed22e42263d17703b246c42634003897e000a184cec106123a423e8c57f23751ece28180108f6302542d647a18f7e1004a7445ab812a16aa305c04f2529181e96d95fa8bd32234411888f1036212c250853f0c8e1b441db937b226a246c9e09371098a08b41fd860a8a5b15fc09a4229aa2e31749b58228850b196412886df059e46949c6935b27ae14b40fc887c8453181c53582291706316c14292ff159e17a462c835d2d862ca22f4d51718ba47dc142d51718ba181c5358285055e1e82142d51718ba17a444782850f434c6c62c428590ae1f2ca8b8c5d04522e0c594834d18b6181c53596c3159e275462a85e518ae57bc1028285017a301a2f4cc5b2a2e31743038229170626ac2f489d518aa4c0c2958a1317ae02dc4a489f127f619d49f045e98bd22b3c6d093da8c0f181c62d8229170608e462e825710c254e23bdce6b1b51181e594823918ba181c0938ace847308a45c18239132a316a11cc22917060dd43bd816f0472296462b477b84521ecc5c142398c0e2b3c1a48da116520d6433e822917060dd412b85e90de255f410282390e65181e1148b83059e559462e92fb2a7108a611487a118b508a6594860718ba08a456789230ef51e866038229159e181c62e96352a69181e3038c3f0aee301a303c7d116520d9416687b1065a181c3ac87a118b51f461148acf068a236462d47b184522b3c0b08163143a31223d0c229159e485444990570ef7046462a46078dea0c9cb534229aa5608a462c83430c0e0b2c9b58c5b27ba221c24b8d93258629aa114d51f18b60b6c6d0867f06860b2c2f49417111a221c44987d9092e20046c98b29069e0c5c8b19327276a0ba411483948c0f545c62e875d0c0d08a611480d9056a1f449e246078ef6316c3038c588ef7456462481630bd20d4c2b9937718ba485444994170eb2316a303c34305960b6c2f48da127ba224c400835325da067c8b18b288c0b1be430f44b78d9e5b921b9c34512990a2643085490c4a22aa0f7c0cd17ca0a243b280cd17ca150c14440cd851207445f381ef0e5a1ab406641ef977e0a244b589ff11a907462bd8bbe824f0dcc376871d0da60b241a483170ef61ec482b87330e6a181430391cf1bbe226c44f81270fb21f8c43c8801276a0ba450f9163045207440f784b70f424ffa3d8c3730dda223444987e310024d940d291628ef70c5c1a486d3227e0e5430294450ff50f4e0fe85aa86e304d408383d285132f74144856717cd0a261b886df05122f943ac92d885130a245b08371068a04645ef8b0d1162415a144c3712b5a0a24527437197ba0dc45f28aaf06922c3418b93510ff61dd43d846a58a56454a1b8c77b17b90a2698d8bdd26d62f941b88289155d0dc65f182af06924f74449880106ba5602144c2790e5a033414482790e5a03345ee896b1426156c5ed4289a5f6154a066c0cd17c9051e3f687750d4a364a066cb61068a293c122896912d6259458682cd22e21fc490a84970f96209c44f87f911ba2f7c8fa8be714162f8c15786650c7e1f741b88f23051240dc3448319028e033440448dd961a293caaa8b6091b31d649ad48d58ae22f6a458c887092e4a04527867d11625bec5ee48b191622f6c29894329163221c24b9281149e224c40086f526a20c5c55786df062a1c9c4b583690f9216345f180110e291ec69d98bce8ef71b6c3bd915117b51dee2ab8bbe8d47064c0c894dd0ef2048a2f9c1f910fd110e16885f2886f35e4845430385961b4c1a3915b0605094e1298e3287ab110c21b846a86973e14146c1a52009029e2a2834b03fa140c3bd8011051a16542cb84f50a564c94351854d07aa)))) (q (q (ReplayFast.packedGroup 6 0x15ac4c386eb0ed25bca375c9810fca260c37586d10cc218fc97a8e1d12691f962a2804d009e182caa485a512be260429f8cc88ad7014c4cf804f0ad6542c4c1455f933e157c2ac898329f6261a3e8c7650fa21f943ac899e8fcb1d642b289fa8beb1bdc2fa47d18eca1f923e2c98b0f8a262cb7894fb0ab2261a3e2c053009e13ac2af89828f6b02744e0447780a601340278476877319fc033806b04f20abc1dc478f8c8e5a6ca0747899d5206a40d28e848b0715ecb6d426b8c2e09aa108c211213e160c7f247338b122c1a379d6910e691b8e9bb8a2a863f0cac8b8831e844b089416246b38dbe26f422941f7804a26f450081f68bcb179441f88e08c73165c04a45d18a4a148c31586bf0e9d13ee3e2941881d709842e8834309f62b742bb80ea89f717441a185d92c26098427d87470a8a58e404e8ad48bb309842b280ea8ba309845bd85d904c213ec3a385d1013a2e2a2e8cb7b0a8a58e42bb8b9489f713ec130c5d1068a0d243a38a9d0c721594b0985452c720274130463986920d145508577153917662b296128ba313ec1a48345153a13ec2bd8aa889f713ec56384fb0af610f227dc343177615ec07544d9849a0aeca9793bb245112d65549742887b2aa457d43f18d1e37da1f5c77903290f160db81b11ef50f066878dbf10590e7e07381ce86133f7c762819b1f6d0b869dd818c82571bcc63a40d98fa2138c99240afa1be1cca055c647153d02a6082931e80bf017c76d408d809e0b8a02fc0ab068a02ac054805f1d6a02340c28e7502f60144760804f1d2211f475c8201271a02dc4a389312dce24e2055c05f1d6a02340c28e75009e3a4405481890dc60144760802100da11f475c8201016e281c1e289771dce0edc4dc40a980be3ad404681851cea04ac76980511d82013c748806908fa236c75c408d81561fbc717805f1d6a02ac0c38ef3015e3b9c21481791d3a02340958ed300a23b0416d82f101523ae2057c05f1d6a02ac0bc8e9d011a38bc0958ed300a23b04010806d015e0b6c1788eb90786108405440af8fde02ae0958ed300a23b040278e9100d239d423e8eb90156236c010806d078e39d40278e9100a23b0423e8eb902563b4c176934a8157017c75a80af05b602aa057c04f1d220144760847d1d72338494140ab80a63bac77383eb009e3a4409c8e2f000e1e643cf87a3101a1e3c40a80af01563bc426984bf09f502ae2d180531dd60fac0288ec12de23bd426585e3073d017e0278e910276017c0558eb9250603647178d8319c2014c77580511d82001477a822707e2220421085d081b302ac75c8265072203f2055c0ab1cea017c3f740ab80a23b04027847d1d21017e0288ec1009e3a440558e7500be360c06c80fd04ca11f475c405f85b6013c74880ab1cea001c3cf80350276014c77580511d82017c77a40ab85b6013c748813b02563b4c0298eeb00a23b04010806d05e23ae418482e11c5e4e5c11087b507d61e34773953b01550b8602781c105c10c260e0804f1b060b860bf85d6825701440278e9106120f04170843d025639d221ec43d009e3a440bc81b11d3910f621e8eb485c312d473a82e11db512d616d87ee887b0e3c76d43c180a63bac02784d71d210ee616280fc82574e1c09540fd87823fac07e8cfd07823fac07e86b31ee104de09b91f882974b7423c411b82ae236a07ec7791e3200d40a780fd1b7a353c0028ecd0f123694a1080c901ce12e484e8e5520e2050c0a58fbb02fa4294185811b0f19052e07e8d4f0f123b340738e5502961e3452f414b8ef23c646de80fd1b4a12e483881430f12053ca10909d0192353c00280350237136485340fd896a3dc408d83b92142051478c80fd02964b6c83843b9823612d47b88503029a512c78c814320e1046e21e811b214212d47b883b927de3eea1dcc4b51ee2046c85083b909c2425c26585a3213a18e4852857d036a3b3403093bb1ca90ee625a8f710f2e3eeca288023036a590c766411b8236176478c411b887a046c31c90a509ea12d47b8857d0b52429c1fe83b90996459c96e8fba8773429c1fe8639214a12d47b8857d0f2e3eec8b384cd212e1004a939450823718e485284bd20e20ee408d82e121010ee68388639214a12f42be87a3102a0ee48534639896a3dc42a683c11fd616742cc817d0312061c84e90a11f76395478c90810112051431c879f0f461e3c40a94a72122541440390968c7336f459f890b05ca41c431c903a896b10f425a86b3888a06ec76645d98bb21de47b845d987823fac0bc84b583623eea21ecfeb07830f040d28f7087830f040e0847887834b740cf8fba826f5374951858c815f34dc6998d371a6101fe0579401077e0f0443283ff05aa252403f8b3b06ea04bc2788fd50eba481203fc0af04a246fc0fd81d92802196c012894923f60f041df84b507fe220c35980b700fe05f4694843d116235cc21085d9026e38dc8c588bc8bb302bc12891bf03f60764a00865b004a25248fd83c1077e12d41ff88830d6602dc03f817d1a5222c42ec8d73084223546848e372b7a3454055878d09b2109246ad2d7129122f62128881044e3502359c949016e10e40cb93b12e6e1acc910407f832e105403f921a9163219405783ff05aa22c44a488bd038e306a45ec375263638a2458c0af004a25248fd8d56910750044a48251237e) (ReplayFast.packedGroup 6 0x20e00d898480db006c38d406980361aea033c01b12fd017e00d886e805f006c01740538036020a028c5892131013e2c39102809b006c33a89f080431ccc7f1401f834a3a9a00ec63d2369006e106801d0042006c026804f06da014c4d189cd00a2007c2ce88a702ee14fca9181d080a7013400d801d0042014c02784eb0b46003a028c04d009e169c007401f809a013c007401d803a007c2a8801b2a3e126a00fd153003b006c02f801d13ea006c0348a152842014200ec01f003a019c47581271231019e034801b2842019c00e80210e8e013402781270bae01443b5845b1241019e034801b2842007c00e80210e8e013402785d700a21dac22d88f480a30084028804d009e11dc0e38d190bc63d2c74f81ad1f45017e033805300da023200fc05f04fa007c00e801b00ce01b41a68c6d0556126200fc27d003e006c3ca91fd00ce01b43478498803f09f402f801d0e8e01440268a5700be007400f895320d20a1a00fc3110dda0b3400f88cd117e230429d88b6803f09149dc8345003d0c462b3891884fb017c00e87470036014402682430c5a09346368379003e0c4448488a9068a43748298ed51ca609f48394311803a1bb402f82430c5a093400f8c6d20d20a1c1a282cd237a4ee433388c6850f00741aa8541272204644a3401f98da014c0288953119a24a416686ed23ea4ee444e889b0f961f8c08785f1003d043e3378287071a0c4202fc021003a1d1c9a4402186da017c087802102e61ef2010c021021e017c1aac94312a500860878161003a006c033806d06aa00841e39377242a227c8f783b908b612621e3c01d0ace23aa1dcc01d0ace27a21b6c6a500bd0086010810f003601a4026804f068a50846824021821e017c29593d713ea008403689630f7a4f4c08c83c6821f006c026804f021e182c2d185a105c5043e087801c83a3007442b81d0841b0074265810e82ef270c2ba89cc80bf013402781771992017c027801d00a60db4275857904190db6027804d1992007400d85950ae6159c4e9420d803a15cc4e14177803a006c029804f2e6e13ac087405f8036019c03685450a8e124a00ec01d0abe05dc02f89fb003601a4026804f0e92277ca7d89cf2de2270427b942105f905de00d805f02ee27ec033806d133e124c3d494fb0a8e0db20bbc06700a601b450d808d8cda126202fc01d00be05da035c17f2c95017e3af801d803a023498d805f00ce01ac10682c5003601b44a48494841b0dd4106405f80be150c42b89970aee273202fc01b26364cec2318053009e0ee495f84650022017c1a28909127a04a47ca84cd1f39017e026805f00a60144027905521d63e1487a84d3139224f448989a30cbe178c0d682cd0dc20dca232c94f068a11921dcd33b00a20ee450789251192253c103834520a90ee61dc88a9115a0d3c1a2837721b91196026804f2bb10fce2a285d0811b0fcc026808c87e7007400d85a30c16273c029804f07e613342688f9488b7014c028966287e7013402f801d0036013c2d181bb1f390db64e089fb00a6273cb7883cf09ee448200ec01b00ce01b400e849901f719d4960401d93f61ea400d806700da1264249899f009a017c05e85c111a1006e03480670aba006c07d801d0ad6267a00ec0fb003a116c4c385591315007600d80fb08ca007407d856712d9007607d855d0f8a00741dc845b0c8219840298051131622cc2389063223e0db4156868910d244f4a2c890e86db1984028804d1fa60a844c7834d23de178ca0840fb8aba006c2fa855d0b7e013402980fb07e6257a07dc55d0f8a006c2df801d0fa20db407d802100da0f0c661810f0b5e05ec8d3436d877215142fa836d101117d6029804d0f990db62a2836d0bea1f921b6c5450a561bac4d386d106d91bae2b7852b0dd51f964eb856f131d1f463e8854f0a8a35c23e8cda900a601341f989968b7f157400d804d00a616fc3e6c3f3133d16fe98b80530aba01342b983f3130d15ae0e787cc803b00744c9401f803e233200dc7c50aba006c0348067009a013c0e782e288b7157400e401f942a081c494401ba67e006c8c796fa803b014c02683f2803716fc99d8051009e1f9400d820d2bce007400f898f197e260a00fc04d009e15ac05e96750fa10076029804f118e22e445983cf02523e2200dc7e526760dd43f78a0f1192081c00e801b003e008422d96f28fdf0dd41dc8053009a0fcc45947e5924a1f941ba83b911511f962df820d11524cec4908053009a243c05e856b1dbe0f3caf387d08b7f0d3499f420d841a1ffc2df47d19226081c4e4456b80a60144026856a8f8b1574029804d07e64c6c4cf87c52636267c43e810e88b7013402f805300a2418422d90628f9b0134029902300be013c68681a108b63e523dac53f04511bae48789810da2216a2b5cebd20b2116c82d42ab80a2013433b82aa8abf1d7c3da455d8aba1d7c2ae8177809a013c2af898b0f9a003c0bb893502e6156c4c34177809e0134007898b003a006c19381772dea15844c1455f8aba15c42b289d32dea15dc4e2455d8ad61f442ae855f0dd6155c4fd46eb8aba1f442b7855e8aeb14d44d1455d8fa2157c2ba855d0ac6277a2aed4fb0ac615744e745758fa2157c2b589fb13a653ec2ba89c488cb151c232456b8fa2157c2bd87b48abf007400d801f0042267c4cb855f1316)) (q (ReplayFast.packedGroup 6 0xd2439c888f109617340f382850a6e0d2439c888718d2193c14285370a1e111c128955904ea0aec44b95d3030605ec408900083db07b402c8bff0a1e08e40188c008473547c5ff41ed80b21b6a05fc289180101662508411122e074c36b853300b244d4422884d09f20fe42c2882b106a568c04480bf106207c40f640bf81ae02fa0e9c5c5156e2b5c208853315ee074c48b913500b2035c422884d106a20acad1891b03e202249bc8b3e83a72adc11c857d15ae12842e28af70a660edc0e988291072246c26281f12b460ff459f87a3102a07b62b684fc83a72b5c3228533076e1044425881b26f610ac9b8822d01ae0fec0f6808b278e074a0f6cad7076e191440d9371082214cc21580d708c615f42e28af711fe240c2da861b09ce197422e8af908fe48dc0f6881f15f61e2c0f88825106a536430a41f1894214cc1db891b028a13120f6c1f10c961a5a0e9c1d303d908e63758af0841b08341794055a6362eda01dc239007601542b28b7a8a9f156c2b28b7284731d64961405580761ab49618759175100ee356854f26362e9c5ba82392bd614fc8ec888f1746206c36e803b076201522a7d2c30eba1ab42a7867d24720d3437a853d0842306424881c70ab615945b88b7916e62bfc42084a9153a2dbc36f856b143a57ac2fe913b11221ddc0be81810b263a1c78246598952593400d454f8ac21ab42bb8b7488931124524857b147d112651f84490ae2290a224c449148215dc51f4449947e1594522875f2d3d0cae30c832a85130a2432c84490a9e4dacb1a8b3a8e67093cae342878ab60052013c027004602b414346db8ab62fea357c6d50f5a131233cc46916150a269b582888a931754ade838d1a090a262a4828902262cea33ac2c90db2128439085b70de24cd435788370fce4d14ad14551abb6064a2a4d36b0226154436d86790cfe19d42a496d9191d1c6e081810d0319154636d871b0ab64dac32c855102262fea38dc6db0e36156c32c936b171a2eac04e87428e371b6c8ae876526d6156c3f982288db7456436d4209841220ba36dd15d0eca1d1c59d4679822619e4a8f86db26d64544656857319151c4e71a94208ddb161c2c28d148cf3547c33c46eb8aae2b2233cd36b0afa19d42a4855b0ace327233ac6590ef5192608181208bcb18b43a691a486df1bdc1b74285850a158e2f28563179d17962f28229072e19fc3af8503257e293415780fd290a39ec07683d28bcb15945de458f8ae200522b1c57717790a161428bd8872f0e5c5ea455d8ce6123434b4397850a4c6c5ec43518faa0db4a0f42858af62ef2112c5730029051e0e38353072e22d43fd4015844a00548a98c50802b01345c08b27002a314c4918b6b189604645664015809a2e04593834f002a0a141a287270ec25a2c86e8377187a16347808129254a04d47c240158cf2313c0a3801514d1051e142804d17020d14112875f257e2c9c61e81291f0a13c43bc938b0321005631f804d17020d440a3935f0f8e21ac5668015040a0464af78c4b2a9a31321e7c63f068a0d444d882af028e1fec43583990b1e50620a3c345028d089633c8225050b158c1144225844a1d7c295804d17024c6c96188a1189d08962a78c50809b0134112936b18a5089602681130d35026e2ae82cf21920a14026cb27009a2f4404d82cf0aba43249c6816f13aa4bfc1df82510dea160491a83cf1ac6557c2f9859505f224347aa818102fe09d4327822501e2330c3c0875f038e08a21e7c09b059e157486486f50b020efc474938d02de29a46268617040e5574355802f187a0eac0948f69079e301204dcacd164e01fc1df8c510aba29a439583491d9222ac6278c530c9e19d42f2968b0ec2192461e8135013604a474080bd180917962a98bd70eba43e22aec5e5022626542ae45e598a217941a48acd2b5a19e63a88c528bcb17946298b2706b2159c114811318a21bac62586cf2a5a5b4443e8c4e8bcb2c9c1ac83750cfa56b4566831721522cdc3aa9179178a08a22b1c56518090136593856300fe4bfc4ea804d06ea312c6278a690bca313433c849a8ac70ffc2aec56318a515462a8874487ff15741ff42938da6191c14946eb823222aa2b1c2290ac6301234dc5670451166e0a9869a8b2f166c2cf859707a51b86033852e8d67040c90f401b80361aca0fbc01b03ed18e600d863887ff006c1ff45ab803616aa142c01b050901fe00d807e87a7006c1e946bb80361ec224ec01b0939094e00d82528d57006c43f41fd803607f204ac01b012917ce00d85f2814f006c05343a580360e92352c01b0d55002600d80088d1f006c389468180363d1a13fc01b04fd02c600d80b08ca7006c777460b8036467a2fac01b1c8117c600d89ea8baf006c50045d3803623b22e8c01b1c790af600d82bc8b83006c61842b780360ada2dfc01b2af1165600d8d4a8b13006c68145758036254203ac01b00e915ae00d86808abf006c2e943bd80360ef22aec01b1411150e00d8a0489d7006c46940e38036038a268c01b13ed126e00d89f0892b006c3e444778036194a232c01b13c1027e00d809e88b7006c4ee43c78036276a1ddc01b13b10ee600d89ca86db006c4db4073803601ca1aac01b27290c4600d83ba8557006c49d4287803626ca13ec01b1359083600d89a883a3006c4d0417780362642046c01b1311) (q (ReplayFast.packedGroup 6 0x1b7c38741478686051a173c7231d650b96394865883ef00b40fb42dd8a7e1e3a001c145000509863968260846b08d4263428d8e563cca141c59f0c7109de24d807e849347b434e423b81d23d22009ccb70026327a11cc64d089908ce32d80671c8a4bca107c0a9041d087e35c8eaa841f0cec16b931e841338ac0dd8e3883d73e3c0d88fc682970f147df81bd1e79050e0de81bf1d0104ce0978133095a041c31340638ab25b52015c06300563e14aec81b1088a3f0a08bc02b1f0a0a3401594f32bb103ce0318179005607ac7c2406380560d2a030c70b01b100ae01590052c2206ac0cf90dd1f86088c0a5402b8ef200ac87a8f2d028a018c87883f90b0a082426584fd105e1e2c0308fc302f611140be8e611db60c2c87c4061a1ea3cb40a284cb21e20fe42c284fd105e1e2c0b08061031203cc73040619e5a3f0c87a806121f1018e005814f00c6453c7e14063805643d4104859d21f201843bc8f2c80c305848d384bd022d012e1588e8880574c9401585a321e216642be814f0996140427090eb07da1164025806901fa037403080e712f2415487d86830bc611fc8f583d6809700ac2be85990b4643c426584e121d6018402590dd02f606dc7e1404ba1621384875802b0a02132c2cc90f90b4643c42be814f0ef23cb40a1806102f60d540258fc280c343e40308e608097087c03c87791e5a00d422c87b900c24394730804b01ba03448408dc11db5012e1f6804b0ee6421c4068421073a57a2015d7370412138487590f108b20fb402584dd09c6132c6f191bb01b21de401581071e5a33dc07e80dd1b9a439413b87f5006a1c2c73f90b10286018a104c14f02621e5c7e180232c8658220f8c1fd0b5907b6034817b04d907ae0d88fc283d3169c40941d383a6005429f8c9683a714cc29b8c6480db08ec036408f811e0d9a0b3c26709d655fa0b2c4092799045e2898014822708dc03640f99ef606ec76a40cb819606d40d88e8281973a5c0dd8f3e817f1bd408640b5856e093432d8d4504de02d40ff80528083010463040ab8b020dea052c4b1005d028e15d824d2c9d016625a843c8027016400982dc8117156c5d540598b8a010457b80590c863b6202cc2892b4d01060eb8013171a2b5c1a3864305961b5c0b1930a802701fc43d8571051230ec00988c503a6128429980412b4605848a586c1058e1ae436b83b700b2022c26284f5099219c42e295fb0e1e25143d296d711ce492c17284cf079602ac2f490e10b3e27e2045c251051214cc1db86450822128436b85b50e4220a441288231096206c94f8835111a4dec9b8861d0c9e568c0f380a302c209b48a5914528020b1c3608787235217bc04585f70de22d6a045d5eb1971004e46281d30512004c5dd805912aa25640444041876e1b5c2e28839106e20ec425882311224dec26482e510c1004e02c81d30dae143c00985c70082221c0458bd9051230040ea83470e71022e0208887104a205c02c80130b92074c0f585c7006e0b2c36b85c50822044c0eb84a10a664dc448d81f1098a10ac06b82e507fa02fc3be878b29b20294045951c817f0a245134041817e26fc0e980590026010424b85c903d2171c01b82cb0dae17142da872101f2032c3c384a5094e145428881d708220b2c1a381130662223c124881b0ee210ac219878d01ae0292065c9bf082220d435381d70a6e044c28b888f02ca059c40d842b08660fec06b80cb29b103e605f89bf03a601640098041082220d42e481e90b8e00dc16586d70b8a16d439084a303ae1e1c29b811309aa145c44783a102ca059c40d8771085610cc3c680f381ae5362065c78d10061dc41d084590bc20f5a05fc1d300b2004cac7804185122f642e382388027074c28780f30c1a004c5ec828900823002009c0bf106a03cc12382490c3218340e982cb0dae171406589bf1376075c29b83470226223c446884b0fb2173c17582e70766050c00980f781f203dc28b40138026537a065c5b50e4212841db8533019624449bd89150f0e1abc42684cf103a20ac21581f101ae08247a040f383a6171407984a1050a045c44381ec822f03cc25082850c8a10444dd89bf094e12940e982cb00b21b5c2da8721092e218c0eb8537068e1bbc39c8331111a059c3ec891f05d608cc0a181170f321ebc3b687850bbe0c14141820e81e7074c16586d70b6a1c8405f80f30f0d02fe0e985c5108a221c05f937b03db075c089c537068e218205fcbd9017e0b2c1a3925e81e7074c07988350dce01642da87210822191443185dd022652740ebc28918d5044e32287210b6a1044431865d03a620d416586d70b8a14dc1a388610a2e1f6c447888d02ca059c42587d926f6173c17582e7137e319c1d98143022e17bc3cc820503ae1db2079c50f17b20a2460086430083075402040ab8a66191439c80ab111e22340b0881b104603ca044c533076e191420886d706921ce4055888f111a212c40d882326f610cc9e081f103d602241fd80d7248d016602c8bd903da18f40e986d70226221c14496151801044e02c81d303da044c2098bcc82272f642238b6d08ba300408986da88bb20d430a816104a20cf41a68b15033e2102223cbd90c7a0a2411ccc010a6a010202cc05903da074c1448c6b0c7a1b5c29b965d111e209cafb8c0e83db074c36b81ed050a19141448c6b0a6e) (ReplayFast.packedGroup 6 0x5c0449f91a512e60a94960837e80d70b3c0ac806b054215d2035c06b059e1c1417c8701127e1bd497f9701067e25cc1bf950d054901ae36f806b0d2a01d2035c2cf2296094403542a1847e27f2149c047006a4ad2139c76901a21c5a0fec0cb037a06fc0db8e76819b196c20a4097a7760a82020c25104e60cfc35c8003271a1b0416b86cb0a8607f41a680e7263e0a244a482f52aae5564a7e8655012e056c8bc94ed0bde0334276870f0ebe0102066d4fd0b4a5cdc281874f0d422f840d88d3c812f09cc128833f00061ae436080e7043e0cd438a404192961a8406680410cc22cd4149809680833c3cb828040866b169489742f584a209cc19f938d051a0bd410f43258a6a14dc14242f584e64e34128833f051a1ae4360947904a209cc19f938d051a000c35c86c101ce073c2d28714851b056c46d427382f6000a0fec00302f645120e9cf2118e9000e001817182e6150a001c003011205c20d2c599014d05c659d8503055100fe2cb876a8007022412886e504da000c17a833f02e62cec001872b0dca09b417a803f04a20cfc0be81a50b521af4547858902de0efc0ad8d45246a102c1d5802f03f20c9201fc2510dca09b400182f5067e0694b258d45051a0f4c0b987251ba9000e128964b034a00fc00183d301120a343b58478807f57ec988400380064e340bc8900800707f4128826d0dca37dc6a2964b02e2165c00180891d760d340d282730c760a3470e8e4b0602453419a8ad107ae02e401f842703a60e348f843d7a3e615cc57143358ae62b9a001c2510dca3514b2581fd02e2165c0d28089051a38741df81cb082637dc13683011c96165c0bc84452cd60cd4001834907ad0cd62cb833507af5c8443c803f0ae61dba19ac3491c9e0f5c1424003a15a3974001907c83fb05c40d2825104965c742d44171834a0224128964b1a8a0a34372826d0ed6092c19f817302f205f44808e4b17ae05c20d2c08904a2592c14681a503fa1c5c2d3876a83fb09b437282511a8a592c0d281fd01120bd419f8173055107f6077825103fa2a3c17a815b0672014c34c93e283fb1be46f6871709d2169c79341a581120944b25828d066a37b438b81a50df2160427691af0ed607f40cb41a5866a094438b80892c960a340d2876a87cf1bdc8bb41a584a20cd4afd833f1bf637b4b2581fd0a420a346a2808909e206944a580cd0a7e0f5e29b8014866b0944b258d450dca09b439582f5067e0cd41eb863125c6065a1ebc5ad09210cd612886e504da0bd419f964b1a8a0a340fe8432828b06040b786ab0ba503360a280cd17e504ae21985d281131bd4044412381521de40cb40899bee09b48ff942d0e9e02248a687090e561b9414682511a8a592c1eb83350d7a2a3c25c870d0ebe0cfc0b9812b17ae048a095c25104da1b946fb828d1a8a0f5c19a833f01122a3c095874f0ebe10cc0cb420381ea1202095c2f125c9048e0b9872b22f21cc4589817d02f201ecada960f256648d40918dd3025502266fb826d23fe50b48a68088800708bc1c68f2b21e6000c87641a587ca0694ad883931ef102266fb874f0ebe094413686e5051a35141eb8335067e0224480877908661d3c3af890123fe05cc0bc8bd725a63322044cdf70e9e1d7c128826d0dca0a346a2964b07ae0cd419f91ff285a079c395843d015205e4a2e8b131b4a05cc0be8d73040600b45eb8e4b1b8a113479c83e708be048c1f68089088e2fd2226c75f17ae2c4c6da870708c2117c0448de9088e2b045fa8e62888f111c55a8abf157221dc55544479cc60d2436b8a8716b2210c619408998162f2461b8ac5185630740448a6282572c7c095443d9bee094413686e5051a35141eb83350e9e1d7c128833f23fe10cc70081970ef22f5caf6807725be3322219c1730aa50cd619a82d7059e4f3c03e84331b4a5ad2219c74f0506104e090819487af588c988415782ae57b21e2cf9f20625be40d18223221d013e02791c720190ece2818599014e15143d9894a873b07f42d9427583de15dc5e64171ac42330c14241458af207ba091d12509b63e5c88e80391e69034698d80d10ed20f5c0ad871f10fa4b5c34f96690b3a0eca068c76907ae056c38f887d0dbe0c84452938b078e1a7c75683c50a8a05c4293938912c20dfc0bd83a104ea0f5c0ad823f078e01a41f48123073a492c16d92ff00ba3cbc7719105221a41748848e65028a03441138cb487db3cac8798f8321d2393c01c43d78ed21aea13ac0471aa1048e1d0876910fa055c13a85b1091e12342eb8095029a0484af6802302461da446180c284eb1da40ab818507ae1a7c1fa92d705e209d21ebc1570ed249141e342758c9e09d21d7c40b0b1105c63b4869f047e0fd47568677057e023404185890e3e492c293897502e205e4658957c87430ebc3b483d72a8a0ebc295876907410f5e1d7850b0a1217021e2c87d05510ebe3b4852b075e16b21dacf871dba068480343af8ed21c5c1d7931b091a1da438f852b10fa01a4b3483b38a420aa21d7c52b12b90e862d785090a1621f424783c726361704154850b0ed25c04b3482810a1214843658e9b047a25e40f284d0873b1da481f43679d3614a21aac28918e10d2e29f8014868f17dc3c9433b82f214a2198d00d1ea6134c804430b876e0ed49d0400380064382182c4af075d08ce05b823285d7))))) (q (q (q (ReplayFast.packedGroup 6 0xbec6228acb16fe2dac59240578512011429291a70e0618ac291813903b217bc89984b125c61b2cab4823d02e203ac38683150ebe211c3d38ac31c96393c6228acb0452051c5bf4045800205c438187090e1a015c14480eb007e08f4423874d00d2165c11e8729008a1cc4a5d8dfb00464b8c0c64045851208f4423858b074a03ac3948045004614a4133812d04a600bc6a28cbd03b2124491a95ef12ae1e9c0f78cd919f2338c34181d2808b37ec9d8804480d306249dd8d0480af0a24000803f02e203ac39496250d92052a022c11b0319000604987690eba1c34022800102e639a419e89732a11000692592d70d1a000403481510a86106c28e851f04e2174a022c0930eba1ca438187090e1a0114081810d0afe0a24075924b00ae01a4b418d9480af0a24258802901d6492c33f8dcf00ae149c060837900ba435486d90d71ef63c941fc80dd046239bc0238035273e171468090410a8e0f2a060c7290b19011604983e305120404075924b01261d7439487030e121c341bc805d21aa436c86b83f9020e41cc06e8231008a0b6435e861f0e7e3dec023813f2a1219fc3398f43244e414c86985e30a961802022c02521b641cc11890d501ba435c1fc924b166e19fc327950904de07d433980c1051a046c8bb9749008a0504792827b0701041e144875d06f203ac386805d21ae024c86a810124962cdc39492d70d1a1a4c305806902a211ac7928ff91ef613ac07a85911a4650ac92790d08203041c1278100820f0a240498e6925ae0544925806901d61d7439487030e12043408383791b29041e31b8625051e3652080c72905b21af4257825281270a24348868b05c2024c27f80ea81271da438680930eba39c42e987090e061ca439f86910d160b84235924b020e10bc1bd8f7b02021af428d826882030dec217872903c60b64080810b026e3efc0d68ed4820f1da4049875d1ce21c2438187290e7e1a4434582e108d6170c12e825b06fe05d401784af0d7a0cdc6ca4093966e1a44394868b05c211ac92587690eba1c2430281e308460fcc049953109fe10bc16c837b1daa042c08386fe8847108c24943f39ce22cdc1f9849288470a24254931501d50fce0f184a9262a040616c810102160632170d24b0ed2105c59b849284d309a40e4877905c10a6e9dd829b1bed0eb62b28567164504e61d684b1027109fe21185030ebe4bdc37e81cb04fe0fca22cc17b1bed108e3af962c87d737dc07683ea87e721d42d443d98dfa0f0e3af96a6855716b42ba85ae82631d7c0b983f282431514ab0838b0e8e1ca4090859b0a12169438685a1078638741bd8361039204c466483c107b215e421181ee82634eec9638d27111215e425981ee82431d1c1c584d10a8a00a40988121004a590c155845906c2032c29186cb2c7e0dea22cc289004a590c1b0874702e603ac1bd80f88557134401281212c860e2c014813106c21d1c70e82d105560f4e0fc890c85570dec06541218716134401481310a8a0f4c0908e1d05561d2c29242abaac21164a868cc905fa0d843a3811907920aaa22cc029004a4eec007955d02fe33ba090c28907a60e2c26880290262151409093bb1c3a1162090c0292d2604840cb445981d63412155c37b04120f642bc8782826304c4a2882aa87130a241c48caf0ac2321a1c4c28925210e1e0b7914a857f05443074051886610ba010c0210b0e01420d3c387034e0afc1c4839320e511361ad8b64888f2cdc8bc4445970e26ba21ec5190ad510ce1a98a3506b200ec57e442f86b20d8470c44278d7a466a209c53d0a760e5a205d001072642b21a3c6e9068d00762fb9135284a007213ec27d1e9e3a8c0dc8fee87eb0d0c0b1835316a90f861f085ff202e12f478143c78b06307c2b98c3a804700a4011810d00bd0cfe76385ca84ff1d7c902862d0dfa16640e5817d067e09fc35c8132835f350c96985d4834706bc0dc81a31f723b2c2228fe682b30f1c0ac43eb8cfa11ea091c12307d50f862ff84bb09863c1a1ecd00703523b721c5c61110fa0e2a1ebc0e1088a1f0a1e3c6110cfe0e2e2a29549234e02a49f788f3229d0e1629b83f686b700ec22442f98dfa558417242f5a17a196c05b846505af1ccc2df427b84f60f8215fc315071e0e1a155d69307a5069e1c395a1070a0e2c833419d834e067474a427d9aaa06841ad425f813a0a1211bd4dd2a0e000a05dc2370175084e33d8eff229a0f64109802e83ef18a431a41d19742155c5be4139883a00ba08fc11f03a22d1208fc11f16a204e498d8b52823f07445a2811f16a61d7c3d992c30d7628e40e682af1cf603f20e8c5651639056600886ba827321f42bc8b32823f15ec58e40fb82720a4a046c08d00d61a7a046c2cf229603ec0ac811f02e6060416782a100d60fd48d2837f057e02342aa411fa8761be4155811f03a2141415e837e82b30b3c8bf8851059e45fc0ac825f2349074637c82ea82b30b3c8cd92dd04460b8a067c0cf085d051695180e50b860312095c179121a08f48cd406b80d601d6191811f120101ae03a832100d61c5c3ae82cf04e6020403c81f7261224040bc814480eb01ac16786df0e5604ac37c81d104fa181422984ab0ba21cac0b786f900ea1c3a095d31b078e1744a8f806b059e5084095930880eb107c361406b859e01ac8cd917f02be002411e8a3d0e1a) (ReplayFast.packedGroup 6 0x3b84121861901662fca088c15700d62e841a2802a81e7055c0358ba1068a03ca035c03115d256340188ae9022201ac1f1411180622ba49be8c9d13aa044c0888bf2822709dc14c89488223324c00a815723b23082018c15700620d24079c02b1e1e111a018c01502ae0b6c0188b3a81af0b24a2340b38c9e509c94f8c9280db055c5d083452b363b8202dc05b1d9e3e6a02dcecf09ae4482028c051039a368a028c185225e14242d2815500a21adc36286bf0c92175c74d4051a25e05e42d280510742016c1f592c080b7166429182a880a344bc2cc81790a4614242d285a302aa02cc03680510fd61a82028c0112586016c9c4845f00a101b689785a30b321694284806d02260db40a680f31cda3e7c8949131208e419486680d7027a0fec67240b38b821a7a050c47b17f61ed412d4093984a15dc63a4051983a013e2b68c14803f15dc2b88c6e803706ec00f401984ae4c02000c05100020c8439487030e121c34027875d022210f401192fb02421cfc00c86cb0a3607243a6801b01260bc4131818c812759848bf401b8e521d34a5d86c70142464caae40198e121c0c00087290e1a02cc02780510eba044421e80230a8e048439f92fb06460b6c35e82f30d6a14a4b2682d10306006c00c826d247246a41118377056e0fa47138d2901261bb417e40939ae636c40a0822905fa342c21284bf0f12541404984c1196a0a4c2668e3a8127024c7e741218c0a181c2c5411186420c8c97d845b0176500c12781f92aba45fc08881930476483a088c17f2326006491c404f8166014400087030e1a013cab082e50ba5013e38680010166014439487030e1210f4011804f0c0a181c9d6404fa5f6111c394843d0b1a01741bf873f02220bcc294818304da11fc02789ae8223146c0e440cb86f618bc1bf40bb88b6500c0fc93d922fe3d5429240a58e52029400d40b3800202cc3868051012a02ec1788f5527b2149205dd56108b60094014831281671c3400080510ed20c8405982c501e216aa059c0b30e1a014404a845a8167000415c81190e121c0c394838b0e7e1c3402880950ed21d7c01680252aba006c97d80bb05220a542de923501661b1c2178cc9076a0824090842904e902ce28f800e80a3032c381800100a215ac20b855f2b32147c25884a9083a10f439483230e12183c08892272266084c7008377016504462d383210e1a0eba065c703000201442b58139083a590c21e862b0c6e188c191839f243639c47008dcf088e48e41bb81df1be5017e22b847715590146000805f00a20c8c190940307a61492028c7090e060004191802d0e52009400d80290c1e167c28d818724361cc4a9194010b2a33bc0ed8051019604441bd405f80020c8c22d859f073e1cc40be812d00bd02861bb805f04b20282028c001069a4ccc028428985120f1a1d9c289076500fe144803e89470a2447e40138512004a24dc28911ed1246144970480ab0a2402a405985120162075c28901d5123e14485d8891b0a243b744818512252a23fc2891ca511ee1448e3088f30a24b20446185121eea021c28900850c36144830c88bb0a245eb444785121daa211c28919450fe61448cb687e70a245a043ed85122a021efc28915210e961448a7687030a245bd43798512305a19ec289158d0cde1448caa85f70a2464642e1851227ca16cc28913dd0afe1448b94851f0a245cf428d8512325a13dc28914e109c61448b4a84d30a24577425d8512329a12dc289195d08f61448b20844f0a245ae420385122ea20fdc28918ed07d61448bf883db0a2461341e585122a220f1c289186507761448c8683b30a245dd41d3851232e20d6c2891905068e1448c3682eb0a2461d415b8512307a0abc289193d05461448c9a82970a2457d414785122b7209bc28915cd046e144855282170a245e5410785122fc2081c289192104061448a8c81bb0a2461640c185123032059d20f00ba031c0654093844e08b475b81a11ec501a684481a31edd01161448a0c80030114000875f00d2056c90d839f04d901a614480692ac21c2438187290d6600043af804502e203ac3868e110452393c92585da80d30a2438487030e5200043af817101d601a4254851b0e7e111c15140698e1205c4000875f166e45e4144964d166e1ca4075806925ba030c6824069857e0a8a02bc729095e365a000c2890e121c0c39486b3000200fc3b5804500ae06440ad85230a4a1344365863729da079202bd24b008a07b41448157000200fc0cb8289000200fc022817101d61ca438187090e1a05fc02b86bd0c3e12bc36485db1c9e10bc1bd90d721b63c947bd83fd0405015e144870d02e203ac39487090e06043430393bb0bf610bc8e240458512000402b803f008a077422d40458512011400080570ed600fc38187290e1204340b880eb0e1a1af430f84af25c61b24925842f06f60f7c86b90d91e4a12f403440578e061ca43848045021a05c402b851b299e1af202bc7030e521c24022810d25c60a24384870d008a1d7c0b880eb0e521c0cab0845b142e077435e861f0a3e1b2456180571ce2056c8bc839f1bea01ec91d83df1c9e0fb43d38563045214f46224057832e02cc9628d04808b011438191a70a461494ab484b1027218ac97181d90bde44cc02b81fb051200043b5817101d61ca43868e4b1c9e1b24034c2890f4e)) (q (ReplayFast.packedGroup 6 0x4c145c44047805a011c02a80a7025a0da405f817d06f64c7c0f54055808e0154037403d8772196c05b803d0aa101be0168009017e0d1407e838d217243341be9595006d01561a280bf008e04b4016800900aa00dc1bd910e80ab0da417a821f0541011e096836900120a0c023812d017e0154141838f06d200b4004834500da00dc1bd900f0b4e4c7c7c681b11f8a36bc0bd8119079201ba02ac12d06d200b400480bf068a0154042803705060dec85a40858c9e02dc243854d05ad01560968369005a002405f83450b2e0dec85a8037008f0ee432d80b7007a1ccc2a885a70b7d00de0368325069500b605f842e801302fc21780bf025a0d14004802d008e04645d7803717563fec1c5809d00aa2e5a01bc345025a02fc004802d008e021408c8baf0c861b4429d940f111e223440d8823006e01b4b4e8b7c806f046439480b72b36151c98b93d3090a0fc41d889e3155a0f54afa96a3172e048c01b408582322ebc36f80510cda2eac4f193d316fa01b41db82dc808f00b43688009025a1b7c1a280471ff601b4323853f23e61504028c6730c9e1bdc3b482730aba0d443884047805a1b44004864f0e5204b436f8345008e01b4323853f23e61504339866d0dee414407984032dba489c00084530ad60da4168858d08d6094c11583dd2d8d011e32780b70a8e1ccc22d4037890a122c2fa884900a61704120402d817e0d145c6869b071615e45bf4009817e04b400481110e52088c19084b8801302fc1bd812d017e0d1410982230e520d247c78009006e442c09f8047023a0bc417790450dee046488885411dae0ff402894710c2e00b4ab883c900da43fc2e48bad170a047cb2f8bae80a344441789045023a557482f84eb0442178c19d80c9220240442eb80db0802441a023d10b027e1ca436f8f31006a001c07a879b008e0bb417986050dee44442a0917707fa417c2f1947f2202032444585d727a643fc200806d249e11cc88340478dbe23c48bf403786421b7c38281190d52444422982f31e620b4c1689045000e11f4116879f20be1edc7a1821503e61b842e4915721fd0026023812d017e0d141118349095212bc2588253010a0bc411d91bf208a0144af4806d023200dc80890ff2222214c09d822d0b9200245d68b85220e11d41854085895e1afc365850f22fe3cc40fc800701ea0c4405287991f8e02140b4423b8d7e0bac09642238dbe0da424a837b21720e3c808821f0c0a466c19d80511e25084e05f812d022300fc0008369092a0eea05fd31b017e04441a291c8829314ec298801482230d140a4811100d9077e1bb814082931d7c05f812d068a196c05b809f0e664814268874116f22e4c2b48b9c817f02fc231812d068a077c0368149042608a42348b6e8427027c3af854d240a088a0a4c12d068a077c03680bf08c6084c04f875f0a9a0524111c0110b51084e1a281df00da02fc2318213262e153a109d31704132e642b88b7483bf02fc1a2836b0223050401d8376817f04b41a2811100da0ee476b8345022201b4096863f03be02fc22482af283221b4435880b0eea503cb2e852b041202dc32d83b901fa51dc6fd875f03ce1154b3b8ba28413196c05b83b90cfe4f7c7ea841527c2119404f875f02922a3c0088716817f196c05b87330e4e1b7caca867d0dc20ae408e82092cba14ac05f819484130ab431f867f111e209c344865f0a8257bc37d8c410ead077e1a2811100da18fc0ef888f104e50642249595055a2dbc331868883bf04b41a2811100da196c05b873303bd07c63af8ada83bf5974295845b002a15c45b74111825a18fc33f834506b6506443588190eea57ac0ef801503e25974931852b04520504268875f19765ac4168811125f907c608c8ed683bf4f04b7483b1263a3b5a096c34506922a742b8812c83b705cc08d41b38ebe0504281827f03e101c636e87f10c424aec0389297080e1c441ed92f905e504a626581290cd506b680094dd102106760b08a1c83373fe476a91c50336453c7df41858d2a1c4c0d3414d8ae2068a09ed2dd2d764b6a027c309033a3e94184819d03663a8201cd0951ede427c01c8f16803f007c02780110dea1d7c8f683ff027a521489581cd073904f60a6875f003e1bd409891ed009e00ac1a4801101fa0abc1758a2d146215a4517404f8ebe013a00fc75f003e013e09e95e6803f04c43b38131003e013a0a6c141029a04f6281813c829b053409881558aee15b40ad414d82620d542b8837882831bd43af8752827304e40d6413d8ebe09fc35d41398aee068a00cc01925a60d02096c2611545044611d873280ab0154265811100ba0df458483712d490446367806d007604443b48bab24c62234411913917190486217837b1ff1044601d856d17421ca41bd88f880ab19fc02a857903b101b65af806d0af62db2059c6d1050901b6059806d16c902ce37a875f0222481c5b4406d80da15840f7406d80da2d8c2b88b5e80db4c6c5b4806d22de02cc5b241118cfe10ec5b287b3258607c422482af01fa03b489540f38e2a0004387406d882e01b40798b75045211341018b650da214fc45140f380da105c059c67f183215941c08b5f16de0d6c29e86d1128101b631596fa806300540ab811101e61da4647853b00d62e841a293b3111e221c24b8b4302ae03cc0358ba1068a00c4574917100da) (q (ReplayFast.packedGroup 6 0x246393824880d7024c44c809300d6027444280911886024c04a8e1d04524bec569936f0fbe0a2a035c06b013609e41bb81410161026e03580910126310c537867d2df6026a035c09100d502c604982290122024c2b08c428123024c00a8885012a024c1c582290176024456980b900a1024637e809306b20e2c0488095000612a439486df143a15ac2c085fd0c4e04340b0913b17120b1cb00852b242a125c96488930ff210d49b48399072e0ab498e82010896110405840bb812a0e2c0018447005502e6295964908250296117877f045e1f043f4831f048a0ad204ec0930029026e2b082288127024c58f8093013a159404d8859014a024c2b28c14814b0254049853b0da2000c39a8887092e2214028960102c22874562409d812615942b38c3881371584049c09b01261d7c0428094813701ac049809b012a000c04e802a8137024c2b9838b0ec5024e04a80a50006026c5d3809326ba221c24b80b9169219a4b008c7502c2067c50e8e0315d902e604a800301362e9c04994831915029604d8ba70126025465688c11691026e0528b490dea025404d8bf72bd6224c4008887106a1b440b88c8b0ada49cc63a96e3093a2bb2052c327014a216464540a58ae632b204dd619191615c461240938a56025429a8c8b0a7e2fdcb248092812f196c6fa8f2908a9025604a814d02a1025609c838b066e15940d14087810e3fe40df8ea4810f06acb2b408193c637bc8d5405d83f615dc0f6403384ba484c138400788e211a40854005800a07340038095000a16940158033010e168c0ae8081012e1a7c075805901fa01746638573091a0d145ce4081812a00140e68033010e16942cc85a302ba029402e80810b1225e4922955d198e026c22d86a0810302042808e070176331c35040a5800a057404a80978a1207342c48979012e2a3a04dc50300090256019808706f500ce00280330081021e0028033000a168c2d2869f003e2b6a035d6ef00d500ce0768007847e020a002d4230e1a057490d869f01360e7c0e78da529e6032404a86df01fa0014003827926fa07dc12a842f01b2441c8888e671f1e0fec1188033198e221409287f6800f057490d870d012a0b6c04d80a502ba486c07e94f31b4a0e7c08b838301fa05748888e671dca021c06787cf0f1a10dc3ce88671a6a3e3c0bc80071e61029607e8cc70706045a04dc70d02ba026c0e7409f8006078a04dc09501da039c382809b01125a9a04dc0ed01ce1b7c398837b06fe1cac2c09349059e095c0bc810d02de24346fb82a5046a0eac6774095966e44ba046c2810129022e3b483a1219a03f41c9811520610216001802a80df4db4084831d05d101ae64285771871018e36e80f280a3000c028933080b758940be965a80a3224c400828a805b58a40b092ed0da208a2004c2cf25fe044c8644003805a000c0048b3a80730b0c91f4009a6360024001803900a200b4ad686f50b020156128938d13aa060c0c0811b1a8a240413b865b27be175c3158aad28c5014601c8009000600b4023c07f023500e601c8009000600b41a4807f008e2b84559805100aa1de40c88161174a08a202ac3490012000c01c807f008e00b45708051156614dc029d1ff199208dc0c74051a3fe01369fb8040808f00e4004807f000600b4004834908ba011c368855b053a2b94238894123fe28c2023c02d0012156c026403980124e3400186df001201d409995ad005a00e42f2827708ba011c90d95071991011e020808929ba332201cc6df00ea04cc960829b05c6486c22c40038012000c98d801e800700240238075059e000c2be8349271a0e1c01c8051039a05f40bc817b121a04ac04180531e6e048c2f9912d07d23e7c09f800701ea1e8c9278815223613f46ba805a80a300e40048047059e01d400180a7206201441c882ab01f900e6004804704a210340018047001201542cb806f07fe4e3403a86df0afa1cac1a4860f010a00e448083e502fe0e44031403980120b3c1c3808b0be6079c4ea938d077e00b43958f550d7a1c34035923526e60e44abb803881174e344838f55250d021639586df00ea183c14b92fe80df0b3c1c392ff271a0efc395958d008205e44868299084e07e42f9816680a30c84150805080d70d247ae8fe71e1240bc815800701ea08c41fe924f0f3e03ec3d288330c05018e0698b9b1fce3dbc1c7813b20da068438696671d96428c84f9039053e0ff4110904a80ab1da4046958d26fa095c4ba895a80a30f941c795d0808f00b40048349008e01ac2b88ac8808f00b41a485730af62af201bc7690b59000e004800300fe000c0168349064a0d2c05c40038742002401b83ff00060024943802d269205bc2f982a8800700249a4937d069a1cbc016817f13aa000c19282ad05320a44035809b229a14fc5f78bed068e2faa01bd58d001100b60b88009805a002405f8345008e00dc5cc856f16e9011e0168009017e0d140458030806f018c0e8402d808e002405f812d0dbe0d14190832300a200b429580370772196c05b809f05ea119420a960308ae510c9ba811d05fe4f7c4f182352be500b61a2812d0dbe011c190800900a200b405f808524b2046476b8055013a01bc2b789ed260a2bfa042c0bf00120aa2037cb03260a2e72028c7690742014443e80d1207e15046fc81a50436379202acb8d1602) (ReplayFast.packedGroup 6 0x36600b8887092e223c413863f0dea506407981a10d6e0d4c06c930f0b76058437140578022005c31f86f50842015c2198063023e026c447882728320d6c0de81ae8103023c00b81b70356065cb1784a90002515c21980232106020406c8057035e1b4429f894106b606f4670811e837b57ac4438497111e206c31f91d903160cac54a41af835e08a20c5c3b70a7e10aa06ccb110aca2c2a02bc46708e22c6a011c0170952515cb1786f50e4e141438380d909e6015c32b85fd274e2964af783771b4e07848d4818b0046546c9ec41b78356065c001808f002e1b7c0db801103720be450e8657037a14ac0b082c70b72159444383cd15fd06f60cb81ab011e06dc00882290da21b7c00b82f9143a195c582852b02c20b1c1a992c8837318fc47281b90a76159457f83f7163106de36f81ab036e23942b2855b163106e62c78b16836f1bd407941af8aca2c5a0d5c1970ebe02120cbc08f002e1bd41e18196835315942b08378832f08f42b282708327080c2b2838083230fcc2b8823c826704cc1f6885d026d038607081fc828b14f43da40e1839203840a29179066a37b41eb95a50aa905160f581b717723f1a097c1af00363a0c0d48f528257015400b805e8213010c05180d302560c0202ac05500a605cc59d4105837e06ac75140c5808e03140a2812e80d7483420f806b0752042207dc011002e1c9c07d82f9234e59940cb93bb004203ac68240ff8dbe036207dc017020a03ec9dd8197032603fcb6541058ef20644082964681f7005c3af8cc9001e11740dc817f0aa2374420c80fb0e1a15220dcc75f199256dc22e41b385f203aa0a1c0eb005503e60a180f8835f006c0d581bf1cf106b612d855b02ad06960a88b8c8347000c9bf933083430d6c22485bb00d9066e394813902ed063e3af808f002e2b6a035d66d00d5005e33f8016812f19fc04b408b811601aa046c08d00d500de01b806a830b0614035418389b201aa0bdc23900d5032e065806a807300e4035407180e201aa0bcc67f036505de1f1806a808b19fc022416f874201aa01fc67f007d05b644a806a82d719fc1ce416984e601aa0a2c14500d5059e140806a82bb19fc0f44159aab201aa0a8c67f0921028e051806a829b19fc3d0413f90fa01aa09dc8f900d504e63ad806a826719fc246412f9d6201aa096c67f042d04ae4c6806a824b10fc03541238cfe3c8208ecead00d5045e33f8b12822b19fc36641139b3201aa088ce0b00d5043e33f8478821b0af40354109919601aa07dc67f0bd503d649f806a81df17b403540ed8cda01aa073d03f00d5038ea97806a81b71fc403540d3acde01aa068c5c300d50336467806a817b566c03540a98b1a01aa047d31b00d5022633f93e080f74aec0354077a36601aa03ad05100d501a6310806a80cb48ac035405f8cfe111a02ac75d00d5014e3b4806a809f19dc035404d8ce601aa023c64f00d5010e15d806a805f0b04035401f890a01aa00cc69f00d5005e01780171faa05c400c801f27ee0efc0978897008600ce01981e48087000c68240338ab60fb2017c171002e007c017811b0032007c01780430066022402681ac8067006400f802f008600cc02680530d464b741f240338032007c01780430722007c044804d29ba3f9c0d48eca805f00bc33e8276805f586400f86f500fe02dc4a4858107724f7c9f080550199005e1ba80190dea4bfcb7687570cfa00bc00b855b146100be33e814114f615c452e40178cfa01ac0e3855b146e005c1f64019803209e49ef80330ebe011c97f807f0f7e38a401795071faa0efc09793f704fa0f04068835d0335011e13c8019005e00cc3af93f71faa0efc09781730e9a09dc0ed845d00a500be00c82791faa0efc09780330ebe4fdc37a872b271a452c8a2800f0d72023c324818c803301ac157801880431c1c06c401984f200cc3af804d04f200642ea94dd0111006613c87790032537439e818c80331de4019805f0ebe00642a1804703210066019805f0ebe01ac27893ef229e00642728e7300420cfc55f81ed1d922c6a00cc01925ba4fbc27881730ef200cc02f875f07de4d548a18047042208a472783e1071e3c7a00cc02f0032019402792dd034d0066017827900324b4c48e40198032031435c8077026500be13c9389005e05cc02d932f19e100be017820f19e100be02f80330ebe05bc0b580a902fa05ec16a802f00d201d41d4844f08ba3b2c7b781b9211101d616a827929d208740b6807f08b901a6019875f02fa05ec0b5816f05aa00bc03a80a900d210140f4406981de1264034840112de117203ac2d504f21b2c0bb955f074e0ce410e862502da115422e405f80664bec37a85810ebe09e439586df00ea183c05e80d3039e0e7ca10807b01c239f40da8f3b02de05ac0be805f1edd034e39586df00ea183c0d740bd8e561b7c03a860f037606c40d78075039e0e7ca10807b01c23a540b7816b02fa3b2c02fc05f08b900ce00f86f50e9e187497b933f069a01ac21d82af010a07b4138803304ba02f402e885501c6108a019c27104d20c5c164825d006617dc78d842281a301ac55a8003062e0c32004c00900fd033e3af887081931d7c75d40bf8006201205dc00323e1006e0de801a81731d7c0ac40238e52008a058c1d5094502760018cd28137000c25b409588360c12049c35f021d)))) (q (q (ReplayFast.packedGroup 6 0x2b845198669005a19f456c818b240a008c2548aeb000257ec508404b800618fc39b8893100222443bb888f104e206c0e38471085a4d444b885930d0a10c4215831b05660ff41d8804b19c223bc0c588e280b3000c31f805700b200b427d85bb00c50166001863f059a0d6402c92ed02c62b842b28abc80b31b441438da0802700fc01d8013006607c402c826900be156c09b405f816e09a40e3805706b2151c20b85bb2c924c8c9e9809706ee00440a38d750661016602b8317068654cc02f81e5038e4d441fa81330ffa151cb2487e300b1017e02b83170cfa017c0e383f50b7a15940ad405f8cfa017c2de82fa80bf15c40f64059862e54cc9b783a4807700fc009803b00b20f641c08577057d01660c9803b80ae00ec02280590102009454e85711545016600183590da64f747648317111a224c22487d9100209348e1403b8006015c210803b06b60ddc33282af1d9205045528a9b0a7a35fa01fc01300b200fc02f8b7c80b301b401f805915ae50f402d405986a601b431f801300b21b4c16592ed02c600c4012803e80db00fc0ba805f8ae2016e0128030807f016c009c0170026000c0178013002e3874018807f008a000c31f85370e6e223c40d8651110e20d444687d9010a00fc0a8856d0822032406789bf188e1b4c16483591082140c06b81c3038a43cc07b96b300dd004e00b81d700fe005c0b8814b044e0c5c06c80450062004c33a836f03a5017605b865b0dbe1ccc38d86e0804f196c05b86df004e51dc399820d2d9900ce022803308e215f400381d900be0d4ca9f837b220d016e02f8059005500ce003825b004a0a2200ec0250901001e00e8033000e0172019c007035100760038025003a1ab41d2856d07d9007613c81de800f05e4a9f8007003a01b4022864100b602e41bb819106b2064c6f38cc1006502e6207841102b5016eb178001095259341bb80c72166016c082401d808a01b437e80072a7e02e406092bf000208a400e8023275a420c86287792a0a3c7425f90ba803b12a4b2686fd0dbe0b942b581190bfa0e8c2f88423003a0972060c49b017354fc003806d008a4afc2ad856502b6000425481c71fe203041eb85391da2431c0da817d1f7901b602b86fd0996011418b806d04d2080c36f822901720bec01684a905ca17f41ee825d003a046421140b9862e09a4114834f059a0b8416c831b063219040b1949d107220f44139215264e217c1c6861302321a24343842308ea3204495406d862e071c03680b9008a11c405f8565067902fe50e82f902fa54fc7fe40b9895258bc0228471062a1bf4393848f036628742b5817d03020bdca9f8db319d61d34133406d862e0c5403640b38ab60a3a036c55b026e0da403692d1263a5414499406d8236117400a81c7008a11c437e8103003a0a3403680df10ed01b608b814d07c90116022806d03ea1594085406d8172011602280b302e201b2022c0450186097c0424045808a030c5f9804501861b6a059c045018603945f9802517f615945e64045811e005c0368057008a0f640f788210509011600b806d00ae0b341a9863f000601140b080b2808b03bc01680d30cc6005c0368057000603cc14286d106e602fc44682ad0fb201140f79629143a2acc3c893d8808b127c02240f38aca034a077c0d30ae215945f440d381de034a059c0b325d903be00b81f081cb50f414240d3802e01b402b82cd06a618fc001953f1786071c2ad884117822aac0168085016600042218ffd25da116c0c381610d4902a6021872b01524f6412880390276031407a816c8187030c01285730af62f02061c5672c55026e1268047008609bc0ff92fd00721a0404d821906f6034a04dc6df01de01d42eb809a81730094083857102150286393867d0a5d026e38a83e71c7d001e003810e810704741b3402da9d600b2022c1f5101e2c42016c057011e00b423884690216026c29582850da2005c60482cd06ca158402892c9024606746dc402d811e043c31f8017181208a404186d10a5600b46dc80450e72223444388930fb2125c400835300ae4ddc3348317276a058405c839503ce58a415693d8805b08a4041852b0dea023c087863f002e302421e800306a6015c1668669005a02e204dc08f010608a423882848107023c00b8c090142026c25482f91b72148c36c8161010611c4234810b0c7e4bc204dc08f002e302404d810f0da202e424f860900ad02e660981ee8143023c00b8e0c8137023c00b8c09002211c42348123050a042c27b849f176214ec3688e15111a0b9c02b40839b720b2c114810f008a1b64b474079884208a429f80a10af607b2017c05f005500a60e681690106168c0178018804b009409881f0804b01e42688029263e134470e8079018603ac2a280250136110a012ce1d00f2134401296430b4e0dec05c40c39c3a01e426880252c860dec07c40b99a9a3b940dd8f8e80f30e2c26880250a8a03cc08f80c300f203942d78053017204b40e440b989a2151408f8025018603942d7800123f605cc0d3837b0172023a08fc0f305c603cc0078173025e1d7c1bd40f389a200a409a40d986c20d64113409b800200142d44057811e005c0cb81ab00ae06e2040caa50aca2a72031ca330aca28b202bc08f036e06ac0cb86f50102004402b809b00c6047a04dc09b01b2118c98b86791621) (ReplayFast.packedGroup 6 0x5400d91e507a215e45c7402b802600a45a68579166100a6014802a8047004c1bd8729000e013c04d80228057004c00e8007002a006c0b8809b17562c140938aa4803b005400e80298026001c00a801b064e0dec0cd4023827201949dd8108803700a4011801b002a00ac01681710a8100b60098ca90cde000c12291bd168d00ae009802906ba006c0018015005605c45d58245005a329436786432aa62d32016c013000e013408c807315e2011436982cb0c8e02ba015c007005605c4723402b809a000c1cd8647008a4f4c03989e301d900a600993c2804f05c400a4023802a008c01381710891009e009802300362a2c1b0809d150a1ba43338329023228ca011c01502e2005400d802106ba008ca0980450452004c32385b700061b4439d80bb110e2eaca478c288047004c1be80150036000c1ae92d3004612a4a2b8013008a01e486c402382fa021a010c0130889006e00a801b003b05c4101401b8026096c0f2835f0cde001c1228271059a47d48de801b113a226c12e87cb0fc601d410280928037081c166866f048a47bc8de889d11361f2c3f18092802b004c59d40058e1a00140af8007002a006c00c870b0e0a01a435882de8037001c00a815f000a10240b2850d02de33ca00ac00702be001400a840902ca14340b7948d178d005600d8007002600540b3844480371c14003815f080e143406d807110e500560038019047e0474385870502be05ec0228cc301d202b4132817f0ca6179c00a802b0aaa02542ca80ea802f004c1bd40159c020022009c007011d00260038009011e04fc029816f00520234128800700720efc09a80c501520dfc06a4009800e023c12880070072004c35c86c1002a002402a85fb258a092c665813d025d002600980070d821ae400482510072011c39595d300860344071815900824834056800f00d614b200ac0070012094401c83bf237644bcb568015025605dcae9401584a2001c01c80c501520dfc0974013800e452c8648055015100462848168800f004c00880070ae6213a008c0110006001c1b0952d0da20894009c011000e1d1c0018025005d0046003857b0ace004401281ec80231d1c1444007803a005c008814106ee463c012875f0026021401180068023007402b8359002e004c00880150056006c01681a1000209e4221836906ee0084a9f90d480370074008801700ae005400d8209002e071c0a485b911262004791897108920d6c156824d23fa011200dc011003a005c0598202802b007400b80110006064a008c01d00ae005c00980110006001c00a83690886196c05b83b900ce0284010802708a2278ca74801b048a126c2b280dd06ae027a013c013003a005c1b4844300ce02841bb8a650112069a010c01700ce02841bb933f0a8e4c5c119811502ba069a00ac01306420c5400e80170022000c00386f500ae196c05b83b90e6600541bb8215267e57bc000801b055e0d8c12e855b0519006e08083ed04f611841ef86d509421bc419940158e4e19f400d95948023007402b82cd06b2005c3938013002200ac18a870d00020c843ee84b9002a001c01387fd0ff61f8c3f68a992c02058c010402786b20e549a882ad2b2a0792010c6f50e4e0d541f680270cfa006e9d8805c802b0c5402b863f002a0b341ac932725da125c36887f926a208a200ac161036206d415187311d010046009801d00ae0d6400b87270056110c1b4801121521d341bb86e1008a001c0a285b9110e224c24b88010c665802008c0130dbe007437a8715002600740158057002e1c9c00880210a0a141c00d8015000e02d41bb8a5904d50056009801d023200cc36886cf04520f3c2ad8a6d002a02d401680be8067004c00e863f00ae0b341ac9553269a4bb412187fb02c20e6450e82ad23fa117408d840b022e0c1a00dc01d00ae0b341ac81c1038e0e4c07d82290a56006c368819f2591006e009801d00ae0d6400b8007016a0ddc7bd91b90035007600e8003006600ba01acbab0ac22e5a019c01d002602140a88033077a303c2b880308067004c00e808502a200cc0d2863f008a0e1402d40339c3a0ffc4ea8031008a31842b686cf188e1be424e401d807600d400e8463002600cc2a683ff262e00f2019c013003a118c01d81d702a200d40b5803f00661cac70e938d016203fc1d983c4807f075c0a8802b01fa0e448c4403b806a004c0eb803b008a00cc01282cf00624e344ea8161121a1f4c1fc403b806a0ffc11380d9006a004c0eb81510dbe0dec094925903b900d612d801d08d205d200ec01d04b6004c01a80332c3e335201ac01d006a58640d64035803a096c0e380d903ae05441bd910714ca404200ec01303ae054400e80d9006a00ec1bd91070df2140c24184890d1d00ee1ff8035804a00c400981d7008a00cc058864108224d240b095a31072206c21583b713aa0fe2011c6f50e4e1b7c32d80b70142017404893572bbe37f49d882f10a9a0652009c03f00ae0d6401d82cd002618fc00180230da64f74b2288b5062e21049789553111a1f843fd8303038607140cc82430c26091c3ec8395006a0c3c9b288df055a0ac402486f103ce17e410591cb1b8e1ebc022846f0ee5008e0c780030c7e015c16683590e4e016402281450dea1cdc1fb888f110e224c40d87cb092e20041979171065a184c30c804b0452)) (q (ReplayFast.packedGroup 5 0x640228557003e006c007894500290066003801f004600ec01780152aaa0062005c007003e006c000814900621be4001807b0dba0ec400580450aae0072011c55700350076003801f0006003c01d802f0da21bcc00cc0bd0065002e003801f0e3a006c210864726d20334447888d103641d4007803b005e00e436884a12751000601380070016007c00180190dba12a40008049002e008c01685470312011400e81851cb500b600384a9003e000c00d90d928ae104a011c0170092002c00d80190e0e008c721801b0a5615940164019800e006c0e3800b0002007c00196cd09ea141c00c8e010092005c02590d92e6e38241cf811308250066003801b038e007c001852b0a8e01149b488871122224c0238565092e1ddc400805106b225c402080430b264d4400c846d08e60c6c05292fb005d00b600f803b006600bc46b95550032046400a4029946a00b48874021800e014a00fc021003e00942b2801a803f001c00f8155005204fc2ad801a8027004c01a404d80261202025c013024100c600980308093004c217404780260eb2021c01313310106009899c807f004c53c403d80262b7a01dc013164500e60098c348067004c533402f80262df2016c01306f900ae0098b388053004c0ee4021802605d200fc01302ad00660098ac8802b004c617400f8026303a006c013188d002e009802b001605f400680e11676004c003854301ce0df2005c013001a002c003800f025e038496392c5024a00e2007c013005600542a3800d0032003c0ed837a8033002c003948100310036009802b003e002c0158007001a05f467b814f0222046c0148528801b00ac08d800b00361eac003806902a601848a78082801700ac00584092e6e37c4006877927de0632006c013000e01a40058409013200ac01097370df2003c0978d05001a007e2a38b3a801b004c08d81db095202ac075400b804200340058e3500421be400380690c1e1adc2748401092603c437c80070d6e1b7c274801f0c4601dc94d401f8056046c29481db0285002e010802b000e01a400f8439013200b40058013000e032c45d402d89be229438c402b8026006c2b28b3b088a159c1d695610df20b94b248175038e0d64564847b034500a639486b70d7e12a4358402782e2002200ec87307920f2c4f1958309dd006e0098015005200ac00e801b169a2cc454b88af02e22c1200dc013003a000c0158029000e005400d804f004e2bc463c86d326de1f843eb93b503ce05c4021824d01460dec9dd82a6804f00740158127004e2a946d083d08057004c0148389002608a400a801b23ca00a4368802b005a2eac9c78c78805b) (q (ReplayFast.packedGroup 2 0x59c045810d0051002e00381690001000e000850b000e00040e5807d027e002c01280030099002e0008007006d000e00380010022162405340018036159c00d8001000615840064003800e006c000801f000614ec36885610056156c0288031007a4bec00b80130de6060c01f4001804e006c00080310016) (ReplayFast.packedGroup 0 0x1004a001c000813f0002001c001802102de00440058009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33717 : (runProg 6 (evenMask 217) (s33717,get4 s33717 0) p33717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h91 h94 h96 h103 h106 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7449 u94 94),(R u1 Z4 1)⟩,⟨(R u86 Z908 86),Z4676,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1851 68),Z5707,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2691 u60 60),(R Z6628 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z173 68),Z3861,(R (R Z7651 u64 64) u94 94),(R u68 Z173 68)⟩,⟨Z1146,Z5290,Z1146,Z1146⟩,⟨Z2056,Z5810,Z2056,Z2056⟩,⟨Z2865,(R Z6907 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z421 65),Z4310,(R Z7781 u64 64),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),(R (R Z5421 u91 91) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2273,(R Z6100 u64 64),Z2273,Z2273⟩,⟨(R u124 Z3084 124),Z7071,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4516 u103 103) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1607 32),(R Z5543 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u47 Z2456 47),Z6386,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3353,(R Z7252 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7470,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4720,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z5731 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z6698 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z225,(R Z3935 u106 106),(R Z7681 u64 64),Z225⟩,⟨Z1176,Z5331,Z1176,Z1176⟩,⟨(R u57 Z2089 57),Z5839,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2911 u116 116),Z6934,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4352 u91 91),Z7823,(R Z490 u106 106)⟩,⟨(R u124 Z1435 124),(R (R Z5462 u91 91) u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2342 u111 111),(R Z6166 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7124,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4554 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1680,Z5565,Z1680,Z1680⟩,⟨Z2497,(R Z6448 u64 64),Z2497,Z2497⟩,⟨Z3418,(R (R Z7292 u64 64) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R Z7522 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1018 u116 116),Z5226,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1961,(R Z5755 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2756 53),(R Z6783 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4230,(R Z7710 u116 116),(R Z328 u79 79)⟩,⟨(R u86 Z1221 86),(R Z5367 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2152,Z5962,Z2152,Z2152⟩,⟨(R u121 Z2938 121),(R Z6970 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4394,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5486 u91 91),Z1499,Z1499⟩,⟨Z2376,Z6238,Z2376,Z2376⟩,⟨(R Z3207 u94 94),Z7181,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z758,(R Z4588 u106 106),Z758,Z758⟩,⟨Z1750,(R Z5655 u103 103),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6498,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R Z7356 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R Z7617 u64 64),(R u4 Z157 4)⟩,⟨(R u86 Z1105 86),(R Z5263 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u47 Z1995 47),(R Z5778 u106 106),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2808 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4274 u106 106),(R Z7744 u94 94),(R u68 Z365 68)⟩,⟨Z1300,Z5390,Z1300,Z1300⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,(R Z4474 u106 106),Z599,Z599⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5523,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6314,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3298,(R Z7201 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u65 Z851 65),Z4650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u103 103),Z5675,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2621,(R (R Z6566 u64 64) u94 94),Z2621,Z2621⟩,⟨Z3574,Z7426,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7454,(R u1 Z12 1)⟩,⟨Z938,Z4690,Z938,Z938⟩,⟨(R u68 Z1862 68),(R (R Z5712 u103 103) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2723 53),(R Z6650 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,Z7656,(R u1 Z180 1)⟩,⟨Z1153,Z5296,Z1153,Z1153⟩,⟨Z2071,Z5818,Z2071,Z2071⟩,⟨(R Z2883 u64 64),Z6911,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u91 91),Z7787,(R u65 Z428 65)⟩,⟨Z1349,(R Z5430 u91 91),Z1349,Z1349⟩,⟨(R u124 Z2285 124),Z6114,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3091 124),Z7078,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4526 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1612 32),(R Z5547 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u47 Z2463 47),Z6402,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3372,Z7258,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7478 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R Z5737 u103 103),Z1942,Z1942⟩,⟨(R u117 Z2743 117),Z6719,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4196 u91 91),(R Z7688 u94 94),(R (R Z253 u14 14) u22 22)⟩,⟨Z1180,Z5339,Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z5846,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6938,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4364 u91 91),(R Z7839 u64 64),(R u15 Z512 15)⟩,⟨Z1450,(R (R Z5466 u91 91) u106 106),Z1450,Z1450⟩,⟨(R Z2347 u111 111),Z6182,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7132 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4562 u106 106),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u111 111),(R Z6455 u94 94),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R Z7568 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5234,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,(R Z5761 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R Z6792 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,Z4240,Z7723,Z334⟩,⟨(R u57 Z1239 57),(R Z5372 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2161,Z5978,Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z6976,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4402,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1513 32),(R Z5490 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u78 Z2384 78),Z6258,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3233 u64 64),(R Z7187 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4604,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1763 u106 106),(R Z5659 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,Z6518,Z2576,Z2576⟩,⟨Z3539,(R Z7387 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,Z7634,(R u68 Z161 68)⟩,⟨(R u86 Z1118 86),(R Z5269 u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2038,(R Z5785 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2818 53),(R Z6862 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4286,(R Z7750 u94 94),(R u68 Z372 68)⟩,⟨Z1311,Z5396,Z1311,Z1311⟩,⟨(R Z2236 u111 111),Z6046,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3010 57),Z7018,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4479,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u15 Z1567 15),Z5528,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u47 Z2412 47),Z6330,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u124 Z3307 124),Z7220,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z873,Z4656,Z873,Z873⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨Z2658,Z6578,Z2658,Z2658⟩,⟨Z3586,(R Z7432 u116 116),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R Z7460 u64 64),(R u1 Z17 1)⟩,⟨Z950,Z4701,Z950,Z950⟩,⟨(R u53 Z1879 53),(R Z5717 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),(R Z6666 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R Z7666 u64 64),(R u65 Z206 65)⟩,⟨Z1160,Z5305,Z1160,Z1160⟩,⟨(R Z2077 u103 103),Z5826,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2899,(R Z6916 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z440,(R (R Z4330 u91 91) u106 106),(R (R Z7796 u64 64) u116 116),Z440⟩,⟨Z1363,(R Z5447 u91 91),Z1363,Z1363⟩,⟨(R u47 Z2296 47),(R Z6130 u94 94),(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7085 u94 94),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4538 u103 103),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 Z1620 32),Z5554,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2472,Z6414,Z2472,Z2472⟩,⟨Z3378,(R Z7271 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7485 u64 64),Z35⟩,⟨(R u4 Z989 4),Z5200,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,(R Z5743 u103 103),Z1948,Z1948⟩,⟨(R u117 Z2748 117),Z6733,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4210 u103 103),(R (R Z7696 u64 64) u94 94),(R u86 Z264 86)⟩,⟨(R u32 Z1200 32),Z5355,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z6942,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4376,(R (R Z7851 u64 64) u116 116),(R Z543 u91 91)⟩,⟨Z1472,(R Z5474 u91 91),Z1472,Z1472⟩,⟨Z2351,Z6198,Z2351,Z2351⟩,⟨(R Z3179 u64 64),(R Z7144 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4569 u106 106),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R Z2505 u111 111),Z6466,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3488,(R Z7305 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,Z7579,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5250,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1973,(R Z5766 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6823,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4252,(R Z7733 u94 94),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R Z5376 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2196 47),Z5994,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2952 57),Z6986,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),(R Z5495 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2394 78),Z6274,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3259,(R Z7192 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z814 1),Z4622,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5664 u106 106),Z1787,Z1787⟩,⟨(R Z2607 u116 116),(R Z6538 u94 94),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3547,Z7405,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R Z7642 u64 64),(R u68 Z165 68)⟩,⟨(R u86 Z1125 86),(R Z5275 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2044,Z5794,Z2044,Z2044⟩,⟨(R u53 Z2822 53),Z6884,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4292,(R (R Z7758 u64 64) u94 94),(R u68 Z379 68)⟩,⟨Z1328,Z5402,Z1328,Z1328⟩,⟨(R Z2240 u111 111),Z6066,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3014 57),(R Z7030 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4493,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1571,(R Z5533 u103 103),Z1571,Z1571⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z6348 u64 64),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3321,(R Z7237 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z888,Z4666,Z888,Z888⟩,⟨(R u4 Z1828 4),Z5685,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2662 u116 116),(R Z6594 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3594,Z7438,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z7464,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),Z4706,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),(R Z5724 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),(R Z6682 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3882,Z7673,(R u65 Z213 65)⟩,⟨Z1164,(R Z5326 u91 91),Z1164,Z1164⟩,⟨(R Z2081 u103 103),Z5831,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2907 u116 116),Z6925,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z464,(R Z4344 u91 91),(R Z7813 u116 116),Z464⟩,⟨(R u32 Z1399 32),(R (R Z5456 u91 91) u103 103),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2326,Z6146,Z2326,Z2326⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7117 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4549 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5559,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2493,Z6430,Z2493,Z2493⟩,⟨Z3412,(R Z7282 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,Z7508,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5216 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1952,(R Z5749 u103 103),Z1952,Z1952⟩,⟨(R u117 Z2752 117),Z6755,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z4220,(R Z7704 u64 64),Z281⟩,⟨(R u86 Z1211 86),(R (R Z5363 u103 103) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2145,Z5868,Z2145,Z2145⟩,⟨(R u121 Z2934 121),(R Z6958 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4384 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u94 94),(R Z5480 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2359,Z6214,Z2359,Z2359⟩,⟨Z3183,Z7173,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z722 15),(R Z4584 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1734,Z5583,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6486 u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,Z7339,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3792,Z7598,(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R Z5259 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1982 47),(R Z5770 u106 106),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6833,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4260,(R Z7737 u94 94),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),Z5383,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2208 47),Z6010,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u57 Z2956 57),(R Z6997 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4419,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5504 u91 91),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u47 Z2404 47),Z6298,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u124 Z3291 124),Z7196,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4634,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5671 u106 106),Z1794,Z1794⟩,⟨Z2611,(R Z6550 u94 94),Z2611,Z2611⟩,⟨Z3566,(R Z7422 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R Z7646 u94 94),(R u68 Z169 68)⟩,⟨Z1129,Z5284,Z1129,Z1129⟩,⟨Z2050,Z5801,Z2050,Z2050⟩,⟨(R u117 Z2843 117),Z6902,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4300,(R (R Z7765 u64 64) u94 94),(R u1 Z396 1)⟩,⟨(R Z1336 u94 94),Z5414,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2264,Z6082,Z2264,Z2264⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7042,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4510,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5538 u103 103),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6370,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3339,Z7244,Z3339,Z3339⟩⟩,⟨⟨(R u86 Z895 86),Z4671,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1836 4),Z5691,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z6610,Z2672,Z2672⟩,⟨Z3614,(R Z7444 u94 94),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7451 u94 94) u116 116),(R u1 Z8 1)⟩,⟨Z914,Z4678,Z914,Z914⟩,⟨(R u68 Z1853 68),(R (R Z5708 u103 103) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2692 u60 60),Z6630,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,Z7652,(R u68 Z174 68)⟩,⟨Z1147,Z5291,Z1147,Z1147⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,⟨Z2878,Z6908,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4311,Z7782,(R u65 Z422 65)⟩,⟨Z1344,(R Z5423 u91 91),Z1344,Z1344⟩,⟨(R u124 Z2274 124),Z6102,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3085 124),Z7074,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4520 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1608 32),(R Z5544 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u47 Z2458 47),(R Z6394 u116 116),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3355,(R Z7253 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7473 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4729,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,(R Z5732 u103 103),Z1935,Z1935⟩,⟨(R u117 Z2740 117),(R (R Z6710 u64 64) u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3954,(R Z7683 u116 116),Z228⟩,⟨Z1177,Z5332,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z6935,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R Z4354 u91 91),(R Z7829 u64 64),Z493⟩,⟨(R u124 Z1436 124),(R (R Z5463 u91 91) u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2344 u111 111),Z6170,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7126 u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4556 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z6450,Z2498,Z2498⟩,⟨Z3420,Z7294,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7527 u94 94),Z88⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨Z1962,(R Z5757 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2758 53),Z6785,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4233,(R Z7711 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R u86 Z1224 86),(R Z5368 u103 103),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2154,Z5966,Z2154,Z2154⟩,⟨(R u121 Z2939 121),(R Z6972 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4396,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1501 32),(R Z5487 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2377,Z6242,Z2377,Z2377⟩,⟨(R Z3208 u94 94),Z7182,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4592,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1760 u106 106),(R Z5656 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3524,(R (R Z7361 u64 64) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R Z7622 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1108 86),(R Z5264 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2030,(R Z5779 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z6848,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4275 u106 106),(R (R Z7746 u94 94) u116 116),(R u68 Z366 68)⟩,⟨Z1302,Z5392,Z1302,Z1302⟩,⟨Z2225,Z6034,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7005,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4476 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1564,Z5524,Z1564,Z1564⟩,⟨(R u47 Z2409 47),Z6318,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R u124 Z3301 124),Z7202,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u65 Z854 65),Z4651,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5676,Z1815,Z1815⟩,⟨Z2623,(R (R Z6568 u64 64) u94 94),Z2623,Z2623⟩,⟨Z3575,Z7428,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,Z7455,(R u1 Z14 1)⟩,⟨Z940,Z4692,Z940,Z940⟩,⟨(R Z1865 u116 116),(R (R Z5713 u103 103) u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2724 53),(R Z6652 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3875,(R Z7659 u64 64),(R u1 Z181 1)⟩,⟨Z1154,Z5297,Z1154,Z1154⟩,⟨Z2072,Z5819,Z2072,Z2072⟩,⟨Z2893,Z6912,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z430 65),(R Z4322 u91 91),(R Z7790 u64 64),(R u65 Z430 65)⟩,⟨Z1351,(R (R Z5443 u91 91) u103 103),Z1351,Z1351⟩,⟨(R u124 Z2287 124),Z6118,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3094 124),(R Z7080 u116 116),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4528 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1614 32),(R Z5549 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2465,Z6406,Z2465,Z2465⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7479,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z5193 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R Z5739 u103 103),Z1945,Z1945⟩,⟨(R u117 Z2744 117),Z6722,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4198,(R Z7691 u94 94),(R (R Z254 u14 14) u22 22)⟩,⟨Z1181,(R Z5352 u103 103),Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z5848,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6939,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,(R Z4366 u91 91),(R (R Z7842 u64 64) u116 116),Z517⟩,⟨Z1469,(R (R Z5468 u91 91) u106 106),Z1469,Z1469⟩,⟨Z2348,Z6186,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7133 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4564 u106 106),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u65 Z1700 65),Z5571,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u111 111),(R Z6456 u94 94),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3441,Z7300,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,Z7574,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1044 u22 22),(R Z5247 u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1968,(R Z5762 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2781 117),(R Z6796 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4246,(R Z7728 u116 116),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z5373 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6978,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4404,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5492 u91 91),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2388,Z6262,Z2388,Z2388⟩,⟨Z3244,Z7189,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z797 78),Z4614,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1764 u106 106),(R Z5661 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,(R Z6526 u116 116),Z2581,Z2581⟩,⟨Z3540,(R Z7394 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,Z7637,(R u68 Z162 68)⟩,⟨(R u86 Z1121 86),(R Z5270 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2040,(R Z5788 u106 106),Z2040,Z2040⟩,⟨(R u53 Z2819 53),(R Z6873 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4288,(R (R Z7753 u64 64) u94 94),(R u68 Z373 68)⟩,⟨Z1313,Z5397,Z1313,Z1313⟩,⟨(R Z2237 u111 111),Z6050,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3011 57),(R Z7021 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4480,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1568,Z5530,Z1568,Z1568⟩,⟨(R u47 Z2413 47),Z6334,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3314 u96 96),(R Z7228 u94 94),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z879,Z4658,Z879,Z879⟩,⟨(R u4 Z1822 4),Z5681,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z6582,Z2659,Z2659⟩,⟨Z3589,(R Z7433 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7461,(R u1 Z18 1)⟩,⟨Z956,Z4702,Z956,Z956⟩,⟨(R u53 Z1885 53),(R Z5718 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),(R Z6670 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,Z7667,(R u65 Z207 65)⟩,⟨Z1161,Z5312,Z1161,Z1161⟩,⟨(R Z2078 u103 103),Z5827,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2900,Z6917,Z2900,Z2900⟩⟩,⟨⟨Z456,(R Z4336 u91 91),(R Z7801 u116 116),Z456⟩,⟨Z1364,(R Z5449 u91 91),Z1364,Z1364⟩,⟨(R u47 Z2299 47),Z6134,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u124 Z3101 124),(R Z7108 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4540 u103 103),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 Z1623 32),Z5555,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2480 u64 64),Z6418,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3380,Z7274,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R (R Z7488 u64 64) u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z5201,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,(R Z5745 u103 103),Z1949,Z1949⟩,⟨(R u117 Z2749 117),Z6734,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4212 u103 103),Z7699,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u32 Z1202 32),Z5356,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2131 u106 106),Z5856,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2931 121),(R Z6944 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4378 u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1473,(R Z5475 u91 91),Z1473,Z1473⟩,⟨Z2353,Z6202,Z2353,Z2353⟩,⟨(R Z3180 u64 64),Z7148,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4570 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1718,Z5579,Z1718,Z1718⟩,⟨Z2506,Z6470,Z2506,Z2506⟩,⟨Z3489,(R Z7306 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R Z7588 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5251,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1974,(R Z5767 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6825,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4254 u91 91),(R Z7734 u94 94),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R Z5378 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z6991 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4416,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5498 u91 91),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2395 u106 106),Z6278,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3260 u111 111),Z7193,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u1 Z817 1),Z4624,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5665 u106 106),Z1788,Z1788⟩,⟨(R Z2608 u116 116),(R Z6542 u94 94),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3550,(R Z7409 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R Z7643 u94 94),(R u68 Z166 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5276 u106 106),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2045,Z5795,Z2045,Z2045⟩,⟨(R u117 Z2833 117),Z6886,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,Z4293,(R Z7759 u94 94),Z387⟩,⟨Z1329,Z5403,Z1329,Z1329⟩,⟨(R Z2241 u111 111),Z6070,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3015 57),(R Z7033 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4498,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1572 15),(R Z5534 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6350,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3323,(R Z7238 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z890 u22 22),Z4667,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1831 4),Z5686,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2663 u116 116),(R Z6598 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3596,Z7440,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7466 u116 116),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),Z4708,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1914 117),(R Z5725 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z6686 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3883,Z7674,(R u65 Z214 65)⟩,⟨Z1165,Z5328,Z1165,Z1165⟩,⟨Z2082,Z5833,Z2082,Z2082⟩,⟨(R Z2908 u116 116),Z6928,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4346 u91 91),(R Z7814 u64 64),(R Z466 u14 14)⟩,⟨(R u32 Z1400 32),(R (R Z5457 u91 91) u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2328,Z6150,Z2328,Z2328⟩,⟨Z3105,Z7120,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z707 15),(R Z4550 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5561,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2494,Z6434,Z2494,Z2494⟩,⟨Z3413,Z7283,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R Z7511 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5218 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,(R Z5752 u103 103),Z1954,Z1954⟩,⟨Z2753,Z6757,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z289 15),Z4222,Z7706,(R u15 Z289 15)⟩,⟨(R u86 Z1212 86),(R Z5364 u103 103),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2147,Z5871,Z2147,Z2147⟩,⟨(R u121 Z2935 121),(R Z6961 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4386,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u94 94),(R Z5481 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2360,Z6218,Z2360,Z2360⟩,⟨(R Z3184 u64 64),Z7176,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4585 u106 106),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1736,Z5586,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,(R Z7342 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3794,Z7599,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z5260 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R Z5772 u106 106),Z1984,Z1984⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6839 u94 94),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4266,(R (R Z7739 u94 94) u116 116),(R u4 Z352 4)⟩,⟨Z1288,Z5384,Z1288,Z1288⟩,⟨Z2217,Z6014,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7000 u64 64) u94 94),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1560 32),(R Z5505 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6302,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3293,Z7197,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z843 65),Z4644,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z5672,Z1799,Z1799⟩,⟨Z2613,(R Z6554 u94 94),Z2613,Z2613⟩,⟨Z3569,Z7423,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,(R Z7647 u94 94),(R u68 Z170 68)⟩,⟨Z1134,Z5285,Z1134,Z1134⟩,⟨Z2052,Z5802,Z2052,Z2052⟩,⟨(R u117 Z2845 117),Z6904,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R (R (R Z7768 u64 64) u94 94) u116 116),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),Z5417,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2266 u60 60),Z6086,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3036 121),Z7044,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4511,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5540 u103 103),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6374,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3341,(R Z7248 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u86 Z897 86),Z4672,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1837 4),Z5692,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,Z6614,Z2678,Z2678⟩,⟨Z3615,(R Z7445 u94 94),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3621,(R (R Z7452 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z917,Z4686,Z917,Z917⟩,⟨(R u68 Z1857 68),(R (R Z5709 u103 103) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z175,Z3868,Z7654,Z175⟩,⟨Z1150,Z5292,Z1150,Z1150⟩,⟨Z2068,Z5813,Z2068,Z2068⟩,⟨(R Z2880 u64 64),Z6909,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4312,Z7783,(R u65 Z424 65)⟩,⟨Z1346,(R Z5424 u91 91),Z1346,Z1346⟩,⟨(R u124 Z2276 124),Z6106,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3088 124),Z7076,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4522 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1609 32),(R Z5545 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u47 Z2459 47),(R Z6398 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3357,(R (R Z7256 u64 64) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,Z7475,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z5734 u103 103),Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R (R Z6712 u64 64) u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3959,(R Z7684 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨Z1178,Z5333,Z1178,Z1178⟩,⟨(R u57 Z2100 57),Z5842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),(R Z6936 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4356 u91 91),Z7833,(R u15 Z499 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5464 u91 91) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2345 u111 111),Z6174,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7128 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4558 u106 106),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2499,(R Z6453 u94 94),Z2499,Z2499⟩,⟨Z3422,Z7295,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R Z7538 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z5228,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z5759 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6787,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4234,Z7718,(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1233 u96 96),(R Z5369 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2157,Z5970,Z2157,Z2157⟩,⟨(R u121 Z2940 121),Z6973,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),(R Z5488 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2378 78),Z6246,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3209 u94 94),Z7184,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4596,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1761,(R Z5657 u103 103),Z1761,Z1761⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,⟨Z3536,Z7366,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3806,(R Z7629 u64 64),(R u68 Z159 68)⟩,⟨(R u86 Z1114 86),(R Z5266 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2032,(R Z5781 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z6852,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4276 u106 106),(R (R Z7747 u64 64) u94 94),(R u68 Z367 68)⟩,⟨Z1305,Z5393,Z1305,Z1305⟩,⟨Z2230,Z6038,Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R Z7008 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4477,Z618,Z618⟩,⟨(R u15 Z1565 15),Z5525,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6322,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨(R u124 Z3302 124),(R Z7217 u94 94),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z859,Z4652,Z859,Z859⟩,⟨(R Z1816 u103 103),Z5678,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2635,Z6570,Z2635,Z2635⟩,⟨Z3577,Z7429,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z7456,(R u1 Z15 1)⟩,⟨Z941,Z4693,Z941,Z941⟩,⟨Z1871,(R (R Z5715 u103 103) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6654,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3876,Z7661,(R u1 Z186 1)⟩,⟨Z1155,Z5301,Z1155,Z1155⟩,⟨Z2073,Z5821,Z2073,Z2073⟩,⟨Z2894,Z6913,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4326 u91 91) u103 103),(R Z7792 u116 116),(R u65 Z431 65)⟩,⟨Z1358,(R Z5445 u91 91),Z1358,Z1358⟩,⟨(R Z2290 u106 106),Z6122,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3097 124),(R Z7081 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4533 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 Z1617 32),(R Z5550 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2467,(R Z6410 u94 94),Z2467,Z2467⟩,⟨Z3375,Z7261,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7482 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z5197 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1946,(R Z5741 u103 103),Z1946,Z1946⟩,⟨(R u117 Z2745 117),Z6725,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4200,(R Z7693 u94 94),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1182,(R Z5353 u106 106),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5849,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z6940,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z523,(R Z4368 u91 91),(R Z7845 u64 64),Z523⟩,⟨Z1470,(R (R Z5472 u91 91) u106 106),Z1470,Z1470⟩,⟨Z2349,Z6190,Z2349,Z2349⟩,⟨Z3158,(R (R Z7136 u64 64) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z716 15),(R Z4566 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1703 65),Z5573,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u111 111),Z6458,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3477,Z7301,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R Z7576 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5248 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1971,(R Z5763 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2782 117),(R Z6819 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4248,(R Z7729 u64 64),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z5374 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2194 47),Z5986,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2945 121),(R Z6981 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4406,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,(R Z5493 u91 91),Z1553,Z1553⟩,⟨(R u78 Z2389 78),Z6266,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3246,Z7190,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z799 78),Z4616,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,(R Z5662 u103 103),Z1765,Z1765⟩,⟨Z2582,(R Z6533 u94 94),Z2582,Z2582⟩,⟨Z3543,(R (R Z7397 u64 64) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,Z7639,(R u68 Z163 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5271 u106 106),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2041,Z5789,Z2041,Z2041⟩,⟨(R u53 Z2820 53),(R Z6880 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4290,(R Z7755 u94 94),(R u68 Z377 68)⟩,⟨Z1316,Z5399,Z1316,Z1316⟩,⟨(R Z2238 u111 111),Z6054,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3012 57),Z7023,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4488,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u15 Z1569 15),Z5531,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6342 u116 116),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨(R Z885 u22 22),Z4660,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1825 4),Z5682,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u116 116),Z6586,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3591,(R Z7434 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7462,(R u65 Z20 65)⟩,⟨(R Z964 u91 91),Z4704,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1903 117),(R Z5721 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),Z6673,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3880,Z7669,(R u65 Z208 65)⟩,⟨Z1162,(R (R Z5316 u91 91) u103 103),Z1162,Z1162⟩,⟨(R Z2079 u103 103),Z5828,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2905,Z6920,Z2905,Z2905⟩⟩,⟨⟨(R Z461 u14 14),(R Z4338 u91 91),Z7804,(R Z461 u14 14)⟩,⟨Z1394,(R Z5453 u91 91),Z1394,Z1394⟩,⟨(R u47 Z2308 47),Z6138,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7109,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4546 u103 103),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5557,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2491,Z6422,Z2491,Z2491⟩,⟨Z3382,(R Z7277 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,Z7492,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5208 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1950,(R Z5746 u103 103),Z1950,Z1950⟩,⟨(R u117 Z2750 117),Z6740,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4214 u106 106),Z7701,(R u86 Z270 86)⟩,⟨(R Z1205 u22 22),Z5359,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2140,Z5859,Z2140,Z2140⟩,⟨(R u121 Z2932 121),(R Z6945 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4380 u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1485,(R Z5476 u91 91),Z1485,Z1485⟩,⟨Z2354,Z6206,Z2354,Z2354⟩,⟨(R Z3181 u64 64),Z7159,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4574 u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,(R Z7333 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3787,(R (R Z7596 u64 64) u94 94),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z5256,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,(R Z5768 u106 106),Z1975,Z1975⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6828 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4256 u91 91),(R Z7735 u94 94),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z5380 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2206 47),Z6002,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u57 Z2954 57),(R Z6992 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4417,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),(R Z5501 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2402 47),(R Z6286 u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3261 u111 111),Z7194,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u1 Z828 1),Z4629,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1789,(R Z5668 u106 106),Z1789,Z1789⟩,⟨(R Z2609 u116 116),(R Z6544 u94 94),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3563,(R Z7410 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R Z7644 u94 94),(R u68 Z167 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5277,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2046,Z5798,Z2046,Z2046⟩,⟨(R u117 Z2834 117),(R Z6900 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4296,(R (R Z7762 u64 64) u94 94),(R u1 Z389 1)⟩,⟨Z1330,Z5406,Z1330,Z1330⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7036 u64 64) u116 116),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z644,Z4506,Z644,Z644⟩,⟨Z1594,(R Z5535 u103 103),Z1594,Z1594⟩,⟨(R u47 Z2418 47),Z6358,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3331,Z7239,Z3331,Z3331⟩⟩,⟨⟨(R u86 Z891 86),Z4668,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1833 4),Z5687,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3603,(R Z7442 u116 116),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7467 u64 64),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),Z4714,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1917 117),(R Z5728 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),(R Z6693 u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R Z7677 u64 64),(R u65 Z218 65)⟩,⟨Z1169,(R Z5329 u103 103),Z1169,Z1169⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨Z2909,(R Z6931 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z472 78),(R Z4349 u91 91),Z7819,(R u78 Z472 78)⟩,⟨(R u32 Z1405 32),(R (R Z5458 u91 91) u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2330,Z6154,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7122,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4551 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1659,Z5562,Z1659,Z1659⟩,⟨Z2495,(R Z6442 u116 116),Z2495,Z2495⟩,⟨Z3415,(R Z7286 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,Z7514,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5221 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1955,(R Z5753 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2754 53),(R Z6763 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4224,Z7707,(R u15 Z301 15)⟩,⟨Z1215,(R Z5365 u103 103),Z1215,Z1215⟩,⟨Z2149,Z5954,Z2149,Z2149⟩,⟨(R u121 Z2936 121),Z6962,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u94 94),(R Z5483 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2362,(R Z6226 u116 116),Z2362,Z2362⟩,⟨Z3205,(R Z7178 u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4586 u106 106),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1739,(R (R Z5653 u103 103) u106 106),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,Z7347,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3795,Z7601,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z5261 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1985 47),(R Z5773 u106 106),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2806,(R Z6844 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z4268,(R (R Z7740 u64 64) u94 94),(R u4 Z353 4)⟩,⟨Z1291,Z5388,Z1291,Z1291⟩,⟨Z2219,(R Z6022 u116 116),Z2219,Z2219⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7001,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4470 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5508 u91 91),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u47 Z2406 47),Z6306,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u124 Z3295 124),Z7198,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4646,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5673,Z1805,Z1805⟩,⟨Z2618,(R (R Z6562 u94 94) u116 116),Z2618,Z2618⟩,⟨Z3570,(R Z7424 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R Z7648 u94 94),(R u68 Z171 68)⟩,⟨Z1135,Z5286,Z1135,Z1135⟩,⟨Z2053,Z5807,Z2053,Z2053⟩,⟨(R u117 Z2847 117),Z6905,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4308,Z7772,(R u65 Z415 65)⟩,⟨Z1338,(R Z5419 u91 91),Z1338,Z1338⟩,⟨(R Z2267 u60 60),(R Z6094 u116 116),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3037 121),Z7048,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4512,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5541 u103 103),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨Z3351,(R Z7250 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z899,Z4673,Z899,Z899⟩,⟨(R u4 Z1838 4),Z5696,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,(R Z6622 u116 116),Z2679,Z2679⟩,⟨Z3616,(R Z7447 u94 94),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7453,(R u1 Z11 1)⟩,⟨Z935,Z4688,Z935,Z935⟩,⟨(R u68 Z1859 68),(R (R Z5710 u103 103) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z6646 u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,Z7655,(R u1 Z176 1)⟩,⟨Z1151,Z5294,Z1151,Z1151⟩,⟨Z2070,Z5816,Z2070,Z2070⟩,⟨(R Z2881 u64 64),Z6910,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4314 u91 91),(R Z7786 u64 64),(R u65 Z427 65)⟩,⟨Z1347,(R Z5427 u91 91),Z1347,Z1347⟩,⟨(R u124 Z2278 124),Z6110,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3090 124),Z7077,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4524 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1611 32),(R Z5546 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u47 Z2461 47),(R Z6400 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3359,Z7257,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7477 u116 116),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z4731,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,(R Z5736 u103 103),Z1939,Z1939⟩,⟨(R u117 Z2742 117),Z6716,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4194 u91 91),(R (R Z7687 u64 64) u116 116),(R Z250 u14 14)⟩,⟨Z1179,Z5334,Z1179,Z1179⟩,⟨(R u57 Z2102 57),Z5845,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z6937,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4362 u91 91),(R Z7836 u64 64),(R u15 Z505 15)⟩,⟨Z1447,(R (R Z5465 u91 91) u106 106),Z1447,Z1447⟩,⟨Z2346,Z6178,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7129 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4560 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,(R Z6454 u94 94),Z2500,Z2500⟩,⟨Z3424,(R Z7297 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R Z7563 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z5230,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1965,(R Z5760 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2761 53),Z6789,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4236,Z7719,(R (R Z333 u79 79) u103 103)⟩,⟨Z1235,(R Z5371 u103 103),Z1235,Z1235⟩,⟨Z2159,Z5974,Z2159,Z2159⟩,⟨(R u121 Z2942 121),Z6975,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4400,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R Z5489 u91 91),Z1507,Z1507⟩,⟨(R u78 Z2383 78),(R Z6254 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3211,(R Z7186 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4600,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1762 u106 106),(R Z5658 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2573,Z6510,Z2573,Z2573⟩,⟨Z3538,(R Z7369 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R Z7633 u94 94),(R u68 Z160 68)⟩,⟨(R u86 Z1115 86),(R Z5267 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2033,(R Z5782 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2817 53),(R Z6855 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4282,(R Z7749 u94 94),(R u68 Z371 68)⟩,⟨Z1310,Z5395,Z1310,Z1310⟩,⟨Z2235,Z6042,Z2235,Z2235⟩,⟨Z2999,(R Z7015 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z619,Z4478,Z619,Z619⟩,⟨Z1566,Z5527,Z1566,Z1566⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6326,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3304,Z7218,Z3304,Z3304⟩⟩,⟨⟨Z864,Z4653,Z864,Z864⟩,⟨(R Z1817 u103 103),Z5679,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2639,Z6577,Z2639,Z2639⟩,⟨Z3579,Z7430,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z7457,(R u1 Z16 1)⟩,⟨Z942,Z4696,Z942,Z942⟩,⟨(R u53 Z1874 53),(R (R Z5716 u103 103) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z6658,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3877,Z7663,(R u65 Z202 65)⟩,⟨Z1157,Z5302,Z1157,Z1157⟩,⟨Z2076,Z5822,Z2076,Z2076⟩,⟨Z2895,(R Z6915 u116 116),Z2895,Z2895⟩⟩,⟨⟨Z436,(R (R Z4328 u91 91) u103 103),(R Z7793 u64 64),Z436⟩,⟨Z1362,(R Z5446 u91 91),Z1362,Z1362⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7084,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4536 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1618 32),Z5552,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2469,(R Z6412 u94 94),Z2469,Z2469⟩,⟨Z3376,(R Z7264 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7484 u116 116),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),Z5199,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,(R Z5742 u103 103),Z1947,Z1947⟩,⟨(R u117 Z2747 117),(R Z6730 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4206,(R (R Z7695 u94 94) u116 116),(R u78 Z263 78)⟩,⟨(R u32 Z1191 32),Z5354,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z6941,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4374,(R (R Z7848 u64 64) u116 116),(R (R Z540 u79 79) u91 91)⟩,⟨Z1471,(R Z5473 u91 91),Z1471,Z1471⟩,⟨Z2350,(R Z6194 u94 94),Z2350,Z2350⟩,⟨Z3178,Z7141,Z3178,Z3178⟩⟩,⟨⟨(R u15 Z717 15),(R Z4567 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨(R Z2504 u111 111),Z6462,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3483,Z7303,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R Z7578 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5249,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1972,(R Z5764 u106 106),Z1972,Z1972⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6821,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4250,(R (R Z7732 u64 64) u116 116),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R Z5375 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2195 47),(R Z5990 u94 94),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z2951 57),Z6983,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4408,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1554 32),(R Z5494 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u78 Z2390 78),Z6270,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3258 u111 111),Z7191,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4620,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1782,(R Z5663 u106 106),Z1782,Z1782⟩,⟨Z2585,(R Z6534 u94 94),Z2585,Z2585⟩,⟨Z3546,Z7398,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R Z7641 u116 116),(R u68 Z164 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5273 u106 106),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2042,Z5792,Z2042,Z2042⟩,⟨(R u53 Z2821 53),(R (R Z6883 u64 64) u116 116),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R (R Z7757 u94 94) u116 116),(R u68 Z378 68)⟩,⟨Z1317,Z5401,Z1317,Z1317⟩,⟨Z2239,(R Z6062 u94 94),Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R Z7026 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4490,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1570 15),(R (R Z5532 u103 103) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u47 Z2415 47),(R Z6346 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3319,Z7234,Z3319,Z3319⟩⟩,⟨⟨(R Z887 u22 22),Z4665,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1827 4),Z5683,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u116 116),Z6588,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3593,Z7435,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7463,(R u65 Z21 65)⟩,⟨Z966,Z4705,Z966,Z966⟩,⟨(R u117 Z1905 117),(R Z5723 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2732 53),Z6674,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R Z7672 u64 64),(R u65 Z212 65)⟩,⟨Z1163,(R Z5320 u91 91),Z1163,Z1163⟩,⟨(R Z2080 u103 103),Z5830,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2906 u116 116),Z6923,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4342 u91 91),(R Z7807 u64 64),(R Z462 u14 14)⟩,⟨(R u32 Z1395 32),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2320,Z6142,Z2320,Z2320⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7114,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4548 u103 103),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5558,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2492,Z6426,Z2492,Z2492⟩,⟨Z3384,Z7279,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R Z7502 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5214 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1951,(R Z5748 u103 103),Z1951,Z1951⟩,⟨(R u117 Z2751 117),Z6749,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4216 u106 106),(R Z7703 u116 116),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1209 86),Z5362,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2143,Z5862,Z2143,Z2143⟩,⟨(R u121 Z2933 121),Z6946,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R Z4382 u106 106),Z546,Z546⟩,⟨Z1490,(R Z5477 u91 91),Z1490,Z1490⟩,⟨Z2356,Z6210,Z2356,Z2356⟩,⟨(R Z3182 u64 64),(R Z7169 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4582 u106 106),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1729,Z5582,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6478,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,Z7334,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3789,Z7597,(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),Z5257,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,(R Z5769 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2787 117),Z6831,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4258,(R Z7736 u94 94),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z5381 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2207 47),Z6006,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2955 57),(R Z6995 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1558 32),(R Z5502 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2403 47),Z6294,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3263 u111 111),Z7195,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z833,Z4632,Z833,Z833⟩,⟨Z1790,(R Z5670 u106 106),Z1790,Z1790⟩,⟨(R Z2610 u116 116),(R Z6546 u94 94),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3564,(R Z7421 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R Z7645 u94 94),(R u68 Z168 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5283,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨(R u117 Z2836 117),Z6901,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4298,(R (R Z7764 u94 94) u116 116),(R u1 Z392 1)⟩,⟨(R Z1335 u94 94),Z5407,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7038,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z651 u79 79),Z4508,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5537 u103 103),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6362 u94 94),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3337,Z7242,Z3337,Z3337⟩⟩,⟨⟨Z892,Z4670,Z892,Z892⟩,⟨(R u4 Z1834 4),Z5689,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,Z6606,Z2667,Z2667⟩,⟨Z3613,(R Z7443 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7468,(R u65 Z26 65)⟩,⟨Z970,Z4718,Z970,Z970⟩,⟨(R Z1919 u103 103),(R Z5730 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2738 117),(R Z6694 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3886,Z7678,(R u65 Z219 65)⟩,⟨Z1172,(R Z5330 u106 106),Z1172,Z1172⟩,⟨(R u57 Z2086 57),Z5837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2910 u116 116),Z6933,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4350 u91 91),(R Z7822 u64 64),(R u78 Z478 78)⟩,⟨(R Z1418 u60 60),(R (R Z5460 u91 91) u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2339,(R Z6162 u116 116),Z2339,Z2339⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7123,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4552 u103 103),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2496,(R Z6446 u64 64),Z2496,Z2496⟩,⟨Z3417,(R Z7289 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R Z7521 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5224 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,(R Z5754 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2755 53),Z6781,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,Z4228,Z7708,Z304⟩,⟨Z1218,(R Z5366 u103 103),Z1218,Z1218⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6967,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4390,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1498 u94 94),(R Z5484 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2365,Z6234,Z2365,Z2365⟩,⟨(R Z3206 u94 94),Z7179,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4587 u106 106),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1744,(R Z5654 u103 103),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6494 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z7353 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3797,(R Z7604 u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z1103 86),(R Z5262 u103 103),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u47 Z1986 47),(R Z5775 u106 106),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2807 53),(R (R Z6846 u94 94) u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4270 u103 103),(R Z7743 u94 94),(R u68 Z361 68)⟩,⟨Z1299,Z5389,Z1299,Z1299⟩,⟨Z2223,(R Z6026 u64 64),Z2223,Z2223⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7002,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4472 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),(R Z5521 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2407 47),(R Z6310 u94 94),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u124 Z3296 124),(R Z7200 u116 116),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4648,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u103 103),Z5674,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2620,(R (R Z6564 u94 94) u116 116),Z2620,Z2620⟩,⟨Z3572,Z7425,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R (R Z7650 u94 94) u116 116),(R u68 Z172 68)⟩,⟨Z1137,Z5288,Z1137,Z1137⟩,⟨Z2055,Z5809,Z2055,Z2055⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z418 65),Z4309,(R Z7775 u64 64),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R (R Z5420 u91 91) u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2268 u60 60),(R Z6098 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3039 121),Z7070,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4514 u103 103) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5542 u106 106),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u47 Z2455 47),Z6382,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3352,(R Z7251 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u86 Z901 86),Z4674,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1848 68),Z5704,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2690 u60 60),(R Z6626 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3617,(R Z7448 u94 94),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33717 ok33717)
