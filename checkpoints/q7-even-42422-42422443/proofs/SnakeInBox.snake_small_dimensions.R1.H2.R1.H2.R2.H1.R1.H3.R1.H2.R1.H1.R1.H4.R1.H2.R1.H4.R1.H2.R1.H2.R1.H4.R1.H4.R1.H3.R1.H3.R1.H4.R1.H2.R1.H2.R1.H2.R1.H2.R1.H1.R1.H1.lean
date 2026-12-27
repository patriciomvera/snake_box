import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s37863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1024113) (lf 6936651393026784149524) (lf 90117)) (node (lf 52231030431767) (lf 138547525812278) (lf 8191345257408394657840) (lf 52231030431767)) (node (lf 12685107373) (lf 1144030862041055286) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1130493677161185312) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1384593) (lf 3309863) (lf 6789122477532624715798) (lf 1384593)) (node (lf 10847144904496058220550) (lf 1135026961925505114) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13222035588) (lf 1080980466318344268) (lf 13222035588) (lf 13222035588)) (node (lf 6241853473) (lf 1022425978875985968) (lf 6241853473) (lf 6241853473))) (node (node (lf 1812111379) (lf 3408215) (lf 7969714100451206758426) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 9298113863140357341214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1135026961187111002) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941707) (lf 1130522267685158992) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707987) (lf 131950321729543) (lf 8191291205416773091360) (lf 50031738707987)) (node (lf 103916265447589) (lf 9298239971626505338924) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 1044959917650018318) (lf 119311307530389) (lf 119311307530389)) (node (lf 958515) (lf 8191327223218675843084) (lf 958515) (lf 958515)))) (node (node (node (lf 1335431) (lf 3178765) (lf 8191075026037589147668) (lf 1335431)) (node (lf 122606218076311) (lf 1135009369605242938) (lf 7674701321951836094524) (lf 122606218076311)) (node (lf 1432179320012849182) (lf 1144046255204073526) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 138553297944788) (lf 1130517866417356832) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 1155085) (lf 3473719) (lf 7305658333195195957270) (lf 1155085)) (node (lf 7046832169) (lf 1144040758250029158) (lf 7046832169) (lf 7046832169)) (node (lf 963883583311200390) (lf 1144052852273938508) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1859747) (lf 1022438074040942648) (lf 1859747) (lf 1859747))) (node (node (lf 10182836929063844724740) (lf 3473761) (lf 8191201130125690634266) (lf 10182836929063844724740)) (node (lf 1071953479747289230) (lf 9372026940224896368670) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1712209) (lf 9372081023002843512934) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 6493893502061884063756) (lf 7584194605) (lf 7584194605))) (node (node (lf 102815008776331) (lf 810742499986800684) (lf 7010609514903689986084) (lf 102815008776331)) (node (lf 65425170161703) (lf 8855274923874838855732) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775720983) (lf 1022435872601735188) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566549) (lf 8117243010447808053262) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1613957) (lf 3293461) (lf 8191147083631627206676) (lf 1613957)) (node (lf 2214846481) (lf 139646903238732) (lf 8191291221909447508030) (lf 2214846481)) (node (lf 12685090993) (lf 8043735281518988918842) (lf 12685090993) (lf 12685090993)) (node (lf 52232909873183) (lf 1130507971080994852) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 10671497359) (lf 3309887) (lf 7231970436092025864214) (lf 10671497359)) (node (lf 1417387) (lf 8043555122140730982430) (lf 1417387) (lf 1417387)) (node (lf 6107537483) (lf 9372081009808703979598) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 990895278759051324) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 118208171532435) (lf 3359083) (lf 7231862355198526914592) (lf 118208171532435)) (node (lf 11879686313) (lf 1144008871808253996) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 1130507969470382092) (lf 6107603027) (lf 6107603027)) (node (lf 8523735119) (lf 7674539165976971395084) (lf 8523735119) (lf 8523735119))) (node (node (lf 12684894349) (lf 1144008871808172037) (lf 6936768496512700645414) (lf 12684894349)) (node (lf 12416622745) (lf 9298113875234985246772) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1130506870629826582) (lf 122609976533143) (lf 122609976533143)) (node (lf 15571026104) (lf 7231844330904412749838) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 598021) (lf 3178785) (lf 8191345242015231868948) (lf 598021)) (node (lf 55528894275619) (lf 1144030862041055237) (lf 8560280156475442823248) (lf 55528894275619)) (node (lf 13624729795) (lf 1035930175722520634) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 1022424878693253158) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 3288604689) (lf 3375437) (lf 8191246163922941165590) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 837756398820868126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 9372026969911710318676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145129) (lf 1022431477776384068) (lf 16175145129) (lf 16175145129))) (node (node (lf 5973155865) (lf 3187075) (lf 8191183119025716002848) (lf 5973155865)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1130491476929937422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584161873) (lf 8191102043237306908684) (lf 7584161873) (lf 7584161873))) (node (node (lf 34636831121435) (lf 1135006071204577332) (lf 8191345251910836518950) (lf 34636831121435)) (node (lf 9224218816401005428890) (lf 9372026952319524274228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52233044189211) (lf 1022413882771505178) (lf 52233044189211) (lf 52233044189211)) (node (lf 139105000063196) (lf 7969840194643703595022) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 286727) (lf 3260675) (lf 8191029990041315360788) (lf 286727)) (node (lf 86441664369572064459407374) (lf 927843786880041018) (lf 7674692312553558081592) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 1144031961552699446) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 1022418281220735008) (lf 8389369947) (lf 8389369947))) (node (node (lf 1006739467) (lf 3457325) (lf 7674566193072293806102) (lf 1006739467)) (node (lf 15503532199) (lf 126452897726564) (lf 15503532199) (lf 15503532199)) (node (lf 47834058006599) (lf 1144031961552699468) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 1022438073504071728) (lf 729169) (lf 729169))) (node (node (lf 10403094675) (lf 3539287) (lf 6936714446720102334490) (lf 10403094675)) (node (lf 11879669903) (lf 9371909846634584522782) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967695) (lf 9371981937213971415130) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958091) (lf 1130525566220091472) (lf 1958091) (lf 1958091))) (node (node (lf 10404369013426501148690) (lf 981871589245796382) (lf 8191345248612301635616) (lf 10404369013426501148690)) (node (lf 846777897163571348) (lf 98961147215924) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510599237781) (lf 1022407285298987028) (lf 121510599237781) (lf 121510599237781)) (node (lf 811091) (lf 5903624714399380570126) (lf 811091) (lf 811091)))) (node (node (node (lf 1597579) (lf 3293453) (lf 6936714443421567451156) (lf 1597579)) (node (lf 105014031999119) (lf 1144016568860000314) (lf 8560172059089269456956) (lf 105014031999119)) (node (lf 1564831) (lf 981886979388571706) (lf 1564831) (lf 1564831)) (node (lf 8523604059) (lf 1130524463487221792) (lf 8523604059) (lf 8523604059))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 6789194535126662774806) (lf 81000834017446539126980612)) (node (lf 12416524455) (lf 1135039056553410672) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 9298122896727891165262) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 1022421581634715708) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12147925139) (lf 3424613) (lf 8191237158922709663770) (lf 12147925139)) (node (lf 1450033) (lf 7600869300864496861228) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 1022398488668962828) (lf 5436448841) (lf 5436448841)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805797005) (lf 954857687928700972) (lf 8191201135623248773156) (lf 10805797005)) (node (lf 93696104730989123407855638) (lf 954862082686812212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1130525562193559572) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 6493947546356924235790) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 319495) (lf 3227927) (lf 8191183112428646236180) (lf 319495)) (node (lf 10805829777) (lf 1135020364721520718) (lf 8117459212916736180292) (lf 10805829777)) (node (lf 855787295642878112) (lf 9298113878533520130106) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 69825364353055) (lf 1022431475628900388) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 113810124955787) (lf 3178821) (lf 8117414151631694954518) (lf 113810124955787)) (node (lf 1400995) (lf 810734799445983262) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 9371909876321398472788) (lf 14698537163) (lf 14698537163)) (node (lf 1071984270166999206) (lf 1130525564877914172) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 963857191877664902) (lf 3506539) (lf 6494001599448057430048) (lf 963857191877664902)) (node (lf 16174686377) (lf 8043618180232095678508) (lf 16174686377) (lf 16174686377)) (node (lf 5839151123) (lf 1022431474018287628) (lf 5839151123) (lf 5839151123)) (node (lf 1974511) (lf 6493974566855176880140) (lf 1974511) (lf 1974511))) (node (node (lf 14832279693) (lf 98964972421172) (lf 6936804525309719674918) (lf 14832279693)) (node (lf 34638710399003) (lf 9371909858729212428340) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917878962077846) (lf 1130517865746268182) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1007707) (lf 8191075022739054264334) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335897) (lf 3359011) (lf 6493947550754970746902) (lf 335897)) (node (lf 88255274378863047984037892) (lf 981902375571374166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734143692867) (lf 8855473085556978401338) (lf 46734143692867) (lf 46734143692867)) (node (lf 6376104025) (lf 1022438072832983078) (lf 6376104025) (lf 6376104025))) (node (node (lf 10805715087) (lf 3490125) (lf 8560226081394077073430) (lf 10805715087)) (node (lf 95119232770189) (lf 9371783745845017919518) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 892971) (lf 1130524465903140932) (lf 892971) (lf 892971))) (node (node (lf 14563877015) (lf 3416479) (lf 7969840204539308245024) (lf 14563877015)) (node (lf 31339638464533) (lf 9371900847131911159852) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1022418280012775438) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225344864161882050265136) (lf 8117360102938608271372) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 52229017165847) (lf 8926101558) (lf 8560118009296671146032) (lf 52229017165847)) (node (lf 68723570860085) (lf 102261292744758) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961290) (lf 1022421579353014298) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548160517701820) (lf 7674728318260832927758) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 7305604288900155785236) (lf 286739)) (node (lf 88521357582479) (lf 981886982408585274) (lf 7674701319752812838968) (lf 88521357582479)) (node (lf 12685058221) (lf 126450683117622) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1130506871300915232) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3244337) (lf 8560009908611962896406) (lf 9597722763)) (node (lf 2751782949) (lf 138547391594596) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 131948912345164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986931216839938277408) (lf 1044959919931719728) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 12013723795) (lf 3440987) (lf 7674638252865355120666) (lf 12013723795)) (node (lf 16040468623) (lf 9371927861033094037534) (lf 16040468623) (lf 16040468623)) (node (lf 131405532684431) (lf 1080990361923141732) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056395) (lf 1022439175700070488) (lf 2056395) (lf 2056395))) (node (node (lf 12550660251) (lf 1134993976442454046) (lf 6789194542823244169252) (lf 12550660251)) (node (lf 31339772796967) (lf 1080962874132054068) (lf 31339772796967) (lf 31339772796967)) (node (lf 990910679573217428) (lf 846758100450377748) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056419) (lf 6051207674188580175886) (lf 2056419) (lf 2056419)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 8117306064141126238228) (lf 7158066364012550996100)) (node (lf 7010483411371519295630) (lf 116557292929100) (lf 8191291220809935880252) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 1135009369000869946) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1022408385884373028) (lf 6376054815) (lf 6376054815))) (node (node (lf 11611021453) (lf 3359035) (lf 8117360108436166410262) (lf 11611021453)) (node (lf 15637749925) (lf 1144046255808168048) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 9371927887421373104206) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 891816086956720188) (lf 1892455) (lf 1892455))) (node (node (lf 14295670933) (lf 3359079) (lf 8191291202118238208026) (lf 14295670933)) (node (lf 11216124826914660876304) (lf 810742497637990444) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595473) (lf 1130491476795719692) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177901) (lf 8191020978444014092300) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684845205) (lf 94566926286892) (lf 7674728330355460833316) (lf 12684845205)) (node (lf 31339772813337) (lf 1080962874132234292) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 1130491477466808342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 7231817309306648477710) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1368199) (lf 3162395) (lf 8191201126827155750932) (lf 1368199)) (node (lf 2617548835) (lf 981901276059746388) (lf 8191345268403510935620) (lf 2617548835)) (node (lf 104465954111648) (lf 8486466146488078221370) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699612367) (lf 1022438072698765348) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1187857) (lf 3293509) (lf 8191210135125922136086) (lf 1187857)) (node (lf 12550758539) (lf 837756396002263070) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 9371927890719907987540) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 1022431477373730878) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214797335) (lf 3359091) (lf 7231916398394055458848) (lf 2214797335)) (node (lf 3959857203) (lf 9371783753541599313964) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1130524462145044492) (lf 14698586323) (lf 14698586323)) (node (lf 17114718415) (lf 8117288045344570212364) (lf 17114718415) (lf 17114718415))) (node (node (lf 990879889287708812) (lf 954862085975212084) (lf 7305757421183091310630) (lf 990879889287708812)) (node (lf 94905178124558541550600218) (lf 9371927873127721943092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 1130524462816133142) (lf 5973385289) (lf 5973385289)) (node (lf 2056411) (lf 8191093037137563779086) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1106053) (lf 3195173) (lf 7231817313704694988822) (lf 1106053)) (node (lf 6641602578041397330052) (lf 1144031962022789206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 9372026955618059157562) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376071249) (lf 1044959919260631078) (lf 6376071249) (lf 6376071249))) (node (node (lf 11879456909) (lf 3457359) (lf 8560280124589605617686) (lf 11879456909)) (node (lf 103915728511117) (lf 8043708244528061857822) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232104501263) (lf 1144031961552814166) (lf 52232104501263) (lf 52232104501263)) (node (lf 909355) (lf 1022431477910601798) (lf 909355) (lf 909355))) (node (node (lf 12416458905) (lf 3539325) (lf 7969849211738563002400) (lf 12416458905)) (node (lf 93091568025198314593337364) (lf 8855419034664868462636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 1022425976594284558) (lf 51132995510293) (lf 51132995510293)) (node (lf 132506789224625) (lf 8191183108030599725068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17044242358287) (lf 119855693643830) (lf 8560136023695180660784) (lf 17044242358287)) (node (lf 1423205656064065580) (lf 131948912148534) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 104576584825607806998102042) (lf 1022431474957811738) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 8191345238716696985614) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 6493974571253223391252) (lf 1204357)) (node (lf 122606352326799) (lf 1080966174076698682) (lf 8117504242315940200504) (lf 122606352326799)) (node (lf 34638576148511) (lf 1080990361923141686) (lf 34638576148511) (lf 34638576148511)) (node (lf 139103053766869) (lf 1130511269347491872) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 10403045515) (lf 3424565) (lf 7674584207470803320854) (lf 10403045515)) (node (lf 3288670245) (lf 139647037456484) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 1135033558256894028) (lf 118211393151171) (lf 118211393151171)) (node (lf 811075) (lf 1022421581366280248) (lf 811075) (lf 811075))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 6936804518712649908250) (lf 7748434236364146507923)) (node (lf 16040386703) (lf 1144001175227236382) (lf 16040386703) (lf 16040386703)) (node (lf 8781587041621250719886) (lf 1144046255204073572) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941613) (lf 1130525567025397852) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 1144001175226662919) (lf 8191147092427720228900) (lf 12550627467)) (node (lf 31339772698647) (lf 7600896326860307644468) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130511268542185492) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7010438366023221690382) (lf 1859763) (lf 1859763)))) (node (node (node (lf 565253) (lf 3178773) (lf 8191102047635353419796) (lf 565253)) (node (lf 8191210140627843072142) (lf 138547391594572) (lf 8191345264005464424508) (lf 8191210140627843072142)) (node (lf 12819341473) (lf 8486430117691059191866) (lf 12819341473) (lf 12819341473)) (node (lf 52232909938767) (lf 1022420480512458788) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9961376916589078724614) (lf 3506491) (lf 7010591492808599076886) (lf 9961376916589078724614)) (node (lf 1400875) (lf 6641602572536254922782) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1144027563506303054) (lf 7047094345) (lf 7047094345)) (node (lf 65427989127207) (lf 1130517868296405052) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 84022336846697872777953286) (lf 3211625) (lf 6493992592248802672672) (lf 84022336846697872777953286)) (node (lf 1450153) (lf 837764092583657516) (lf 1450153) (lf 1450153)) (node (lf 131955422773392) (lf 1022418279878557708) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523751535) (lf 7305586270103599759372) (lf 8523751535) (lf 8523751535))) (node (node (lf 14832607387) (lf 1135001672419213317) (lf 8191291207615796346916) (lf 14832607387)) (node (lf 1405154423310975000) (lf 9371873829932193398836) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610110881991) (lf 828744801452490774) (lf 122610110881991) (lf 122610110881991)) (node (lf 1900760) (lf 6493974567954688507918) (lf 1900760) (lf 1900760)))) (node (node (node (lf 204807) (lf 3408159) (lf 8191210134026410508308) (lf 204807)) (node (lf 12013854883) (lf 1080980467727859796) (lf 8191345269503022563398) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 8486484160886587736122) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122609976598687) (lf 1022418281623388198) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5435957263) (lf 3227975) (lf 8117450180428713984022) (lf 5435957263)) (node (lf 33538393350181) (lf 1134993975837900830) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140365) (lf 8855473099850629562452) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282160193960348811304) (lf 1022439173955239998) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3825410069) (lf 3506547) (lf 8560081971703559094304) (lf 3825410069)) (node (lf 12148170899) (lf 1135001672419475500) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1022398488803180558) (lf 14430134467) (lf 14430134467)) (node (lf 7584211049) (lf 7231862344203410636812) (lf 7584211049) (lf 7584211049))) (node (node (lf 990895282853150860) (lf 98965107015732) (lf 8191210143922015158310) (lf 990895282853150860)) (node (lf 105015911276699) (lf 1144013269855141940) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 1044959918186889238) (lf 14564368537) (lf 14564368537)) (node (lf 8389566525) (lf 6936804512115580141582) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1187973) (lf 3162407) (lf 8191048005539336503318) (lf 1187973)) (node (lf 810742502202318980) (lf 1080983766396960858) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97926090784102505085681668) (lf 1135020364117164108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376005665) (lf 1130506872374657072) (lf 6376005665) (lf 6376005665))) (node (node (lf 14027202705) (lf 3424597) (lf 6936696432321592819738) (lf 14027202705)) (node (lf 130303739076749) (lf 7896161313535881281566) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 9372026971011221946454) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 109412288176133264657432618) (lf 1022439174492110918) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1269787) (lf 3441023) (lf 8117450185926272122912) (lf 1269787)) (node (lf 101716973740197) (lf 1135001672419672108) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 1022438071222370318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919390896) (lf 8117423153333391573004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52228882915343) (lf 131948911968263) (lf 8191237171017337569328) (lf 52228882915343)) (node (lf 16980091067) (lf 1135020364117164086) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1022439171539320858) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555359906676926) (lf 5903633724897170210836) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 7305586274501646270484) (lf 286725)) (node (lf 52231030431759) (lf 139646903238710) (lf 8560280138883256778800) (lf 52231030431759)) (node (lf 139100906021037) (lf 1035945568885194806) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 1022408385615937568) (lf 1810525) (lf 1810525))) (node (node (lf 1384601) (lf 3326247) (lf 6936696430122569564182) (lf 1384601)) (node (lf 88859811120682653817520134) (lf 1144034161046044762) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 116561454579844) (lf 1135023662652096588) (lf 116561454579844) (lf 116561454579844)) (node (lf 761937) (lf 1022431476434206768) (lf 761937) (lf 761937))) (node (node (lf 5570207763) (lf 3424599) (lf 8117288053041151606810) (lf 5570207763)) (node (lf 8707709976289488486540) (lf 9371900839435329765406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 1144034160576069722) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941675) (lf 1022438075651555408) (lf 1941675) (lf 1941675))) (node (node (lf 50031738707979) (lf 774706006386376734) (lf 8560226086891635212320) (lf 50031738707979)) (node (lf 101716973625493) (lf 9372026947921477763116) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 1022399588717477908) (lf 121510330785941) (lf 121510330785941)) (node (lf 974947) (lf 8191345237617185357836) (lf 974947) (lf 974947)))) (node (node (node (lf 1597575) (lf 3195149) (lf 8560009907512451268628) (lf 1597575)) (node (lf 105014032031887) (lf 1135009369000722439) (lf 8117423179721670639676) (lf 105014032031887)) (node (lf 1564859) (lf 1144052852273938486) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1022435873407041568) (lf 1826911) (lf 1826911))) (node (node (lf 42334217707533) (lf 3506487) (lf 7674593214670058078230) (lf 42334217707533)) (node (lf 7046897705) (lf 1135039055815114757) (lf 7046897705) (lf 7046897705)) (node (lf 1035941177349128326) (lf 9298113889528636407886) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930430971973) (lf 1130524465097834552) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10182981044251920580612) (lf 3490145) (lf 7674728324857902694426) (lf 10182981044251920580612)) (node (lf 1071961176731369614) (lf 9372080983420424912926) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5436465229) (lf 9372081028500401651824) (lf 5436465229) (lf 5436465229)) (node (lf 8389501029) (lf 5534689831825006821388) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073901723) (lf 94566925910060) (lf 7231970443788607258660) (lf 120409073901723)) (node (lf 65424633159703) (lf 9297996781644673400884) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1022438071625023508) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 8191029986742780477454) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 3326229) (lf 8560081965106489327636) (lf 1105927)) (node (lf 1297054836638023696) (lf 139646433067015) (lf 8191327250706466537534) (lf 1297054836638023696)) (node (lf 12685090977) (lf 954865382295502906) (lf 12685090977) (lf 12685090977)) (node (lf 69825364451359) (lf 1022424878559035428) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 113810124972175) (lf 3350935) (lf 7305757412386998288406) (lf 113810124972175)) (node (lf 11611234467) (lf 9297933719155262193694) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 8043744303011894837332) (lf 6107553867) (lf 6107553867)) (node (lf 131407277777095) (lf 1022438074309378108) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 711652314142883974) (lf 3391851) (lf 7674584212968361459744) (lf 711652314142883974)) (node (lf 11879686289) (lf 837764093791649836) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 1022424876948422668) (lf 5704933443) (lf 5704933443)) (node (lf 16175194343) (lf 8117261023746805940236) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832377997) (lf 1144008872278605868) (lf 7674638259462424887334) (lf 14832377997)) (node (lf 1515689) (lf 9371900851529957670964) (lf 1515689) (lf 1515689)) (node (lf 999917878962176198) (lf 1022424877619511318) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056315) (lf 7674566188674247294990) (lf 2056315) (lf 2056315)))) (node (node (node (lf 204817) (lf 3211553) (lf 8560289130689348747284) (lf 204817)) (node (lf 55528894308389) (lf 1144030862511161428) (lf 8560289163674697580624) (lf 55528894308389)) (node (lf 14161600707) (lf 1080966172667314234) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088606) (lf 1022425978204897318) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 5436088337) (lf 3391821) (lf 7969930271034297679894) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 8486340030305348829214) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 9372081013107238862932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582760) (lf 1022435875822960708) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10268893333) (lf 3219847) (lf 7010609512704666730528) (lf 10268893333)) (node (lf 33538930286629) (lf 8043735273822407524396) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 1022407284896333838) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 7010555458514021908492) (lf 7584161841) (lf 7584161841))) (node (node (lf 52229017165851) (lf 1144013270325116980) (lf 6936804530807277813808) (lf 52229017165851)) (node (lf 9224227823600260169882) (lf 9372080995515052818484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278171) (lf 1022418280818081818) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105000063164) (lf 8117414147233648443406) (lf 139105000063164) (lf 139105000063164))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 5903651739295679725588) (lf 155659)) (node (lf 88521357615255) (lf 954865384510095418) (lf 8117414170323392626744) (lf 88521357615255)) (node (lf 1548461) (lf 1080983764853276726) (lf 1548461) (lf 1548461)) (node (lf 51133398294605) (lf 1130504672277626912) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1812045835) (lf 3522861) (lf 7969714098252183502870) (lf 1812045835)) (node (lf 15503515811) (lf 131950321729636) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1080983764853276748) (lf 56630687899719) (lf 56630687899719)) (node (lf 5973352481) (lf 1130524464560963632) (lf 5973352481) (lf 5973352481))) (node (node (lf 12013707411) (lf 3211609) (lf 7231862351899992031258) (lf 12013707411)) (node (lf 12819243175) (lf 981871586896986142) (lf 12819243175) (lf 12819243175)) (node (lf 113813078204559) (lf 9298239996915272777818) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958059) (lf 1044959922079203408) (lf 1958059) (lf 1958059))) (node (node (lf 10404369013426501148682) (lf 1080950780913909790) (lf 8560280130087163756576) (lf 10404369013426501148682)) (node (lf 828761849185206420) (lf 954862082686631988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307415701) (lf 1022408384810631188) (lf 119311307415701) (lf 119311307415701)) (node (lf 811059) (lf 6936642382528994508814) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 3326221) (lf 7010501419716539875348) (lf 1335443)) (node (lf 122606218043535) (lf 1144016568389681159) (lf 7969885255928744820796) (lf 122606218043535)) (node (lf 2089151) (lf 102261292892218) (lf 2089151) (lf 2089151)) (node (lf 6376087583) (lf 1022439171941974048) (lf 6376087583) (lf 6376087583))) (node (node (lf 9887797121270329483268) (lf 3227961) (lf 6936768487716607623190) (lf 9887797121270329483268)) (node (lf 15637749927) (lf 1144046255204073477) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 9371909873022863589454) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280612) (lf 882808887701962812) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14295408787) (lf 3457381) (lf 7674737332057157451802) (lf 14295408787)) (node (lf 1369121227708629008) (lf 7822230229749414133804) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 62127843418185) (lf 1022399588180606988) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389500973) (lf 6936642381429482881036) (lf 8389500973) (lf 8389500973))) (node (node (lf 12684894363) (lf 963864887183458348) (lf 7231979450987862016036) (lf 12684894363)) (node (lf 93696104730988573316399126) (lf 963869282075770932) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 1044959918052671508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 6789095451536813932558) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 581639) (lf 3277079) (lf 7305757411287486660628) (lf 581639)) (node (lf 1319065) (lf 1135020364855738446) (lf 8191246189211708604484) (lf 1319065)) (node (lf 104466222612656) (lf 9371900854828492554298) (lf 104466222612656) (lf 104466222612656)) (node (lf 122610245099727) (lf 1130517866685792292) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 13892706443) (lf 3195205) (lf 8191201127926667378710) (lf 13892706443)) (node (lf 1532075) (lf 8043591150937750011934) (lf 1532075) (lf 1532075)) (node (lf 13893197963) (lf 981901273710936148) (lf 13893197963) (lf 13893197963)) (node (lf 1071983720075411622) (lf 1044938474623098940) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 963857191810515078) (lf 3285391) (lf 7674593220167616217120) (lf 963857191810515078)) (node (lf 16174686353) (lf 837764095402262572) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 1022435872064864268) (lf 6107586627) (lf 6107586627)) (node (lf 17114718439) (lf 6936696424625011425292) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832607381) (lf 837768495663366196) (lf 7674674288259443916838) (lf 14832607381)) (node (lf 33539064422427) (lf 981883681524891700) (lf 33539064422427) (lf 33539064422427)) (node (lf 999917328870719638) (lf 972859989528608790) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007675) (lf 8560009904213916385294) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598041) (lf 3424547) (lf 6789095455934860443670) (lf 598041)) (node (lf 88255274414891845003001860) (lf 1135024762768031830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128323) (lf 9298194943326812946490) (lf 46734412128323) (lf 46734412128323)) (node (lf 6376104017) (lf 1130524463889874982) (lf 6376104017) (lf 6376104017))) (node (node (lf 11879456911) (lf 3359055) (lf 8117540252421261557782) (lf 11879456911)) (node (lf 103915460059277) (lf 1134993975838081054) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 1035945568885309526) (lf 52232238784583) (lf 52232238784583)) (node (lf 909411) (lf 1022439174357893188) (lf 909411) (lf 909411))) (node (node (lf 10805780629) (lf 3441021) (lf 8117414157129253093408) (lf 10805780629)) (node (lf 64325255864341) (lf 8043744281021662281772) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076869) (lf 846754801915494414) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192074449) (lf 8191147079233580695564) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636831121423) (lf 9060319286) (lf 7010609521500759752752) (lf 34636831121423)) (node (lf 68723570860077) (lf 1080966172666970166) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608357357961242) (lf 1130507970409906202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 7969876223440722624526) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 7674539170375017906196) (lf 548883)) (node (lf 105014166282391) (lf 102261292744709) (lf 8117423177522647384120) (lf 105014166282391)) (node (lf 16980091061) (lf 131948912345142) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1022421579755667488) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403029131) (lf 3260721) (lf 6789140491931134230550) (lf 10403029131)) (node (lf 3288670247) (lf 138546787418119) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 138546787418188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 846777891659677752) (lf 1859683) (lf 1859683))) (node (node (lf 14161207443) (lf 3473755) (lf 8117360110635189665818) (lf 14161207443)) (node (lf 11476983951) (lf 1035914782559731742) (lf 11476983951) (lf 11476983951)) (node (lf 131406606491791) (lf 1135033558256894052) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056363) (lf 1130525566756962392) (lf 2056363) (lf 2056363))) (node (node (lf 14698143899) (lf 1134993975837704199) (lf 6936768495413189017636) (lf 14698143899)) (node (lf 34638441930791) (lf 1135006070465806388) (lf 34638441930791) (lf 34638441930791)) (node (lf 972894631594852500) (lf 1022420479438716948) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056403) (lf 6493929531958414721038) (lf 2056403) (lf 2056403)))) (node (node (node (lf 106501) (lf 3260687) (lf 8191093040436098662420) (lf 106501)) (node (lf 8191075032088930599054) (lf 119855827861580) (lf 8560226102284798001212) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 1144016568389828666) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 1022413883442593828) (lf 8523604047) (lf 8523604047))) (node (node (lf 774698310208405636) (lf 3391803) (lf 8191147084731138834454) (lf 774698310208405636)) (node (lf 12416589993) (lf 1144052852743716988) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1035941170838798414) (lf 5973286981) (lf 5973286981)) (node (lf 65428391796839) (lf 1022425979681292348) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7822230218758660702340) (lf 3424615) (lf 8560226083593100328986) (lf 7822230218758660702340)) (node (lf 1450157) (lf 8855247897879028072492) (lf 1450157) (lf 1450157)) (node (lf 16107839694) (lf 1022407284762116108) (lf 16107839694) (lf 16107839694)) (node (lf 16980484269) (lf 6493929530858903093260) (lf 16980484269) (lf 16980484269))) (node (node (lf 14832328853) (lf 1035922481221517356) (lf 8117450188125295378468) (lf 14832328853)) (node (lf 11511025036863824265240) (lf 1135006070465986612) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110882003) (lf 1022407285433204758) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 7674539167076483022862) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1630343) (lf 3195163) (lf 8560136008302017871892) (lf 1630343)) (node (lf 87650737709102135901454371) (lf 116557158842452) (lf 8560280149878373056580) (lf 87650737709102135901454371)) (node (lf 103366442483872) (lf 9298122885732774887482) (lf 103366442483872) (lf 103366442483872)) (node (lf 122610245034143) (lf 1130524463755657252) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1140973581) (lf 3342661) (lf 8560145016600784257046) (lf 1140973581)) (node (lf 1417261) (lf 981871586225602590) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 1080980466318475348) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454227529) (lf 1130517868430622782) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3825410071) (lf 3391859) (lf 7674638256163890004000) (lf 3825410071)) (node (lf 3959873587) (lf 954857684640301100) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1022439170599796748) (lf 14295916739) (lf 14295916739)) (node (lf 2089199) (lf 8191075021639542636556) (lf 2089199) (lf 2089199))) (node (node (lf 990895282853200020) (lf 954862086109429812) (lf 8191201136722760400934) (lf 990895282853200020)) (node (lf 94905178115550791936065562) (lf 1035926877187637300) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 999881587292880918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056379) (lf 7674638246268285353998) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187975) (lf 3227941) (lf 7305604289999667413014) (lf 1187975)) (node (lf 774711505958748292) (lf 1144031962157006934) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55530505183301) (lf 9372080998813587701818) (lf 55530505183301) (lf 55530505183301)) (node (lf 778329) (lf 1022418282294476848) (lf 778329) (lf 778329))) (node (node (lf 14026940557) (lf 3490127) (lf 8560289131788860375062) (lf 14026940557)) (node (lf 130304812916909) (lf 8486430102297896402974) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 9298194958719975735382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811083) (lf 1022435875957178438) (lf 811083) (lf 811083))) (node (node (lf 14563942553) (lf 3359103) (lf 8191210140623480274976) (lf 14563942553)) (node (lf 93091568007182266614972436) (lf 9298140892434703007788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400632900) (lf 1022431474152505358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 7010609501709550452748) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636696870935) (lf 8926298166) (lf 8117423173124600873008) (lf 34636696870935)) (node (lf 12685107381) (lf 138546787221558) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350227) (lf 1130517866014703642) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204511707358) (lf 8560280120191559106574) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 6789122476433113088020) (lf 1335429)) (node (lf 122608365609119) (lf 1080966172666970119) (lf 8191291218610912624696) (lf 122608365609119)) (node (lf 69823216705591) (lf 1135033558256894006) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 1022425977802244128) (lf 14832853205) (lf 14832853205))) (node (node (lf 13624270987) (lf 3473717) (lf 8191093041535610290198) (lf 13624270987)) (node (lf 3825541157) (lf 1135033558861054054) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 1144040757645852748) (lf 127007486173379) (lf 127007486173379)) (node (lf 811043) (lf 1022424879901212728) (lf 811043) (lf 811043))) (node (node (lf 1220629) (lf 3375457) (lf 7674674281662374150170) (lf 1220629)) (node (lf 16040583311) (lf 9298194927933650157598) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297806) (lf 1144052852273938532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194661) (lf 1044959922884509788) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698111115) (lf 1144001175831429150) (lf 6936804524210208047140) (lf 14698111115)) (node (lf 65424767508519) (lf 7822257255745224917044) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232775721043) (lf 1022425976996937748) (lf 52232775721043) (lf 52232775721043)) (node (lf 1728691) (lf 7231799294908138962958) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1155205) (lf 3195157) (lf 6789194534027151147028) (lf 1155205)) (node (lf 8191210140077751713934) (lf 138546787221511) (lf 8560289152679581302844) (lf 8191210140077751713934)) (node (lf 12819308721) (lf 8855364999165921312826) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 846766898154012708) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370651179753903570950) (lf 3522875) (lf 7674674279463350894614) (lf 81605370651179753903570950)) (node (lf 3959791659) (lf 774706000950558750) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 9298194954321929224270) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 972880880249536572) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84023517438318590189256710) (lf 3228009) (lf 6789140497428692369440) (lf 84023517438318590189256710)) (node (lf 1450129) (lf 954857684640120876) (lf 1450129) (lf 1450129)) (node (lf 16107839632) (lf 846753702403866636) (lf 16107839632) (lf 16107839632)) (node (lf 7584211023) (lf 7674521151578461880332) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805747853) (lf 1135001673023848492) (lf 8191327236412815376420) (lf 10805747853)) (node (lf 12416622761) (lf 8043735278220454035508) (lf 12416622761) (lf 12416622761)) (node (lf 122610110881943) (lf 846759199962005526) (lf 122610110881943) (lf 122610110881943)) (node (lf 1900728) (lf 6789122473134578204686) (lf 1900728) (lf 1900728)))) (node (node (node (lf 335879) (lf 3440927) (lf 8191237155624174780436) (lf 335879)) (node (lf 12013887651) (lf 1080980467862077524) (lf 8117540284307098763344) (lf 12013887651)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 846767996055027750) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2214731789) (lf 3260743) (lf 8191237156723686408214) (lf 2214731789)) (node (lf 26941055082509) (lf 1144001175226859550) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 9298194957620464107604) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282160193960214593576) (lf 1130525565012131902) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5972893717) (lf 3539315) (lf 6936804522011184791584) (lf 5972893717)) (node (lf 12550824099) (lf 1144008871808434220) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1022399588314824718) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 7674584201973245181964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 1080962875541815348) (lf 8117450189224807006246) (lf 1302559)) (node (lf 9224227824150620029098) (lf 9298194940028278063156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311374647448) (lf 1022405086678351898) (lf 119311374647448) (lf 119311374647448)) (node (lf 8389369917) (lf 8117396132835138928654) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1253509) (lf 3211559) (lf 8559982887014198624278) (lf 1253509)) (node (lf 1368103) (lf 1135026961187028997) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1144027563506122828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778273) (lf 1022421580829409328) (lf 778273) (lf 778273))) (node (node (lf 7674638256168252850316) (lf 3473749) (lf 7010483408616565243930) (lf 7674638256168252850316)) (node (lf 130304812884109) (lf 8043735266125826129950) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 9372081014206750490710) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958125) (lf 1130525565549002822) (lf 1958125) (lf 1958125))) (node (node (lf 32437673615379) (lf 3473791) (lf 8117459193125526880288) (lf 32437673615379)) (node (lf 101716973740181) (lf 1144008871808630828) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 1130524462279262222) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367650955440) (lf 8191210129628363997196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 52231030431771) (lf 131950455947318) (lf 8117504237917893689392) (lf 52231030431771)) (node (lf 103916399665325) (lf 1144027563506122806) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029675162) (lf 1130525562596212762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849841) (lf 6124994653782087483412) (lf 8523849841) (lf 8523849841)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 7674521155976508391444) (lf 90119)) (node (lf 86440483642843358226989070) (lf 139647037456438) (lf 8560289146082511536176) (lf 86440483642843358226989070)) (node (lf 16980091067) (lf 1080981565829988406) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 1022413883174158368) (lf 6241869909) (lf 6241869909))) (node (node (lf 756688309946728580) (lf 3375405) (lf 7010483406417541988374) (lf 756688309946728580)) (node (lf 10847144912192706764806) (lf 1144034161180262490) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14228693124) (lf 1144030862041055308) (lf 14228693124) (lf 14228693124)) (node (lf 6241787937) (lf 1022435874480783408) (lf 6241787937) (lf 6241787937))) (node (node (lf 1812127763) (lf 3473751) (lf 8191075029336124031002) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 8043744273325080887326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606508239) (lf 8855473103149164445786) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958115) (lf 1130524466708447312) (lf 1958115) (lf 1958115))) (node (node (lf 10404224882845061103626) (lf 837756401169678366) (lf 8117540257918819696672) (lf 10404224882845061103626)) (node (lf 103915996881045) (lf 9372080991117006307372) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1022401787740766228) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 5534689832924518449166) (lf 974931) (lf 974931)))) (node (node (node (lf 1204363) (lf 3244301) (lf 6493992585651732906004) (lf 1204363)) (node (lf 122606218076303) (lf 1135009369739460666) (lf 8191210156016643063868) (lf 122606218076303)) (node (lf 12819325087) (lf 927843783054819386) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1130522264463933472) (lf 6376087639) (lf 6376087639))) (node (node (lf 9887652990688889487364) (lf 3522871) (lf 8117315072439892623382) (lf 9887652990688889487364)) (node (lf 11342766245) (lf 1135039056419192944) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 8043744299713359953998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 59930430971941) (lf 1130525564609478712) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10182981059645284720644) (lf 3514795) (lf 7969876230037792391194) (lf 10182981059645284720644)) (node (lf 1071961176731336846) (lf 810742494550982700) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434573) (lf 138001326563388) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645))) (node (node (lf 8043618172539877081226) (lf 837764097616855084) (lf 7674692301558441803812) (lf 8043618172539877081226)) (node (lf 93694038668630720082395158) (lf 9371783757939645825076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 1130524462681915412) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564565) (lf 8559964868217642598414) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 122887) (lf 3162391) (lf 6936804515414115024916) (lf 122887)) (node (lf 1319071) (lf 139647037456460) (lf 8191345265104976052286) (lf 1319071)) (node (lf 12685025441) (lf 8486457139288823463994) (lf 12685025441) (lf 12685025441)) (node (lf 69825364418639) (lf 1130511269615927332) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13892722831) (lf 3547567) (lf 7674692293861860409366) (lf 13892722831)) (node (lf 12550774955) (lf 9371720695450234617886) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 963886875201421396) (lf 6107521035) (lf 6107521035)) (node (lf 128108608413863) (lf 999902478013808700) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7895918115861830975622) (lf 3441003) (lf 7969732118148251156512) (lf 7895918115861830975622)) (node (lf 16174686381) (lf 7822257251347178405932) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 1130511268005314572) (lf 6107619411) (lf 6107619411)) (node (lf 17114734831) (lf 8191048000041778364428) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832607393) (lf 1144008871808172039) (lf 8191147093527231856678) (lf 14832607393)) (node (lf 1515673) (lf 8043744285419708792884) (lf 1515673) (lf 1515673)) (node (lf 999917878962176150) (lf 1022425977131155478) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1024123) (lf 7969714093854136991758) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335889) (lf 3244321) (lf 5903651740395191353366) (lf 335889)) (node (lf 55528894341157) (lf 1144030862041055239) (lf 8191345279398627213400) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1135009369001066554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530023070) (lf 1022431475763118118) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5436219409) (lf 3440973) (lf 8117504223624242528278) (lf 5436219409)) (node (lf 103915728511147) (lf 8855274911780210950174) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939107644646129676) (lf 8855419057754612645974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 1130522266879852612) (lf 893027) (lf 893027))) (node (node (lf 10805780631) (lf 3375485) (lf 7231970441589584003104) (lf 10805780631)) (node (lf 33538930286613) (lf 8855392013067104190508) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 1022408384407977998) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129454063665) (lf 7231916387398939181068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18144022421519) (lf 1144013270459334708) (lf 7674674293757002055728) (lf 18144022421519)) (node (lf 1548349) (lf 102259682132022) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 846761398985261082) (lf 52232909905947) (lf 52232909905947)) (node (lf 139104999932092) (lf 8191201123528620867598) (lf 139104999932092) (lf 139104999932092))))) (node (node (node (node (lf 286731) (lf 3326211) (lf 6493947549655459119124) (lf 286731)) (node (lf 88521357615247) (lf 954865384644313146) (lf 8191201146618365050936) (lf 88521357615247)) (node (lf 16980091053) (lf 1135026961187029046) (lf 16980091053) (lf 16980091053)) (node (lf 68725718605909) (lf 846764697520144416) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 2885787659) (lf 3178801) (lf 8117288050842128351254) (lf 2885787659)) (node (lf 1035920284480454790) (lf 131950455947364) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 1135026961187029068) (lf 56630687948871) (lf 56630687948871)) (node (lf 729121) (lf 1022439173015715888) (lf 729121) (lf 729121))) (node (node (lf 14161191059) (lf 3359067) (lf 7674584209669826576410) (lf 14161191059)) (node (lf 11879637135) (lf 8855419026968287068190) (lf 11879637135) (lf 11879637135)) (node (lf 122609439694991) (lf 9372026973210245202010) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859787) (lf 1022438076188426328) (lf 1859787) (lf 1859787))) (node (node (lf 10671579283) (lf 1080950779503951879) (lf 8560289137286418513952) (lf 10671579283)) (node (lf 846776247694688404) (lf 981883680853508148) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510330671253) (lf 1022413882368851988) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 5682272792713718054926) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 3162383) (lf 7231862348601457147924) (lf 1597587)) (node (lf 122608365592727) (lf 1144016568994218042) (lf 8191246184813662093372) (lf 122608365592727)) (node (lf 17114325151) (lf 1035930175722324026) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1130525562998865952) (lf 6376054863) (lf 6376054863))) (node (node (lf 9731940491) (lf 3277113) (lf 7231916392896497319958) (lf 9731940491)) (node (lf 11879653541) (lf 1144046255673950320) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 8855419053356566134862) (lf 5973286983) (lf 5973286983)) (node (lf 107598382910851810972958756) (lf 1022424880169648188) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 12147957909) (lf 3506533) (lf 7969930273233320935450) (lf 12147957909)) (node (lf 1369155862660481040) (lf 7896017206044386557996) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 7583965261) (lf 1022401787203895308) (lf 7583965261) (lf 7583965261)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832378011) (lf 981879285692973100) (lf 8117423166527531106340) (lf 14832378011)) (node (lf 1515577) (lf 981883680853688372) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1022401787874983958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 6936669404126758780942) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1171591) (lf 3293463) (lf 7674692292762348781588) (lf 1171591)) (node (lf 1319057) (lf 1144027564110495822) (lf 8117504248913009967172) (lf 1319057)) (node (lf 104466222612640) (lf 8043744288718243676218) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202699612375) (lf 1022435873675477028) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13892837519) (lf 3227973) (lf 8560136009401529499670) (lf 13892837519)) (node (lf 1400971) (lf 9297969747952281223198) (lf 1400971) (lf 1400971)) (node (lf 14698504387) (lf 8855419056655101018196) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 1044959920737026108) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 3457393) (lf 8191102054232423186464) (lf 1253401)) (node (lf 1466419) (lf 8855274919476792344620) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1130522263121756172) (lf 6107586579) (lf 6107586579)) (node (lf 16040911055) (lf 7231844329804901122060) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832607373) (lf 98965106819124) (lf 8117396146029278461990) (lf 14832607373)) (node (lf 94905178124558541550665770) (lf 8855419039062914973748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1022435872735952918) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 6936714440123032567822) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598057) (lf 3457315) (lf 6936669408524805292054) (lf 598057)) (node (lf 95119098552483) (lf 1135024762163740679) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530505150531) (lf 9371981919621785370682) (lf 55530505150531) (lf 55530505150531)) (node (lf 778333) (lf 1022439172344627238) (lf 778333) (lf 778333))) (node (node (lf 14026940559) (lf 3408207) (lf 8191327228716233981974) (lf 14026940559)) (node (lf 103915728511141) (lf 1144001175227039774) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 1080981565830103126) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007727) (lf 1130525565414785092) (lf 1007727) (lf 1007727))) (node (node (lf 12416393365) (lf 3473789) (lf 8191201133424225517600) (lf 12416393365)) (node (lf 33538661720085) (lf 9298122878036193493036) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 1022420479036063758) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057856721) (lf 8560081960708442816524) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52229017165839) (lf 113258757996598) (lf 7674692308155511570480) (lf 52229017165839)) (node (lf 68723570810925) (lf 1135009369000722486) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608357357895706) (lf 1022424877887946778) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800687) (lf 8117450176030667472910) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 8117261028144852451348) (lf 77978150488493595035746308)) (node (lf 122606352326807) (lf 102263507681338) (lf 8191210153817619808312) (lf 122606352326807)) (node (lf 16980091053) (lf 138546787418166) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1130507970812559392) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476770955) (lf 3309873) (lf 6936714444521079078934) (lf 11476770955)) (node (lf 3825541159) (lf 138547525812324) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 139646433263692) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827491) (lf 1022420481854636088) (lf 827491) (lf 827491))) (node (node (lf 12013756563) (lf 3490139) (lf 8191147086930162090010) (lf 12013756563)) (node (lf 12819193999) (lf 1080950779504525342) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 1144040757645852772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1663147) (lf 1044959922616074328) (lf 1663147) (lf 1663147))) (node (node (lf 12550627475) (lf 1134993976576671774) (lf 7010555471708161441828) (lf 12550627475)) (node (lf 34638441930775) (lf 1144013269854765108) (lf 34638441930775) (lf 34638441930775)) (node (lf 990909030104334484) (lf 1130506870495608852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056371) (lf 6789077437138304417806) (lf 2056371) (lf 2056371)))) (node (node (node (lf 172037) (lf 3293455) (lf 6789149498030877360148) (lf 172037)) (node (lf 8191210140627843104918) (lf 131950321729612) (lf 8117540273311982485564) (lf 8191210140627843104918)) (node (lf 12819341497) (lf 8043708259921224646714) (lf 12819341497) (lf 12819341497)) (node (lf 6375989279) (lf 1022418281489170468) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 3440955) (lf 8560081966206000955414) (lf 1171471)) (node (lf 15637815465) (lf 1144052852273938439) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1080977167783592014) (lf 7047028805) (lf 7047028805)) (node (lf 61029942616103) (lf 936852083230507068) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1237015) (lf 3457383) (lf 8191345245313766752282) (lf 1237015)) (node (lf 11879686289) (lf 9297969755648862617644) (lf 11879686289) (lf 11879686289)) (node (lf 14027440272) (lf 1022408384273760268) (lf 14027440272) (lf 14027440272)) (node (lf 138554573168812) (lf 6789077436038792790028) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 12684845197) (lf 1080958477495304236) (lf 8191237164420267802660) (lf 12684845197)) (node (lf 11511025036863824265240) (lf 1144013269854945332) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748167) (lf 1022408384944848918) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 8117261024846317568014) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 57349) (lf 3244315) (lf 7231979442191768993812) (lf 57349)) (node (lf 11208532131) (lf 116557293060180) (lf 8191291226307494019142) (lf 11208532131)) (node (lf 1597507) (lf 9371909862027747311674) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 1022439172210409508) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214731791) (lf 3162439) (lf 7674728322658879438870) (lf 2214731791)) (node (lf 26941055131661) (lf 86868129923102) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 1135023662652227668) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807456308923179341512744) (lf 1130522266477199422) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5972893719) (lf 3424627) (lf 8117360113933724549152) (lf 5972893719)) (node (lf 12550840499) (lf 981879282807177260) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1130525561656688652) (lf 14295916691) (lf 14295916691)) (node (lf 1958095) (lf 8560009903114404757516) (lf 1958095) (lf 1958095))) (node (node (lf 990895282853200012) (lf 98962757812229) (lf 8560136018197622521894) (lf 990895282853200012)) (node (lf 94905178124557991190806554) (lf 1080962874132430900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384981) (lf 1022439171270885398) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 8117360104038119899150) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253511) (lf 3260709) (lf 7674539171474529533974) (lf 1253511)) (node (lf 810740302977712260) (lf 1035947770123173978) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55531042054213) (lf 113256409186380) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376071201) (lf 846773493613166640) (lf 6376071201) (lf 6376071201))) (node (node (lf 11879587985) (lf 3375445) (lf 6493974574551758274586) (lf 11879587985)) (node (lf 130304007577741) (lf 9298086841542593069086) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 9371981935014948159574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 811051) (lf 1022438074980466758) (lf 811051) (lf 811051))) (node (node (lf 14564139161) (lf 3383707) (lf 8560145022098342395936) (lf 14564139161)) (node (lf 93091568025196665124454420) (lf 9371927868729675431980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 1130517865209397262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587504) (lf 7674692288364302270476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52228882915351) (lf 126452763508790) (lf 7674728336952530599984) (lf 52228882915351)) (node (lf 12685107373) (lf 139646433067062) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 1022438072027676698) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204511707326) (lf 8560289127390813863950) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 6936696429023057936404) (lf 1138823)) (node (lf 87421577519247) (lf 1080966174210916410) (lf 8191345261806441168952) (lf 87421577519247)) (node (lf 69823216705567) (lf 1144040757645852726) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353243) (lf 936836690067718176) (lf 16980353243) (lf 16980353243))) (node (node (lf 11476885643) (lf 3408183) (lf 6789149499130388987926) (lf 11476885643)) (node (lf 7046766629) (lf 1135033558995271782) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 1135039055815114828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 1022431476971077688) (lf 1892579) (lf 1892579))) (node (node (lf 46732801122323) (lf 3408225) (lf 8117396139432208695322) (lf 46732801122323)) (node (lf 855780697633505422) (lf 9371981904228622581790) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 9298240003512342544486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533805) (lf 1044959923018727518) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698373275) (lf 810742499852582956) (lf 8117396144929766834212) (lf 14698373275)) (node (lf 30239992635415) (lf 8043618184630142189620) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721031) (lf 1022431474555158548) (lf 52232775721031) (lf 52232775721031)) (node (lf 137454121795762) (lf 7674521152677973508110) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 1220741) (lf 3227925) (lf 6936768486617095995412) (lf 1220741)) (node (lf 1318945) (lf 138547525812300) (lf 7969930293024530235454) (lf 1318945)) (node (lf 12819308705) (lf 9298086856935755857978) (lf 12819308705) (lf 12819308705)) (node (lf 52232909938719) (lf 1130506871569350692) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9961593089371192508422) (lf 3195197) (lf 8117396137233185439766) (lf 9961593089371192508422)) (node (lf 3959775267) (lf 6862963501421172195358) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 9298239990318203011150) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 1022435875286089788) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84023517546404981246148614) (lf 3309929) (lf 6936714450018637217824) (lf 84023517546404981246148614)) (node (lf 1974449) (lf 1080958476085542956) (lf 1974449) (lf 1974449)) (node (lf 1728595) (lf 1022420478901846028) (lf 1728595) (lf 1728595)) (node (lf 8523735143) (lf 8191029985643268849676) (lf 8523735143) (lf 8523735143))) (node (node (lf 12684894357) (lf 1135001672419213319) (lf 8191345250811324891172) (lf 12684894357)) (node (lf 1515701) (lf 954862083760619572) (lf 1515701) (lf 1515701)) (node (lf 119311441649815) (lf 1022420479572934678) (lf 119311441649815) (lf 119311441649815)) (node (lf 1769656) (lf 6936696425724523053070) (lf 1769656) (lf 1769656)))) (node (node (node (lf 598023) (lf 3490079) (lf 8191291198819703324692) (lf 598023)) (node (lf 8338730055520019054755) (lf 1135023663256404052) (lf 8191327260602071187536) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 9298140900131284402234) (lf 13624713411) (lf 13624713411)) (node (lf 140202699514015) (lf 1022420480646676518) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 3288473613) (lf 3293511) (lf 7674737329858134196246) (lf 3288473613)) (node (lf 33538393350157) (lf 837756397210255390) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 9371981933915436531796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145191) (lf 1044959920871243838) (lf 16175145191) (lf 16175145191))) (node (node (lf 3825475609) (lf 3252619) (lf 7010591498306157215776) (lf 3825475609)) (node (lf 12550824083) (lf 9298086849239174463532) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1022401787338113038) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 8191093036038052151308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18144022454295) (lf 1135006070465789957) (lf 8117504232420335550502) (lf 18144022454295)) (node (lf 9224227824150620029082) (lf 9371981916323250487348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 8191183109130111352846) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384581) (lf 3227943) (lf 6051252714582900473878) (lf 1384581)) (node (lf 56628540137507) (lf 1135026961791287386) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926681115941660810297348) (lf 963886874261880908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241853521) (lf 1130507971886301232) (lf 6241853521) (lf 6241853521))) (node (node (lf 1204243) (lf 3490133) (lf 7231844337501482516506) (lf 1204243)) (node (lf 6936768500368374268044) (lf 954849989132714014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945547) (lf 1035947767908565082) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941731) (lf 1044959921408114758) (lf 1941731) (lf 1941731))) (node (node (lf 32437673615371) (lf 3506559) (lf 7969930276531855818784) (lf 32437673615371)) (node (lf 103915996995749) (lf 9298194935630231552044) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510599237843) (lf 1022439170734014478) (lf 121510599237843) (lf 121510599237843)) (node (lf 1085497268139327664) (lf 7969876222341210996748) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 34636696838159) (lf 138547391594550) (lf 8191291214212866113584) (lf 34636696838159)) (node (lf 12685107381) (lf 1080980466318344246) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1044959918455324698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040509) (lf 6493929535256949604372) (lf 1040509) (lf 1040509)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 8117243013746342936596) (lf 155655)) (node (lf 86441664369572614550798358) (lf 102263641702458) (lf 7305757431078695960632) (lf 86441664369572614550798358)) (node (lf 1548469) (lf 1135024762163740726) (lf 1548469) (lf 1548469)) (node (lf 6241869901) (lf 1130500274231050272) (lf 6241869901) (lf 6241869901))) (node (node (lf 1138699) (lf 3440941) (lf 7231844335302459260950) (lf 1138699)) (node (lf 11342766243) (lf 126452763508836) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 1135024762163740748) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 1130522265537675312) (lf 761889) (lf 761889))) (node (node (lf 10134659219) (lf 3490135) (lf 8560009910810986151962) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 9298122870339612098590) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945487) (lf 9298194960918998990938) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056431) (lf 1022439175163199568) (lf 2056431) (lf 2056431))) (node (node (lf 10404368998033136959498) (lf 927828393717252126) (lf 8191327234213792120864) (lf 10404368998033136959498)) (node (lf 846777897163571364) (lf 837768490630168628) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 121510599237829) (lf 1022405086275698708) (lf 121510599237829) (lf 121510599237829)) (node (lf 974899) (lf 5682263785514463297550) (lf 974899) (lf 974899)))) (node (node (node (lf 1335435) (lf 3260685) (lf 6789140490831622602772) (lf 1335435)) (node (lf 122608365592731) (lf 1144016568389681157) (lf 8191237177614407335996) (lf 122608365592731)) (node (lf 17114325179) (lf 963872580610654266) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 1022438072430329888) (lf 6376087631) (lf 6376087631))) (node (node (lf 9887797105876965343236) (lf 3178809) (lf 8191102048734865047574) (lf 9887797105876965343236)) (node (lf 11879653543) (lf 1135039055815114759) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575865442438) (lf 963883576666538062) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731139018789) (lf 855787289937690684) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10268876947) (lf 3375461) (lf 8117450182627737239578) (lf 10268876947)) (node (lf 1071961176328683662) (lf 810742496027377708) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7583965263) (lf 1022395190134030348) (lf 7583965263) (lf 7583965263)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805797013) (lf 94566926090284) (lf 8117414159328276348964) (lf 10805797013)) (node (lf 93696104730989123407855654) (lf 927840484519936052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 1022439171136667668) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852564533) (lf 5903651735997144842254) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 188423) (lf 3211543) (lf 8117396136133673811988) (lf 188423)) (node (lf 10805829785) (lf 981897977524863054) (lf 8560280146579838173246) (lf 10805829785)) (node (lf 12416589985) (lf 8855392020763685584954) (lf 12416589985) (lf 12416589985)) (node (lf 69825364418591) (lf 1022425978070679588) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 10671480971) (lf 3359043) (lf 7969840199041750106134) (lf 10671480971)) (node (lf 11611234443) (lf 6862999530218191224862) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 9298122900026426048596) (lf 13893198019) (lf 13893198019)) (node (lf 1071984270166999238) (lf 1022439173821022268) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 963853893275631750) (lf 3457387) (lf 8191093047033168429088) (lf 963853893275631750)) (node (lf 132503030833297) (lf 7896044227642150830124) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 1022425976460066828) (lf 5839151171) (lf 5839151171)) (node (lf 16175194319) (lf 6051252709085342334988) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684796045) (lf 1144008872412823596) (lf 8560081975002093977638) (lf 12684796045)) (node (lf 1531963) (lf 9298122882434240004148) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 1022431474689376278) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 8117288046444081840142) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598033) (lf 3277089) (lf 6051225692985136201750) (lf 598033)) (node (lf 88253503491431971867082756) (lf 1144030862645379156) (lf 8560289170271767347292) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1144016568390025274) (lf 1613893) (lf 1613893)) (node (lf 1144036915261587614) (lf 1022435873809694758) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 9731956877) (lf 3457357) (lf 8191291199919214952470) (lf 9731956877)) (node (lf 97318390292621) (lf 9297996769550045495326) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 9298140915524447191126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893003) (lf 1022438074846249028) (lf 893003) (lf 893003))) (node (node (lf 12416393367) (lf 3391869) (lf 7674692299359418548256) (lf 12416393367)) (node (lf 64325524332597) (lf 9298113870836938735660) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 1022413881966198798) (lf 51132995624981) (lf 51132995624981)) (node (lf 7583965233) (lf 7674638245168773726220) (lf 7583965233) (lf 7583965233))) (node (node (lf 34636831121431) (lf 102263641554998) (lf 8191183127821809025072) (lf 34636831121431)) (node (lf 33539064504365) (lf 981886979388424246) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909840411) (lf 1022420479841370138) (lf 52232909840411) (lf 52232909840411)) (node (lf 1139548160517701820) (lf 8191210130727875624974) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 6936669407425293664276) (lf 548875)) (node (lf 122606352326811) (lf 963872583899070522) (lf 8560136028093227171896) (lf 122606352326811)) (node (lf 2072765) (lf 1144034160575987766) (lf 2072765) (lf 2072765)) (node (lf 68725718605901) (lf 1022420480244023328) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1812062219) (lf 3211569) (lf 8191075027137100775446) (lf 1812062219)) (node (lf 1384489) (lf 138546787418117) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1144034160575987788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 663585) (lf 1130525564072607792) (lf 663585) (lf 663585))) (node (node (lf 10403111059) (lf 3391835) (lf 8117306067439661121562) (lf 10403111059)) (node (lf 12819243151) (lf 9298140884738121613342) (lf 12819243151) (lf 12819243151)) (node (lf 122609439662223) (lf 9372081016405773746266) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859755) (lf 1130524467245318232) (lf 1859755) (lf 1859755))) (node (node (lf 10671579275) (lf 1134993975837704197) (lf 6936723459416915230756) (lf 10671579275)) (node (lf 846777897163456660) (lf 98962757828660) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 990910679573217476) (lf 1022418280415428628) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 111830139851395718072385586) (lf 5903633721598635327502) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597603) (lf 3211535) (lf 7674584206371291693076) (lf 1597603)) (node (lf 122608365592719) (lf 116557158711372) (lf 7969930291925018607676) (lf 122608365592719)) (node (lf 12819325087) (lf 1080966172667117626) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 1044959918857977888) (lf 8523604055) (lf 8523604055))) (node (node (lf 11610988683) (lf 3309881) (lf 7674638250666331865110) (lf 11610988683)) (node (lf 12416524453) (lf 1144046255204073479) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 9298140911126400680014) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 1130511271226540092) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14295441557) (lf 3539301) (lf 8117504225823265783834) (lf 14295441557)) (node (lf 1369155862660448272) (lf 8043591158634331406380) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 7583965257) (lf 1022405085738827788) (lf 7583965257) (lf 7583965257)) (node (lf 16980517101) (lf 7674512144379207122956) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094669) (lf 94564711235589) (lf 8191210142822503530532) (lf 10403094669)) (node (lf 31339772813353) (lf 98962758008884) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215052822) (lf 1022405086409916438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800631) (lf 7010456380421731205134) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1237127) (lf 3326231) (lf 8117414150532183326740) (lf 1237127)) (node (lf 1335331) (lf 981901275925528660) (lf 8191327254005001420868) (lf 1335331)) (node (lf 104466222547104) (lf 963872581550260282) (lf 104466222547104) (lf 104466222547104)) (node (lf 122610245099679) (lf 1130522264732368932) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7600770206283894702214) (lf 3260741) (lf 7674701301061115166742) (lf 7600770206283894702214)) (node (lf 12550758563) (lf 9371756724247253647390) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 9298140914424935563348) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243941) (lf 1022424880303865918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1677910037) (lf 3482023) (lf 6789194540624220913696) (lf 1677910037)) (node (lf 3691421747) (lf 9297996777246626889772) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1022438071088152588) (lf 14430150867) (lf 14430150867)) (node (lf 1958119) (lf 7674566187574735667212) (lf 1958119) (lf 1958119))) (node (node (lf 846764701211852940) (lf 927840488345157684) (lf 8560118003799113007142) (lf 846764701211852940)) (node (lf 94905178124558541550665754) (lf 9298140896832749518900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 1022438071759241238) (lf 5973401685) (lf 5973401685)) (node (lf 2089211) (lf 7231862345302922264590) (lf 2089211) (lf 2089211)))) (node (node (node (lf 79791760605869320014184452) (lf 3178789) (lf 7010456384819777716246) (lf 79791760605869320014184452)) (node (lf 99517145063587) (lf 1135024762902249558) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042021443) (lf 9298239979323086733370) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376103969) (lf 1130525563401519142) (lf 6376103969) (lf 6376103969))) (node (node (lf 10805715085) (lf 3440975) (lf 8191345243114743496726) (lf 10805715085)) (node (lf 97318390243469) (lf 7896134291938117009438) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 1135024762163855446) (lf 52232238784527) (lf 52232238784527)) (node (lf 909387) (lf 1044959921273897028) (lf 909387) (lf 909387))) (node (node (lf 14563877013) (lf 3506557) (lf 7674701306558673305632) (lf 14563877013)) (node (lf 93091568025198314593337380) (lf 9371909854331165917228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1022424877082640398) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 6936804511016068513804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52231030448159) (lf 116557158711350) (lf 8191201142220318539824) (lf 52231030448159)) (node (lf 1423205656064114732) (lf 1144016568389681206) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 104576584816600607743361050) (lf 1022425977399590938) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523604031) (lf 8191327224318187470862) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 6051252713483388846100) (lf 1138821)) (node (lf 105014166282383) (lf 102263641899066) (lf 8191237175415384080440) (lf 105014166282383)) (node (lf 1564735) (lf 139646433263670) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 1022424878290599968) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13624254603) (lf 3375413) (lf 7231862349700968775702) (lf 13624254603)) (node (lf 7046766631) (lf 139646903238756) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768159698950) (lf 1080990361923141708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843875) (lf 1130506872911527992) (lf 843875) (lf 843875))) (node (node (lf 14161240211) (lf 3539291) (lf 8560081968405024210970) (lf 14161240211)) (node (lf 12819161231) (lf 1134993975838277662) (lf 12819161231) (lf 12819161231)) (node (lf 8191291231262545068174) (lf 1135039055815114852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023323630321834) (lf 1022439175968505948) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698111123) (lf 1144001175697211422) (lf 7231916400593078714404) (lf 14698111123)) (node (lf 65425170178103) (lf 837768491838160948) (lf 65425170178103) (lf 65425170178103)) (node (lf 990910679573102740) (lf 1022424877485293588) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859795) (lf 6936651389728249266190) (lf 1859795) (lf 1859795)))) (node (node (node (lf 303109) (lf 3326223) (lf 6936723450620822208532) (lf 303109)) (node (lf 8191210140627843104910) (lf 131950455947340) (lf 8191327249606954909756) (lf 8191210140627843104910)) (node (lf 12819341489) (lf 927843784531230778) (lf 12819341489) (lf 12819341489)) (node (lf 8523603999) (lf 846766896543399972) (lf 8523603999) (lf 8523603999))) (node (node (lf 43432789811215) (lf 3473723) (lf 6936804516513626652694) (lf 43432789811215)) (node (lf 15637881001) (lf 1144052852877934716) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1135020364117344334) (lf 5973352521) (lf 5973352521)) (node (lf 65427989127239) (lf 1022431477239513148) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 47832447049751) (lf 3178857) (lf 8560289133987883630618) (lf 47832447049751)) (node (lf 16174686381) (lf 9371756731943835041836) (lf 16174686381) (lf 16174686381)) (node (lf 131955422773392) (lf 1022413881831981068) (lf 131955422773392) (lf 131955422773392)) (node (lf 1957999) (lf 6936651388628737638412) (lf 1957999) (lf 1957999))) (node (node (lf 14832328845) (lf 1080958476085460999) (lf 8191246171619522560036) (lf 14832328845)) (node (lf 1405154423445192728) (lf 9298086853637220974644) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 119311441748119) (lf 1022413882503069718) (lf 119311441748119) (lf 119311441748119)) (node (lf 15638143161) (lf 8191048001141289992206) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 139271) (lf 3277083) (lf 8117423157731438084116) (lf 139271)) (node (lf 12013838499) (lf 1035944471454072916) (lf 8560226107782356140102) (lf 12013838499)) (node (lf 4765294659) (lf 981886980059775034) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 1044959919126413348) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288473615) (lf 3211591) (lf 7969876227838769135638) (lf 3288473615)) (node (lf 33538124898317) (lf 1080950779504148510) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 1144030862041186388) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 1022438074443595838) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214797333) (lf 3473779) (lf 8191147090228696973344) (lf 2214797333)) (node (lf 12148170915) (lf 1080958476085723180) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 1044959917515800588) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7010501415318493364236) (lf 1974385) (lf 1974385))) (node (node (lf 990895282450497676) (lf 98964972798004) (lf 7674701309857208188966) (lf 990895282450497676)) (node (lf 103916399648923) (lf 1135006070466183220) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 1130525562327777302) (lf 14564384921) (lf 14564384921)) (node (lf 8389566557) (lf 8191147080333092323342) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1384583) (lf 3309861) (lf 8117261029244364079126) (lf 1384583)) (node (lf 810742502000967812) (lf 1080983766262743130) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 1080977167783411788) (lf 55531042086981) (lf 55531042086981)) (node (lf 778321) (lf 1022420481317765168) (lf 778321) (lf 778321))) (node (node (lf 14027071633) (lf 3391829) (lf 6789122479731647971354) (lf 14027071633)) (node (lf 103915460010125) (lf 9371873817837565493278) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 9298239994716249522262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 1130524466037358662) (lf 614443) (lf 614443))) (node (node (lf 7969822190145161576596) (lf 3408255) (lf 7674728328156437577760) (lf 7969822190145161576596)) (node (lf 103916265447603) (lf 1080958476085919788) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726248130400632852) (lf 1022435872199081998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 8191201122429109239820) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636696870927) (lf 131950321729590) (lf 8117450194722365145136) (lf 34636696870927)) (node (lf 1548475) (lf 1080977167783411766) (lf 1548475) (lf 1548475)) (node (lf 122610245066907) (lf 1130524463084568602) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204511576254) (lf 5682272796012252938260) (lf 140204511576254) (lf 140204511576254))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 7674566191972782178324) (lf 1204359)) (node (lf 105014032031895) (lf 1135009369000722437) (lf 7231979464182001549372) (lf 105014032031895)) (node (lf 69823216672799) (lf 1135039055815114806) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353237) (lf 1022431475360464928) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 6936723451720333836310) (lf 7453250302387237781643)) (node (lf 3825606697) (lf 1144040758115811430) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 1144046255204073548) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 1130517868027969592) (lf 1859779) (lf 1859779))) (node (node (lf 46732801155093) (lf 3440993) (lf 8191183115727181119514) (lf 46732801155093)) (node (lf 1071961176731369638) (lf 9298239963929923944478) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092016033906830) (lf 9372026979807314968678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 5903597691702104670220) (lf 7584194637) (lf 7584194637))) (node (node (lf 102815008776339) (lf 810742494416699399) (lf 8191183121224739258404) (lf 102815008776339)) (node (lf 34638307581975) (lf 837768493448773684) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317923927) (lf 1130517865612050452) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566565) (lf 7969669057857863204878) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1351813) (lf 3277077) (lf 7674638249566820237332) (lf 1351813)) (node (lf 2214846489) (lf 139646433067013) (lf 8117504245614475083838) (lf 2214846489)) (node (lf 12819243169) (lf 9371873833230728282170) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451407) (lf 1022421580024102948) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9961593097067841052678) (lf 3244349) (lf 8191183113528157863958) (lf 9961593097067841052678)) (node (lf 3959775243) (lf 7822194193255813709854) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 9372026966613175435342) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 1130522266342981692) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84023517546408279848181766) (lf 3342697) (lf 7010501426313609642016) (lf 84023517546408279848181766)) (node (lf 16174686353) (lf 1135001672419295276) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 1022421578413490188) (lf 5839167571) (lf 5839167571)) (node (lf 7449927759) (lf 6789095450437302304780) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832378005) (lf 1135001673158066220) (lf 6789194543922755797030) (lf 14832378005)) (node (lf 12416622761) (lf 8855392017465150701620) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 846759201572618262) (lf 118211661586583) (lf 118211661586583)) (node (lf 15571026104) (lf 7010483402019495477262) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 204805) (lf 3522847) (lf 8560226080294565445652) (lf 204805)) (node (lf 1351717) (lf 1135023663390621780) (lf 8191345275000580702288) (lf 1351717)) (node (lf 14161584323) (lf 9371927876426256826426) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 1022421580158320678) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5435957261) (lf 3342663) (lf 8117459187627968741398) (lf 5435957261)) (node (lf 33538124849165) (lf 8043618172535514284062) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344237589254090412032012) (lf 9298239993616737894484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 1022425980218163268) (lf 15638257833) (lf 15638257833))) (node (node (lf 5972959257) (lf 3449251) (lf 7674674284960909033504) (lf 5972959257)) (node (lf 837768498751226002) (lf 9371873825534146887724) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569875) (lf 1022405085873045518) (lf 14698569875) (lf 14698569875)) (node (lf 7584210993) (lf 6936723446222775697420) (lf 7584210993) (lf 7584210993))) (node (node (lf 18144022454287) (lf 1135006071070359604) (lf 8191291208715307974694) (lf 18144022454287)) (node (lf 9224227824150619963546) (lf 9298239976024551850036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52233044189267) (lf 1022408385213284378) (lf 52233044189267) (lf 52233044189267)) (node (lf 139104127525053) (lf 7010609502809062080526) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253521) (lf 3260711) (lf 6493974572352735019030) (lf 1253521)) (node (lf 10846928731713944436742) (lf 1135026961187028999) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115943860034904068) (lf 981901273039798348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 761945) (lf 1022424879364341808) (lf 761945) (lf 761945))) (node (node (lf 1543675923) (lf 3359063) (lf 7674566195271317061658) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 8855392005370522796062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1080983764853358682) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056429) (lf 1022435876628267088) (lf 2056429) (lf 2056429))) (node (node (lf 50031738740763) (lf 3539327) (lf 8117504229121800667168) (lf 50031738740763)) (node (lf 99517816152213) (lf 9371981911925203976236) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 1130525561790906382) (lf 119311307530437) (lf 119311307530437)) (node (lf 958547) (lf 8191291194421656813580) (lf 958547) (lf 958547))) (node (node (lf 52228882882575) (lf 138546787041287) (lf 8560226095687728234544) (lf 52228882882575)) (node (lf 139100906021045) (lf 1135023662652096566) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224362949183415074970) (lf 1022407286104293408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040497) (lf 6789077440436839301140) (lf 1040497) (lf 1040497)))))))
set_option maxRecDepth 524288 in
private def p37863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32e464a84c30e524af40bf937f88522c629bec7d30f9e319c1f287c30bae17646788cd70a7e1ec43d086e506a6305a9bdc707067a1de2653c63b0c7e329a769c3c51da60adc49a87cf0e261c1c21a84410ef21ff46a080ed06454de61a380849da724d43e787070eea1dcc3dc82b301f205d473ec7fd1a8121ce4ae88729a832a5c54c8084926b0f943e887cf0f861f4c68d8d0118ca4dd47698b170c8605fc49a87bb0dba344c39e87ab0fe225dc64989690982243c45985f10f1a0f3a49ac935036a1f3c68d87d318ca4dd45488407081610d422083c304f22de46a08e7d05b639026f5c0ed010924d63e98c650fa234047698b1702fe1f3c68d93751bd610d43e78d1b0fa631949ba87d11a023b4c58b817f1bd61f0c38389349da73b4c38387c30f9e346c3e88d010fa631949ba9379126b1ef43dd86cd0dc21b746898935086e1de249ac7ab0e7a2a545488935196e14c464980850c52181c26085d70fe233bc4bb931926a924d63d5873d0d2e18fc26187f112f625dc4a78969126a243c9908cef0baa33549848c92a6f310d4769537782ea0212769c7cf1a361f4c6329375152a2a443838407081609145bc8ed308820f0c73e877904f2390495b82db01e63502769ce150f7611443b8868f1da54dd620d8c14a6e718fc654537186960d24042536f866e4db63a483228fd31f3430f87e8a6d74d342ff87170abe157416382c300614da60c8928b88024a2a991c7cf0ea64c8a9b3c7c906a605fc94e85eb26cb22ec462891692371f3c3a587f4921b246c486534b8f6a4d2a97fc7d125fd4a9e3e6861f0fc1240e4af8902a4d715449354943a54e250a9a2c73b0a4a1be49a284f2a6c72494479536181f202129afc8c511754d764a78934a6031f2c20d9300a6b71f2c1a9841907994d6624f86c6a6af4aa44b253558a8a18942f453538f9605fc31585eca6a30fdc0ce933691d725d4475534f81d6033a9a6c70d0f2e17fa9a5c13707554c8624686bca62f1cbc3f14943921e250c99052738fa649bc1f0927306b60d7498b47e58fa61f92428c96110a14d26433881b903601ba937c7d30e2a0b3c168926ea68f25744555345928625a447648af923222ba9a1c5450b594d063a48778a67f251c37c533d8e8a1fca99dc4c926554ce63a4831ea62b1f4c3cd835b06ba4c5430049678fa617ec3cd83e2901f203c4b353378fa60b2c21183dea66b0b2c38b5333819a146a994d329120510c63e984310ea61fe2998c9751219248e30f87e49023204449152ed80de4bb41dc532f821e052a996c5cf0b5915562a9855500614cae3a38716a653257c4bc53278996131c01846c18d2e1b02992c69d0e9a127c365532388621fd2990c5e90f121be24a0c4e325fa23843c488139026250437c531f8fba1be44b2897512814c7619e844e922b245493a92b4a637204448a531992d2243a98bc4cf262b13340185313a54e243a988d30312f14c3e34f86a100614c362ab864f0c014c2e4b688e7929e239a984c5410c1617a2983c2cb06454c161fb83daa607257c4995287a50e1be2482c935129e2412980c35307994bfe30c87e0a5fb17a427192fba5f624324b9c97325f725d447052058ece1d8490252f991aa24da97bc90d12ea259297ac74f05194bce0838132a5e32ccc59b87fb16694bbe1db806f25db22b440dc94b10354bae22d84a2a5d300fc152825504e94b9e41d92e592c6218a0c5c5570bf506260c5800b03114b8e086810b0f394b861aa83daa5bf1e6c2e152dd8b661e7296dc03d25b305b404252d78d8a4b2296ac25504e54b4e34f8480a5a31f4c1628716a59f05d496652c585824b12964c05125914b3602882a901094b2e4b1888ea5930a3401784a4a58f108c5a852c58e9e0c82961c0530109460e3b1876723054b060dd81c1071921c64b18870a57f014495f4f6f854a014412a828c9e7f3cfc88c81a91edd3cfe0e081ab1e7d4afe146801b010923564b088d4a5731f3c95c52bd8f8a4aec2f683cf121a1e0440989650fb94aee3e288b11172204c4088965122a17ac2f6877f0dce1f7295cc75308561fd295bc3c3078a021295ac7c70f5e107c3f846e58dca1f744b28813116225441e686f50f1d1b9637286e90f1e0f34959c95512be22d2958c07f0bb54abe47486f910222522956c53f0b9e16aa955c7550a3d4aa64ba88b0923725d448d52a7901e25da952c523097e138a936d26d0c014a8e24c8030a443487c7b984d724414a3634a87a70e4e4a3294dc7d307f210943f1870307b54a4e3e68733082a1f8a944d28910264a4c68e87cd081e4a6a949c7fd1a3d4a2668f9293081e347c486928925431f343f252898f8e1874682862925114a6e3f18d11192e1c6494d87e4a53f0ef41c4529b91ea2384301861f0c3a336468287a50a8211dc26084dd0d1215ca944c61f25124a6a94ec17f07a94a6e301861d1a0a325c26085e8a53304dc10352978fa2155c32584c90bf14a563e885570c96132430052938ffa3472948c977251f25a4459528d84ca1aba945c2c507bd4a262a08cd8a50f25a44a1528586a60f4a941c35b05194a062148236a4ff1f242a0860d0bd149f63e4817f07a149ee4ba8972a4f30ef493bc131071149d6408897ca4e717fc3cd83e0a4e318442b9526f8bfe49b62ae855f006149ae30c85f8a4d318b425f848d09e5) (ReplayFast.packedGroup 6 0x1dc437086cd0fa21d5c06880f301ee03b469886211ca63532698cd310d0e19fc7124d319a623536787868d1c5134c66b08d4d0d1a34c26b0c7930e2600cc7438e071ac2022470c84670b26072c09883031c2209e416e8e01014a0a64411c82325960cc270cce0700661e7c39186950f861c4c70c86a9090224a4017895f12d61f741f282dd0606029413988231c02258c14c888f06613a1e3cf87230d2a1f0c3898ea30d5224a44af896b0fba0f94181868d07ca1e5477284810b1a00bc139838d1d0d3a8e3c9871308ce164c0e5813106063a1e3e787d30d1a1ff47438ebf05ba39ae59b83e916a1369673c881688eb1dc436e87d10eae1edc23a80d101e603dc07685311b4a17543108e6b1d5e394c33d8e289cd71f443e7866503b639ac2dc8e531ded39ae729804b1d163a8c6bd8d51053e02247354eaf9e32394e3048e529b4b034403987d10f9e197c2538eaf1aaa3a947478efb1c5a35fc044829f009636946eb81e51cd70cbc05c8895123220d26d2c29f01a201fc039832f112a246441a80b903b6052223ac7b70ee21b7437087130e0e11d42ec8e3d0109303e3fe8aa091571ff450244758fa21d5c3108485271202140a6817302d205bc23a8e531d163a8c7148da5181e03844554e538fa21f3c30a87fd191d303e3e887cf1cd61ff460744758f9e18243fe8ee91ba23a2c7518e291b4a00e4023829f01c222ac7358c0108ea4bba455c29f065e22444ae88ab07720da47b78e529cd739ac6e883991d454e2638987071c794e1607f813a9d5f1f3c7578ed58c4a189c3148caa9d5f1f443e78ca5994a33a43168cb0994b18bc3198ca4916701bc40c895d11220cba31cca150dba1b84383833d0ef222cc31c4e159c2a18143038c829c2b32343088cce8c731ef438387130f9e1f4471e8e150f261c443e984291daa0c84146802f004e00ac75784a3034a199431c931182d2050a76ac7bd0fa21f3c3ab80ed062e02140a685d702e605a42ec86631daa3a947478dd71c5a39bc14f80e107324b9619783b7268e224276ac7d10c4219ec3368e289c83090c97288228c7339042e586389d5f14c404285d70cc6393e252851e9c831f443e787930cca128c6bf8dd71bf6172c77d81f1160e2c6c2468af49c7b013402883209c2b1ef4389870708a205cc07b8085009a0c8a459c707067a1de44598e15082e1c4c383832301da4ada70ac7cf0fa62adc512841b140122ce50a87b70e0e0cf43bc86dd0dc21b3449a8713077a0f144598e151d5e4ada70ac7070ef21c4c07980f7060610d476a868d1c2922ce13c8e3d010a03dc4594e3d8fa628944df8e3d13c122ce13c86950f9e1f0c3c980850a6239042539311116604d49c28e4f17c639f45ed538596fa39f45c253118fa21f3c9888e4f16e62e1431f8b5c9c9f38f472753118fa21f3c5f18bcf0c7e2eda720c793262204d445986230b8618e2459c3ad0f9e1f0c3e993850e4e393c71e8be317b61eac4594e3d87ce099471e84351c81393e3e98ba304ca393c3468e0092871eac3d98c2291674e1c15d87cf0f86250c1d4889d114a25a446288b312fe0f341f38be30e7a1fc24a1c7d10f9e1f0c6068c2317e61cf43f886070982250a9c3c35106a62e4a9c2cb4f16fa2cfc5c287af06a61cf43f883a912f24dce4af889ea6231f443e787932622171c32f8f130d1a38b2988c7930c46171431c4eafa59a3aba74bc7a712ab257c4aa878e905b258441646398fa21f3c74b8d0f198218e467d4e979d2e4dcc6734e978c7619146574e7d8f561cf42e385c50c46121c3f893110d7924163d885ab120a1af273cc96310453656075851a969705cc598c0f50109285638389d7867a1dd24a0c3eb07d2267249ac7071cfa24d415986e10ee924d619e8e7d1d2e24d438987070fa61de43ba86dd0f6e25046ca89d701e60c0c1de8a1516962e7a50ac3e91661275e1de8e79256e28541f489d69cf3285c1f489d89b2b1c4c3838ebf1cf24afc6ca8eaf809a0c826cacebf0f264adc96d80411b2a3abc2c9856f14a539e607b868d1c21250629087d10f9e1f0c38987d31a3634046328a91152a344c04283bd0e7a03cc2988bd7060632dc6498b7904f218a426186070e5a0aec1f38e3d12820b6c73c537d81ee021273ece970f761b849be8e7d15222a549b84e7d8f9e39f29bec9351d2e1eec37087070ef24df49c2823d08a54df65488a95010a03dc2294b3193b22f5c4eb83eb010a4dc45988ed381620c0a74bc9350e0e3b4c3bc8e97078a1ef40b9816f068a1f3c3ca8389270e1f4c9be83e916970fb45a553878ffa2f629bece110d1e3ae274bc707126a3b4c3bc807b01061e543e98c65078a1ef40b7838917ae0d145bc827907ce38f474b83691b293b4e6a0817502e61eec6d8c77108a535061e287bc926b24d476987bb0dba35049c38db10ee21ff43de81730fa21f3c6818d150c124df4705c41708a136c63de817302d236c470587bb0dba1f3c71087fd1a2a1a0c9be8395182d4e1e6a08ed30f761b8449a87cf0e0e4e143bc8e7d869639f29c2c7bb0dc21ef43e887cf270a03dc29887fd1a0632e430486271c5238b431085d50cbd4e163e78e7ca707208c4b18846a703011c423813a9a8308f476987bb0dba1b843de893507ca1f443e787d30ffa340c6338d150c1219ec9bd877108a2105c9be8d410a62)) (q (ReplayFast.packedGroup 6 0x1aaa356c6950d591abe34a86aea733014c9cc5397809a4e5a95fc731257d4c460279310942b1f3c50a534f809a4d3a23ac7cd08e94a2e3e9928aa6d31f4c9b4536f85824dba98bc7cd262d4cf63e7933ca5eb014497a49238f9a248a979c03d25e54bae02992eaa65f013c997530d8fa24c320c5c7d103154b863e992e0a5ab0a9496a52d785564b5a146c0510519129602984a48947014c25144a180a61282253c053094d1fde3e787f68feb1f3c3fa47f38f9e1fca3fcc7cf0ff109ce01f8272a507014494145fd8fa217f22fdc7d10bf50f8e3e983e28c031f4430045f98fa217e22ffc7d10bfd49ae3e8926a84bb1a8412e44658d3e1192365c69d0d9505160278144828f013c0a3414b809e052a0a4c04f0291033e02680ce816700ec0594133807a04ca0a1c04f02851b2634e86c88d8f1a743634271807e09c213cc03f04f109d601f827484ef00fc13b448180821202241c04109051216020848487b71f4c1ed43dd8fa60f721efc7d307bd0f863e983e08fcf1f343f347e38f9a1f8a3f0c7cd0fc14e76026939ca71f1f149c749a5807e2692751c7311d454d363e8934ca5a70104969527d87d605fc95d927c9007200c00a53af8ffa308204dc09b0e2d4eb625293ab8d3e118c3ce53a98f3a04649d153a78e1e0b44167879d274b15642ad8030a45f48bc8b3868922d148be347868d245d4e8e387870d013e4c3a9d0d1c123c60e64855539f83b2074c04980b2a4eb1cf435f48f38f8e1d0427b87f124ea23ca9cec0ed09fe4e5a9cdc2c101da03cc1908f6f06014e6623084a2a72f026c0675395a72a19143248b06a72b2bd43238ca8a7271c9c13282e0a72318dc3148b0ea71f1f243e38d0ea6b31d1c34e86dd26b1295e52b80530b914e3634a86971a254e2e25f852309ed4c162ec87bca57f0d1c2f1518f8f561eb467950fd8c6618bc6545087a4ce46f435392509f8317543de4e4f8052132c7274e718baa172252bc5c90b8a118c2514a298a9e164a4fac4cb0192027a4ebc5d70b91272e2a8879c934b01dc010827492833f0484381f121f924ae881908d03e23f1a2f1c7470a621de2038c47500fa00fc038803d125624cc36e8a290bc60f944a088b1877a0e3a2f1c03d007e39c423a92b91256295c4e5807900fa01ec49986dd257e01c419e874914521b3495c9305063e0ae438a89a5271a178c4e4841b2715178e3cf86950e561f14132835113ae1aac8c7841b125225d44fa895f116225443d5896b07a61e3c3ee81790bc614f430185ff13e14e363cf86950e561f1450189e3153e0d3c3d982650d56463c494897512be22c44a8896b250a1e3c3ee81790bc614f430185ff15054c163cf872b0e924ae43e2841726094e2e39587c50f3e4c164d28a4f13af0aec132835113ae463a52bd2b91d46295c4954a29867a1d241658423063e4a0c98249cb8ffa2a5a4d2c7fd1451250601d803f07ca4e244a089cb07da26929c4c345060d4dee0ac92eea63f1a5449388970d560dbc36692cb875a1eea959c79f0e461a543e28927112e259435783750ae21f724a3c69d128d227e44f88b4a3371ed409b889f92be227c1d4518f8d2a249c44286ab05c21b341948774a2df466c84a8399231d3bde44d8889929e2222774c4c324fd3a1e01e803f1b2638e41b48e94928f1b744a342e585ca1c5a54dc6dd0e861dd2478c94f11e124c62da879c925724cc36e8a9b0d9a2a4401e803f12561d2475189bb067a4ae4559916f1d0e1cf43d587c70e4e1a543d386ab124e25d445889311dd21afc13d831f05720b2c510835107ce0f3420e8ef6a2df00f401f82651d0d3c3e1af879c9def09144c8492b92661b7454d86cd15221a543a48ea313761c9c19e92b915661eac39e8ee513be1e9c13286ab124e24ac4ba894f116224c444d86bf04f63ba42278451063e0f941d682cb06de4e1c5104ee9884627f451082bb07ce4c02772c03d007e39c275fc36f1d5f24ac4a7889a9d4700ec01f833705820c02743c9df1ce30ef4203838e9ca724a44af88869c8b1c2c3bc4e25a2de1a248b84e19a5661e3a708c2651c71381e1878ece9b4b0a447384d999b4a01ba517c309061e0f8a50ac7450fe9275e4ba88b10799251e3a186c8928b154430d8594926b4bec26e49338e92275a3e1c93312be23ba23ac475007600fc50a89350e264dec3b883010dba1b3434a87d10f9e1f0c3c987d31b321c945178a7d1566288454d89bb09820aec3d5873d0df225144a3895f129e24cc48986bd090e130403c85350c0e18a49aa9353261229ac4c88a5d0cb235162ea85c2945f1c9401e803f00821b3434a87d10f9e1f0c3ca87930fa61e7c6a28a2f0b2a164c30187b70716295c3cf86950f9e1f0c52783ed04ca1f7469886aa9c03253c4954d9994821ff451c4a578ffa270a527c7fd13c528be50589a9145e298c52b8a4f07d60aec39e84c10c1e4c7a6a2c79f0e4600f401d803f00821a543e1879508ee185c3548d451b323914494895f12d61f741f282df06da0e344ce481992ba20640374d61880e0e22698c92912be25aa598c167010927b65a589ed0f7921164b0884488eb11d49bd49ed82e22cc24a9c96912a61e3a31cc4ed13d911d649a8639142a34c423a4d4d87d20fac4d0447588ea1ef43b88d4c9077258c41d4d4d8e261c1c71e92b69a6324d450a863908ea) (q (ReplayFast.packedGroup 6 0x59c0a148ef94ae059c0a1933f005a128a1bbcad724fa0ddc99089fb13ee23bc60293fd18421ff460f83bd078a4adc1e18b911832302c9e287010e6649ac6098b3d04f22ff42ed82650b9e46ea60ccb910ffa307c60c8c0524fa4f7c934931b0e6625f46098b3d04f24c1c1328bf7094e12348db53fd86ee4f0a477cad724fa0ddc99093c318421ff460f88ef1816155c9e287010c3a17e29fdc2c507c14fe61fe83e0a7ef220413f53f586460c94164828ca7df240c48853078e7a1ec44fd89f70fe2105c20e8beb0eaa4f040629306a7af0b2c1ed5303a7ce17b245dc41d1176243a1bbd321078a0dda4abc351079d0dde1bb932112ae4c0c9f79320a6074f5460f85db26064f469e88662a6071d443fa84351245255e311864b181623be1de83c317222fc447786e30f7123be2e685d517fa15043d493e886ef188c9eb866118322fdc602848d0f62129c39f93210d2e4f5460f853317e2148c4ab8ef111de23ac481930312b61b343dc85cd0bb616ac97f8619129e1e3438c873325420ddc60993f3967a0f945c893f184ca39f29ebd32127aa307c9eb93ef8f724fb615b86e2a7af2fdc2ea8bfd27da302c2998bf10a464f5c1de83c3278a2e443998c13090a2cf413c826523614fb62ee93eba572199298fc725263d4fa69eb93858c164e1449d53db87ca0fe49ed53e7a5ee1f729f2c72b0fb949c623b85cf0a7e1e9493853dfa79a2fc29ebc47718254c8660c93df180a1ec456b927d2642020c9ea8c1f2572308439e93d70fe22fc44bc88f918261b8c3e085cd0bb22ff429f861108ee1e942b953e3900a20ba9f0d2b90ccd4f7e99093dd8bae1ef29edc90f17d54f4e04c80cea7830cec19c8084a6432b5c9e09320a79b181c260893ea64349f460c93d527a6307c97e8c210e7a1eac9908c0527ae1fc44bb931924d21c0438c8c1317e24f349358c0b0a8a4f6630393b8a7af27ec4fb8417083a2fac1fc844b089a0ce44f653d398322fdc39f927d27a63014253848d0a662fc42919254a7ab1ff495c8c20a7a74c8461093c38ea61fca9e0d3c115ae4f0c95c8c210cc61ff460f8bf1278a1c6460993cd27a318649e7c40f25414f366028bfd0bb6173c29f86110f821b3423b87a527971aa49e4c573278f23f449653c58c3a1f829e1cc190cae308439e9320a7832b5c60c8bf70e7e4ae46108667264330643d5927d0ffa307c7e087bb17fa4c843f88417083a2fac1fc93b508954efe2918956a4fb188c31b863524f94ef64788912a64325ec7009320a777151430793b9898217a2977c29f25dd4ede1568278a76b0ad4371539b8a824e2626185e886830d0c1a08084a70b15cc47c8910a6d7155c300879d0b9604549885367821e050a9aac4c10bd94d1640b889506614cfe2e485c30ab6050a990d2690f761c643668c1317e21e9498fc4770d514c2639187dca4fb49f461052fd8ea21fca94ec8ef120616aa28bc7090a2d4a1622d84a4a4fb1fcc3a88bf6a4eb1b343dd526d90062032934c40f0fc524ee260893a9cfb1e9c98f4e4f8f8e39f2517c7d126d5272e25f934492eb1f2497e46e58f8a1b924b4c2bb24f9258e19a939a92c3007472749058d2e24124afc41926cd25763e8926c92b71ec499049598f964a724abc73f24d1254634b9274929f1f444e5494d8fa628ba4a5c047270925263989388927f1f249aa493b8f924c221e8c7cb07a11aa634a86a8824300d409046bd8d2e1af2134c03704d109ae01b826a84cf00dc133447b807211ea23cc03908f111f601c847c815300cc05440a580660292053c033014d02ae01980aa827b011c09e413b808e04ea09fc047027d04e602381388173011405c40bd808a02f205dc045017502fe02280be85030124140428380920a0a13fc04904fd049601a812488ff00e423f428580920a12091c035024524963e592848923012c24844938096124a247c04b091d125e0258496892b012c24a46bf8d2e1afa471c96911c523de4b488f690d325d4434445992ea116240ec975103923fe4ba88fe9013252c40448cf9296233a43fc94b10fd21d64a58874904f252c41348939296224a419c94b1065236e4a588da900f257440348d992ba24ea466c95d119921f64ae887c90932574424483d92ba20f2462c95d11b1229646288a491172314445485f918a217a483c925120d23f649288fc91d32494474485d924a217249ec94f267d094e4a782529253253c4a6481f92be207a44cc95f113123e64af88f891a7257c49448c39186234a48cc8c3127d237e46188de9197246449e48c19232230244ac9191129220648c888090ef246443b480592c62012463c963119522f64b188bc90a7258c429480392c2200a43cc96110f11e3e4ad878e90db25643c7486b92ae1e3a434c9510f1d1be64a486f888b3231c22c425390da094a40fc86b04a52076434825280df207c0374817903a01ba40ac81700dd203640a806e802b203400a480990120052405c80b0029201e4038014900b201400a53b388ee1c943d284e501420c1412f86ae917722ec46293b192fe1fc2487c643083a05fc1e7878d0f8e0f4437b87870de21fc44bb8969121e17c21e6c7cb07990f563e583d4879f1f2c1e743d38f960f4a3eec7c50fb91fc63e387f08bdb1f242f645f18f9217c22f4c7c90bd117ae3e485ea8bdf1f242f746ab8d2a) (ReplayFast.packedGroup 6 0x51c63a6849f0d8d33660ed83770c3e0fe44898e0103b6177433286630fc61bec38187190e6651bc98d897d256a1cf437589131c0224443018cd90a8251c266cca5914b6334c5b28cd9287a127c3638bbf0d9a51d613287a70d5551c63d787c9260e51c41a6835512aa51ce3d28bd4a8e3108c1ed546f99c2327c68c85410f4a2cf423b85cd278a1aa2a36c6f707a951ae3c387f08863076c2ee8430a4fb0fd493e541b884e0fe4a0d87e2a8d310243f154678dd21f72a32c2c10605518e1608322a8c305fc1e9544d82fe30baa24c26506dd4f7e2a085eaa5c311dc357526b87fa0d54935496986aa4e9c97044318c060ddc4b48b1f1a1610c4637841906a605fca308d231a3e17b437b86ef12b24a4495a4d1f86a61064a264aa589824d4a218c96927be342c1fb83770862348c3e48aa9154a2c7c3018ad717be0d3c9838cdf1a3e327467b93cd0a8a511c3d38d1692d325a4a249461a7be4f0aa22d3270e2d50a64489343a68e0ee293cc96927be10c4a244d1f8fa6153c7e085d50b8a0f140a1810f06ba4e9c1f04b9187ee0d5493c49698ffa4f7c4b493c3164125a6301837725724d0c638841906a605fc4b48b8317223384a0f83e507d22f8464f84c126a6245c42f8333077a3f042298cf9047a4a625c8c41912d22e0c0bf8ab1155a1f143d085412852257c3d987b50dd21bdc68f8cf9257a0f941f4833317c20ef4a2584530f76175c1268b90a687188495c934317c21e8c1bb834f0f8a180c64f944519f21ed42a293bb1222255434a8d18a88b108ca22545f8de617a2a20c7a30e5651029a1c35507e60ef41c492b906ee4d0c2c4944aa6870d541f983bd0712046c5588aad0c0633843d08541287a33e409b87b50b9e4d0c2bb88f791ee2402477cfc10baa23baa2ec3e303720f6aa2dc0910061516639e943f12f24ad256bc42315ad515e21194558666113aa29c7412569514639487dca89f1ca49f3544b877a1ef29efd2b927be2c7c3fe8b20a887058c0a153dfa57219949c786632886342c1bb8d23083e180ca258cdf193a13049ef8c6f06a64d4ca26c91726364d7c4be89590de24ad29efc7d30baa3f043dc93df27d9512e5548aa50c0615049838bdf287a31bc48ac17f12be17ac3788914a60f15043d7834f0f52511c98385e8a8874ae4a2194498ffa3432983c6ef0de64c1c95a54478f5e244498d895512fa1bac95a5443a8864ae433186030c421ff4a22cfc1077a17541bb8aad15622f8495b824d288a102c1fb8b8318e210644b45445889e0d0c07c8b8307da48baa21d2b90cc6180c31087fd1f820ef420b8c9f17c21ca4260842318e205fc1f492bca8830fb43ee543f8d2e1ecc4aa543d87ee1f4c1de8355274e0e240d983e0a8771064638543985a20f7a56bc2cb15ad50de15d83eb26b550a60bf8353285150d60a5932f02220f729a4d349048550ce40c8830a8630d4c9a5542fa80616b2a16c1370f6a4cb629f932ca85704dc9a1542992be17ac37a91b6a84f1c541815425826e1ed42e79342a84704dc3da9342a8430d4c1e7541fa5760f3aa0ec1690291506e37d87f4a8331d4c3fa541782621642a0ac07f0a75503e1aa8388a7f710049fd50eda1da07947f753fd82ca050a9edc2bb06a20f4a9b5c7550e2d49f616283daa4d70b2c1f04c1987ee4e12602c2c525c12fde168855497231b7c0424ad787e64b821bbcad724fa0ddc5c893fd18421ff460f87cd17ee1d346028c0b099249ac5f88bfd0c225054264869d0aae127c9b585c2980b0ddc5c893fd18421ff460f87cd15ae30645fe93df17e230149e6891726be4f6c4914c198ffa307c93e85410c0a2fc4260893b1226245c473935f27b61f8c60c8c130e321a2423b84dc97ef4ff461087fd183e2fdc3a094171816503c935870125fd503e5f8927d281e2ff2a0bcbf727fa30843fe8c1f24fa505c5fe8bf10a66148c303861f24bd505e3a0927d17e2503ea078c12a7fb1d2c3f953d788464f5a9f9c7a912a94ca699485aca7ab0fdc99b53d18f721b1c2e684870b554f1636687b897230ddc9fe93d5183e1f349e28b9127be4f429f4c02706bd4f7e34e849f0a9e3f042ea93de97234f5460f8bf10cae19446028c0b279a4cc460993e90c3e4a84209840517220d445f553e997e21c944918413082a4fca9e2c37727fa4f5460f874d0c462ff49f48c2117e218449e2864b282b30143d685cf182611dc39287a50a7e15cc47d88f51c0223fc35485ab0d9a504e24386c6a78b2b5c3118c2117e20ddc9fe874d1816198c49d849f1226245c3638e0126be1b349ed8c13278a1f8a9f4cbfd0c46195c3288c05181615142e793e90f4a304a9f4cbf117fa4fa46055411a63617aa9ffc5510b1d49ce0ce9272a7fb4f5460f93fd17e20ddc5fb92b918421d043e886230d3a199c2ab8c13281e2ff42ea93ff1f81503e3928523097e18443d2847709ba239447088d311d61aa427986cd090e1d3c363540d84ae09c2a05c19d07ee49caa04c45b0941501e39285cf0f4a14fc308940588ee15cc26e88e711f5500e483886ca803153c2c753fda7fa19929ffd3df093a120430f858ea7fb0ddc215891aa78b1e949e253df8f3a171c08889f6a78b1c64354847717e14e160bc9336a67f103c990c61d25414c1e4a98976a36f4c6c4364c1998261e945f88b3d88ee4e124fdc10f13ef)))) (q (q (ReplayFast.packedGroup 6 0x4c3c0c781429b1f569471a8e9506da363aae1c0d51ae557061829493060556fe6c3815b1c4556f61b28159024156ee0a795b981fe04e2adbc393076556d608c930eab47567c77784b11e153696ad18da51cad51ee1b6947aab67057c0ab8da0ab6320fc09155af807e00ec18255ad81b656ae04580a4a9271a84a4955a981ca035c6b955a786da2ef2ad2d5a51b260d8c6c455a586ca0da471c55a3853a0a5c71855a1807200dc721559f897212d4770559d81b6038c6a454b7907652daacdc0350072365aaccc3832ab14d1602480451ac93c1e3b293449dff566477f86751e0d566634586791e21565e6cd85a31b05565649e88b707a5564e41680b8aab31a84aac5591a552225aac7cde31bba0da46c2558d8a06128aac5c6a71c2d56260a8813aab0f03849a255858096011c6e255838f2e1a7434f85c70b8a140425155818ae22ef2ab6c0c30a3555a6ab4956caaff1bdc2f7557d8d4255ee1588274a7971c9423b93caaaf355cc70b55778a0e525aabac3470ef155ce3478ee0aae31a3c785556f8d1e3922ab6ce1f0d12388a40bc8cb102d55ae34e869f0b721292ab4c68d0d1e3bfaab3ce79014955961cc8daeaaa700f4aa955638d3a01dc371556181e614eaaafcf0b0ece3a42aaed2e9063d556e0798534aab30abc13a55578f4e1a9c1b75555866e1dd2aa9c10901264c3aaa8c69d01061b8aaa7c91726be0f3aaa6c7712a9703e429c55498336065c01855478df61c0c191554584b20d7aa5ac1692969550e0168146aa83132428d45bf8b7e1e72a9fc2a9051954f636287b8a5e7058c979425584aa09c2a9dc35b059e0f6aa9cc0f701f2113aa9bcf7723520b6c8f7423b809e013411d53158346257498a55359196210298ac1a305a20f8a4aec79b26290b4638a82cf05a22572a99c13721dd54c695b80850dc21f02a97c4772a2954b61578278a89f089c33248579066215a9ddd3bb0c1e513a3bed3710ef71df437d877a92b71a5c4ad552b8f3617cc2fb926f07c5109e21387f4aa530d3c3da8868aa4f059c0a453158c02133c98a55258aae170aa91c49f0b85548625f84f2aa3f208c052551d81ba0cac052951b9cf2223aa8cc93d10d5545e7008912aa2b1aa426e951391d224b2a88c2b104f1154e2a98480aa1f17343de4905891a2412a86c2bb07992fde3cd94ed17ee0f82a85c4cd09014a6620f9298aa130ef43e0550786b204a41c455058aa2186ca0b49698fa625a2a81c11326215406a808b630c122d9aa80c6050c262dcaa7fc6e100e20212a7ec5330a7603b428f54fb8a721b7425354f981aa077c12154f786d2099aa7ac16729e7051c089c11302221e72a78c48f106f237c41b54ef8d961b8aa76c35b059e0f82a75c121076653a64578840a98f12a422b8123298e11e2a73c6bb0501539635d8281092a237c44154e390f209faa70c03301be2032a6fd4ab1029537629d94db8eda1dac38b54d991be213a28ec11b06d215bc2c9838b1779145e28b851ca9af012c02390e0a9ab1d2c3fc54d3a98221ba415c479118620aaa68c0f90a75533e09c801104fd5336a638122a9971d4ca64c4330ff1531e4618842a98b12bc40c54c382b603fc2d1813ca98321e4140548b81ce522aa5fc1150f3952f607f8122a977095c13a54b980d6019c036826710ee210441494b78242002c05254b58b7a051aa59c101024552c628085c1094152be4a594ad908e52ae41d8122a953178442a54a78016029aa52c8771081528e1cc82510505528622d8482a93f39e4417549d824229e409d549b80fe14d242ac105030e04ec4248854a933022c052818710a22082a4bc09101ce033aa4ac4c90ca61802951d3a52902170c0a092a2a9270ab413a5491855e09caa47c1e502a2520c0828831109204eaa46c0410109522e04880b2a913155c2e254878a8a14fc6675485820a04e2a41c08f017540b601a8039006e40b236dc81711961b6aa40d3a50b8951ee1288266a8bb0bbc1394431886217d49ea543d8a7e21a293cc53f0aed44fe0b281489a0b048453cc83b108d10c621893231a1a180c0ed83f724f2187c3318665199a322c67f83770e4a11dc20f943d124e24b493d88e928f64ad437d86ef0e7a1374682842315ae4cdc347849f0d9629e40d692e9227d50f6645861f199a33fc23b87250f4a1abc53cccff14f229dca1e945d179a09945b8527983b649e4685547f83e23efa1b8c89906e10ffe1ff83550fc61c0c1f0547d869e50faa3dc3f90fc551463d09450a7cb1e849f254798e4a4b82a3bc827107d51ce26084e4a8df4e9c1ed545d8e66100c3f1544d821e0512983c2cb28b9347e09b83a8987730ec2918c2e99b31a2426e490f8b9a4f12218d2b90862187c66c8603121e347c6238aa51901347e2a0893b289a17aa487c1db0bba198c66c860312263804207946f1a3e245c9af87e30e664c1c6238bbf16ca0f9c487530783b64c1c1bb53858f524e12983c5410f9224549838ba09a3f1f340ed94690dfa51cc6238d1f06ed51cea3992dd289551ce2a087c903b60d341bb9447122a1e94631546f993e3464392946ea70b51cc5df4cd999b2187c0ed837707f2180ca3b87af28f24ad44bb87e307f21c0ca3d8541190213049c2547b8f9217ac2f481790de613041f08c8119220d343d28952a8f31bbc9c2d3850bd951de670893b193d) (ReplayFast.packedGroup 6 0x364054547b852251eab30c1570245539e14b94e6a9ef0a6ca7b53858ac64e12218c6230861515e1fa945688b31a6422c481f8d36207a129c69b04a5207634d881c86f30abc1bc490b8556242a285c4c90a15570637e95c0aba30894ae8495b8e7e256aa2ec2ad28b9514e324945292a31eac4a8494b829e252aac9c0d7065e564c44644758dfe11d296ac03f25a958de3aa80cd064d588615d841b07993f760f281e91fb90d661ac9662aa9b0cdca3254fba6ca0f4aa6ec40f262d4dde1599376a19b120401480b2a1830ab41384dc1852e1a9c43fc25104d11dae166831901351b0e36284a28aff03b4283822527a5129e380851a88d31d5428c445582c2206205ec70b0e2a147a030c0bd0afe430425a90cd0966431c030906d0952430c22a81ad210659c42dc85f5094e198432f86c3044e1fd222ac57f218212c486280bd219214d407b9674817b15fc86084a9218612c48628501219602f433d9082817b15fc86084b1218a12a4861850121960184836866d035a4322030c57f218212cc86384a9218612d486684b1218a018480080bd0662432c22a81bf2cd91156841857f218212c486284b5219a12a486184b3218e02f4b3883318a0216e4a7d40bd80c240040bc857f218212cc86384a9218612c486280f701e602f42dc92b10b12075205ec57f218212c486280f72ce2420a030c061020215fc86084b1218a01ac03380f701e603b48418f371f2e077cb118863048501862bf90c1096243140308839105a14d42bf90c10952430c25890c500ce140cb30808f1f2d01862bf90c10952430c25a90cd096243146e08dbd08aa42540308f372ac21dac3b68535012a13eca6e40618afe430425a90cd017a420c22a909505620404035812106c2025c23484710952430c25890c500ce018402e806d01165864b108825105e223c4039661049e553429c827121561d5c1698330817b15fc86084a9218612c486280bd1f2e140c29a40bd8afe430425990c702e612a4861805309624314033808f017a021401f909508aa20e441696610a6911562bf90c10966431c25a90cd00d657643db90b6817b04042bf90c10952430c25a90cd00d60ac415b82ab212a42dc84f836904a258dc047806100ba21fc419880908aa02f2b3fc757065d59f61b083b8acf7008c241567983be5722b39c6fb0e160bfa2bfc4850ac6597c86184ad218e15fc2c590012ce6425425790cd00d601b43db90b706d253a6a748124acef008c24056758d0e420ab39d65f218612bc86684ab218a37046de95f51e6e12b486384af219a0ac4035806700da37046de87b70f3a42dc12b94bb04e60d8416994b711520ee2b38c67b219559be2b194a0acdb19b4864566b81e602cab30c4e90a02140c86596611f2d59a615a93608b0b16143ce5667859200c2b32c0f70a7502f6033806d011e0a0405e86b109d2128ab31c357006159860fc80baacbf116c24055cb88b6572ab2ec5072cb703b429a56598e52130430784dca6fb05949be56578ea6595621987f4aca70d5c1ac9326aca306640ca930eac9f12fc26e4325881e248a18ec3250e160c72b26c5fd0bfe155c333485f90be4a62b25c35507e64a7a42fc85f12fe4ad2b24c6dd0f81591e34f8482ac8b155c32685f8ac870cf49b65641858e027aa56c0ff29595826258845709d65822a5ec14f297933163538cc4ac7f206441880b8a9cb033c27494e4ac770224b1d563d85561eeab1dc0d3014d4fde9fb884cac730ba438b561789d6585ab1bc83f024158d625a881aac67094413f5631803e00640b78084abdb023caf6562f83ee57b2abbc22b2aed58b62878219292d58ae46f806eac531d5c29956278116037c6cc961aac4b0484a74d4e907710c1e1b483b885fb0bf43818306a97f045ca5f5623811258860338e791076029c2388122ac3f536424955e382e6578aa55c4932bbe11f2485c6c50519174e2e994ab121558760b985daac37037c26b80a6ac33022c05356178956123ab0ac2b70109584e30d96118aa217fab07c42b0ccd583628393e0ac17054c1518139076e56e6457884ca95b053ca5695b8a89b082ca2656098b52123ab03c2b1258558160838146933715442fd49979336265c04254c580965312ab3c0dd2acd580e12b835eac03005c00e8084abcb0884af254b79cf252daab3c159053e0b741b283b729d622a400595668027004c00584db1056029aaffc4db014d57f602381dd269157ee07b8534abf314042dc84a086f30de413a437b82660dec3ce55f783d25622afac0f3090200a422e94dd81660ba4a6e4a49949629245a5409782ae52ca04ac095012e1c5aaf2c5bb2bc957ce0b485bb0bb557c627781ed017509561528254abdf219412155ed89da02eaaf5c1f1290557a60418148a9bf00d4a6f55e788ae1aec24840a98112135c05455758e6255d2af2c1692899578e01d80ef010957862548457091e11e4aefc8c711ad38563aa851498ff195c97e45118a223854309861518fd14463048e148a17194c2fc43118a16144438b430986120c4438b55dd8b4604eaaedc0f3012e02caaecc10106d20482adbc2952b6d575e3629398abab043c98855d38522094413555d18a1e4f4aae7c54f0baa164aae6c14f01fe07d4a5755cb8b1a120aae4c08f0171571e04c930ea91f0354a4755c18e1e5702ae2c04f021e)) (q (ReplayFast.packedGroup 6 0x3fca4e57978c52342aa36d28f263251b2aaac7310e925552061c0c301f55a4612284290cb25a42bcacb590c222d9abc9c2dd2a39546ea8d832aaf23149c64e55218a4654825aac6090c2a2d52a22c74728895e3e30d899aaf1b012402383aaa8db51b42f8578b848a064c0e957898f960aec390893ca6275dc431f9312af0f04dc5b6578588ce1652bc1c2c105fd518e066842906661d54a3157818c365c1abbfd35f12fe22e498d85450c761fc437785f0aefb1d24190577b88520c7abbcc62927b121562cc8854a9a70944a69826a817b10a405e57778e5e4a9abbac49f0b955dce3978932aee31d0431f87f0aedf1d0432287f0aedb0b04190576b8e021c243ba576988a60c2c226576782125a7ab67c69508ee5b3abb2c18d028208d2bb1c71306455d4e1a79752ae035c04b7b56adad5a25eaba6c69d2d955b161a983d4aaff007cba6542b86a61f240bf96bf2d8a55fa9f7d3ef28555d86088814aaebf1cc43ba575daeae0f32badd73d12f55d661f594372eaf4d5c3ee57558e120c82ba9c27b074d5d4644c836eae9f1274365574d80ea04caa23c643288e17aaba5c49908c90dc61b8896a817b196406680bcae93020406093f4a8bf25ac4b289552662517aba3c113029502f63aa849f017a145c1919745867a5342a33d28f101e519c1e65743863a0aac9fa45fd832617f2b9dc1932e755d063a38778aaff55fc1ea573f880a06441ef573d8f960aecb56c4bf2d595cee24f95232baa172ab9cc6f70de638644ac56bf88320d4c0bf96beae6f394c9c9573586a20dd2b99c329075a1142b98c26528ea3abc1ba559186a20aec13283d32b220dd2b97c41d2a194d0619e93408deb107437a950d0dd6386237ac41d0c8e1bd44bb87f0a6431014990441388261f9ab96c955122217a2b95c71506455c9e3e39726ae531cbca3457278d2e1cf4a8c5725a552249a7efc1ed1fbd5c8e3fa87f70ea21982b90c40b068a113ab8fc33d06395c7694b81ad25295c6e3858302ae331cc418057178e620c0ab7ac3f72de91b0639e86c0ae2b1c6c49e5713a5525182b88c0e9019d5c3e96a8386ae1b4ba4190570783265c1ab85d6f703265c0638497008bfb13242fe57098e5e1f822fec6530bf95c1e327818aae0b0df43ce57038bf206e430057018aae19343005645ac8a1c24b7b56ff807e00f41c6568782c65a1ab7ed31b12754e6e31f939aaccf4c64a2f46f58f964a3c37a5389a69a599c2ff5313a6264e2299ac749266959d63a49674adf719343fb56f98ca24bf2b7bc64d0fe51bd637a8952accf15742af96670e2d5bce08d817903a5341607f814f1a09532630296f2a55f4abcb275381900a053c9c047538ea6196ca6456f583220f72b79c62727352cf62a08b3cade3067493556ef92da11dc47384dcaddb0484404883e8b7f014c9d285bf02315bae30b860d191d4fe6386879ca74f0d549d393f8add30d643ce56c38f421f143c5c53f2d851bd637a878b07995b9e26485fcadcb200c410459f8b3e2552b71c60d27bd5a663069698a7f30d549fc56e188ee593a68fc7b51a3d10be21783deadbf126c36356d58b9a5b52b6ec1f11fe15b6e02880530d955b66320939a9a0b341409c56c38d2e5b0ab6bc02d005e3c3ab33c2cd2ccd4f1e9e386ae8eb711dc3d286950982182c38f8e0111ce24f498f875b09b95b5608d8576ada7030407d56d1aa2651cab67c57311fa21b2b66c6970e7e24f2b65c5570f3951ce3059472ad931bdc1e854fba9f64362b63d48b03a15b1645a85ef0de62552b61c7b112a95b060848132ad7f1f2c488891712aa4d7c37a83d4ad7b4bcc0e850d98c164362b5dc0af03a95ae68c68fcb03fe4242b4ad69503495ade01f803b05f95ad601681a48747182c1d156b3a2aa3f540f290b0ad6303c405956afa2ae43d40fa907ead5b1cb449e56aba11607fc7e256a99f7a420c0ff916c9f8f3f1c84681ff23115a9eb5390cb03da3e5ab53c1e903ca3f927eecfdd22c242040ff8fba9fbb3f7485f81ed1f29301687b916103ea42021fdc3fb18095a960f68f9292bb0b2c1ef42d185a225741f043a38f4a11dc1d190d98a8243629d9ce0111ce4eca86cc4c10bdd0e8ea8b86ae873b15043d2869508ee182c26090d923b617bc1d1839d236d5a8e0ec80f1273d3f8e7f1916b03ca432222ec45d09055a860ee9154ad3f05bc099449d80a61274018569d8d9e3482b4dc31f063a1d549e956998a8217ba4b3c9670e2a17f2b4bc31f269e0c9a96fd2df2622172ab4ac0290ac15a4e3e4854112a55a460668236a6671d54999568f868a5a363988778ad17300420c8b02ad13030c28b5687820e0512a93d5270292058c1c456858e461e7c35556838aba13342fc56818e620b1417f55958f965652b3ac2c10e621c5a981c4c10c1e4c0ab38c7250e4e2d4ab36cbbb09822ea2a86c35107ce5432afec1512bf94a8e32c92a2a8df1f4ca374e4f8d2e393ab11c1572c45583e117960e8ba7056c2e9437b82da0deaa75c15929d5598e34e94f4a88f1f1ca2354598f8e51629d3c7d3274d4eb602993ac93971c7c4e54975898225d2b17c0d92c5d217e323885ea533191c94c54f982ba53e248ac643122922ee32188ba967b1e9459e562186a658829bec04f26f957660ac95d8abdb0364af655f181b257c2af3c4b52bcd57760aa95dc8153) (q (ReplayFast.packedGroup 6 0x20437157b38d3a605ab7fd5492699571e0d8812b038e4e8a176c6a105da51b61568272a7df09945c152ff86a21e9c15d826527263bdc1b752a79ca21a9c773525786063fa6a8380af261d287634e93b508a5285e08795c694230d941b491a6941f283c347868d24b5283e8c2868922fd1c2e381870b0ee925a6b7f8968941b036c504c1570485129e37d84a686e30dc43ee4a078baa1ee24f3d3bf0f86256a4c2c6e10109241692f8ff109da496232ec65d145a1ff43ff8a2529ba287232ec0212785195e2ab981a8c331324a3640218cae28442e68021141218645128a070982182431180510ffa200450b8a2d143a28342ea89470cba283c571898513ce24fc3d893ee8caf186451280211412194448246198042282403a807300a6008c0268fe90cae284432584c90bb6154430c84810a7616542ff851903621bec3f446579fd228740108a090c46173432b8a0f140e4f3448889030ffe28b432e89852846279a32bcfe9143a008432b8a089fd3285c3978a07254e28360108a090c4601d42e685db141a192c59e8a108caf195c3ff8a2c804313a403985350042289495c89058ffa28b2010ca1700a6007c01080770f9a3fa4516982115c6241450e86e30a4e1b3c3dd8f0b24ae123450783bd06be4b72482d82115c6188c39797090e8a1dcc3668905141a5bcc50349058e7e17342ea8619141e28442a289049fd33fa44c287eb142e13a4bd985d50cbe4bfc39787ff14395ece31180750b9a176c506864f14222cf45034fe98fd6285c27486230046013402785cd03b6199c2ea8a0d0906281c30885232f6611dc7f488e721aa07944908690b0431d2cb6d581f8dba1b1ac0ec7ff18bd581e01f960699cb18bc3148ce4b037013c02985cab033155c9fc53e3a7c602eaba6c5570fa21e74ba698178d3e128ac0ac3990505510e083944287bb0d541ee523f8d1248fac09c6112f6560463d286112d9d5dfe10f95d4ae77155cb9d52e5853e4b92b64c977251e25e444c897b1112380439382bb06a20f9c3d3826528ea4c04170836f2fce0dd435784b505424dea95ed6c9257950c620c9430a8db1d4428f463b8c761514bbf946d07aa25dcc07c6f10fe160361a887a32eb913e605a84f8add31f4438684cf2dd14fe63e893f90c01602e3d587f0b0135434c03d2912edd60162149454a7e715049f957158d3a127c3a697750f3a1b2c08995448193132c064851e89cf1a54b8a44df89ce1b9c26f580392da60067009474afff1b2c23084a0affb0ac413942cf86b60b3c1f14fd983be3f62bfdd00103ca3e2abfccfd903ca42dabfbd33124f617b42f586ef0f0a1fc2bfac19127a94da62129368afe71504a2357f1812600c2b65c7d12d955fbe01f803d07154d5e9ab83d2a55f1a54957400985320cac448887310320024133546182fe51843c685ea8be315140bf85f0afdb06b422957eb880e114ab79c725263e1844b79554d8e625532ac3c2db2b0d32c631a8cb095f35fac57d863b15f15fae321864719855fa63a38514afcf0b8c06e82e0afcb2b5c57357b988525ee2b79d5132f3d49e62e79278924b0aec4924577adc65bcc2bb4ee99dd218349f352af88ee1c9430892aeafc71ebc3f8546b8a7e51aabf0c54108ee182c2bc57df8e6259cc3bc546b8b9e15ca49ec7c70e8212fc49e88b712f651ac1e652af8a464abab68c4772da251e270cc7c706a6386498057dd8e36181423b84c1127614b449a54258c565092becc53f0b9e50be3e58353026e1ed4a1757cf8c2e4c7c69887dc99b311dc98f87612cb12bf60bf8afc98d713243004c69834e114a62cc4990b950f761f983dc988b319459e8c3095c75f649e7861d15c530b629184bf280d2b8e616860315c631ac6228c5918c2314649d891311ce130423b872519b22cf240bc8170db130e649d951728f12b8e6348ae30c6a18c431b8c392f9e3142bedc3452e2d31b62c781bf0b2531ae95c8c6d0ffa0c946354ed38e623b4abeccc6b0ffa4ae463657d3a8ee52f2b2ac099034949a626497a098d349a4be986fb0e5e31a43ff965518d949a693497d2afab197497e52b1a56214d2be9cc6b2faa5f4abebc551292b064ca4a57d598d62004634842d142910362069316afa71ff463657d1869e1ea44a957cf98fe31b2a67c54f0baa1712424c84910fa533abe6c08901715f2e2a785d50b1d5f263469242af8f09948d757c586ba0f8a8dbc7c9279a15148db442f859606442175751a8820fb4132975112d5503e0ce929487fb0ff4098940ea6d70b2c9b5450b8aa2142abe1c46702361652be0d2e702495efe07f94deaf7b130449e54d38522534ab87c7992e1d4cd63e99334a5c31e94970560d84325832b17c08f2c5d5dbe3d6976ea8f31e94a3c46c18f561b02b7ac4252de94c7e3d2931ea8eb1c9ca3a437984ae0de228ec3ad0a39539614b94e4af530eecbd457bb88160ccc22957af848a5ebabc1c3332f055ee61228448af6f130430384e29d7f1c9ca3a82651d7d5ed60ab94deaf671c94bcf545588165152bd8c28f05015ebe214931caf5b1504306942aaf570aec59b57a985620e3abacc72b2eb15e9e1f38b84af4b0ab4229452f8a5e4d22bd1c41907a95e7e23b979eaf43033495552af897e4ababcfc5232c9d5e763088ca0af37044c0a1579984f60eaaa15c41928555cf6b9e886aa93b) (ReplayFast.packedGroup 6 0x3aa403881a12dfe07340d086a10d3e5524b7f81cb26fd507e0bf862b0c12507a038c6fd0d3a01f403886e2a6ff0e7474a87a30d420d8413b81a107ca4bfcac781d102fe180c75497590c362dec5ad984f16d13fa6562985b16313aa65ba985b1a053a5668d985b17093a1e15d975c9a134aa473e4a9f930a60da3f4c69d0d421efe155828c873b103c0d0c6fd153e0e7475487e325fe3a543f487bf03423a1cc2341a1a5fe068474a87e913c6611a0d0c7990e1e0f8474a87e90d3a5fbc1c3838903423dbc68447bfa5fe3a543f4879926fe36f43df97ef0712510c08381db042608a49878e0f1ada021c0ae8d9381aa287670880b88f7f1efc9bf8dbd25fe3a545d2842928862b3c6c98159143a39dcad280e101ae03747078d6d1a7a059489f94971fd2043c6f392952b89569697f8e950f7e4dfc6de8a1d1cee0a7c5f195a51122200419755a5a5fe3a5450e8e77053e10a4a218d93268705649a14a1d97b24bfc21f833d143a61e45f0537fa5fe3a5434e86a107323974b1e828c8f7f4bfc74a87e90d3a1a841d783b10f7e3974146831706163dbc04182ab1ada39dc71c8d8f1d9a56946de937f1bce554c69e82db011254729bfc08f03e2564c367937eab4b041c7f447bfa5fe3a541d883610d420e646de87bf1fd2020c0b182752b491efe1b092ff1d2a041cad2957d1d9a1aec759983d0f7d3fa60a181db043e084c1148de71c1e35b406a95c91c2320b46f1c86104851fa60278051305d0e7697f86fd1c220e7400f8075134a27946c781330fd22adc1f683e92ca228b21cece11153e1ecc38287970e1e1e6437e869d0d421a7cc168fe92b5e57049eb833305fe097c7b7957d04ea0c84bbd80830122525c018839d17b22f8c5d28acf0f3e12046f181af036e55242ca8bd12f5a2f0a6f1cacf25fe1c343cb8de30392510c2ff92572b8b05fc5e84de397b21e7c56787970f3204640a4929517a25eb4ae78bc2873b028437e870f2b5e1e5c3cc869f09020e746f183e918ce30cc39195c50232052494a8c5f2da2573c62555c598ce02843868797039204ac2ff8c4b2da2317a6f1cd1b18e62c8c6f1944302565c3c6714de396464bfc3cb87990232052494a8d0f02fe36141b28de2873b1e5c350869f02f206bc0db95c52a9216549c797a707d2346c6508d0f073a338abd3cc671866317c1ce8c4a9fd31e649eb8e6b9cd631ccbd38be29c234bfc3cc83871c223fa2c31cdb51bb21aec6e2577b8e0a1c3cbbd4fe9a5fe1e641c386a11fd25ff4ab2570fa5fe495c0bf86fd2e1e1f8c687570f8d3e12043cb87992dfe4fe4c3781bf0c3a61d465081dd08ee370aab2d2ff0f753fa697f870f0dfa0ccc7f48302a4af377c6d683991bc53fa63cc97ef1fd1384634e8f6f0e0a1c3c3508077009a09cc1998320963b55947014a9f8d3a60b469092ff0f32495c74a8ea908522a7c58e83892e1e3426a21982e963b1a745bf8d150d4209dc7088bdc953f1a7458e92ff1d2a1e649eb8ae3153e2a84382870f0dfa1a8434f833305fe0c0c7b78e5d06420e64a4b80911b7a00c4a21810f0712379c13a817f0106342494a8148a4af1a743cc93d715c62a7c55092ff0e1e1bf41f583e916fe2f741999256b05f36f41cc8e5cb05749d497fd8630e1e1e6437e987d0fc64bfc766982f08760f6c1de94931cae0cccc15582f877a618c97f987d1d9a1bf43f1870f0f32556472b82ff27ae60aa97fd86930f60ef43cc987d0e1e10ec1ed83290dfa1f8c1d69493305e61fc68c8c7117c20ccc1f492ff170561fe37e9863126561eec3486fd30fa1f8cc3898630e0a1c3c350877530fe0f0c1de987b04ea2f8463882ff07d24fbc71c58698dfa61f43f1880130d161f6c38987cb0ff61a4691587d8e0a1c3c2208435063d61ee382870f0f324f5c2118441063d61e63678eccb0ef61dc7785875b0ea386ac3bcf0b0d763992c3ace030d7638bac39c4b509763b8ac38c69d0d4254fac37c69d0d3e129432584a2b0db3b7c3538e46b0d7350c6a5856f1a5161a634e969cb0cf1f8c0e287e0ab17562c71741a1833e068498756518e1e1e6437e83e1035e5942c32c7a5309d6096c128e84a7df34649f78be0b08f1c3c3cc9846b05f2f8c6398333305d618634e9860b0c71edc34e86a1056e0a34382870f0dfa0f14c31843b086a10f471e83210fc655a407694ff27d9618e34e86a1056e0a34382870f063e618619e93ecb097612c702585f856e1a749f689ed30816176733868d1c05616ea3a97252a1951b6350946cb0b3392469984d71c85615e6a184d91dc1615670282d91c1d614e38286fd08821dd2c15ce6b30562f8a735ce6b07da0fac5d258519a7a3ab426b8eb6b09f1c8cbe7584d84ca2792c25c68d1d0961266978e0505b637fab28c305138e270cb284d5d9b5a35740f28ddab08f59441f058459d12394416d8d4eb087119c2c958418e0a1bf43bc583f8d1e3ada9bcc6a1007e0ab49bc8272b07b1a7434f85bd094960ee71886a71cc160e630986151909591e2c59646b06f1c1437e8774b06b0fb4708558bab1637fac19c1bb034e4e8ac18c6071a1d5a76b4e8d1ab05f60ac5c283e71c7160b637e87e2b057346c1328b848d7f1ec435f4d618f323582c14c6090c2a323ab7fc6a10d3e5bfac13c35107d20dbac12cd8d0ade39fac11c6fd0382070c3f358178d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x122457987b71dde12bc76f84a3094a140428185991dd635bc0ff894a95e71e643c8869d1c0e3b8a0b5ce610fde370c0a795d1009200d43cc87910d3a2bcc0b5817502e23b8c70b80db102a1224703c4ad2b0658f2579c82f01a2205424480ed01ee35bc70b81e52f991226ab98ee082d739843f78dc3029e574407f8049006a1c14387816b1cfe0c7c7038d6f01ba205442387990f221a74ad0813b0b32567c9d68eeb1dbe08bc255848b09123b842838af2ab43037444795a11dd607d40f48ded1c2e06ac75682dd0655381e06e882f2f9a07f40ff8ecf2b423baa0b5c7ef1b8620bc0b58d6f01a65f340fe89eb88763b3a0b5ce071cc21fbc6e1814f2ba2012443d8847006a0e7c13f95bb04a207cc1008e431bda3bac01f89eb0afe05ac40a47ef8fde3b3cb3f843b1cfd59fe3f78ecf2f4e39841498049111e00d4bd68e1702ae59fc40a57ad8fde10f476757a781c210f470b567f8d3a60dc777967f27d955ce25b95a30f6e3b8a3f7c7ef0e0a1c3c20b831e8fdf105c38287ef0fea01c23f7c4171cc221ec38787990d3a1a7c3f78eeb088e110470b83db2ba255ccc3094b11dde3b7c35d828508362b8aae8c293052e36566ca8e7eab43568421e8d6f03ca385aad0c43d1c2e03840ee88151bda15fc77095d13065567e2cc869d0d3e16a42528edeab370acca19c69d0d420a326f4c049052e20524f5c2af13d63656c308eee93d7567c25780f92f9d18e631c8393087e3b3a31cc3ad0f760ad431c807b00ea27b231cc7050e1a1a749da88a70ee201340298ee11ade146431c8ede914f03d437e869d276a619ca7f416b81be3b82001c29500921a84acd803d13d636546f494331c2e03d40b597a7076a229c456887904fe000c128881b1c860ab4a2e8d4301a635bc0268084a867566c6ca8de913d60a5402486a1076e229c456887904fe000c128881b1c86036ca2e8d429bd300f41d6815d02a6385c6e180f5009e37a45ee4d9593d6566c01e829500921c3438786a107320e4c6e18ecf009e041ca21930f2f5a076c114821f013e385c6b78ded28ba0574c2795c92b4250ca4f5c3ad0f760eb4acd982d1b860e6403580670e0a1c3434e93b50f7a1dc40b78ee113d612ac1b08edf2fde5eccab58d94b05b00f40278163306e3bbcb3498690f79566e1d6869d305e60b41cc8dc32b3660dc77793b50f7a1dc4c34d83d1dc260ce2558edeab370eb4c17982d07263b3cc198e17309e365c721836902b2566c14a804925d9613e06a830f1add60dec3984af306b60f476f5833875a60bcc168d971c860da40ac82952f5a03f4b12582f8f320bb41c49492b05b365c0ac82951c8609441b4827f10f2229c1da49eb852a524c721825104fe21e4453982d1c2e5e9c4f58d9702b20ed24f5d4931c8660b470b97a7052a094413f8879114e27aca21982e93d7524cc168e173066041c10889eab067524c721982d1c2e5e9c14a825104fe21e4453982f9b86054c1d9582d82ba390c128829504fe60ae43c88a7076d5e9e1b094931c860da4bd349eb9dc206ec0df937f1a863b9c26c89eaafdf3b8414a8049076a229c456887904fe000c128881b1c8612ac01f82ad2f9f4b0c76f57ad87320e4c6e18ecf02ca084c0a157a786c6365c0de8eacaebb07047565651aca20e6414a83b6aca30e6414a80490f321e4434e88a7115a211443c95c5050a000c008813d027216640f481e503ba3bac6b78ded0afe3b84071965110355c3eacc95591b2e0d840ab8120ada351b416980a4aca3122cb1ed3ad1dbd571614a839904fd56960c7930eab1f1fbc03855658f4e1e8c5bc541f81aa03846b3537f807a60ca2b2d8710ac938d671a81dd03be356a97fc7050e1e38260268051064d37a63dd87bd02de2612038cde900e1280e4008c2280e301c420b92ff0e0a1c3c2b2831e80e301c460b92ff14061eec3668e0926fe4a4c20483f916822e54c2d8beea6ff01c45018e0907ca308c9bf8bf525fe1eec50286fd182e308c3cf87230d9a1a7460e97cf18023f049828c0929fe279c2f18bfaa6ff01c492bc8011841382697f87bb0f7a281460b870f0f321bf434e87e308a6308c0b98e951c121b8a74ac7050dfa1de407b94fe9c130ac417f8387168260d45ca4a0380e2280c22284371c264bfc3dd8bdd0ee21a3c7684a039406281497f87990d421eec3de8bdd056a0d141a5808504e605bc1c38d8f172901c60388de9a5fe0cf45eec69d276a1eea58ec69d0d420a9c146439d963a3822038c07108520e72038c70f0e0a4bfc03883210acb1fa43dd407180e20e76c158e9483431b444594071834201c41ce87c50e1e1c1471e83e525fe1e5c34e84233056495c2038ba5166e2f745ec89e3159e0d4c39582bb0f3e50dcbae88b7116a180c700943f2dfe1aa42b28bd108ce2f0c0bf8595288637a292bc40b03410e76038839d0342101c5f14e359b5e07c46af407180e20d3c1b0839d03420f9497f86930d3a1a841fb840b18e62b8c633827716a21f143d187b30e46099471a8e3f305610a4ab28e7d28ea5cc43de87e910d2234c718896b07321f746d9856702d2312c7e081489bd33fa46f4831724ad3fa601e86a10d3e026408480308e3b1c74754c7231a313a56382870f063e1fa476e4071b05655940d0840b073a3a541a7870f0e0a38f41f287e9063e5dec21c8fe9283e) (ReplayFast.packedGroup 6 0xb6c133407b809e05ac74d8159023660bc72183692bb204846f680fd00f6285a25bc16b1d36039406c80e31cfe35bc70b8639096d0fc60018ee110ea0fc43f7c0e501b2530c73f8d6f096f0c3473043f1806a000c77083b302d63a6c0ac881b008a35bc0258edf0d3a1a7c251983d0a1e3b8c3388eea876712dc25598351dc5000e0018ded020205ac74d83f106c20ecc0ac962487e3000c6f6810102d63a6c0ac83f10242210445783b302d63a6c0ac83b88913022c06e80a487e3000c6f6816b1d360ecc0ac811b006a1e5c3cc87910d3a1a8434f836906ca390c756803f305e55f44d2827725d20bdc73f8eef05a639846a180dd009256ac4128819298a60dc76f958d2751000e0b58e9b0006385c1f8836503563ab21f8c0031c2e05ac08d87970f321a8434f83f11a861fbc721838b09123ab4ae082df134226740d695491dce16545978b2b0c162c9a3f7c0031c2e0fc40b5811b0e1e1bf4350982f0fde09dc0d583028fdf05ac3cc811b071212260018e0687e3000c0d48e16800705ac74d81590236000c07080db01aa39fc6a18d6f305e00ec0da804d0afe285c6c78eeb1b86567c0f4949c800705ac74d83b302b21a84001836106d20d947218ead007e269413b92e905ee0b4c7308d4307e20294043930f021e59446e143f19052225457943b38d3a0a3c151829f1dde39fc3b886e2800705ac74d81590912090cada8ecf10ca209445f889107660fc418580031cc10fc60b5811b0f320e2c7218e9b02b21e5c73f87ef133e350c0db81b51dce165475682d907e2184c595499f806a0b6c05294b7133e0034a5c88148fdf1c3c37e8301036a0bfa1d9c16b02361a84c178e7f0fde05ac08d982f1d36056401a87990d420e246ca83b329d622b4003800b01fe206c0da8dc3306e350c77780a505a65ff26cac03f0e0a1c3c34e8f6f1cc20e646e1804f142e0c82432c16b26863a6a244c16b1d36056408d886510ce4d1c44984891c8660bc73f829f2cfa2bce0b58e9b023660bc73f829f0d421fbe13b82d3065512264329347060f056414d830682d705ac73c883b15e6365473f84891c2e55cc3f78d43036e566aadac1ef03d63bac2bf8d6eab371a1c773557989d2123aab9cd951cfe122470b8157006a2244070868d0cf63b8c77587b72ad63bbc76f82a129891fbe07087ef014a002cb878e4305320caa244cd951cfe2bcc244816b1cf2046c38687970dfa06ac0d481ad1d5a350c77385950fce0b7406e80a5011235bc2bf85f90a2136566ca87050e1e566c9d6c43b064d36566ca8af302d620ec0268099088e385c0ab812101fa03fc9878dc300f701ec10e81429c0f06ac70b4d9586c25564721836d2f4d2bce6ca8e1702d639e46f68af31a86381c2238e7e9c0f03743f795aa9b2b37b45798d4302d639e40ab95ad2c7e1fbcabc8eac95e737b4080957302d620ecada8e1702ae04841b095591c862bcc9d68299053a3652579c4890d3a1a7c0338af30f6e3bbcc1b84af1b86381c76f884b094620cc27485032bd635ba579c0f300763b8cc398af3095a3bbc0b38edf056e4b0aab9c0492ae556d6ada8e7f2ba25d74b1fc10102d620ec090836106da556472155d182e21224079803b02d621c40a78dc3259a4df473082af1c86070475682d928f556d6244803b020205ac41d82b32b6a04840a7937d1b8556d6350945d1c860db4bae53ad9bda04040b5883b1c2e055c09083612ab2390c1b68ead275a55e62208e7ea75b385c0ab8ded006a038440c8831275a59e46b75573b0e239829d6c0351c2e055c0708ded0076122408d87970f321a8434f804d012200c408c95771dd6078c9a44489aaf21224c3887050e1e10f418f49eb89b202aa3f7c6a105a60b6ca488e42891305ac43898711cc2530c73c87ef1ade4eb46a180890912385c05282d328da55cc72144898fde35bc9d68d43011205ac43898711cc2530c02484891dc239e401a81572da2390cb1d8291103220c4ada81eb13d556d629180baa75b1fbc6b7816b10e261c473094c30092122401a86a128ba390c14893ad036a37b404781c11c2e055c0ef963ea75b1a84a2e8e4330e239840b5887110763ab41b6947b05a65ac40498ded020204840ab93ac8fdf05ac43898711cc2530c41d804d2ba2390c3f78e1702ae56d401d8091261e03f4bd68ead2f9f0db409057ad85e2522aadad8711cc205ac43894c32ba2390c6a195b52f4f1104756567fb0ae58f60dc8ee6aba30134159816b1cf21a8401f955904e651741b082d31a8652dcad5814f1bda285c6e147ef82d621c4c388e611c861fbc6a19573aae63ab4adac2df28f555ce6a1816b10e261c473094c31cf206ac0e28ded1dce615cb0c47ef8382522c3f78eaca9873b8435080e501b2037c0718e7f1ade350c70b81c128ba522c7568e430fdf0b4ca3d416bb0e239843f78dc3029e574401a8049108e381c40a94c302d63b82a61c0e501c639fc9d6c4471c2d05ae0b58d43007639843f78dc3029e574401a8049108e381c40a811b0f2e1e643c8869d2ae63b8cac193ad1dbe530c1cf8ecf087639fc07080d71c2e35bc0268091035256d2ab9ce610fde370c0a795d1006a01244238e07102a24e43cc87910d3a1edc77795730b324eb476f86bb0db256863ab9560aae703fc0a7813d073e3b3c21d97a71cfd381e6e1869d0d3e)) (q (ReplayFast.packedGroup 6 0x39447348df504a207741878ed7073e39ce9fb8138912b04d40318067000613a42838503112a3bd409d845715f3212c46d848e9307038407187970f32507c7758e83009a024401d930f28b604d44c18e89036e072408c498381c2507c0718e831306141c3378e8c930703840718e8300062be42b58e850ae236340b78eeb283e0134068945b293200ec048930f01fa1c1438794970cde3a3411785391cf60c7c4c298711d22260c7394af99dd6507c026860300760244987800308ce1e5c57c812b0b292be60708eeb283e038c57c8e82a933076c0f494970a0e3a3257cc60328b604d4026803b01224c3c38287970e1e1e6457c866f1d1a15fc1178de102320f8c73d831f0e1e1bf40e381291cee4ba41e48e3305fe2e6c621826516892be601d804d0f2e525cb7f85070a064f0c74685cb15f201c2a2dcdb72aee19ec7464dfd9bfa36042bf8f1ca89b1a84147829904ea39429bfc0db012e51dcb0c53438956206a97fc30f1da13b9ec388ee69fd30404a6f4f07856e523225bc04f096d3bbe3d397308157546c0554eeb81c2036c69b4dcd82be05446e64ee7809601247314ee381c6570a770ce131bfe0c34701825101fa361c3cb87991b5e04641cf81b529c6383c41c97ce9dbf389c33f8e229d9f0adc96d4385870a55f2756c7612abd3a6e21e87f49cff0b6ca8e4e61a6ee1eea21fc705087e1fd2721c2932f25390620d80709c2f053ca4e4e078e0a1bf43db84470ee937b607f8de9873253aa6e1cd4709e2354a6cbc5d50b2136560c695a49adf10f43dd420b82ca043c10581429a87053cbdf4835910220d25ccc1f7087e34fa594c69d16511156256845496531dc49da4003a5a6000a53ac3eb0fb9267e5cc8bb707d62ca24cec7db1c1d260e1ca960a912b3c5c77a85a91b9d20a60b2944c8c73013c087886484cf510c2e34021a93e0292008cc8d186205fc57540038006365c1338ee3002206fc3468e168023000c6cb8639020e058c0088267130600f43cb8ee70b1e5bfc01046399b86099c77188291dce000c6cb8011130622543cb858f082618e24c1c797009e014c2e342679306385c00882670b76370c414959a9307004413385bb1b8620a477380031b2e1c343cb81a70bfe175420947ef96aa2d62209c6fd1339008637e813308261442008c0210006365c0b780108043000c6cb80212d0e370c4148ee71dc61fbc9a681a70c731a0470b40118006365c01096871b8620a401e899f2dfe4d340d881af034e176c7568d431c2e04c400886392b82260a4cfc2672ad63b7c2b28e610006365c01096871b8620a477387050e1a1c3c37e869d0cc2176c4cf804d0a321f8453a86bb1dde2bceab187711c7929d653a86091539267e0018d970256000c6cb80212d0e370c4148ee704ce1a1c3418e171dc258349bf47ef8006365c01096871b8620a477387970dfa163c3f78e17133b06f43f385108fdf000c6cb80212d0e370c41487ef1dc520a60018d97036620a244ac0031b2e00f4350869f2dfe5524414c1bf1bda385c31c88288043000c6cb80210437058cb0240219b86086c0108dec8fdf1a04773421b84ce000c6cb803d0212063c11392ff261d00863f782670006365c01e87970e1e1e6437e8179112a06fc0dd81bd0432086c7738ead07c21f9c7678511079204ac6368021274522fe026945a912b385c0ed959b105305440018d97039607247568d4301b6004472095ac8fdf076c0018d970bba064c6f6934d020a072c0df81c91d5a385c6a180db0022526231cc0031b2e07740f28ded02d635ba25bc107261d0fc60a98399305657121d9c22b0b8d0bde37e87e084cf3bac1338ee70006365c37e83b305ee1f9a1d9c70d04ce0fc46a18eeb1dce0ecc6f685e10f2e17e40018d970d42144409884b704ee390c3378e17037a3ab416f8b5516e512de13380031b2e04c477383f11dd6570417bc1bd05ed0fc677582671dce000c6cb81bb05ed0ece0018d9704ce3b9c77581a705ef19bc70b42679dd6000c6cb81bf0cf6385a0b5c04d1fd101ee34e869f0949004616982df05ba390ca368e7e8007000c0b58e9b02360a7c14d8e7f305e390a001c0031dc205ac74d81590022370c07f82671a860bdc090883f00f621d43f742f782d63a6c350836106d20d947218ead05ee09da133c0111b8603fc02380031dc205ac74d8159023600d435080df00f604841b083691c8660bcabe82771cfe3bbcad1863880f703fc0238ee102d63a6c0ac80350d3a1a7c41c883f108a206cad184ab1dbe12942cc813d07321fa4730401180063b840b58e9b02b200d402783b307e220fc25b807b1ade011440a8e7910e220a472183692bb204846f680fd0022099c4328d432c760b7cc2b963d1d592196350869f00765fc2414c0031dc212dc01a83b302d63a6c0ac807b1ade011440a8e7907e220fc027811b0f321a8434f803f10520d841c4812101fa04040188ded0126350cb3f963a905305ac08d982f1cfe011474d8159006a1a84abe82771dde18e61698f0680f7000c77084b707e220fc1d9804f02d63a6c0ac80350d4201ec73f86391c8600fc50b8ded020204841b0836525d255f413b8ead1cc23bbc16982f71bd2350c73c84888c730fc441f807b1cfe000c77084b70766013c0b58e9b02b200d41b495d9024237b40038011142e205401d88711a86) (q (ReplayFast.packedGroup 6 0x7a42d4961f1295049e06d800f130656745948d5701aa349c1868d3508f2351c35d82ed009a285c09342ed80061a7401f82ed150d049e00780db13060354693830d1a6a56745948d5708f2351c35d870f0f321a7469681271a7a0f8457183c9061e34fa176c6a71a65049e093803d096e003c06d898301aa349c1868d352b3a2ca46ab84791a8e1aec00182ed1a661a9c21b8d2d0d3a34fc0f080c71625049e06d800f1a5a260c06a8d27061a34d4ace8b291aae11e46a386bb00061c1438787990d3a049c1768d330d4e0c3c69f83e303c22b8c589822b0ff239046084127847a073a007c98301c6018c06880030e1e1e64350803b28ba003c77197ad1c920134048830d1d6e4c3c73280fd08fe1a9c78586450a6e37c41f08127096e0c3c31c838d1b3a3b44420836d079207844578ac72b6e08ac74e87b71dfd14de350945d1c92554c6ce853728f5049e071800f1306000c350945d1c9211fc3538f0b056a3b8c026803b01224c3c06887970f32046409380848c8b038c00786a1130651747248ee3061a3994128804d0076024498780fd2f5a018c4378875107e18e46e3864525fd18e675b803b10a511fe07186a1130651740078e491dc60c347328251009a00ec048930f01fa5eb475b806308fe3b4431c886f10ea20fc3228dc710a712dcbe78d9c8c8b01941cf94e28c73094403280d104d214de16980b288ff260c007830f1dc5003e0078983031b2ca43dc400f81aa003c0c68d710006260c5948d810d4251746b186a70076034434e847f1ab62c746b286bb15124ddc6b48399182111fe23f800301aa003c0c68d7108ae260c5948d810d4251746b186a70076019c068869d009e05a404282a71aca1aec659851d11a211f42b185372be64cf446e8d7d00e21914249451d80ce019446586d688ff000c06a800f031a35c422b898316523604350945d1ac61a9c01d806701a21c1438684e90a3e11fc027851d2be605a42b1808508fa0a9c4648d6511aa579a28ec03b001e1a844c1945d01aa358c0c6847f0c7213a46b8800316523604353870f0f321a7428e9871088235946b683e12bce1aec46b8ae310e2574c1f38dc08a3b03540078d770006260c5948d810d4251746b186a708ce1e5c3cc8d690a3a1a046ac81c91af111fe27480d51ae203546ad800313062ca46c086a70d3a11fc6bb95830b4633ac35d8b1d1ac911fe06a8d5b00061a9c4c1806501a21a7458e8d652bce1aec46e8a8911024ddca518d688843018c0338420831b000c4c18b2901aa003c6c086a128ba358c35380d100a601ecbd98501031a035400797b30a0235f4c1e86751aed06366be803b047a1e5c6ad85c503d24ddc6b48b1d1aca0e6456a8233031a2192007c00f08f3140cbd9400f8dfa260c00781b5036e1f9c0018467009a554c3cb85950e1a15fc2fc863902f200ec048930f01fa0c3459486a128ba0354031869d0b9611e42748853112a11fc6c18da71b12362c6cd86a70d7616a467548959b9e3c5c0f4889488ff018c03380030ae2048c41c883f11aa233c4608ccb19aa183c23f48c18006119cc3695e73075214e6ec8e571bfa36ac7668efd03d216a4426c36d293911e64c1804d00760244987818d269d0bc63d783530c75003e026803b01224c3c4c1830d16521a84a2e80570f32003c23c934f061e253442997b3109a55dc17894cb1caa563c71f484d81fa000c38687970f321a746d681191b6636d46e298630392094422b94e715c617fc426887a85e3000c42986a7012211e44c1934f009a00ec987830d0f2e1e6434e84b72aee05049fc94cb00f601c41788da71b162be46cd42f181224d3ca6580710f321e5c9fc80030d4e076c026803b261e03f4186869d11820db41788ec71cba3acc57ccca70d7633f2178c09101a20bc405948c180c601940908839107e214443a95d304d6377c736800d194e061a429c983012211e4187934f001e2ca46ec8edd2aee532cac78f1c88f3003c026803b01224c3c07e898316521a84a2e870509d2141c281847910a60c3c3fc958f1db9214e350898328ba2ca4048804d00764c3c07e800f09d2141c28184791182078c42948c1861a000c6ef8ddd1bde579c12888dd1102539a429c6a1130651745948091009a00ec98780fd001e13a4283850308f21e643cb93f9061a019400184670e0a1c3c34e830f0ff20f8c066807110a660ec353986d2bce38fc35d88dd15c6220420d828490a718a4585484d800600e434e82510d4e20140c18cfc88f31e643cb93f913060c3402b800300721c3c34e8e6d1caa37e46ea8ef91e3a094423c84570d4e1aecaf38b1319fa235c114880507c6060c630447983c20c3c76c400f801e076c0ee81e9292e141c6fc442195f204ea0c4c457091d003e350898328ba0244026803b261e03f43cb8799026a04640e48e7b061a01941878189109a003c4408ddf1bba2304b19418981fa260c186804d00c60344ac481390b3201ec0c4839f07323a64159816d1bd5062607e8e5f1cc60e54aee8e591cce0accb18400f93060c3c04881c7009a00ec98780fd061a1a84a2e806700ca000c426884710a6231c21088c11cbe39741e48189030a181c302800f08f1230601d80d1073e0e6474c82b325b1108646088811dae108471f96331cbd3b5e72e96331c7110861e484209cf7260c186806300ca) (ReplayFast.packedGroup 6 0x6154a80403b802e00ec007806300ce000c233879700fa06a40da81b71b0e389c2ca80ff0ae2048c41c88d50146381406b80e51abe387c02684790afe365470d8e2b292e115c2d495788147003c7078d87002e000c23387990d42517409e8dff071a05ac6af407d80fa005c00780630006119c3cb87990d42046409380a31b0e357c6ed80ff01b2035c71a8e1f1c0a51745948b1d1bfe562c7018217039a383c1b68121294a574a10bc0d1002e00ec58e800f1b0e000c23387971c4e16542b88a55295a4ddc1ce40a38f2e1e6408c807d002e018c00184670e1a1a840b981c30382608c2ca85ff0146035c2ed8599042e51742098da31bea3b0c72881f11099104e00184670f2e16542884217800637847448d8d020a07c42b894ae81471e5c38681c30bfe000c23385953046049c2888d7880fb005c01d800308ce1c343cb870f0f321a8434f859300fa517409e82170232104c0e181c130464b042ff83e1014635dc6ac8d791ada358c2b7836d13a62e6c5dd8bc100620fac30780af16a5028e3cc801700fa04f410b841303821e5c0e186a128ba4b04c11800308ce164c06c84211652028c78a8da11c9a3af478686a706da5602210c7970e1a17fc2888f0281471a8400b945d0f2e000c23385932b0601ec59480a31b463624acb8dab0ad63312051c00308ce15bc0518efd1d66391cc3695a6814703fc0514413801e018c0018e231b0e357c6ed856f01fe036471a81231c3e20e4ac1807b108a577470d42178d4251743cb800308ce164c0078799035206d47118d871bfe357c707838d0ade05ae1b680d9177a387c594958a827b1a8400b945d001e018c03287970f32049c08c81a9061e3b8203ec00f00fa38147118d8701ae039407f8d5f1c3e11e470d80a38b46028a03ec0170e1a1e5c3cc81c30352608c2ff8119024e01f40b58d770b4604f20b5c59901ae3a1403d85a31d0101f60b5813d01b2035c741958300f904f66b38d71027a56a20b5c797090e171c03e80d71ab203fc0518d76824f00ec350869f117d028e03380030ade174a03ec7970006119c2c998251d12331c3048cc2802f003c031800308ce1e5c38786fd024e037400b807d2b0601ec10b8e811c0a36dc74285a318da05ac0df81c51b1a609418180ff298e028c5b0416b800605ac744421780fa005c0c6407d802e049c06e80df001e387c74184470f79005e09380dd01be003c00b8e1f1d06111c09380df002e037474180d31ae601340078e1f02e6229c3dd4017824e037406980d1042e05cc2098d67009a108429c8a9f00fa005ca19977b019d10860018413024e03740698d6708f23a0422b8db7042e05cc033879709d2141c2e58e8d0bb616a42b1848f2bc2235c26d883b1d1252f42c48d8c8827085c22382ed96521eea10bc12701ba034c00780d10006119c34e8d5f1c0a013423c8b29061a61d43dd9377007e562c543416b89b615ac63e413dab0601ea093c1271a8e014c695800f1a5e018c00184670e1a1e5c34e869f027a00f40df81a71a9e17fc69684130b1e04acab5930f1aa6129404385e103ea215209ec1271a8e01ec3cb800308ce049c6a3813d1aa655ac2c9986b1a5234ac2cc80ff001e34bc03187990dfa52f441c8845027605ac69681ad0356353c3f38511252e5d320b5c1f303e234fc69384791a9203941878d36827b34a40938d471a56003c697806300061e6434e86a10d3e188c03d859909464bf4038813d0ae2353c0d681c51a5a34f494f81f52b82527413b836d1a6504f669480ff297a20e442286370275049e69580030f2e121c22b81271a5203fc0b586230b52172c10b82ed027a349c0ff84f1084104f62d4800308ae003c697806300ce03449e984e90842123c10088df1a7e213c18b813d1a6a0e6421e8d3885db085c2d486230006115c3cb87991a5a4fe40fa84210c4e2c1210bc5a90c46000c22b8487001e34bc38281db0842370c69382170ff218cc038416b824e34ac0b58d2705da35240728d37061a34d469480ff001e34bc0328447088a60bc69c8d8f1bd10bb66a9800f1a5e05ac69385072bf505ae0938d290006115c695800f1a5e019c06c80d71a9234dc5948d5702d60bb46a7843f0d4e34cc223982e887f000c2b8847d1186210ca5e42ed801e34bc06b8d371a52018c0d681c51a5a34f45cc949d06c20db4a498d3282d703646a480d71a6e2ca46ab800f1a5e34a407f800308ae018c03384670f2e16642d185a51a9605cc2ed85630b2a180c0d68d2d1732023ca5e94c7107220fc42888cf030e11f43518974824f34ac033806501a2000c09385a91aa605ac69380d901ae352469b8b29163a355c69a86bb0a6a14ec27487572bce4be436c416b8b32003c69780d10e1a1e5c0b5847f043235240df80e50bfe34dc21f8662824f049c6a4800f1a5e06fc3418d4e824f003c697800308ae34ac0318067024e349c06b8d371652355c0d38d2d020a2e6409d884b11b6124c35d8b1d1a69049e0078d2f0006115c695816b1a5a0414093842109d257ea093c16b1a5a013401e81db03e607d469f8d530a0e06fc21596ff0cc9003e03380d10006036c06a8983001e56746938b29061a355c69a84791a8e115c35d81271a560bb4696810503ba11fc24994d92b1111fe23c8d470b52354c283853485db000c23c8d4708ae05ac2bf8d291aa6)))) (q (q (ReplayFast.packedGroup 6 0x1eec3a786c925520f14145950d07a64b341af84172d1605e412480c1022208c2446cc8519ae338c36687a7069a1eec1d686152ea121be00c879b30365d2c018486582ce5e6a42ac21f13f515ee0aa813a8aeb15ec3bf857490a700640429377056a1eea428c01901f259a4730484d8032013c59847f981b213b405f47e5872a56ea3a8c7a10c1a4f9cb4c46c588760e3c1c482ad04ae09ca358c7510fe91a8e0f581fd20fd134e1b49138881354341328d088027004ca6f42178f4e512203cc90f0ae5015ec0992fb2991015626c91f480870fb43948927125e234c409888b12d60b8c269944080831d0cc0f403f869e174a00cc6b1003100f623b86170eed006600c9351008629f436285410032015c02189bb15ae277c54882650f52108c03c803d007e01041fb842f27aa4f5c4c8817913fa0d34a23841f205615c48d54043803201e41fc80430ffe2132021c01907f210bc99086c50f4a4f5c1a687e50c064cdc0bc931715ae01e402182170d4629dcbf9898a80870fe498b83c700f21ffc02140198032288403c840f262e1ffc50c4019803227f400c80551346006420493cf0c3a085e362807913e627244f489f104ca18a461c4019842e1a8c00c87f913764c5c4da47f98d8a21343d2869510a201e43d7803d007e0aec42989df07ce099470c87f90ad240a2429c8510d8a00fc020931713b628d41f3826508ee468a426ca91262e2a2a00cc21707ca0064426840f152121361f280792c4222dc70086c5081e28e423b931f0ff21b3400dc3bd0f7500663518079042e1b1400c801b137626c44da84092ee618fc1af86cd13661cf44268927263e269a428c03d007e22c2426c6c50f4a1a541a9807908361ebc3e3927b255221a43f89621284214fc2a0862302f226acc0c89ac8ff326ec4ef96212e4a4a323bbd4411a624a32362c6c500f21fac1928ee5109a1ddc52789de8eef01e43fc87af0d8a010401e95cf069e1ff43bb8a38909b00f402089448ff31ff44fe477794d62a4453e86950f4e46da362c0790d8a1ff452e476b88461d961fb844e8d8b1a8c52c872f0fc63a8c4d48a5313de01e4b94977307f227443668a0b0836616a204c03d007e1022358c7fd00f11a8e3ff80788c93011c6a146458dba1ee231fc6dd2ee5010e50c8043136918e623b8265236517ae19192f506391786aab928c80f301e401e8041128a4ae4520807925722a0c020803d2b9e29c430393cd263625bc77289e3042e270ca2083251565102620488b08ba71a5474b45a58a8a500ca11453785ba466202bc3f500ad123e9a986f728c111fe394930288f307e40f8908e88c33f240fa8f8e887f135cb1d4421a2760db48ad44158f361652209c79b0b25100e87d947f210901e695c8078873b06e494a431982fe0c4eaa785ea846b15847874079846a3b945318313150601544e18a9713c6099418c8aad152e01e401f8041148214ec23b852d23610c6654b803f00821cbc3f087e3038a290423b8c390cf64502189d33f046b3b944f18ab3046a2a5c132872b07da298c3d486130fba25b470092e1148108d64e182178816015a021c4030085067e3958e868043022406980212f9906160c9930c82d71e949e5413d8e4a09941d14129a8ea0f9cb9b405b86a21ea430b872900b5017623b928c80b70fa4bab83ce80af0cccb5b4055882a010e16087332b5d002600486430c92291a004c9870c7e2622003c2ab0d8a1b8a002c0451f460124853831721a20c348598055000e001402b805900ba016c0948f6f2136010c169813d21960bf41958009111a0db44289009035e06ec83c908f03c20f240c2413d8816010e02490a702523dbc84d80451f460c34859804305b6522c79e4043827a01147d18049214e0c5c02186fb136e1ffc3fc89c4827b012485381291ede426c0228fa3061a42cc0218701000a015c02d8dd71baa1d5cb3a948b1e7a0b6ca8f4129a9ae012485386c521e601147d186b1061a42cc3b1805700ba016c197889111b21b62021c0451f46012485394d71bae375402180eb01da439c18983170632030406290d10e2e575c9cc90f30eee53540948377155e107c4c6412982521d948594043808a3e8c02490a729ae375c6ea8313061a0c5c18c876b062242cc8688717019e575c87987630eea535c4c0846100864e642508289051653540429481093a27e45578173083608d40cf8a1a825301147d18049061a429a093d4f701475294aec407d83ee572201dc7252a5d005e007800308ce1e5c3cc86a1002e00ec6d781c3037606a40e08dcf1b06165408c8dbd0ae2049c6ad80d700fa36dc6ec945d1b664b0435395a680fb00ec06c80d71b8e2ca46db403b802e003c001870f0f321bf401d81bb035e07240e38ddb1c4e1f9c70783e100fa028c70f80d909aa357c4ce8c3107920c3c70940a3801e005c01d81bb0d4201f4a2e81af1bb6071c70786fd03921f9c713800308ce2ca4ac580a31abe38d404781290fb6376c71a869d162e344c118830b30e904a6007806300f65ecc2808599295238aa051c6a128ba000c23381bb1652562c3cc81af0e1e071c1f08e0f0dfa07243f3869d061a049c23c987502522b8c5e983e91a2501f600b803b035e003c0dd81c70f2e1c340e485ff1c0a035c6af8127025604a403e95992afa1eea03ec6fd0fce389c38782ff1bfe) (q (ReplayFast.packedGroup 6 0x14524dcc7c92f7926be126824b13091ab61f283f7080e102c3568d2b135e34ac4ea8d2b288225ac44c8d3514251ab6205840707ee103c1f28033006e287c4ee89b905761ab4171888711a634cc54746ad87ca1ba438c8721154624cc019803700721b3454787270d5a394c1714d358f4634d26a1c12f010934ae3918d2b14a534e63238137265234e269fd2e32d3d34e632392b49a6b00dc01a83e92e69282e1a88a0a9a6700dc01c87a70d5d34c6a89928c9a5b0dd477b82e29a5734c401b80390f3e1aba2b3c1030ace048a682c3991a09349e06e82931b321222684d47b06da21d441f812080330064ae34cfd8032365225bc019096d33ae00c8dea99930064c234cc78032617a662c0192dfd261600c898499870064b744cb3803249ca3bec0190ef9329e00c944498fb0064ba74c6d80324c52168c01905a1318600c93888b7f00642df4c5180324e9a24ec0190939304600c96a297ef00649be4bd38032594a1acc01906b12e6600c937696a70064a054b4b80325522598c0192cd12c7600c953096270064a954af980322fda56ac01925452ace00c9480955b0064a374a9f80324e9254bc01927812a4600c939e951700649d44a8980324e8a1a0c019068127b600c89ec950f00645a54a83803249ba517c019145d29f600c937094ef006499345558032155253ac019261d29c600c92cc94d700649674a6380324b0a018c0190061021600c808480ab298c02a91fb09ae47da02ac4db00a9298e7b48f6709aa3d9252ec293053e472a52cc2dd05b23d6a52ac7972f0a000a529c79f2611254e34a87a7069e254a528c7970f265d1a527c01926c1291e31897d89353012c4d44a418f924fca22ac04b08a90fc614a83f092d30d544b44a3987d2603231dc7ad0c7528d63cd92de94431c94b704a1b8f465d4250cc60518a1285e3d08ee894171c9c77747c3ac8e1f0a064c659019127f63e9936a82530aec09449f98f46609a4f9c5211d5927c63958a7493df1c24bff49e98c965cea4f1c7a52fc1277e31e942293670f9c4d943a38e4a0e8a090c14f0241276e08095bc8fbf03b43ef4189895206224e9c65324d119462ac974a8c33194430c49d181a65f32002c047000927261a283f52d0127163d296ce938712bca7249bb8f92517a4dbc7ab2e4d26d63d38ebe93671e9cac8475b8f921d6a4d8d2d32be926b600c82b51695048607f81209353038c9a1498d86665ee2004c04d00a6002428b898d0cc61324234498d931a01340298009131226a43fe87e1132926a6004898d13524a5c9e789ab8ffa2a024d4c94d1352181c3028a30935325340049297131a007c00e89a9034a26ac9e789ac93571ff40118483279e289452f817f1356449a4d4c009131a0134029898913521ff43ff9341155126b63fe8a3c935711dc3fe8a94935310143f349a783be3e824a6c54f1299268e4d186090c0a297a4d1ca510c262a024cec54f1b2d26364c680090e8e2ac44c8804d00a600244c487e09323200455b498d809a014c00485170c4614642648663150a29143038053009e26342e3854f14ce314454c498d948a17342ea8a67167a2a624c4c6fb0e021462004c051003a00244c48ab70fc24a8437d8703131a10dcb4b498d80a201344c5c6fb0e060c824c4c00910022ac44c3c74926820cf43818e3c80131ff43ff93cf15524d043fe8009279e2a5452580230e02120451e8523130e297c2a8894d0cce17e24c3c61108ee49324c1cf5122fe135c8bc498180a6013c2ab85c6929b014c02785d50b8d24160f581e71f4519f633e9180801319940048a85149a189c482860714890026332800900a6014402787fd0ffe4f3c5258a81155224144a386050d062a7452f92551ce2123453749458d0e1a0c8c0490580a60134482492f9276545c98f490fa79a4ef49df48db9ede1b74aaa92d4824f094409345138a26143438b48cf8b765072460c7410c66151426193130b5619f427948bf85ba1222458c019256d229e31986271621225600c96148f1f15043d7873908365a4c3c7951912ee4d7c3f885e707a922360ee813a9117115c254847c8fbf140c06747c38b1605bc2ed92e306f6156424146c78fbe48ba239c54f1a89050635e87c309e5032600c8755093e1b2cbd080c905164c9c9d281410b9504fe06d961880870a541cc83b72b7204fa009ccd704ca1e9c393869506c20b4c53287cb06a20aec1f3801328ea04a4b988ebf124e24bc0ac829f2552222c1e997e705c60404a5994df107e224c413961908e61214363840f19c6010c3af832e8d8f468ca88922880271b1c1f382bb06a2335c13287a70e4e299467182e128822254c138375111a0a8c0ac83d3116e3804444928d2fce0b8c25a8012912b1c9c53282e128820f9c15d826511363804444928d05c6136c642488d8e4e338c53283e705760d4413287a714c2609c1ba82a302b20404091883f111a22dc7008889251a5f9cb1a488d875a338ca8684172d160914228833d10023382170c3e705760d4413287a70e4e25b44b589651c02222444c92a9251a0b84bf3982706ea0f4c25a829f02b23fa2363c7cd0d9a0f9c66b82650e4e300444683510f961e9c34a80711cfa1ee43ce853d10d21ecc3da8cdd19921d3c2da86c6911b006436683e705760f1c66b82650e4e0d841a6888d2ee633843678cdd1cfa) (ReplayFast.packedGroup 6 0x307a6adc741277e548468384870081356695f947516e5355e16d95ac88bf117c241410dac2217fc08681329aa70acc15782fc9a9703fcade4d4581a656aa654c03301ba206a653c3e129da1e641ae8ca693d327a494a46ef8dde1bacb96482bac36135c4154187820a07c40c34a8f8e8618a4a084a138e8618a4b7e49ed875a085a4acc03502ae038440648498526212441880b900160034739491582de162c2ed48c18b760854b4344ef820a168444640bf89de02fa399c1b7252d17a620f841b163e5fd463744f9983e1d0c98d86290fd613e4944878112ee4a3c3998cdf0c0a150437985e917be1bdc1de8ad718de257c9808b1f07ca351a399c73317be0ef456b8fc118de33dc1a9863b02fe2c7c2038d468e6718a43f592890f0225e49b987af069e21b467b8787197a1d54399486d8f5e17547e0854f140e0eb436683a9026a393a3c3c743120e4d8c24688c08e670d3c31487eb25121e044bb928f12f24dcc3d787c70e663f044368cf68e670d3c1d683a704f60f0c1e28aa911622a5c06293f5064210a421182b9163e256463744f98f5e2aa43a193630c521f1c3a78787075a0ef41e28bdf0de6337c4588a9709f21bc43a08cbd018a1ccc45a891518de236e165842306451cce1a7874f26e61ccc436c5450ba6345a27cc34f0e9e1ebc3e387f112f625e47009373074e09ec36586c91a2e121c36685d328ea15145c08733258a130c27c46f38f5e1d0c98d86290f8e18142a085e90dde1bcc3f897d112ed1e1e3d78743120e23f498d86290f8e345c34a878719be18142a087a50bd21bbc3f8897912ee2554be8834d06a62f7c54783f318dd1e1e5548fc10f761ef467b86df14251d0e31487eb0f8e22e4451897d0f021ffc3fe874325121e1c3f897710de21bac39b88db197a24546378ad717be307c1a78d170f4e21b42a085450e66337a49fc4230f76113422586df13d9245648a83e5183e0d4c4ac8b1f28c6351c5c083bd2a1a2f7a48ad301183d236e06493ce8f0f1ebc3ff87fd0e8603249e78c1e8e87245406486290fd61d0c3c389470dba01042ee833d1266236c3bd965f0fda551c21484231862319430390870a0219923f6c5032cb51e1e3a18915019218a44be878115c60b2c3a48423067a2b5c18f8bdb25d2344c4e48b7d04ca46b43038c988e871e1c36e891512fa18a43a187f10f5e1eb460a8ca917fe28645f947438f0e1fb44a382890e821bc446d86dd008224540648629067a1decb2f874317f230545f985010c0e421a3a1c6dd0ef6251c13d87432db6228c45c8353074e4c041d683e52c92114c0b980f701091e1e48a862912fa1e0445c8c1b0f5e0d4c3f886f112b21e1c1e6491581925c221eac17510a103261ea80c90c521ffc94994dd122a103c49f4d35867622c4699c7bb0f7a26b42264cbb9ef60b7c8d7493f864a2d946238cd327ae2b5c211842f06b62efc57f827704ca10c48d749158ffe0f54a6e9293019222e42078915064a2d9415d83e7177e0ef46a38aff12b20d4c5fe49158ffe0f54a6e80c911724a4c1928b652c422ff21eac0c90ffe0f5448a893f162b1ff458a86dd17fe32a65038c06962b1ff460f493f922a0f54301862912fa1ffc3d685450fe21bbc3fe893f1222240c2d58c1e922b0f54301862912fa1ffc45185dd0f8e1ebc3f897710ffa1bbc39b96db122a151449f8911120618842d58d1727a21b7c509944b007e2f7a509c5cd0f6e17644ef8a97010a2c7c214824908a116ae02086dd090e1ee42e685aa922b1ff43d786210e675b6c3998cbd19ee51c42ea8fc1093e1b7ca2583ad29de5d4c5ef47338dba0cf4503877b0f7632a429888b087ab0324314897d0ffe1e0445c892d0fd64a241ea87af0fe25dc43fe86f10e6e2a7466d8cbb1a261ccc2a28cf30baa281c7e0944b0d9a2f6c45894750a6255d45be4733867a180c399876b15c6257c980878796360f94bd747338c06071412281ad16364cdc48a8ae287ab1ff4314897d0f02306a064c5630bba18840648d35262d03263fe8d3507aa05e42a086030c5225f43ff88b90f8e03243c387f10dde1bac39985e91222284c99b8d4502fe1504a8683531a6625541de87a5162a351e214824508991e1e3d786290ffe284a064c6030c521ffc3c087eb251205e499b8c6f02fe2c7c12287871552150431486ef0e8217a465e891101920334214890319ee08c43d68135265934d62b185dd18250f562ee83d50ac6304e207862094272fc450c8c128f0f1fc43d78c1e87ab25f41ea86290f0e180c9ef89110ac6177450987af0fe21bac69a8621262e35163ff862918c628646174d358f5e1ffc3148d35262e4f5c56b834d148234ca69ac56317d717743104a138ffe1ff42b18a130c421ffc98b842f06ed284e5f6863f17d51e1e314897d0f02158c2ee87eb0f0e1ce46a247878c521e043f587f10ffa1ebc3ff9289262e306a3c0c73d30150f5631486032fee23d42a0897d1172284c1f287870de21ce41ea8781069a0d4469a4d45a5124c5c3104d358ac6180c2ee8d350c412a3e5478bde9a6b15043149317151e34ce5ea8a1917612a3ea2596d5253d1e1e30185410c5225f445c8a1307ca158c2ee87f10f0e0f5415d8621262e1cce3ff86290fc61ccc5bb8a1916ad284e18983d10f0e603a4fac5312ad9025604a80b293bb063c4fa49d5a9fa))) (q (ReplayFast.packedGroup 6 0x382256ec039006e00cc7ac47218e4248c433d91668e4319dc347916c8b4b095413c8339063d0fe694985a512ee4a3c1fc950d1b2d0fe6390834d069e2f941fc93d68e435374949872116862d5a390c5a50e422b744bb94dd185e325c16b83f90f561f1c5f88c9112a625ec7008c9128ea1b3494682650f4e25e444c87bb075a0dcc491856919011c862d2897926e625ec70094dd15ba30bc64882d707f251d43f18bf10d9a1bec3dd86c9075a09ec3904add8ffe36b2390c7af074d16961b08d990e4231d416b8c77186630ac97e97d52df231fc34a87a70c462b746148c270f9215146af8be50f6a169443585cd1c024f14a3a4c7786a20f9ca8692a91b561c9c9f84c75a67e53743ff8c8b17e21bcc6da4721a9ba36646d0835107ce54349548da718ee1c849f88c749b4f3664a6e8da11b4e543445c931b29ba36cc6db933f191536dea6e94c91b6b0c946404db3aa1a4aa41f383510e424fc46d5d2b9192936866d08dab1b5b0b5c95c8c329b5753746d3c7410c661ffc3f887af17e13686a6e8c771b3630925a1cb431b371ffc16b4d99a526365ea6e8b570ffe4ae45ad4d958c6624f26c5c67b0ce645c22f0c35130b6543436688b7116a1f047008899075a1782655c6350c6232aa577caef15ee18b45844aef8c6e18cc3178aee994b3b546524d878b0e12126c0c7a706a21c9498f8477124e545495486f7079935f6712868d0d1e48f26bbc02d005e0d7a578c6330c5218dc5784d73895257f26b8d07903ca3eda6b6c0830bb535a63a087f12ede1e043d78c029acf25e43c04d658d4e12d436d4d5f97ca0d3c5cb4be7973a0d3c5f34d5b97de0d3c5d24d59869e2ce269ac315273a1c5a699c8b108a133d626086070bd92dee3a1931b2ef10926123824913092de61ab827296ef4ae45bd8b790ffe2dda5bcd2b916f653743fe8b789987133466143ff8f3a4b4c2c742d787f24c5ca0d83ff05ae4cfc1fc92a10fc61c0c604861f127d0ffe1aa929b064a0ffa66bc27307765e921ffc3f905ae4a8498b933f283624fc1aa83ff036617a249fcbd1159e2f0c5ec8be1127e2ed2600d05106d246a258ad23120ba0db48dc49b9970614b45ad486f948a14b455842d786c24cfca0d83f925264a843f1870310de0b5c5ba8a85191e0994211953b07b60f7c192827706ba1214668875908ee0f148d58c09035a2c440a1914103ce425a16bc42310de506c94983f90fc61c0c16b8b4104ca2fd41ef817907460c9460042d7864a0b5a3accd3308950b5e1a7886f07f21f8c381871925424a4c98b941b162a2da46708c8519ae2c0c296862b0846130413286950c060f7c0bc85ed12264cc470088e71cfa51d427182d70eb226e266bc3f918731f8c3818c09884a5cfa58ac86f07f24a8494993172836108c99b8179085e06b42278af904ca0e8c5228d3495f32e0c5ad8ac5127f18acbee486f87f21f8c38192a1267e506c437834f064a335c3d48d0319ae15043e48c95162a2444a1f8d1515322be41e2893e962b436449d81790c560f7c2128b1895f32a642119337035a2a5c2274a958a82130423b947918722774496867111d213724eec477279251e2437d41b182d1b961ad835d090a21ba2e9c47717b1160e4588fc0867f14c419f80c513121de2163c0af058e277227ccc09162a2be454a84f90b061e6c29e861b0c06174c6478bf51866189437285e917691b961a987a307d250ac4dd86e515da510420b824528aa2d6a2e9cb1515f22a5427c861b0c3e4e3c29e8cf51ab2317c5f793cd069e24442e98c669ab3186c27c8af9181233d43d18729152a187c9c7853d0c060d441f487dd12d625942e99331279a340a67acc09162a2be454a84f90c36160c3cd85e917a22e545d28bd906a61a543cf91b6981313e42c1879b0c3e30242f48be2981313e430f853d152a2be430d8d0f19424f34488938f162a31cc1a885d31a352c563cd83f727ad2be627c854f1812186c27c854f19d2322430f8cfb271e15f42c1860315f22f243cd85e895f31304394854f14e614f43d1834f162a33d4a1f891112d617bc3ee817907ca0fa457c8c54952b13e42be854f0c3e2a5467d8c090f6633d458ac8010f721b7467c4a958f6a13e430f8c2309f215f454a87b8866b031419a976c952b1ec43da8c1d0dba495a27cc7fd09f1254659783eb173917a6203929e89f315f4a25861f0a7a153c2be861b271e1e6c6af87ff1aca13e45e793d917264c6c064841708364c1c5d144f98ac6187c2a785e91ab213e22f4c7ff0f5e463c3d68b1489f3187c29e854f0afa186c9c78d5f0ffe35943ff857d0a9e14f430f861b0f7a1ee44a88d0b0bd213e24a8c6cd078a357c36e8d0119de2a5460a8d13116229f49ec873d121e244c98d8cb726ba25f406485e312a24ad420b870304f658dc58b4d598c3e14f42a7857d0c364e3c6af87ff1aca1e9c34a861b0c3e14f43cd854f0afa356c1a78d5919ee46dc6854d5b8f4e1a546af8c0d180e1ee49ec91b70d9a244c98d93871c0203245f69475082e49f459f4d598f4e1a546af8953069e23b443585d31c022444bbc8ce71502356c3de87b9195e0f143668d59130935966438a3d193a1ef43dc87ad28960f1436e8c9317662fcc4c28c9914fa0d3c3d389530e7a51644bb87f115d6105c3a497489ac70d442e94d5f8c5e18a467345e98bd2) (q (ReplayFast.packedGroup 6 0x30ec831449d8ac201745a183f92542001c0d98d87252606dc04f87e30e061c0437e86fb29ba1f3424e81ad0b4a113422783c3078a52fc0d2801d0132293c645922115e2178482c449d8ac201743f58b4307f24a840d9809f252654ec13b849d160a416491285e186da46ba24ed293013e54ec13b87e30e060f6c1ae879b000e575495081b31b0e06dc5a1870129ba17542e5981b184e1d640cc922107861b9424e928315e2434482c91af197634248ec456180ba1fac95080071b0e1f8c38086fd29ba1f342b08c390cca198c2dc865125ba52fc1ec835b0332309c018804d131115861928560844f198c113844c8ac34a840d6805d0fd6001c3f187010dfa1bec3e694bf0bc24b743ce86630cbe158411382250046118c226844f0a320f0c1e28a4e8bc34a840d6809f0fc608d4113822506be113412c8cd6846b4fa40d2405d800e05e404f87e30dfa1bec3e682d71246017409ec7f50fe608d4a5f842d0cc206949f492dc80bb0b5c5a183f9013e4a4c0098935027a0f9c15d950d116e38041a894fb00ba340a09ecc67027a317a003c325000d149e3668a06800f001c31187bd25264a840db8b430a4e245c3638b63199617845708c408d8f2d0c94992a1036e1ef400386230a4e245c0bc809f0fc61bf437d94dd0f9a1b1c5708235165e1ee436687ff16e233fcc2d8c5a846b1fd42168c7f297e0694014802704692cbe5a18dc312692cae113866295c31f8c38192a129ba0b5c60487ff13711b1e5a19293254206dc3de80070c46149c48b83f929ba1b1c6568b7119fe24a6c0984771a611b1e95081ad0fc6537429986c7168606dc3de80070c46149c48b83f90ffe4a4c16b892907ce2b2e95c8b74925330d462b93c52de5245e04f9293078609e43f186fb29ba2cbc5d68b8d17962f345dd852d08ee1ffc5d089170fea14cc242843b125247d248bc09f17961e9434a94dd179a1f8c37d82d717422e743fa842d18fe2b2c5238bc48a4f001c3118179013e53749498527122e2ddc4ea8abf16565f745994abfa542180c4ea84c10bda4c6c9498b7716861e9c3a192a10c06275426085ed25262ddc3f186fb05ae24d43fa842d18fe28646e38abf16762d845a287b52d7d245e29380070c4605e49e292a10c062dac26085ed26362d0c3a192a10c062dac26085ed122e4d7c48889031226380404f8b430fc61bec16b8b8b28ea54346218be918ce1fd42168c7f15c250946274b8b97162d945cd8a19173d2e2e5c7892f17152dae04f8b432542180c1fc8b89175215049ef8a8f122e0b5c9af8b9716cb0aecb624527a542001c3118179013e2d0c2938b650982130c1fc8ba696cb180c2f680c9a6360322593c7ff16c9149e95c852693ab027c5a1929307f22c9a494ca59192d149e16b92a1035a001c3118179013e2d0c3f187190c0653749498013289e24d49ef844f1226245c19487b91c0224a49af86cd0ed22e8429394752a1a1cec61b47699b82327c68c93ef1529149e5d087692a1a149a4dcc4311619001e9498db51b561f8c37d87f30f7a05e438094dd1246001c4ea89350c5218bc5b58db70b8524d69498b77013e1f8c38c92a10c06537416b801313722d6c5ba847721b2130449a49d5a5262ddc3f186fb0fe6027ca6e89d505ae004c5c18b5b2fba2dd24eac7e30e021beca6e89d516864a8430194dd252636dc6e28a8f1b8f15142a08b609b8b1ffc5b84007822e1ee44ea800708c64fb499285609b6b2d0c3de809f25260f0c13c92a1036e32ec6d587e30df61fcca6e81ad1b6a113c42a8dbd08522c126e1cd030bc2317a6e0c7a50f522f626dec5c91b6f1ee424f93ec9b6b1f8c37d83c507861c04a6e843b191636ce02680eb010932ee6d6843b197648926d6d5370a6f14dc16c82df1ed514de29b8f5c9b574a840d694dd0a6636b46d594dd0a661f8c37d87f3013e4a4c3de83c304f22d0c38187b91b66087c33d8e249b6732942e485c500a6001c3cd818f1b6936aea6e85330fc61bec3f9809f25261ef41e18279078a2d0c38186fd25421f34bcd8dab00a636cc652867b1c4a295c21d81b70b8a22c4a9e80fb0f3602646dac25d156536cea6e85331b5b36646d64dab8fc61bec3f987e30dfa1f343de83c52f361724a6e8ca51b5636b22f0c3e70bc136b629991810d12461a6d5c5c9194a53742998d998d1e1a3492e4cd78e061bec9d6832098fb59b42f68bba813f0c941de87e30e061c0437d92a129ba541c66b8387071e0d5ca2587bb036604b40df81c90bb6114cbb482b5276a53bc63e8a6301d6027a66bc3bd0f764a4c95083bd1b320e240df8cd7005e114c15692d52a0e4cfc3f186fd0df653743e6944b0f3a15842da94ee9b4f1ffc67f4da18f4a1aaa6ccc3572ffa1eea6cbc7b5236d357e10b8eaf251930ee16f8c258d4e2dda293cc3b0a5a149c6124ce999d21d9c3b1913299d344443b09116992f469416d8f749917309c28d4c77819a551a617c76323f92e865ec8bd12fba2ed25a6cc6318b64e145a68ba1185e30ae1328a9480272f0c5b48013189530a620c8bf4984f54e429d4b05960a18dc318862b19d12c165828b110c4a2c225a1cc27078a1f8c20b8b430df61c0c6148c2b061a113c63ac24d11612c163178629160930ae5a18a972a8d30a61e28417152e0c7a613c7e3082e2d0c3ac4bf18a5a31c25a1c7030df6) (ReplayFast.packedGroup 6 0xe54ab34b8d96d62e2e5a181c50cee3b225a1c683168507ce388933303e52e263c9816502e617120f9c1f316d610f43418b6b0fa21f3433b8f191f8218820f9cb6b0cee2e2438887070a2a2dac76d8b8b0d121a0c7898f190b7a375c0d681f31bf52e2e3e787cd1646200423a8b2097131c44383851b01d21e4cc0d8b6b0dfe1f3433b8edb1712107434487fd0ffe3c4c58f817329fe1df25c4c7d30f9a1ff43ff847518dd2dc63158cb096d7091478487d10f9e1e4c3888707160a606c5b585c51b9205cc5b8851b1aea2bc40ff88a696e303a40428b711be606b43368f0496e31f443e78b050b3207d43368f05037e07146cf8eb91c2e0d941b68e9f055e392a5b5cf090fa21f3c58287110e0e05940a18025021e37cc5b580e9019e14542de86731e012dae78487d10f9e1c44383851b1aea2bc40fc88a7914e2bda5a6cb6b0d1e2d325b5cf090cf638825b1c4b12c4d2d863e787d10cc52d3633b8e2c968b13b4af6883703112d0e33b8f1896770dfc3ce4b3785de5ac2597cb27165e0a8414991ce965f2c9c8df829723d12c9e14a82a3053e471a415c08910552c2e2d195dd29b2125257ec8452bb92bee29f8af98f5a34e2570c35d14692a3e2a08a8e82530d441f381292e6626d256fcfbd21f207c48414ad3a0de43ec0f28fae83c32b4c0fb81e103e63e3a569c40303be07747cc447988c211e40ee81e31f451186569847908c12b4e7d3906503fe4412021c15300852b26149829f21392b06be980a4954b181c55242f182fe0bc20b8c17101ee225255fc60d2dc64bdc9f249d5809a33aa4dcc70d0e0a1462191c4ed2c5e20dc248409d81320274191498986f21e742a7845e92bf03fcafb493f8aa2132430d85f888f3077c23c49359f5243d40f29068924709949c98e5328f1245e8d6921306d2415a02ec75500b9096612c828c913f04d449581dd03ca3ed23c7d17709b63d3a3b4c76711651d6e0ac815d1ff11d6685790dd21aa4014070804b09523fa2363cf7109ae486a358c35106a62e522d2d2912c41158616d812689c71ebc3d587ad18051276896868f220110261a88d58848f2e241a98b9682ef091c0bb43d98cc61ac43304325a3721a248dd4007881e001a09ec4670902000cb6b40c986a61ebc44f9420813f0144155808480bb03349fa4007a67e0324003805d2572340a02ec0c9000e53746d34007864a032409e805d000e027c5a187e30e064a84a6e92930f4e0994491840907b20b5ca768c0904ee12143ff89b9199a2c3423b86372369102613283e705765434c2d88b71c022224a3c93930ec633321ecc7e30e324a84301849d188211dca3c892d11d223f4c09946b186a313463f981c864b4a4ca6e80c916e21ffc56540c9800e4cdc19283d901924ae463340c981922d0c09e950d11724c6c45b88e707b20c9402e84c1000e027c3f187190dfa1bec950860329ba4a4c3e689230812004c68c9353279a5324296893b163233c465c84e30c46091405081cf25e634fc6de87bc881313043fa87f3085a188c49d8afd0bd90f66192809f2526102449192b907b11026064813d04ca1e9c02e87e30e324a843018a94864b032404f87e30e324a84a6e929308120c943ff849d8c062d346234409864a2d0c09e805d0fc61c64a6e835114261ffc2048cd281932d0c02e849d0c524a4ca6e83252542032449d8b26893b4a4c5bb805d0fc61bec24e8b510fe6188c50c832516891276192929316ee4ae4a6e8b6915f24a4c09e835116ee1e9c34a805d013e1f8c38186fb08522d042d2849d1b2e2dba24ec05d25262ddc5b48477138e04f404f8b43090a28643ac921f2356188c1e2836d048a5d94099905487f34ae459b413d827a027c1fc94dd0ffe2f321fcc32500ba027c5a187e30e321bec950860329ba4a4c1fc8bbf17aa284c3b487f30c4628621fcc7ff027b0c9404f94dd257224fc4f28429048a351c22783c5152d017604f8b4300ba0fe44ea8b89027a0c945d4413d813e2ebc34a94dd17621f243f187190df64a8430185410f4a366c5cb82bb06a61e3c5da87f50fe610b4311895f1591017604f8b4307f22eb2003c49d00ba001c0bc809f16864a84301813d0c521d0c547931b0a8a15042f68c7d098217545d5413d80ba027ca6e82d7027a2f842b08bb4827b001c04f87e30dfa1bec3e683250279158616b849d00ba001c04f87e30dfa1bec94987cd064a05e409e8bd900262e9486c89132f561d6a24ec05d013e53745e687ff25722f421ecc2d70025017604f929300ba1584a9683d884af095c13b43d980ba027c9509293035a15849db845280bb1f8c02e862907b22d0c04f87190e0653749498c09093a369c36387ff18b51b1e2048dc4893b0d445f343d980ba1fac3e38b4307f2001c2e687e30dfa4a8430187cd093a1b1c1ec89170c5218dc5828b0b15a617541a787af0f3a2bec29e89c4922f4a4c950809f0ac209e41e182ad2fd91b1e02e809f16861f8c38c92a1252606b436385610dcb09e41e197a48d8f18a431b8ac115be2c2c2f0c35108130f9c2044561a54206b4491856100ba06cc94981b702f22d0ca6e85e1235241441b487ff0e421b1c90645e1a54206b4491856100ba001c0d98d87252606dc0bc8b4329ba1784819914706ca1ffc347919f162a1b1e65d8533157e2dc22f0c36306da4124798905b0f6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda481e4bad976618245d642f985f258e255ecabd07d22b0a1dac3b5202e406c1b1901c99af28249738096988f311c80f44d3a032134c8a74c47a2be0da48a14127824e407a620c027188d30de01a803900663cb23cac27529761e525d7c2a904b126a661b8cd688233104666886310ce39e441d8baf19d610447978d57205d14be50e8ccd0486219c29789a9053e0a6484949a9943a33344d4852d20e6400c9bf8f388a5f287412188631076011ca5e852f19d70a7c14c9026995b32b47fc815320352e265c48ff28cb7196c32681a4986f038461b4cd7986e039406e8f4e999b00d401b80331e4d00a601496b49997332c0ee81e321e5332e83d81e9226d32ee87f918103ea4222658d58b30922dda645c00305fa34dc73b8e91187638ca62dcfcb212207f48ba4c4d989a4844867839923ad313662690bb0726428a626c395073e472a569c395073e47320f0cad303c1311e01581a4988305440ae90ba9873023c05d4c03853e0a4c81a4119823229d25f3c69f2dad2ebe04b94bd20e92cbe59781dd03c6439a5b5cfb103ca41c2093d14b22be43fc093914296af07b47c64b2fa26207a483a4421808e1082201d0dd03ba44aa0f0c40303c23e9c0fe9064964f41a40f190b2949342fc0f1906a943b055c60148af85320a7c89d486f8112079450e484181a214ec61b47cf84ae09dc3cac6a10f391c4e14d83690dfd15f614f852b86ca1bfa210c04b009242821fec051054e0212188c31121260db485b43b588420d941b4913c86230d941b4909485d31514a1542cda2a644440ee90ae84e742b426b90ae844719ec6cc401b877a006a092cc5b0599006e3de83bd0eae006c29d80730102101c1398baa803709cc00d8baf10de0c4417483bd1ece04c402684070b0e186c1fe9507071e088c125824d0a56158c098903f06c247940ac8125108222bc3e78a49164e0ed45ab4311877a0ba4437804d04e6101c00d861b02620ff4a83838f0446092c12683110a570ac404243118262006c30d840704e621bc17483fd2a0e088c3e781ad048a187c5d78a49165e30e45e58ce901be2004188852b00210c461398baf0ac6192438990a88447073c224809904460692174c86f04e6006c2c3857d29160ef404880e7009a101c0988d6124ee0e3c1ac82f905d20c44bdc80ce86231e54026831090df09cc00d8baf10de0ef47e98131207e101c2c383610ac6541c8f28159024a20ec4318c411ece311c5b5824b049a06b43e7911116ae42bc04f81f118992dae81f844922a6073c5f38b6b03ca42ba620c1c3036e322c8a9486f877a09cc09884070eae0e3c620824b049a1eec158808508961ffc215886e98835fac139c3bd080e49dc1ab8131071e3104199827297a70224af8431197a60c442324cad82b2055c0a79080992f12c423e4b57a07e47fc8fa91e516ae42ba645d4f9222131f6b0080b296af0a8c5ab4c5b98b6077c0ee8f8498b73fe40f88f8895a7078456981eb03ce3e32208d0131352404200dc4110035315e1de8452876b018c06f91e5215e470c1cc83b4989b34148e14c4781a6037c7e94c438ec242d2620c2ad05660e3a61ccf6d0ec23d9a61bcc3701b6038c7b34c379e92037c8a94c3594ee4aaa5ddcbbb1f72034c7a44c0983ca07a47eb4c0382ba05447ff4be9809a039c0424be782ae5f041214bcda2a61d848ac4bcba0861d8481f4bbf9f7241fc0ff91569777036c06a8f20882304c43ab899d177e10445e581d903ae2eec3db85d907fa0e3c93b950705621e6c2ca86e3048a0934b00809f14c602140d294ef3042542c2fc874d0ccd2f2e208813101622eec3db85d9071e49dc158879b178b0214b3b8594977f04c420383bd253e0e3c1ab97fc89c7138c3f84baf877a2eba5ddc131282e154e2a98596975f101c5d74bb1818a03ea3adc1530eb52ebe3de8757003604c41c782b106522eac371874f2db52eae2298173049a0212166cf87201607947fb409b859a026c1904ba9a8520caa244d07509123cea5d3c73501292e867d98b9f83ca41d25cecf3b2132355c83a43bf877e02125cdc2db18492e5e06b80dd1e3d2e36a0484a108c7118c2ca4ac185ba02245604b8b83da079487940bb9c2202ea5c4c1e503d6434a5b5c21f26212d5e25a8648969b043c0a3471386c21c4a5a1c21f265d29e62e0814a949301440988407049a092c1c782a5010924ce3b3905e8f9f059420382452a0e050a389c5630dff0564a7445c592660cf4aa341f383e62d32192c94b14f252f20f9c1f316d60c9433b86892c3a3c4a192cb6b0cee0c9407a8b6b0d123c4c0b987cf0e221c1c3e6885300ee0134029851b1afe3bec2768a4d0ffa2922192cb6b16861a2478985871dda1c4c38386ff0ef23a3c3b381c3038a0c0c6aa8ec905ba135c5ab41f396d62e2c5b581f3035a2d0a0f9cb6b168606fc3c9981b18ea17141228b8d0b7a2dac5a181c307ca07cc5c4879330361f443e787950fa61f341c48b9701ea0d040428e6b055a0a9c57883251aaa3a946fd8da91cde0b7c0934b8d96d62d0c0e181f30f26606c2e18c75172e26b43dd45c596d62d0c5c681f3171206fc0e185c5172e1c4c383824d087a29c418f4b9787ca1c4c37f83030fa21f3c3ca87d30f9a0e24735824515e235547478ea51b521ff416e8365166917163c985c51712606c07a8852971f) (ReplayFast.packedGroup 6 0x62e2838e0280ab38243ab85d50bae1a8c00381f3046a1edc228845d009e16ec3fb8407081607040de81ab049a062c04f8085056214442428df309a6158402a445d83e608d43db8451000e1a8c2eb85d51c1207040d5824d013e117428884d92572280a26ccc4d0ece2b4a22ed6fb252e59342698a0308ba1d6462644d38ffe200465042358d4614bc3dd84431b8507ce00386a30baa382421a8439080e102c1fb8d5b03e61f442ab96452d96540c7108235036a065caa287cf06be2f9c127848309a61a1c5e590e524320fc48ee44d389a613645d987fb176908d620596c7158d07ce6ad83f7087210d400386a30baa38240f981b50a223844a8194bf2caa08d46a841f39c1217543518007125633a46ad8be90b7607cca814be9887210d43518e0917d22b1a674c4071a7e14447084be9800e175c0e8949717d231fc1558a0319d21a1c6a387671b3533a65e5915f22960e648444b2f85e61d9c597492b88721a8c6e241e3979a33a449581e30b7630ba6adce091957001c95c8df28d8b10dc3624c61ad4e5aa24f5c0df13d52a3e3028a8e88f305e423c42f188360bc24fac63719551ac63588d5a93731d1c4fa47338e664a5205fc0d9017d13be0af84ee867f1d2419f498d88162632446c15111192516336894485230a44a51487f937237f2328c29110fd131e26386508b7f00ac2df4c5b8cb25c520a0c73f0281123e315848e86e31e8c1b84b898fa23182351c7570d4614cc63f89178ffe01c2351c75710de1a8a2b0c561122e07ec80a8f43223a443c16d836925e1245e7bc8917235a0b6c9784561a26a418490e8f8323c215848de46a38d4616f42dd96290bae382470d979a8d471d5c351886f81da14ea351c6a3088603dc21c85d70f76027c18e46a39c12001cb148c7f1be60fdc5c4889f036a21bc3db84350d4521be44f81b1252e28744378c5b1aa33f1c5788dea90df2e5c6bd8dd11c5221bc6a84c5b846a227a5c4c5d5000e58a494b851096e320046394a038ffe280a578c1e903da3e8211ad2dd297e08d2351cdf915e21d8c3518fd495e32e2462d48a7914e2bc45b848a795e2229a709c5d72f35382670984431c11384e7048e13009a1edc45880ed1b89384e70484431c2638240da84351c31384e71680fb1c1205d45388e13063938b63ab8e090f6e384c1e1853328e20172709c4351c13384c0e08e089c4b4d1c1db4e119c223c12710c4071a7d386e38387110a3d384e70981bd1c11384e709824503a1386611885bb046d384e0d58e089c231d9c7454e0988521142701c0ed0a7137f638687050a3537ee87090f30d76429a0c3c08f030d37e6923876323e526463ff8990985f481461792629be720043ff8b229be3198c33384c92c2137beb958c608b2b014c018855508b61652457c8af22720a6c8a7498382ba054485f44d989b2260a3c7c6fb0e060c7a26cc4d90f1d37ae5cb8ff11f0648748c490ef02ba21ba6f4c2d905ba3d1a6f0c3ed07ce30c25bcc2ad16f1367e827904706c640c26b0c4cb2c81357601a937a95a747cc56990b096f32de413c4ccb9996367c0f181e920ed332e881908d03ea46224b0d48b12c202ca5c5cbbb0ec62e2cb5c4c09999635825dfc1750bb52eee6048bbe972f2e5c5dd4c0998125a948594b6396c635726efc76720312d8e3b39149229e3d245b1915085e70bccb5744d989b213547a64d5986fe0ac4a5d4ceb9ab233aa6dacdb5215d1d863b0876723e1377678d87611e0508d62038234988f17dcb4a4bcb8d061a3c5e544d389a61d9c6234ac783c210dc5d04ab9959a2ae41f58ac69abb1d9c87a4d599ab240ec1b1902495171e643cb8a8a973f38d46ae4b9781c22e5a4d3c9a71bba077c5cf4ddd9f6607747ce4dd9852a47526ebcfcb220e07c48484dd5947a181c5404dc796b2181c5b9425baa8a0d7c12d832090a703c4429492b979a33a40ee892b18871d9c621492b979a0b343b1892a9b6b1d8c874491b92360c5c3654bcb9b6a45fa499cbcb0ec624ca6e2c52f1b871a1c5e64dbd853e4d223acc76700a914be3ac852e9b6b1d9c8aa4b6b9d121d9c781494192822dac0ef81dd1f352e8649a8dc31b6a36f45d047598ece1d62495c92b19d1370e3b3893496c70a545b147598ec2480a297d1fb0ec64982208ca1d135210443b38a5d0a5e404c88d8713221914be0ee87588823090c29784109b7b077c0ee87671f3936d63b389a6926b24d46da81df03ba3e4a6dacfb903e241fa6d5c0eb10a536a613298589a8f42c4b509112824f049c7a749a7a1123f0c0f890fe9257077487443198a8a0c6244fcd47113e269c4954da78dbe02124f9d55f13e61d8c7414bcda3062f326cfd13503ba43ba1bec37d2819366e89781dd21c9049e09382db2285355626c8f3697172e2c6aa8fa49093054c4244d99812602ca6bfc5f50c4135d604f831701f52de61c48b79071d04663cc879702313586848918d03ea441a6accceb06da0d948c84d5780ea176a17cc389071e1e6417c4849873221226aac1e91fe9351e44f907680535a0c0144b2782d22d32179cb2703d2077488a42e585e60b9269cc2b51b6526e6ab589b8860b057497642f58dfa1c3c18242e785ce0bd438b4d378dfa1c3c1814d318e02509a656c6fb2e35287650e8cac9a2b2e748444d0985765652682c6950d2e3452675d19323c6)) (q (ReplayFast.packedGroup 6 0x1e020f0cc5d0c52078216ac0570f8e0d7c29083f70816101c00385d50b9a0204068853101ee03b40798279090a2b7416a8b59137a2d9c5ae9795169e2cd45bb84770e8212fc31996f33026559495788e511c2239c15e82bf11a623e4475892128f215d42b984f30d220a740ab811d0a8612bc93642d580861f1c1fb840b080e001c2ea83e505aa33546418bc11946312434a967104ca0d443a084bf0576204c73e42d58baa12143e383f7080e001c16a82bb08ba2ecc5db8bd70e824aba22ec5d5090a001c1f2845d192632dc319937508d71d0439682bb2a1a24f49af878327611176132845d08ee45047e7861104ca0aec1f2892306a211dc6af829f0c7206e4885808f03be564a22ec0070806106c5f944038e4e178216ac7c7187a30c45d18c650e82099423b92af232e0b547ac41e1988a317202bc35f08ea14841fb840b080e001c2eb85d507ca015c22285352bf6556c07680130806184c0f08b5f16b62ddc529930b30250786205840707ee175400983e527ca25b447381e1176a2ee45108bd883c3102c20383f70baa004c1f293e512ca4aa420882bb0e5628e423584170372386470981e109b1104661984111749100e2018be2888b0e7494b4403970a338c6508531198224a468d405788ea14841fb840b080e001c1f285110806117402b8013088a2d6c5ba8b770e521304b778a52888b102c20383f70026001c2888c1307ca173439582bb27ca25b44b2896f11ce4aa4408844506a228e41e98489047a091426c81fb0d211366576803d1631122639582bb1472105c205846b18fa0f0c2284445976a2f445ec84772cb1015e203840b07ee11740038511182611d429880f701e6102c20383f7002611145af8b5b16ea015c5bb444587ee102c20383e50b9a004c3d093e5088a2594954846b0ba62ed2235c2bb07ca0d441e981791c42074222ecc33174a312c208cb51007a319a201c0070a22102c2038ca117c6343c6718b850e5a1ea46158d1a86bf0fdc2058407000e175402185332cca55841ce929708061ff4003837d06bd100e299839d252e010c1f28403082205e4b5e888c888b184c2228bd116ea1ddc68144458c2615042b988f511f24cc44b594c914a632e2208cd0d18e22c840bf840397c2348c6388ce117060aec1a8861326ae4f921becc6f0836307a1afc00717be337c68586f3183d0c8e55887fd15510c269cb83088087103c02142f7809a36aa0f1c4990061062e94a86208087010c0c581e28453155cb8141e384524ae40f183230b76010c21b84451be617540f08d7f05ed078e021875303c50c8e02184370fee078a0c5c04d03150bde004818a859b19dc8bf42739f8e2bc487781e51fe108a600380430eae552c63f81e39322062e2eb8a9680ab1e5c3cc93f90c41010e02a81b900aa010c00385d50c425c0448b404380aa0714021412789560c8a021c0550372049c02184291c3104fe22b84a90925010e0c58127008608a43db8450808701540dc812703b6062c3db85d70baa01543ab85990396073450e888d027e078c02191531e92135c24291508087076c3db80432da6027a0f1c5990f6e287409f89a90baa090c430884503c60b342428272859b252c09d8105201909ce1398f3283c726a43db8a1d0486218c73c8861108a16643b382cd1b922e7424482b105a60df496e81e2859b252c297901283c71d9c33d90e6827f26a4166824310c639e417b876703c641a409f8f32859b26a4166908921fe136480f42cd8ece377c83f90f508ba3d22093c0550372049c02a85d70baa0b3431087cd2f350b363e8979a824f175402a87570eb2049a11ac17f151d049e02a81cd0316175c3ab835f12362e84420804d0b720214093861d0e95049e48d88410b7216cc0c5835f00aa07340e587b70bae17541f285990c425b2c326834d09a6102c1fb8451106635d42108d871266049c34782cc824f1d9c093840314ba1d7c2108ccd0e3e26a450e892b082211ac238881910362034412884b11aa1ffc4008d15046a124c6398b8503ba134434b8d0886bf01542ea808112362e84003835e9267333450e8b6312650d7e31096cb252a033c0138025080e0fdc1af491b80aa175400386212e0237ca23cc8d50925118623c84611ae207a45ab40438ece42248af804322951d2e3a58bb10cc91d2e371874b123524ce09382cc9257448c0ee90d490832cbc1798767197520ce3e896cb2e0a50320c5c055038a175402a8757031620cc5e6418b8baa01543ab818b106714cc003839d873a18823fdc8631419062e0c585bb0cf630ba0f1c15104862184495884512963ca20c5c055037201540e587570b32078c5e687fb106621043b1893503160bca420cc090316375a419c757179a558449990f52032252c4258833108214ec29980ed09d257ac7dc49338eae1d8c7aa90231296212c419853b13a203b47e547fba1221d8c83f41e380aa072c3fd81e29257218443188451cf2529c09d488d8a7614cc07686590465078e02a893303c607344d441e38ac216640f1894b108a21840a882428ff7175402a87570eb314cc94a86a3800e18822b0cc431b6914be0a88105027621146f144d99e9e11764a593832c310bde4308863108a39e411a813f20ea252c80942359e823cec0f9c105111901563ab805505ee1a8c4f995630baa2dac0e0ccc50a21) (q (ReplayFast.packedGroup 6 0x1e5c3c883ff0a22522c7138f0d1bea25cc6bc800f02be197c04784e90175090e3cc87970f220ffc28880af1c4e3c3453a84b7001e057c12180fd1b9e01ec4308afd1de926e658286631e2e38ac3408f10936f331406449a99fce43440f291728893108c19993d708920de417e4973843608ca113c2ef16f1032606482270436074a064c3c1044e0324331865f12e608c4283868492e703242148662917714c496d47839fa2426c0f29146844f0f043c180c90d0a2cac45d81d9089e03e411382b325b524f65aa8dc68f071a143c180c907822cac6134227844e0f023c1c0c90f060f0248bc3450e6225241818d53058609d23c1cb2b2e411d7e3c1875e86930d2448b4933899214ca495c5510b210326064868492472b145a0841916a1245e1bb943b16410d261bb841b069122363d28a468bfb5e1c59f4349883e2b92064c3490a6617f41a480c92ac20752064c349122e0d240648197111a505462b8b3108761f0248dd8392f3a338a45dc0f31b312236a0a81330a0b55840ec41458f421e7c3d18bbc81930d245a99415032e0514a828533127e15fc28280c90faa20043fe8c9f164239ac30a8fe281930d2448b8505069214cc49f857f2a0a50540cb814502f22d4c20b800729a2223422983ad0ffe31bc58f8cf717be0ddc5c0813707ce0322446cb2319f639ac61181371fc62234841450586925584299893f0a0a15fca8288ba922f534422748bb86660b04b8682fc906706bc2cb43bb8596108cb21426f84de0e1a1a4c34910660f0434283bb2f5e199a0f0c72b03c10eee0ea80f30fa213243a385ff0abe22ec04a876f0776114a45dc74709921cc4517483383260f0434286670cdf14c44588db10f8117e620e841f17d90eee2988a9102da4b6c1dd8132869702c407d43498bf20d241e0868506965844aed81d48697114c0c9857f0cde199a1a4c349069617e46a18c108cdf14c43a38a91025e3b3c538870b064117e61a288330aa217e4337893f2ab634c2419c6851066199c0c9955b03a919f63468f0c8cdf19bc33e484ba11a45ec2d191848f9f1f2c6b147cd92e6604a2fdc5ff0bf6132433346858f9a283a1e0c6850f9d0efe1e083be8cfb19f442586750cf2496a33ed185231219c48bf466f8cde19f236dc2a10db5223634090c703ca3f823e7c7cf0ce619ec8c2429d853a3592419c7d11065212e92f868b24c921062a88df10bf520ce26496748f9b1a0c343867f22f91a1633687cc8cfb1a1433e91868cdf19a4337866b22f91a16340868524b91fde06a8c388f9f499434691888f9b19fc34391868f1b4f3498d87428f0719fc34391688ebf48d4346916a8eb3416490a8369235d07f67e481fd211d1d2e398932a8d5b1ab4309861519011ab664e861119bd0b3633d82cc8c73327c2918cbe8bc3000c26d84d51a91174e94697c306e915d687796dd2269150e3a497430ee914be8358fab03ca43da279c7470a3d122607080db1ed5117600184b509523bf202ac00700a90d7e17b89d50ef1015e781868f1c4d015602a805708ba1eec37085650e0a1c3c37e85d7067a0d7c3bc445d8f6e614a1afc9d5064106862fa865680ab015c02a870d045219341af40558816015c02a844117b9015695c80570f2e1e4420387cf03421754021859900e20df402a85bb0b7219942749585000600e4310845d036206d40d585111d1239446e78ef51b46389c6a7944d0952053cac3445d802e000c01c845d037a14447448dcf1dea37d4713944d1ae51176ac28017000600e42888e891b9e3bd46d1944d095206240a7962a80ab175402b80550a223c5a02ac0570baa06e402a437d8c6e0df20d0c75303410d7e1af807080af4ae422e833d00ad117600380570bae010c1918a96888b4a443c044118e021c243bc439d93721c042f14057a572015a0f0c72316ed015e1fb840b080e001c2ea85cd00ae06843bd86cd0dc21edc13c84850a5e114420b839d0b9a1754003840708160fdc3bd86cd0dba1edc22884170ffa4e340f08cd517822d9c62496710bc107861f281e108ba1114244841116b2284c5b944118822616c5098d0088bb11745ac84f316b9117615d84110e5a36545db985b196d10466498403176507866188c6503c25bcc2228c3c873b0f94009839d0822184c22e8b5b30ca2dda297c1c5048a00244d744f3ade62dda22ecdc10e560aec0cf8a390f1a2ed40b58bd8873b32845f18b851a36184431c96f3073a33020d0c1a106bf175402187fd06bd0df63148b0c86bf0fdc2058407000e0f946378bdf19be2e0464e82e11426342c2228cbd0c6611aa170c00706f906862058407000e17540218be11a4633845c18c9f007a346202bc0570ffa068216ac96d05c260020d0c05706be14841fb840b080e001c2ea804307ca173416a853526b20e742228511090a1ab40d08b5916ce2ddc22e8b728343001c288938d034233546418bc11892333c66d967106a2130439e87ab1a1222ec0bc96911601068600381e1057612241a881a1047a09149c88691123a4c64947950d07a61074008893b161d12265d98bcf17ae11763148b3c83430aec00383510f5206846498d011a261cb42608541136d06863d483510576001c132872708ba11dc31c8923152a357c8bc951101c229fc683829f02ba0684929445d800e28ec6468a3d19325b2431488b11c16) (ReplayFast.packedGroup 6 0x2954176c6ad00ad02b615b87bb0dfa006400184670e1e02b41818c471962322c3478b9b14b22a245bb40ad831a0adc3dd817513e61c1437e877900321f8c3cb87990d3a1a8434f83010baa0bb43108b4b252a4fe4b7b84a30b764a2408c8c27015a29c2180c2b70f760e14180869d031a0adc4f987050dfa1de400c870f05fe522c43f861b151232d46768d111922243c67f4301831a0adc3dd80191aae33241808385877a5562180c9f30e0a1bf43bc87e30e1e1e64349869d05fe0e34a45887f1512334c65a8ced1a22345c6488c6317aa2ddc9c2853f0e7e1ec43e283512e790ade00c818d0f6e114a00cc01907162ca407c853b30a61eea157c003095212c4778429d998a144402b41c782ae05446c141c1800600e47288da3053a3c6a00cc18d07160adc02a87050dfa07043ba87bb177e29544378bd1003107060e08385056e1bf43f082af0e1e071c1808565127a1a1cc244565856e06c49a641c1831a015415b8a551aae1bf43f081c1055f0adc744869d0d3e063402a84a51dea389c00184670e0a1bf42b287751e361eec3b19871055e39a4953859e8acb000c34e869f094a3bd4254804b001e00e43db8ea102ba4bbc14f93490fd2076c734941d0732373a1c5c2b706bf015c34386831c3d0bb60018a5b146e11dc54642b783960adc1c582ed056e1eec0c6838b00aa1c1438786fd0dc61b8400385650c3e17641af83208c3f07340dc870d0f2e187cb2e97030c411b8ec0b853a87170adc3dd82b707161c1437e869d305e0ac43bc86e287170e2c15b8bdd0dfa4d0230fc7910bb6355c0b48a8a87170adc3cc838b031a1c1438786fd0ef2554402a85db039a187c1808451175210ac0384ba98006119c3fe87ff193a2e045ef8da91a2d0ade0dc82b69513000c233958b2ade1a9cab842b7831a1edc157869d0d3e0adcc388055177e12942b18ee708ba0734220867d9b4a000c23387050e1e1bf462c83010eea32c45e8886f151203f4bda8d291b1236146c6808b1cfd0ade0c682af0d3a1a7c02a84a5039a11040c687b70e0a1bf43b9800308ce1c3c34e830113e632c4ab795710d4e3444c388c26831b1ef433e818d036619f40c69569039256640e5816d000600e434e87b916520adc9f6987118b2612c3ab8c1330ba2fa40248ba9187222ec08397b3180231b25d4c049000600e4027804d00a630045cf8ba92692376c6978de91a4d30e644a80ed1511304e00180391d7a379c6218d3d1c7239dc72e84b305b601246934a2185ea304c00143818456510a157c7970f220abc1c08794831b19f40c686fd187255a43dc869d27da06345108c809737000c69e8e3917363b32640c70d0d421a7c3108d7f169613cc63bc0730a6930e60dc87e2831b063433ecedf0d0e19f20c6c0072ad230e40e7818d01e61c3c1de955907860f1437e82ff18f930e61de955930e230e4510869d039a11043dc93ed0eae6174024984b17d2316400180390f2e1e6431093f930de31b65d488b298b3003c70280dd1a5d31362e08148988f1a84a484ba99752000a622cb9f046226e2621ce0f02be3af2600cdcd180130e6ad995be9857000c233869d1c4e383cc3a958b0fb6344a613d8770d1e61d2612c2b10dc5304e6ff8e0f1a5e30ec7174c019c4605546d74be985320a4c7184bd180e614ea5e6c74927e9150eaa385428a5f2d842974bcb915a224c1974bbd8aaa164213ac27505f914be331933b0ccd1276297849d1f7607c4840449d83be07747ca43ff87fe12725dcd7f922b52ec683681e51f592ea625484b31de52e8639897408ec31d84919876323d92e763c7933493232d8c3f1432393220c8a5b1c0550f791c0e3818e44894f1d1c253877896af0a8c6ec4b558a9e171a38bd23b2352489c6d68c2485f705640a9900085d70bac17d8716966f00c454f8c58956717240298ab287670ecc2e14b2f806a00e482d4b2b8bae0212589d2370b46432a2cfc6bb1a21166e2cd859e961b099439382e2825304a4c2d4afd8a465e424ddc5450c4a26ea578c7ff15cb1ff467b4add8ffa2f7a4a1ca7d089516762ce85a9218d08ee212823a89e7013402984f28dbf1ec43da8c1c8253105c09442399286463c690423784722d3411b428985121b7c3644ad3a45a48ac2d090c2958f1e8c23f49c9884a27241a283f524fa0de422547bf8f7e1ee255ec97912ee599c520423b834608ec6364ab98f4a00ea0a0c48d028118ee1a8863a9563033463b85428493092469943dd884a0f72554c7b506a6255253ac7492d1d297614f8ba894a73004906429d82ae0a72424c0d7109101ee382807b0a3d28ee3d189bb2881118e252928508c528c60448e42945f0d14baf4a218f2e610c0014a1d962617fa08bc117188d284e69b8b3b05f9276e01a80331e55088e11189da937b47f489892311efe41744de921a87ff1a341ff4a0d858255723fbc29f2a39088e11187f693b7088c8c3867722f9208e16e8823117d26f64ed9477117d26e60648ab890c3218452f88610c2228f24dbc67f247d218630986151461215e6ac82fc8fef1a243399180896f1a2484443ff8d1243fa177cb3705de009c86042e79782173c5e3424383be1fda0e9c1df03ba3e5a0c3c0d3030e215caf5409581e20b9c04a40c9957a0f9c1f68ae6817703244db86fd0fce26e40ed8cfd03a6075412181db0f32)))) (q (q (ReplayFast.packedGroup 6 0x619459142f78006219217aca1d12cd0466302811885db5d84a9342cd86a65e8a15bc3f508910abe33682cc853b18c4a1642898f5a1b7a0e3c74f05110706aa38dee834303943b4419f8fa6329a0c6c6ed0ddd04663d28a9480f712b458540718f4a277202bc7b10f0d006606e8822802f11e4406400f82ea2752004c5072c1d000e00c8119001e1bf43f08071034e4d340018dd50c12185451940038012015c03880030262570408c89a5031a1c3c3cc800f034e0f8432e80190dfa1f847618d4f1ca2353416f89be800700640078071034e4d3408c8073031a000c29a84e90dfa1f84027801700a6013403d89a3118a37d46e78d79106257aa038c11900061bf400c8073031a003c29d80570fc2014c0278a5500f6218446b8e071d86373c6d1883b1a963a82004c18d001e015c00c86fd0fc20464026804f037606a452a934d2c3a268c2cc8ec31bea373c6bc8da303e2385c1b0836d134a3942001c05700321bf43f08119001e067c00481a7269a01c42b180031baa18242f08a328007046402982af003201340018ef51af23c0c6a78457105501c600c934d031a0464029804d009e003c001961d134601c2004c019031a046400f801d001e1c143cb8a5503ae5874c0d820f0012109c32d419f8032000c0c6811900a60134027800f037606a452a934d0a225874038cdf51dea373c6bc8f030b3207c45a2401982321c14387807100322bcc3dd40ad87d6067a00cc019001e06343db84470dfa1f8c08c800f0e0a1dd474d832280e31bf400c87e3003206343878799001e06b41f08071023219740e181bf0006119c0568389305e57046c789cd13c226841f59850831b04643dc818d16521c3c3828e3c831b003c37e81190f72558c3de8705088e1de208cc00f023206340b988510382003c02b818d02e6046437e87e30f763a54371418d83821ef208cc00f023206344d687bb001e111c0c6c18d198a015c66481c10dfa1f9c007870f0f3206841c382ff038e06ec14e85e1175a1fbc6f086831d6d0a7638786fd05fe1e641c387050ef23b0c7508b6b1ca261141b18b32838f1c3c37e82ff0f320e1c382877914aa363c2888ec31d122dac72882d91665070663a800e831b015c007811900e226b43dd80ad888e003a038c00f037e070c05686a10e1e1bf41818799071209dc38287e30ef22ea495c8070815b1c3c37e8303001e1c143cc9841188e1f8c056411982321ef20c4cbc1176611dc5eb41198f72331c00740ad871a10f43fa81c680af015c02a800f003206f452a961c80af61f43de4019838a003e00c80570d42003c3cc80ad070e51743878bdd2fb651b2056c057001e1eec59480ad031a007c08c969f0b120d7a08cc0572926003c3dd8b29031a02b4026887f0032363c4ec89cf139a015c00787bb1652000c29184771d3a36743898e48815b015c00787bb165206345ee8019023202b40c4816f14f9062637e87e314aa0a7208cc79907120e1c0b79378815b015ca49800f0f762ca400c86fd0fc606343cb87990d261a74350869f015a17642eb816f02d218841808d8f19922d2c9fc81190c4602bc048887f173e06244cf8c451372105c21680710ffa1d046b48b3517665d6c5d14189b07e383a056c057001e29f45ee407b8a6a13a40018d570b3221840c48ef4801f06340ba81c1001e015c15980f90f6e5664c388a63003201ec37e87e318565804382853b145e5ac434380ac83830ef40c687b70e0a1bf43b980190fc6015c0e0832308761fd20e0c18d02ea015c3db80190dfa1f8c007807b03820bdc43f85d50e0a1dccacc8cc510a60bd40ea8cfd0cc21fcc0e3cba900e1070638286fd0ee60bb4abf8cc50a22377203dc00f031a015c0ba858900f621441de957e8317062c29a407b801e06342c487990f2e06cc00c86fd0fc618849fc956b0f6e1c143b992b930e20ada007c3bd001e015c00c8c11001e295402b949300321bf40c687e305661edc0ba82f501e2298c773850530e221444268c2b002e53443ab88610381003e02b9493056606343db81750032000c01c84670e0a1c3434e869f0aca01ecae784a505ee3b9c22e859f14420e2c00780f930e214d44268da50a3e10ec30d83d903b6071c9a4438b80ae06343db86fd0e0a1dccc38843b0715167e0788c7c80f7159402b80190dfa06343f198710876167c03d8d570601167e382870f29160c9a2b2c057031a1edc3828a2f29a214160c6870500ae10ec3db8a2f30e20acc0ba801929260bd40788a630e0a0e2e3fa82b780e21a743ff8c272511068638286fd0d3a1de461287ba815b0e2c761407b8c42006418081a1039d015e00c87050e1e1bf403d82b70eea1eecacc82ff015a015cab08a2119162e6c343838b80063c6c7288c3b1a9d015e056870f0dfa006403d82b70f76566417f87e307164d3402b8687127a61546ff438bab3206bc02b8687144102b638786fd003201ec15b87bb2b320bfc38287750fc606342c481b3039218845108c8b17361a3c0568533252a2efa056c0031a9255bc61d957080f7006437e8705015a0adc3ba8505056e1eec05698710dfa1c143ba80190fc6000c233870d0e1e1a7434f853310de2f44ab093450606311c18085632b9e129403d845d0cfa17d467e8385a572198a180c6a10d3e18845a581ce815b006437e87e30e0a1de415b89f3015a) (q (ReplayFast.packedGroup 6 0x1872011c61b004612049ff404f80ea261c0c38007153a1cf452f853f0b9e2be43a2404d800e007403a87fd14dd007602684df003a01d44c3840f1502061c4a68629153a268c310804e80a3105c28b404f80a6013c2e4805124b243bc8f086bb24ce1edc90e83991401013632b801d89be0074207823d129a01342e685390c46261c29089a30d222434388404d803a103c03a894d14be09144ca86231302512c54089a313c20e24500401f8f6e36c200ec94d130e0434039853509fa2f44026801d0cb2007c32581a5085a0fdc3e9840f1afe2a44abf83550892512a026c5390a16132c4a6804c8a73261c039864b0a690136003804d009e1e62285c075009a013c11886590c9e105c20784df14962a043a1894d2636268c9cd8a5e89bf1ff403a440f930e103c98b8bd0899701d43fe899a890718bc3148a6883235c240e29316830f01cc02980412db61d3429c410d80e614d43a38bd080ef09943c14075930e01d4029804f030e01dc2e692b90cfe1a345e8977709962adc4a68041181e29cc34b87b1140a14545228191236e2a1430d95051256132442581a7021906461a9834f145a2e444f24077a57201dc0c384df2eee2adc30a8a4480ef061c03a807300a601dc0c884df2eee120c55b8a85129a010460785510c3629cc28a850b127e265c6f886190c3b261c03a807300a60144027807721d6429486f86bb21e25d143db8bc5036231a230cc1371155145663b898689bf2f444c34191930e01cc29d8191030e4ae4265d777156e1e7c54c419183224ae454c419183224ae452241918d2a061c4c3807500e601dc29a84e9129a120c28a8a730f624f348db8911120628144ef8353132e06445164483930e132c5e843138e4a0c4a0c3c987030e59ec5e884cb130e2f44b8480730a6a13a4290805300a201345338ab7148a246c28a8a9908ee49247f691db0d76494c98f98650ee224b48fb88e91462137a206c1d10872075a0c3c02309061864533840d030e2ada206c9870c3a2a145228bd10e5e103454c9469138e1c94c268118830f186403a807300ee1f541918a99133e265c5f58a67130e01cc026804f150a14d452284e9099213cc23b8d7f0c9625045398d570386173c86b91251fd6061c7be499f930e01cc026804f048a267c54281930466194c29a499f8faa2faa30cc00700a601344cf86190c41267e4c38073099614e24c3d2b9130e001c191499b800e26523a2c00714011c4651e8a811276297a0c8c04d009e091421281910461145e028804d2e3d14560298051149a2a843a686ca89971d14c10804d00ee0cf421593f4877f0754bb381d886b7301452481e903ba447a089c74d2db651c499282ab0a2e5dd40b480850dba175428a89d5090a53f470d84c70996044c2828427077e00c41ad8c5a8a2b1454b4487110bc1145ea38932505561d34b6d899b010a1b7402a87b7133e031428b499f81f25994229499b8b6e275a1dfc359084d09be0138359077e09ba4c4c7b50c1226ea4b3cc6f17be0f9c5c0478b8f521e2a4a8c4c90b091c3e05d81a71255149630d86550e1d13de39d84bf0a4a13da46dcb2507d62e4a189c54109825012174c17f0a8a0d4c20c82e90fb20c4a3bcc17f154a4d945b2469f8eaa236a2b2c2f71f81026e04d80ce87131ea42a087af069e0e2222fd68f0a6a09343bc437f86fe1a7c2b2845e90cb041c432814687070e0c12a494fa9e2520a4a1d4d903e524c62c08426921f01542ed487f87320544a42486f85fa32b450648658b6e0dea430c5012811214e1ae819527f5214630d8b52906b185ca28482b8ed218f457648238e521fce0a287dc8fdf338c3c08cda827304141cf81388fd307ac6c947e7af5202123f1d0c51aaa43223f0c7e10d1e4584847839922991f86873921b0732477a3cec68f21151e663108511113d0ba63da82e88f2f09cc3ed8c608f2326bc6b747878f0e25441f683e916911e1e62e8b7307ce2f3a3bfd7a9056206ec17e4389831a0e223bcc40b068a5a3c229955b122d1dce0bc8a8e880b101498b45bf87764d049ce85be8ed3001c3b4476b8c12123a3b4cc870ffa4ae464443dd83220f723a8c0550bae250a3a5c9010b611cfe41a89d08e1f064c4cd47038e060c82386c2a92d351c1654b876a885b1cc421646fd94ea16149ce936e88d70f9c23541e387ee108c9ea93d72a7606540cc81e315c11bbe05780cb1ac119b60bf87a106a20fa43ee875112ca1bdcb8945a58b4a1e022cecad30b3a2c4a0a0c7b102810c6e18d866c8ddb043c9b389f727b9000e0018b9c8dc7000ca6d452f800614ba36fc00312610bae00182ea8d43000ca7a40958006025234fc00316751a76001874a85cb000c1724693800653ca33ec003174d026e001809a8cdb000c69a46618006262232ec0031a7d144e00185128cb7000c4fe461f80065b2a2f0c0032f3516fe00193348b3f000c2df4585800659d22b2c0030b090dee001837a8227000c08945058006540a23cc003129d117600192e28893000c96e442d80064b42213c0030f390fd63bf87dc87c3000c3e98fc110ca533a1ecc45709250e3639c873d1a390e2e2188b1e87132af495a4387acbe171a1b8c4c91c29067e39882c5033d0d8e08d837086bf04dc997908e8613000c075830886070c0cb5581ed03d23e7a181d0ed230d0c065768b031632) (ReplayFast.packedGroup 6 0x2254142896505c50a1608e8541112a1c942608a6114ca15342a5831306a2007c3d386950f924aa4409811f0c1e0fa451c87dd07a625ac0c1889913f20dd41518159024620e443c8803103a1ad41c98284823b0c4c1a887a70d2a1f24129811d10d1094e01d8313124e2594129947905c7047c16bc60f07d2208a129cc8504a6095e9498ca084a70d441f492b2823b0c4c1a8803b0f4e1774954811d190a4a4c65083e90e465bac1e687dd17ea25ac1cb889913f1047600f86950f92130439288130d66047408c811f800e338a08ec7250f921a5426088130e6e0c4c9988351003e1b343d3860f07d2208c2f78d2b12da25ac0c081831c022264a3c86af06ea0dbc5328cdd08da056409186c9107209ec12988028077007c18987a70d2a1f2401d80130a82095c5218a3f16b630cc393826506a20f9c15d838907464e4cbf382e30542047416b80a7023e20941ba89b310fa226c44b81811c024aa443486af2a1a11bc403881d0742117a1d1c3e706a2099436687a7110e2264965836e823b0aec1f3835104ca1c9c2a087a71032203441288790746047420282e3110e221446988990f9e4aa41b783d32a1a060c1cb845f0d5e207c237880288bf1ae4142440585ae029a1d1c2bb07ce0d4413287270f4e26cc6968183014d0e262a084bb096a1b44369890d1936327c306863f19410b5e1f3808b098a1c0a12bc03b00260c4c3d38405071100ee18987a70bba00ec16b83f70c0e18841c48265080a338c1f691a704ee095ca7696f502f20e8c563440584ca1c9408c43898c0e2da405ec8b10cee286201dc313190a2d6c13282d719420fb430683f705ae177431091a704ee095ca7696f502f20e8c55f401f8076007c18980bd124e51d45ad8301a526134a05ec03b0626007c05e8c330602130c63d84bd190a15043ab87a70d2a1f245fa834f2a5221a464487b319364c9424284c70712214c145803103321bba1c4c65b000e1cd205ec301098632142a0871b0f4e1a543e4835110d2001c650860d0cda2bb405e87b517e902f663d80bd0f662fd205ecc89017a326a180cc85060230cc172933118325a62180cc850e36001c650860d03220fa43368b5b11760c02163c63d0be100ee00f83130f4e1304163860b0a5a00ea163c01f033f001c4008ce2803f0c4c00f8ce1112a001c671860f03222da4398819f07d2312c9b485be833f183c0c88b6908161cc439287a70fba25b4700968504be5e0a00fc92f193e0c4c00f845f0b9a173c64482c70ade067c172c0071941067e30287a70e4606443548b5b124e234c998896b08165b8ca6487dd02f231ec1f4819f18650b1e189801f0c0a1e9c2ee8577080a3284310819116b60b1c1f489c918650b1e39187dd142e25b44b28c7b1c024cc43a38659058e368493f92391e320e2412f84bd05ca0bac1619718880b4a4c98b840516b60f945058c328aef001c57683130c0a328439181910cda2d6c61987310b7d117e4978c9f003e181418987a70bba001c650862103222d6c3028541068a102c22f825f2d0a249c4968673266223f411e857688bf102c1a289492fbe59cc0588a2f08be014433f86e10e2219ba339c605124e24b4998881129921a4463d852117410646c019440803f0c4c3128c890ce6007c9498b5b04ca19ec949872f262e06444c880552a5a451200fc6230c562bb43128c890c0a1774310867b048a0f04157918b00aa007a497c54106261e9c260860b125e05ac338803a92571504305847713c6056c2b94313978624ac5da8dc10c162cf433b8312925719cc5e18a1917691c0e2a082bb06a226cc1e988b71172380498d928d0ae217ba2a9c5530b210cfe29c8531018a0cfc96b87028a2b1d4402a85d70f6e0144a9c8514866b1d5419a490d8f4a4f1c2b945eda7be17b42608894874718ac5818aed07462c6245dc245300922c650c867306250c0e346830291573394686862519f122560038c830ffa4ae4642449f800e4ae466887fd199d044e24f8112891312248ab80dd1ea509be0b4861c803b0074137470f803a1c3a3f3c01d0fcd1e4600e879090a300744284751803a1d42382c01d0e09078e00e81e28b0700742c1419f803a067a1eac01d07a905c600e8170909700745de479d803a369a3ccc01d16551e0e00e8b368493007412442f5803a0bd23bec01d117519be00e866e8177007405d4771803a29f20e0c01d03811d1600e8c348e2300745d5467f803a26ba32bc01d1e0d187600e8a4e8c3300744d645c9803a22522aac01d1d9d14e600e89848a3f00746614517803a32ca28ac01d0ef90b4600e82d08a1700745c444fd803a31421acc01d06b113ce00e8b9889bf0074af144cb803a2d4a25bc01d1695120e00e8b308893007458e442d803a25a2207c01d29190e2600e8ad4868300745564323803a2a7a0d2c01d152d061e00e8340821b00745434085803a2a0a03ac01d14ed01ce00e8554806300740184053803a0212028c01d1161013e027868d096d013e3ce90e2809b1d1c264851e804707a47df401d803a01d40118483009a01d4011800713550136026854509be001c03a898717a228f49ec931b00a21d0a011c0750ffa261c0c38007153a14542648075009a18bc3f5832309e6194c4ca804f0c361544b09819d144a10743c0897d10ba008c2e6874502f201d494c81370d0e))) (q (ReplayFast.packedGroup 6 0xac404f8e370746396a051c0250b32349434c869709760b5c49b88d50926167c758407d841637941478165005a39d434d8697042608447538d6b01ae01f4418887d11b20a0472d82a9013e3a4c16b8eca805b1a6c34b802d01f2043474980a31c1a05945fb848307fa0a3c1568ecb1cb638dc0ad8ebb05ae24dc49c887910e20a0c13583931b223a9c109944282b72fdc1568e3702b6086cb0e8d910ac61c4a051c02d021a3a4c0af821b1b221a3475d826f164e0a3c1568de5014638da0afc02d02b61a3475d415b82d209bc241828f055a3b2c1d08e36821b0acc1cb402d821a383475a802d0d163aea016c10d1c1a00b47498eb51a4a05a40ad8ecb056a34e42078d6b01e234ec34986990b3216ec2de8ec51d622f4c41b961682b705a407180590d361a6415184b902be38dc15680531b6603c46b58d3b008a00cca70808902b6200c07e814682bf0a8c01b815b164e086c6f28d910147028c135410d805a3a4c34b8695052e3aec30c810d02be3b2c5ab82ad1cb638dc1d0821b1b220e8e1b494d2874300dc34b869502a2056c28e88dc852f03d40b2802d1d261a6c34b83fd00a6396c14782b51d960b5ca608936805b0acc4268eb501ea03ac7068d6b005a0a5c75d402d82ce349434c86970cf23b1446795e50b7608b46f281471d4e049c0168eb12cc612921cbc0f910990e2625982a684d71a6c34a836904d50d163408e0c85af1a5c34a82a309761b5a153c6990d2a15bc23e42979d6a03d40b0c68b1c19057e153810c82b716f4758804b00b20544257962a82af038c0708eb51cea0a9c30e41558d1e3ad20a8c6990d2e16642de8eb1095e124a0a7c293052e39d430c8eca80d705a434c869508fa325c25a8eb51d9601a607b85392cc9018e33c8ec480b3016470681511b76055c6c8810702ba3a4c0af8ebb00d6053469286990d2e1a5410d8865296a16642b1858b1d6252ac755405980b2082c6dd814f034e364202cc06300d61a646f280591d2605840ac81531d7636446dd88c12886086c76281db042216642de8d6b1d62017e278894e80b337940aa8d9102b63aec080805f00b201a434d8699068a24dc43c8803011e35ac16b82e31cb50d163db8ecb00d601a434b86950dad0556031805f00b2349434d8699037e06ec7608d3b01160d146dd8155020a3aec40188212bfe1f0c7554345848a510a189c1bb1a750c060d38de485c71a6c34b828085af03a453542638dba281a130c5e11c9d095e1de87510f79094e36e87ba833f1ce439d8cc0830750049758b548303155ca9285c70c9e0bda08ec56d297904660038be280f31834336403b96422004591401f80f200ec00f86cd023255546704119833e01e618987a7023a182c2a08477003e00ec08c807908020b14949860b08ee1c94260854105a61b343d386950f9223ec47a8e0111ce4ecc998947928e6137437d873121b2097c13180a10116037c0bc82fd014a4fec9458825069a2364434830b0d92060436787b31841060639284c10c1611dc26e84b91a42336436c411980764a4c08e84770e4a0464639840b030223ec70088e728f251cc12f80a119b225246384181823a0c4c2a0860b00764a4c08c8c73030624ec23b87a70af215cc12988e511ce234c4b6818128f1094e30584770e4a130433884dc830711dc3d3891312224c6c70088f912de51e42bc818186da208a08ec1190076007c1898c330a821e9c3e4811d12222fd41a7943f19360c0464f8731068a2a6a08ec11d058a1f4c36687a70d2a4da45fa8aed069e5b6463d818119361b3c64f83452ed61a720c0c1812d26240457685410e9a51c4644882b026e504c2d841818f661ed464d9471191104763068256823300ec00f83130f4e177408c86a5023a25940c08c8525263284b7583e90fb9060608e896511ea238400f81190d4e0c4c13186a5006e0d4401d82d30f4e130416b811f0a82182ca3989e3125615cc26e80df06da12ec0c088151cf256ac052808d29f506069498ab4823b007c08c86a706260984352803700760b4c998811d0982094c53282e3023e183c1f482d7158e4ee44b681810306152c1cb42e384a62994189801f0076046408e92a90d4e0984352803706a20b4c3d386950f920e2417188690a9615342f285df023e13041a883e905ae0f4c4b682bf072f239c40384dd09ca209406f80a485c7299426093310f0a047c30782d70bde25b40c0818311ce137427284b901be0b8cad5438984a62994189801f0076046408e84c126621a9c13086a5006e0d4416987a70d2a1f242a2811f10d2183c16b85a70bde25b422c81810306239c40384dd09ca209406f95aa85c72094462880708b213ac35b849484a70c4c00f8119007604743d3860b0179047694983510f4e1a54642854125521a9c35285dd19425bac1f4866d0fba2bb44b588f90ae6047437b84c307a631ec2f3946b190a3284b758c890cb212143109250823b0d443e485410bba5bac1f487dd12d64cc4366927f0b3632243e48bf528fa326ca38862718f50466189835100761e9c2ee811d0dd20464642929319425bac1f4866d0fba2bb44b5889906de0eb44c6411984a64cc408e82bd057e1bdc374831306a21e9c08c8a6514c2047c30783e905ae25b44b58e0111321abc1ba836f08da05641428103020217ba142c8092b610476189811d0a82) (q (ReplayFast.packedGroup 6 0x18e0008dbb008e0164461803900de0a3c0168ebb00ca36440b7861d1d6a018c6d98d6a80c700b475d80651b2205bc46688251192235401c80a31d62018c078843f1a75028e34c86970171019601c88c3004a3834041802d1d76232442280011b76011c02c869b0d3203fc401806500de028c04b8d6b1cea022469d80f1015213cc74940b989da1242054c0011b760a543f28e5b06163a9a032c0251c1a230c42188d110ee00046dd806501c2036c0718e751a763ad41ea81211d260d8413582ef1c6d028e0008dbb0106011c02c806f012e39d4051830f1d4d028e0008dbb2b760e7c1868e5a812f0a7c1508e930f6e3b2a041c0011b76011c02c81e503ce35ac753830f1cea03840378293062e396a016c0251c1a230c42180011b7600b46c880ff0ade598203ec5a3027d01ae06d81af1a7500b601c88c911860094706802d1bca009470681b300971a04760402d908a00046dd804700b21a6c34c81f303ba041427785990b46200c7628eb1011e022c6b58d3b0a1e525c1178ea70272396c18692d71cea3b2c07082a100dd00964648039005a012c75d856f004a3642025c8d11102017c46688251186232401c80011b76011c02c869b0d32012c75a806b01a203d407480ef00de39d46b58d3b029e0a7c14c80a90112396c7498e3705a6200c1c180ff1b2101ae0258eb502e62344440805f1192235401c80011b761a6434b80631d62582409f84911d8a1664274801527c1018e46188d1000236ec02380590d2e1a54531828f00de03640728d6b1cea34e428e8eca809705cc468888100be00b42b188c911aa232c0008dbb0d2e1a5407b80532c3a0a3c2cc86d7027e3b2c0258eb080bf00046dd8697096612c425a84a91d763ad47658eb102e603dc025c09f02e2581c72d8e93052238da016c8c3108600046dd802d297a3642016c8c9007200960008dbb008e1a6c34c81bb034e34ec6f2808b020a200a00ac0011b76011c34d8699041e08646f28d6b020a056a000c025005a3b1400a8d91020e000475894b51d7619a401bc1bf1d81000601280151b22510c1088d6b043616640ed802d1d8a082c6f280011d561a64254805f01a60c4a00ac025041637940008eab00721a6c34c8101006e08446b58045011e200c46483891d7601ac2b1961d00023aac34c8039004a082c6f28101006e08446b580450d36023c40188c907123aec00a88df0d2e16642de813f1d6100de012820b1bca04040008eab00b21a5c89f8599006e235c09f8eb10b7a3aec2b794cd071100de012820b1bca04040008eab00721a6c34c88c707123aec2de806b1d6215c40258ec1100a022c0e18d3a805b00940b280011d561a5c10a8c4d288644fc4678eb11b22166475d84ad07b2577c153402580023aac01c869b0d32383401281db006e36440168ec5045608846b58de5008a03540478101100a20bcae44037804a076c70680011d561a5c10d8599005a3b142dd822b0442170475d8d6b1bca3ac425980d507b2231441895c8805b19ec70640259c1a510c6c880011d561a5c0128ebb096619d42b782a71d8a232446188d51086025cb308de501fa4cbc53c859907b23ac2012c8cf002d00060008eb5004a00b4706868b0cf23aec4678ec4805b009489f93fd022234942ad8426804b009475d80011d6a00b4762821502c100b60008eb5004a19c475d4025805a00946f2402d83b6000475a86992bca043c593821d1d8a52d42cc8d6b1d62585c41b87f8804b009470680011d6a00b40478036805b009470680011d6a00b401bcd6b0456018a016c0011d6a016433c87e91d8a08b4753402583b6000475a869b0d321a5c1058213042a08446f28ea71d8a35ac0938045011e3ac405f94b5105e03f40838805006a3642000c02d1cea34940008ebb004a38345fb820b051e379428281db042235ac06b808f017220c4462887310fa0b8c72d82a9054a0aac7498e371d9609ac0a8821b1b2100960008ebb1a4a14140168e7501c2000475d816903b6009410d8b4d0bb636446f2856319ad00960008ebb0b76005e33d8ec4800300b473a805900fa38340008037004a510c6c8808302ce3a4c051829f01c2012c25680171036166441f85cf029603f4b3040178d321a5c25680168107510c029936701e6073a01bc0350066364469d816301e6014a012c0251d9612ec0168e75054201f470680830145009603e8e0d005a39d469280252cbe3ac401b8083053e0a647498e3702ce198434940379a4a00d401b84811b2238dc017837f2af5020e02581db01c2016434c86971036203443388d50926166410d8a091b21009603e81431c1900060168e7500fa38340408083051e00940868ecb013e396c0008143895a028e758845b2962028a086c1db051e038402c84bb0002396c1548e9305ae2364af7400183b6038402c80011ad608ac051c6751d890006024869b0d2e0a0443c887d101a20c400080b8804b0a3c041808100fa38340168e750d361a649b381430292510c6f2802501fa04442cc8d91014600d4749865714e23b2c72d84bb009204344ac8d6b02b7023c401407d805a39d402c869b0d3205945fb820b01ee0a3c6f2807d227e4ff4a218599004a03f40888d91006a028c749865714e23b2c72d84bb009204346b580d7011e49b2086c69b0fbe270c75840a39b221a5c34a80a31d96) (ReplayFast.packedGroup 6 0x46dd80251b221a6c34c869709d2141c76285a9092e237446f8881109e252c4af82011c1a3a9c0b9831700a65ec472d402f80c63ac401b8d3b000236ec0128d9101fe00cc00a80470d361a6434b80d30112202c402888111ae0194274802f092e017c248802d026e3b2c0368e0d050605cc07b809f1cb5019634c869b000236ec0128d9101fe00cc02380371a760224402882f13a2005401695fb1c19018e01b8d3b000236ec0128d9101fe00cc00a80171d56011c34d869908b657e4762804b094216640318d6b011207fc9c04063802e3aac22d80371a760054afc8ec52cb6012e0008dbb004a364407f8033002a011c27485031ad6034c04481ff005d00de0008dbb004a364407f80171d56005402c80f300ce158caad84e9219a02bc091803710723b2c46a804b00bf1a6434b84af0921012eb2f8eb0806f005400b8eab2cd60b4c07980251b2200046dd8d25136238dc01b8875107e04841b48e9302ea172201bc0251b221a6c34a865129ee396c5358e92804b005c7558037002e3aac0008dbb1d7600e40258d3b00be3b04ae58eb1095a00940df88df1c1a213c0f9806a8097012c01c80171d5600046dd94a1037606bc7588e0d1bca12b44a1802480bf1a0402f8e0c8097005c755858d1d820d140258d3b00bf0c0401c8033002a00046dd80470d361a64082808b100a211c2bd81f503e23b14b2e8d6a8097005c755858d1d821a040dd8e0c8073166400a80171d56000401c8dba8067005c75580350066364469d81bb1c1a00dc75d80670b1a012a01cc5a10b463b144308eb0806f162c2424015802a05547064015802e3aac01c8ebb1d6a00046dd804700b21a6c34c817300be379408280151a7600cc06f808b100a200c41c80371ad603a4029828f00c620546c884ab296659bc7584037800236ec08281f1006d018e34c869b000236ec02f8de5020a005469d8033008e022c402887b1d6a037c01c8ebb00b20204147881500c612e47654015802a06ec6c8401583863b040008dbb00be37940828eb500b200d40338563024620e4037859900ca070c00a807da57237c2037c0011b76011c02c869b020a00d434c8285011e35ac091883911aa021c34b83252b9a076c76297112c5a01a627484971d61019e00b84851d5501963358ec480bf06b475a86831d8100e63448eb4806f036400b8eab000236ec02380590d361a64402802f108e13a4276813b1d621664a04402f8d361a649f140258d321a5c2d18492802f1a6434a8025002e3aec259838908f6364403280171d761a5434c8025096611f42b58ec1071236440008dbb0d2e06cc6f28105037e38340168037005e3ac201bd5dd29b201f2017c02f004a005c75d83891b221a6434a84b308fa15ac76081bf1c1a00b40008dbb036637940828039008e1a6c3f6955b1ad634ec0478805105e2742017c025002e3aec1c48d910d321a54259847d0ad63b040df8e0d005a00046dd81b31bca041434b84e900f63ac43f685011ad63b142d0948e802f009434c8695002e36440178eb5006e38340b980f700be11f42b185712cca176c7609317035a062a02fc02f1d6a00dc706817301ee014c14780171b2212d4254805f1d963ac443d81712c0e21c4749826b1c6d00de0178eb5006e00b6000802d1b7500de0178eb5007200046dd804700b21a5401b8e9307aa39d43db80e11d961d8c25a86da806f005c6c88025000236ec34c8695006e3b042b8847d111652b419284b51d620e642cc8ecb25ae396a01bc0371a76036c0178eb5000236ec00b8d9101fe00e403384a91d621fb46b596230ff500de0178eb5007201640db95612ab63794274803700ce12a475887ed048635aa033c0011b76011c02c8dbd2e8a39d201bc7471a4a038406a8e751ad61dbc27f8094805f005c6c880250d321a542588c9708f615c426b8ec11a76070c3478e0c802f009401c86990d2a005c76584b508f600dc706802f1d2601940008dbb008e016434b869507aa39d415080e100de24643b186d4805f00dc70686990d2a009400b8ecb096a11ec23e816f007200046dd86970546020c73a802f1d6a03e430e83fd055a396c71b82910dae246444140378d2a1a6401280171d9612d423d81bb1a76136c01b401782de009401c86990d2a005c23d847d00ce3ad42418e750f6e3a4c04180691c19020e14f80011b76038430895fd1d8201ae0d98de480cf1a5434c8025002e00bc23d40659d6a00be26b84d51a760724760401782de1a6c34a806d096212a475a8eb1090639d400b8e0d00be03dc43d960710e238dc13482db0625005e0008dbb002e00b60ee81e503d237946b5857f1d89005e0168d6b01da0cc400b402d82de120c73a80011b7600b42aa809f1d26212472d402d8d361a5c0798d3b005a396c39f8280805b00b42808016805b1b0c017890a804b00e40008dbb11a223244638881105a218c0128e0d005a01b403384b3096212d42548ebb1d6a3b2c75880651b22018c07680f31ad634ec0f289d080cb00046dd80470d361a6407f8a091006076c0f280870fbe35aa031c0011b761a6c34b816f0aaa027c74998151cb500b60128e0d119221144618039000236ec0168ebb010601946c8816f00c60384071815700d639d475a8e5b1bca0f5443f8e9280c700e4461802d1d7600046dd804700b201bc03180971ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6224bc00718a512560038ba28927001c5114491800e287a246c007161d11f60038c5c88f7001c673446f800e341a236c00717bd117e0038b0088bb001c591445b800e2fe222cc0071845112e0038ae6888f001c58d443f800e33ca202c00719f50ff60038c7287c7001c69043db800e33da1ecc007183d0f560038d16879b001c65e43a3800e33021d0c0071a450e7e0038b84872f001c6374393800e32ba1c4c0071a1d0e0e0038d0a86ff001c68e4345800e2a9a198c00717250c4e0038acc8617001c5e34301800e2f3a17cc00716690bd60038bda85df001c63c42eb800e3272174c00715d50b8e0038c8c85bf001c5f942db800e2eca16cc00718610b5e0038c98859f001c5ac42c7800e2dca162c00716d90b0e0038b5c856f001c56142b5800e2d3a155c00716f90aa60038b80854f001c6804299800e2c5a14bc007196d0a460038c928517001c5eb4287800e33ba142c00718c90a0e0038d128503001c5ff4275800e3352137c00719bd09ae0038bc084d3001c5b3425d800e3122042c085059e0bd41f184cd099e0d7401840ef800e2c0c56780ef164508363e8855d17cd07ce2e7813703e5044e0898d9e82831b340a0415b800e2cfc3fe92b9168103a63a485390ee21dd2065c0070c6e18c467d4091800e1442043c08701223d8c16c8f5681230b7c16e9194810f46848f582db1ee5009e0df81a70bfd00763cd85d700a2014c00e80270122032c19140278f36012c0658086803b01543cd93d70b6e16d42d985570f26014402585d501d200740438027188209a2074c0070aae175431040cb85920a1c12e82b10f75031e003805f14a64bc200ec0e900aa16dc3cd87930dbe16cc2a7855b0aae031c9e1805127ae056cb2a88a703ae032c00e40c781d201542db879b0f261b7c2d9854f018e0834134c01d03ad056e2eb80e900a601542db879b0f261b7c2d9854f0ab6155c0ad8323003a0b2414381d701d20834b2a84232d35056e003809903ae5a7c2888361243a43bc91c92011f06054c0ad408786461e6c2d987930dbe156c3a280070aae16cc9e188a700aa028c04387910075021e00380550b6e16cc2a78557010e06a40e185110ae9021e00380870d46144490e923924023e0c14f979284872fc4619422f88ba580c213413996d22d7c5b78b7f0c5a1ec409c422b8c965222110cd8b2f9245ca10ecbcb0771086629f87a5019d085626487550a1503de125877f01ed084e051833d07860f1436e844f01ee1dea0fcc1f930b508460c99612841f0d4420e83ce83f3099439387a705760f9c1a888b7116a38044448899251a4e4cbf3821706ea12d414f8d5c83eb099446988990ba506063e4818083c7078c1bb41f39b96291a0f4c41d02fe18ea0f3c1372011078e31e87b50f8a0ba43eb818083bb42e48ae81e9242907060c396b081ef03dc029418f831e5aea0c0c35308321514b9c82c70a8a5afa0bac1f503f23e820b8c7b70445059e1458030829306c40a44165883e10745f2416381ee1b8c264853482c32224700869505760f9c946947527262c343ae84d12f11057e34b96ac80e314fc038415b81ba0b7452e40bd8f4a02f20abc7072ec505560aa80071829055695c87fd182d05464bd88f12a41053e92f868f231105260d980ba82870374197413f92ba0b2cb4d413b8a721dea09cc53f277e12342e7929c803f343400f8d18824f3ed40ff9076824354ec13a411d81021c32089ca11233a0db490541118562137a087c10f03524cda087c2b7058a0bf40878379087a0f6a087c423014504360ce82d0820f0a7c14a91c4820b24c4b4f410195ca33e207fd8293062328207ec33d08a103e623284b681eb106c2d240f18c2e61940568b7681df136456240e58c225e7a071c40b0145037e31b92b481b70fdc05140d983ba1a247e240d78fa20602067c7cb155102fe20c877881735fd40f140af877a245a054c1132a45028e225804b0899025e17e8716812b1f440e0408f85d60be2041c5d900a501ee0e78d7f03b101ce68d801f1a1d01a600f8b1880cb0194034406f95ba2f82035ca0306ed01963ea806507da0fa459c4069967e2fb41f38b9280cf2b6456883eb1575019646d8b8680c7001c19e803b807200ea02fce6b0ffa1ffc4b340598072001c95c803a8097111c3de86190f7500e63fe87ff006f001c58f40338ffe2dc2017c1112a8900b602a944a803b1e642e5865d0ab2007419140258ac6587200bc0350d361a64b7640158eae5052000c015004a36440178ebb0072005c0168e0d00963b042b680011a7606a40378de4800300bc75d80251b22012c760856d002a005c0168e0d01ee00dc01c80011b7603fc019804700b21a6c34c8697023a0a1441c8087011223546b587df00d2033a025c015002e00b470680f70a6a13a40178ebb007200046dd80251b2203fc01980470d361a6434b81c31a76012c758849711ae201404581ad1bc9012e00a850100963b1201bc1db002f1a6434d80011b7600946c880ff0066011c0178ebb007215ec4238805010e005c75580151a4a1a5c01b84e900f63ac4280850309f63b146b5804b011e34ec6f2966b2ac252840db85910d3a0b0c03940378d321a6c0008dbb004a364407f8033008e201400a955b1a76022402f402f802a00dc017805facb635aa01bc015005e35ac07680631d62) (ReplayFast.packedGroup 6 0x52f2046c8a9107622b40238439049a004415b81731952176c2b194bd0802118c82584ab095e413482980658cfe14ea006c011049a111c04f824502e606a40bc84230872012c11e800d2572123429c89470e165f6c032400d813e20a40d682450352012c15b800d217a42748548f350fb60a4c51880dd05ba00e47ca842b0656032c44790bf1cf215fc4f590ba801b004404f8829035a09140d48179082e012c15b823d09723ff47fd8f231806401c51880dd05ba1f6c01c820510b20cac3fb928f1122223c006808d10fa22f413f82cd07dd12e6126961d0ac6020c147852a89630b145a383e916590196032857b0a9a1ff4254873d10be125c16283e7061512a657182f507ce0aaa04fc24d02e6027c15b87ba818f36b417e80c6820f479c82090b323de471408383651bd9123601d806b08bf04dc003858d10021012086c623021a2c1222ec56b07b1111e15b817308721f9c3dd439593ea2bba189c6c7242d0ba63318b05185d0ade0b983c30b790a66b9187f50e12584a074d2b908b9038e67584da81931c54baa4039a57200ec07480e3007212a41a78757056e105c95c845d09da13bc211844b01920a6415d962130b6099439388b7116a38044448899251a4e4cbf38217096a0a841d888b281d3117c02c833d0e622a6c17485d714ea1d244b180e885d3016419e87311536111c23a803909720ba495c845d082e18bc3c08977263225ec47893cd277e12344a884b081c70c4c01c92b90076036e203833d0f22315a01cc45f0072038c3db80da81c74ae401d80e309724ae422e862f00722b5c18982cb072a1f4c19e86fd07761dec2e5829925d20adcb2e97c6872b117c01c80e3283a12e425487d3078e4ae422e854b05960c4c02c833d0dfa0eec3bd85cb05324ba415b965b018a5974132862f00a2467c1ca909a8a2b0cec062869e81c74ae422f8515007500e607183bd0626117c3db844b25721174254858f056e555401c458fa572117420d84030531038e22592b908ba12a420d845f01460f9402a84b90c5e038c15b96210ffe4d7c01b897f0f02094c223445f88be105c2c792b908ba16ec254841b08960b2c2d293d7175e00ec2e5c33d267116962d2845e8b77117c20b80a30b4b4ae422e84a908360fdc22544e38f8e18bc3c58d668363186c2c885fb03621c3a22fc4a90f7a4ae422e858f088e1cf43d58697077a0f140288313069e1ee436684e30b4a25ec4bc935d26e61af4436848708be035c520848c8b4b0f1495c845d0b1e111c39e87ab0ffe1fc401b862308ea1784285822b14ad138e0d286cd257211742c784470e7a12e42dd84e30ffe169401b8747067d16ee95c845d0e7a25ec4bb935d251e256c35f84b104f6031419a869f056e5434225458f8f721b7401b92b90b75104e2c784270826072c0e488568b83092c2dec24d00a511fe15d847e8b771ffc22e44b189624ae43fe8af68b6f419c83e81df1f21074e56f81d31761053e4a2814e8b6b186c42043bf8d460efa1a3c3471da515d60ce86a289b701bc0bac8010ffe0462093c57502ea049a10cc695043111fe20d9807260110063ce87ba87f705e423f412188020fec6a9812089435b040ec421b84362c9c2c842d98c6254ca0dec33d0852033455886dd0b890176214805c81574ae461987fd05b1022e02085d5171a12840988be680cf00ec3158d0c802309340de801100a2028a008c1bd034e4f542158245034e06fc00885b11be25872008c245034e06fc0dd843d00962c14331801100ce48347b8911f243a0b7404580912a3a0a3c04140118cc62c140d381bf037624548f79115240247e47b587db09b60042033c663160a5a1c48a829f00ce3ddc89090cb0b6a022c1cc87f723a60b4c96a8dac80cf0a7c5828663122a019c7a291352252037416e84db0155019e3318b052d0e16dc79e8f830fb616ec1698dad25aa3d841cc8067098a05fc26145bb8fb65a1c58286631e7a024409885bb2a9a15dc2bd45bb80d6017c1cc82fd25d23d822dbc2dd01161fda2dacf77224248e490691ef244e432c06e84db2c32054c71288248b67327c3fe82ea8b635e3cb0e45a9877a028a0ffc0f300a101b6036852a804707fc0114157922a0522017c157063a00bc21345a7872e0d4c1ec40bb8caa193c05d41018fa20bdc32786a0800f001c08045a5800e4e5202fc00700bd067e003819e8067001c019406f800e01ba039c00700e501ee003807a80d7001c0354065800e0192033c00700cd00ee003803a8473001c11c4189800e06222d1c0070fdd16860038786871b001c1c6459f800e17e21c5c0070715062e003818a8b37001c57e458d800e2bc22bdc00713710b9e00382e68af3001cb4e4577800e17f22b9c0070d5915be003893c8adb001c48d44d3800e134a2b5c007140503fe00380fe8ab7001c6bf40c9800e03222acc0070cf9155600395648a9b001c7354011800e00422a5c0072fc9150600397968a3b001ca804511800e521a285c0072721141e003938c89f7001c9c744f3800e43f2278c007270d13be003899289db001c4c744eb800e2a4a274c007156913960038a7e89bf001c53d44d9800e2a8a26bc0071a35135600389fe89a3001c60d44c5800e2fb2261c007181912ee0038c068973001c58344b7800e29b2259c007187912c60038af4895b001c5db44a9800e)) (q (ReplayFast.packedGroup 6 0x23e20f83db0c8e076c047826f01ce0e5c07489792fc61bac44683d481d3240c08240e7811e09bc074841f2de249ac3b98382811f042407487eb03b600a61de8ad70aa21f44a82861b0262101c00885fb0bd20764a83819b06b20d5c28f95610b2a00a4333875508d2023c073855881d3107c1ed86470fd604dc0ed87b509b20d14236834f025a09bc08a837f071a1e044bc897726e6240c94783a926960ec41d7827d021215449a8839701d206c40bc85cd059a217c57c85af057e09042a38549091649b208ac3db08da0d3c20f8647026e1ed43a78109022a1b2c243814907520eb40ab89032a1e16ba0abc12d04de107c45a89792ede0f341068515066a0e5ca8682a882930f543a786c90d9a04b4137841f11424dcc700897928ea5dbc15483cd066a083208ac46d025a09bc23c834f083e09ec9a5937312f25dbc1e684c9041a1454aa281152c2504b61a7841f0c8e1f1c09b87b50a7e1ea4a2c837f0e9e04b413d934b113a4dccbe889790dd65f8a096c7b50d960f5424389530e9504261ed838305e20e5c20f86470fd604dc0ed842307ee50d433190d0820b00dc1bb826f053a0f6a074c3db006e0a742da826e811303a40448fe503d64892074d1631f7a080c8b640d3836e20ca044c1ef1fbd018e19980630d8a018c09681a480c710a4031403381d200ca031c0d3035e10dc0258089039e2d0c03140d3809606bc21b8089039e1bb4031c1af086e012c04481cf061e076414a8063085610ec63085f50cc63f0403d4089852a018c21b804b2886074c025842b05320c3c14a8063086e510c6308089044e034c149814881a70ab4084940d02922d84082408980960a54031843728860c3c0d98fe30d0e012c21d829500c610dca21830f17720a6c0d98fe3053206bc19e842b1e963ef48418153011220949a3845f076d022604480d32bfe055c8b24299a8860a5403184370876012c7e081d32d8206cc0b7875e844f44f47e681e52129074e18781d2835f0a54031843700960c3c11381af2886074a113c2a5067a10ac26d829500c610dc21d8227061e10dc21d804b076a0abcbbf829905620da47c581df201d0ac67e681df22110abe1da8bb92ff60da418881e51f990a9621d87bc85333f6488c429586660cf4215842300bd01b6265819d08620b42031c42b00c500d61b280350ba201b201ac03506090a4e0b78186851f20043ff840482e705cc051427f805a16a2127c4a30b8d08360e38051260a014a0f3d2b900d60fdc05181e7040b093402841e787ee028c1e2870483af54ec05182132a7d06863fe803882e70374228414fa65e29446354113848a109498e411189ae0e7c1328118820f135c1cf811905ca0e8c494811e806700cc63840e98ffe1ff41cb40e3ad862b8a06ec33d01ba1ffc95c840b0ffa0aa419483e5080e136c1fb839708ba0aecb1088b711124e4c1ea40dda572038c400840b073e101c95c844109ae012c26d83f701ba0ff2071c4412572012c68c840b1706101c26d83f718e2037693a8128818f0e5449f8b04814f15ac61087fd08b9019e157814e80cb4d9caea9415044501861be8066802305cc15b824d002214e43dd401182e6176c032824d0032091403081ab0b6a2c140e28011056e37c420383f700a61eec15880a700d70d2401d806b083200ca04fcdad013e0bf42b740a78eb2136a04fcf83248a480490e90ef20c22e3c91c408d9606184c074406180c206ac032c2b70032028a030d61d0032091414c40198856002a006c479041a186c24084148017002c1228019001a16c458240198016091433185b52c390036126817300a6003415b800b223e012c8f38011209210e490682451ada158ca0e90bf297a20fc41388bf1ee2070c3c88060801b004412684470016108c21c824500960adc0b985db00a6158c14784010b6a198c582800d0a7204ec89f87492aaa14d44b081d70b0e00646d6809702b612c429581e70af500663ab828f054a09dc083824f00320fc481c857d23a5006683c8f3d0032432a006c245001605cc2ed85b5160a198c1268053051e004422384230872012c15b84db00c2070c2c38c370a7626f406382a5056200342d9913f00d614a4002810707620682030c01100161034ab082b702e609342ed84010022118c005840d088e136c12285b5160a198c029843900c24a24af48065054a04442468dfa80cb044c3418b1480c30044126844709b6091458286630872012c15b82e90222038c3b38b14804b33843fe826e801b4ae4174861b25722104174400b813e20a40d68245035205e42118439082e0934008804b056e08f4006800113b6009485590b72192427c8008f371b7e018456482fb0092037440a8ca925de20ec45683910736159c1dc836b12aa216c45a83cf00ca002c04494df040a184c22540659e6e037402480611032209405387e30a761d5c4594025801a027c0d6817302f210e4126801100960adc04691e3208a3cfc8e480dd0526009432485db0802118c90384ab095e4824032920e811b0adc02580110872027c006882905f602348e093a1207a0a541db88a9107609fa046c011087220a400682fb02e60adc0d481ad013e093414f808d076e0e6481b8f5f060e03748b780250c92176c02982b10802475423184af23a102360088439035206b400688a910760234795827f804a) (q (ReplayFast.packedGroup 6 0xeb41e183c5069e5fd4a2a805f004e00cc32b81a5005e030418e953d00ba4baa017c3b3005e171a019d4011452180c1b1401f803e00a600687fd25722c82013c1e10019007eb2b800d002e18242ee88ab000e1ff42a2801f26d25bd41ee8b83014e0d345f087b51475007e1228001004a00343fe80170c1200cc2149455003e05cc5c18be1075a0d4450d8d18803f0ef42038131071e26345bc97b8802f016400f806d002d007e02c8017003e00044288afe803f5fd400bd2b90066009c00b801f0692016401d800d006e16d40bc80bb28420fa40148be08177005c01d801f00b2009c0068349006e33e459085b502f218c409b87b50e3a0d4c45a88b926be4dcc481885d12e20ea410383ad047a1a1c34697bb005216b42a683f48107188c063401f8002595c0128083003e0162041d657010600cc0068001006e2abc5f08c9f170618543d189f105aa3462041c2452cae0164000840b004a064c30d978f2c2602ecbc581d5031e1c0438a84cd0bb204ac05881c105fe00c41368082815322749b9928f12f24c0437897e280b300343fe92b91a1900ee95c803b006e343201dc03b2f02016203cc3bd1f81016607380268077039c00080250aae175430d859127fe510c1c340179816005c1bb40278002009200fc4070c3604c4bc54017800200345fe8525275d000600b9657001a1ff400b80012fea31c2000c01f12d622640008be1001a005c122842928aa05cc1d693ef13f1007e006800117c20fa441a8c9e80030ef4000898d002d0076082827e8003003430987a11706000467c8c21003a31c41a980ad082e09fa00ec00119f2005c212835507e60d02000c01700020f746384001801a2e0c30987a107d627c44b5800d0f4214fc2038001019e308200bc03b006e4ae400f8059003a101c01382ed19f205f40bd8361155e003430987a11842291c09b80e903e60ef46dc811b002e00443ad4027806e4ae400f8059003a05fc686803b001a184c3d0855718425d641de8b830a3e016c01397ba803b00dc95c80790076016400f800d0c261e84610975901d22e0c67c83bd080e016cbdd944b066606ec12681a7037e00746fb8a1280f300ec01b8059003e4ae400686130f42046c61097591706016e20383bd2f76028ca25824d088d00ee01b92b9003e2f841e38349006e4ae40068613003e016403c8d0d06a20fa45578aab0f42519c05688ed1202327c394883500b628e44b6817902f605f437882bd11ce00ec67c9295197e18e431a952127164a94b2784572dca351201dc059053a0dda00fd2b90076007c1bb40a580c6114a00fd2b90ac602940548037003e0fdc95c8037001a184c3d0964b023603a467c84fd085a069c082c06318ad03a614e88f724f102a603680a5a57200ca03cc17f00f20fa41a886e90dce0f4c9b2969880db0fdc036408f880e16a2042c7ad06a21bd201bc7fd001b029401b80850706023c1cb82eb154a003420b808507064c6c3a1842b07410296214800d811e0e5c042838328320e840068037083a1d0c98d8aa505d50036006827f08da50641d0808f010a0e0c12283d905c21bcc13785d5044235f432c8532811f4ae4bfa8037011e02141c183a1014a1d0c98d93d502f233d417540a5883e0f62047c0850706023c01b85410c4e0e84bea83cc811f02141c1800d0c82190c08283a0810b021407483a0810b02140478637006d021605480850bea03a41d0800d0c960f343a0808f006e155c1bb92b512f6239c47882eb2a42121c052899d0baa099a052c2eb04de604c1ea40858152023c052838b08460212052c0e907420034054864b079a1d04047803706ee4ad44bb928f12f6239c1cb841d02122d9416682a90dd21bdc15f8333021602dc17585330b364444196888f1cf2029495284e10c0615cc23397ca821725ec47880e907420034054864b079a1d049c582ea821303a41d0800d0152192c1e68741011e00dc1bb92b512fa20444bc937312f623c43d785a7072e1074175938b016a077c0f883ab075209ec1d681090e2a1c2426780c900c65a5a084c00d0152192c1e6859b01d2023cb2686032a1e1a42054c0e90742023c01b800d0aae02a41e6874106ee1ebc20f92b512f625e447893730212180438a870912660bac2cd91312716490405a81f100c6108c19085a72f31042607483a101520f343a0808f006e0ddc95a897b11e200340cb82eb2a42121c51a861e815303a41d0800d0aae02a41bf808f006e04241cb841d0f0225f442e8977251e25ec9ae88e70eaa4a5c301929502f213241bb82cd0dd21bdc175873307aa042c28d8371016a0314243965f04121b041cc80510625042e175800d0a42505426e936708ee533c1374109a81e0032082cc7f079903a600680e78c9a4f0a047c00d03265c04006864f011e155ca4a83cd05d6148c29983a104760b842149240811f0034b85800d0aae0e843199495079900361ec800d011e5fd401b400d87b6039c1d0839708360bac3c68383011e00dc0748979020a0f34006859b097e09bca0383d4820b240c31787b52fae09bc956848713a503a60c983a1072e106cbb783cd0ca603341229280801b039c1d083db05d60e5c20d808f006e0f34bb7897b12ee23c498c93bf279a0dfc1c185510326186cb0884790a3e27bcaa2810b0019039e0479657006d023e04792b90741) (ReplayFast.packedGroup 6 0x4f540ed801f2646003405c932f021a43448ec91af04a20fc402881dc801b4f540ce81db2646198c040800c803f007c19d804b082e01440b9401f87ee00c420b844f049a092c029810f15ae5fd4126813f04aa4cdca9d81a9035a069c16581590002067499183c3038e1efc008801f114e027a018d7f5264600c49a886648063105c9eb835d0f3654ec99b97f505961d5428a869f0a1e143404e803108ca028c05483c5081d020604982cb01665ac4a4583f7010254ec2f540298eaa099c34f81c10a3100361fb953b27aa06540cc80312fea4c8c33284c709324f5c56b87d300520764006858716aa0bdc2264029806219942638323070200a42c5969e83af00c4b6f828c802b000c2858014837f056c20f839e82b309140ac41a3857a00dc04d823b034610941ef87bb07860f14221810113aa08c20aec15d1fb506860019687036606fc230416781ce0104280803682c707cc157415d8006077c0f2911d265e42f20a3c0ab06a2091a036c06d2ed90366055828508ee0972027c04f134e0ffc0f880d88047008c0a34143853e087201cc8af07721bfc4568f252032224c0a140238072008c7cc81ed2109051e0a389a882b3082cbe293fc82a7180c28b80fe819303244c19160825b076c1ca8667025a051e48281fc825b076c33383951351017e6d6908716ed017602e80f700c610f42148003028e10d497e83c5077a5b040968c612b4207642ba808d00bd04b609680f680bb03dc031843d085224fc001814725fa533c582812d0ad60a3c5c5805d0f6e0162096c5030a1213fc096414788c20bcc0768763078a172460440f780b60142077cf810d1a3d4a066d2c90936059a064c15d02a60564847944320410236a3282fd25d2262a034c0cf063500e601181ef04063e3a00ac62b0711001e06687550ca65504a4a84c9261a0a4c00a855f028e08ca001d2b9000e000c01c840b011900e601c81a101dd00e601c81a1158a2b3c4cc856310a22ba458c82d52882185457640038006102c01c81a1162218240038acf15b60d3c3d18ac5288225b4700898916122b3c58c80690a4e51d2001c03903422c443048999000e2b3c0648ac52882200458c80690006158c16a8ae880070af415684230e02075c00140c9800e023601c8801057a03a403c81572f0605249ce92e90191001e0d0803919560af495c8adb077a2b5c5748b1906a61e7c0038b110c12101c62b80a3082e02b456282a501ee05ea003c1a1257232ac56d8ad715d20d4c203803903422c643cf8ad715d203a41de82bd18ae028c20b8163158a02b4003808c82c70b04152816302f5095e06d8256800f0ef400d80a501463f0400342bf8992584a012c55103610006012800080cb1d5c03241138226000206dc0db0001075e0eb800080d71d5c03542bd867a00020f3c75703cd022e0458000856f0d1c00041bd837a0002109c2130001058e0b1800085675df400040fd81fa000209dc13b00010ac65e6800084af095c000405f8eae017a131c2630001094e1298000809b013400042af867e0002156c5bf00010296052800085535fa400042a594ea0002001c00300010a662978000852b129c00042938eae599213fd7170001029e053800084fb191400040af815e0002137ca2f000109b63ab893284cf0eec000424988220002121c77d0001089e6d8800084434db4000420d922e0002103c66f000108061ce800083e71dc400041eb8a8600020f1d68d0001074e2e2800083831d5ca6841bb8eae36da0d7c67f0001026e04d8000834b16ac000418faed600020bec53900010106020800082f75554000416daa9a00020abd3410001052eb908000829316140004135ac920002098c449000104b63ab94fc823b4d640004115a57e0002085ca15000104262f18000820b251c00040e988ea0002073c6dd0001033e3b68000818f1d2400040bb8e8e000203cc731000101be370800080db0cdc000405b8a62000201bc77b000100ce0d681a7133a004442540299566171c24c8664804b0fdc19e844f014619fc15b87b8803f1f4c02185052a760f7c00b81950f05005e0cc9438801b0f5c03d4007887a00443de4001a572003400b80010c1200ca000c001004a0034003803707d60fa4036806f0262016a003c00d0fb20004012801f03b6005c01480bb00de0fb4036885306ee16cc1a780c700f20f840a58007091a374c6cb40c7801a02ec03783ed00da214c3ed80290002009400f81db002e177406386630296123487740c78fa6153c2ea899d07c23f042b285c702da01443328501030e0934287834a817700045c8802481530acc08e40a7867a0922016c41b01510076016801c8047080401140a5867a315a04dc33d0e1501e6218801e806f00dc638406d806e2e0a030d2bb07a21ba495e405d83b60d7a02cc23d060500ee184809a806700dc02c800119c2007c0ed8017001a00ec03c8fc10baa0ddc26d83ad0b061e8c1a78033049a1f74233896d12ca239c99892a9193e5964247852104860fdc917403b803e076c00b85dd00c200dc0068cf900764eec2d9403b806e007c0ed8017001a00ec0f18c7080b300dc754800c8077000401b8ce1001a1e8c5c88be08053007c3158016804f121c09a8b54803f007c0138028805f02940514027800200341228753004a10a42a780790baa281c7e080a709b6)))) (q (q (ReplayFast.packedGroup 6 0x38041fe871f140e1b3401a839f09ae1e9c355825f06660bf2010c0ff0712000422c840b073e02fc00180610d46072cae7401da572006c00e8557292a4a54325806504550076000871f074658a4342861b0042047a00dd2b907fa2284489801b07ca001c025801d005e153402980570a9e281c01387d100d6035cb2f8412804f153c1f2802f08b2007408c8351075a00041c480ff004e170c11181bb2c51009e55280030f96188c32c93d926aa0e8c3c2878907960f241d480271395018650783c10cb258a202bd2b900360f94003804b003a00bc2a680531226000408f805707121a8c49d86230781015e95c80070096007408c811f0f5215b400d83e5005e153402983fd06a20eb444d806b00ae018494b9629141d01ae95c801b000e012c00e83330a990186000852d0f961c7c05081b7252a0e8c0cf9629097e4a9411183ff11c223a4311864f079623ac00186f92716077c70e405785fa34c412f818506e6046c0e7807b00ca5222029c3c30baa1e64058834305fa0efc3e885570f29012e003892112264ae4000852d07fa08f41228003154a0e24b8e83a30c6a012c2e685d50ada1a42025c0012572001c1fe8913048a000c55283892e3a0e8c25f96290096006c1f2852d28961534029843d00d648f44db81c310dd014e0008fc10f8215b408f84d700871b3455c401ba5720ff40008043023e006c00389130baa3f0450383c500a6000c55285830712093430d875e80a70914214922f0906113a00dd2b907fa010c08f801b02320d4445b889b08160e7ca86841703ce09140b983ad042e135a021c913116e4ae41fe8053080e102c08c839f2a1a4f6c20b817903ce091400380432d220e8cb1494c90446193c1c440538002184447d92b90a5a135c05e927107121014029805700965c741d196292de61b343b040578f4a226c1fe801d005e04641d68351042e01ac1b7839f1b02097c19986cd05fa56843b04053848a0614327826d0e4100ce4738e0109ae4c7cc0986cd0af251c41d1402191ce039426b4007a5720ff422c8353000214b420287b5000e106409b80cb004215b408f85cf053a24044848903251e229448f83a90d220eb411e97bb005e0e7c1f282bb26b5008695c8405000e032c22c83fd0832076c3da83530002006c08c80210b9a00941c480ff154a060418c891106ce466a010d2b90036046420280070196116409b83fd08321ed41a9800100660ea41d680210036046422c83fd0832076c2a881b100225eec1cf950d116e00d60b084d68067006c08c80cb080a116409b841903b61ed444e88a326324a3c42e8907154a54342d68389073e14f42da861b0362102c10d81790bb200440178209030e1edc02880b50ac203cc0464021871203fc0c083670631001e95c84050042000c0c98001000e00ccb09801b074600d41f1857913cd00d6266861b13de11e4240954502561052019c3a3080a047c61684d68043000c000852d25720ff438f838901fe18949e6854512ea244c47880330de20aec1cf80212716518c1d1403389824f3448983fd0f9600cc27384d68067151431284590f6a0ff41a9818d0852023c08c87a709ad008e04885ec8003000401192b905c9008e01988010046000c219810a8067134c0118003006602ac1fb8112806700040118003048a00cc5da8407014900ce0118003048a10a40b9800102962d6c15e83c3078a325409486cd03a6275401b4023803e4ae426980010156008c647800b028e00040058bb50f460fa45fa8c9500622d6cbac94370c0615b445a855103e900c62058031054a556c0b640238002182431580ab02fe002c0118bb507d20182018c2bd0176078c08a840b04de01440d782268053186c2a887d101ce022c3dc40018ffa000200fc3f7085e003400140018ffe1fac00582db00520b8c00f84230001007e16f801f0de622541b080e9057a02ac0188769140e17542a7813d0d9a06bc148841302520b3a018c0ab003e1d0c483862906c21ebc2a281e9034a000c16b878100ae25dc177928f0061007e00f841b015500a63f58029001600cc16d400b857a101c62b808f04ae06bc005950880670a4415e82df00ea00dc36681af01ce0b5c39e80350ed218bc029803280eb0a4415e80810d9a06bc067807502120144bdd802f059e0fdc09480aa810305ec040805b00a21eea040c2cf05be0bbc31980810ed20224afd802f03fe021a044c3e507ee11fc05540878ed20d8415e844f0dca36b420b93e13012068c055408185de18cc1b08a0701360af43e8861f0f721eec02a865d090a57ec1bc81ff04fe01ec04b8537059d01d61b0829105de1d0431982df0d9a06bcaad8045059e014ea3a8129124e02ac93d801f2fc50116205820d2f7500d601b82490d9a061400180df12f63804a3a8033854a0b3a018c2db0156106ca869463059d00a63f584d2804702ac0b28c28802f2b5c13b400d8846003402593d5003e4c8c1fb8017033a06b40d381a9000254ecb25803301460f0c0908271010e14749119057004646b2006c76515ae0032011c36d02e9003600680dd2a764f540ed801f2646515c9eb833921820d7400b819d005219944538023011245cc7f391af13f6510caea804501aa485482c9243053600d2014c2cb0eaa01d419381d7121600a2006c0dd2a764f540ed809906660c349a780eb2182) (q (ReplayFast.packedGroup 6 0x5e0038031002e002e003800a802f005c0368061075a3f0403980a900c75c7400e802e80c3001c15e801700da022c0308a07006e018c039805b2e3a0074028802e80c301d4030834f00ca1b3406689b480c7005c0368a070151005e055808b002e035403183e5011e214405c80790002173c0384017811602ac06a806300c2019404a80d70f9601ac1fb819d1c7653b400b4095800e0af43d38075069e14f429f80790c3621440fa806b116a249415d950d02f24d6c20b96110006031c04a818f0182029a06bc007057a01d43da85990f4e0d3c34a886b12aa54a470088b5112e51d410b86cd075a1f040088451005e105c1fb950d00d5035603a80610f4e0d3c03287270d2a1f242a295291cfa033600f808e800f20043ff801f000d01263cf87a30091021e01d80be80a7023c029808727b6021203dc07b2a1a2b2a065c4b3095a5cbc16140bf80ae0224a1b83f8817b16748288325219502ee15e83c5027600dc3db824d0d0900ce95c8032806b4ae401a400ba572002a05cd2b902a502de95c81be802b4ae400a40b3a57204b2012d2b90049020e95c808281634ae40d840ada57216d2055d2b9022102a695c8106814b4ae409c4073a57201ca051d2b90531028695c8288813f4ae4453409da572341204cd2b90d61024e95c8ca480274ae40094091a57213e2047d2b90a99023695c944e81174ae426b4089a5722e52043d2b918a9021695c8bc881034ae432f407ba572317a03cd2b9023d01d695c845880db4ae4202406ba5720ff2032d2b9073d018e95c838880c34ae408c4057a5722e92029d2b916dd013695c8cf080934ae45ec40479fde1a347e4403b8ffa4ae400f803b07da1cac3d183610f8a200415e8047187e28ac51386350d622fbc6338265009251040c88777143625b44b5896f0d9a12d41d682a30762239c44c8811006e1f041ba80010a42173429a80e50d220344bda8817020651f2024c6150001011e01d800125720aec1a8880107da1cac3d187c50c2a5104056975912da259447892a9008e4f6c0fd80490a4612fc27a96cd090e010460e4049a5722fea01dd2b90092007c02986350f460d840ed80010c2a1ca43fe854d16a21f744b688f100c200ec13d804d00ae4e2c37889231471015e30a87a30e521f744b292a906a202d403181f700ae0f4a031c0b50c2a1ca451c805785722004110404da572185400f80530e521e8c1b087fd0a9a1f744b688e7254a25bc4088965255225ac9b988f116a20d444e085230c6a105c0268a3912ae056c05b81f11a8a1bc40ef83a5104a548434883af08a900ee95c8049003e014c00087290c2a1e8c1b087fd0a9a1f740308b5112ca4aa4998876b16ea1f4401d8417009a28e405a82b910020aca01dc00100c2076c01d805680c3200415e40578c2a1e8c39487dd12da23c418e878f016a13dc0ab403bac520af4063831d0f1e03b401d4053a5721ff45af404da5721ca430a801f0f460d8420b84090ffa2d7c2a692c71472519c37888ed2715012e025827303721182025c1ab038a049a024c80108160d840ed807902da5e0ca4b92e90091010e25e82bd0492063c29080428093031c0364047aa1a07dc9ed403389f6127c180838908f611f416387a90a220212016cbbf057a5eec01792b9080e35b42ed8279029a05bc0168b050cc61a8c048918920c248048de921d01c20da40a1402d977e00bc07484c9005a5c0c2ae87bb01ce12940268069055100b615e848525722efc01783f70bb605bc20397bb1ada09e481683e5082e000c31181670066004c3fe802d006900ce001941d057a2efc01783f7008e101c1f297bb0092000401386150e52059c2ed816f01d2105ca458009081a00dc08b86cd084e0d340194049977e000ca0e82bd005e0fdc023840701760004013861501d2227c0cb811704b6109a023c485177e00bc1fb85db02de101cbdd8d6d04f240b40a683e50002156c0e68049093a04944a08935172e050c14f8369065e16dc4488047107a206423894bc809317cc30181670c46121495c85db02de35b413c902d000203a420b8317062a0024289850f006e1c6421086cd084e0d3401980130ffa00d6009825d04d609a413a96c90b4500ce01381450fba6194078896b01c6313a013c011177e05cc0088bbf004e0fdc0174027806a000c20b8d6d00222efc2e680272572036ca0e97bb005e000424282790bb60f940a6816f205a01240cb819b00961844019404b808203340824049805e0f94bdd800300c601244a08125009615c40e6889e8093000c20b948b062e103408286030067012422c84c509760cc401984d08093032c02483fd092e1254571834f09c50126283823909e2012421f82c501ea1012024c7cb0a7e50bc4e287a9051500b6024849309d2135425b802d2861012e5cb89351282127423b8471053e13ac4594035882e2efc2e697d50ca652540c984252dce000429e8603004e002c3dd86cd01ce05ac141828709ae0a14145803389e2138a013c7ff000d00160028c0905e622cc25784b5249500863f092e4803b132432582288037192c49f4007800e000495c801b003a1754010401d80364ae4000801d000e09342c180218066047a00ec01b11ce4ae4000852d07fa1c7c003944b003a0e2407f84c12f6e13740508467004200bc1e280270d4612840ea40278232) (ReplayFast.packedGroup 6 0x440058015000a00bc0a480f703fe54b401d87fd1b5a0fe2002c0070006180c00882bd037207340258c0905e61224b2d87ed01ee0a8406480048037001c00b85d50022006c3db801d885203f200dc007012203a421397f50032005400b85870c36175400885d9057a002c01b87bb03fe0f0c0288379008a003c02d8237012610d40144019802e175430d8385003a020200bc007001603a415e827d002e0914bfa801b012200645f3813d009a072c22780230cb208b41274023800e002c07480912fea2f9c13e84730046128a00cc01b002e09140128223004600640d9965b12e500a601380968033001c00b8245004a088c00d80232936006404997f503b6158c0058015009a14d4a04955b01da08dc0148435015e073c10f8027017900a6122802f03721204aa182328047001c15e820100450096003801b01220af400b8245003202040128029009a04bc0e480c3027500a600397f5001603a409e4025800e0914103805b039604c40288177045a03f200dc007002e091400c83c10d0a006c02694010f721ef4040806f0485006e0038017048a00641e086852fea002c074801b0102153c09e401b800e016c2a9812f0261006630d93ff2a16084200bc0170036009200bc007002e001c00c8091000603a415e802300fe1784014822327d60e142e3850f2cbe03ec069804e8053001c074807f0bc20344301800304fa158c076805b01e64fac04f80ef11de01645dd81a10096011c8b6908f15824082013c7fd011d008e02887bc8033001c01383c10d0a4fac1c2805b0b05005e125824d026100560038019002a03a40148003002e007c2cf8743263600045bd878d154a14f424b85d504c63f045038ae3078a1b341304019800e002c00c80290006005c18084c3083e007c23e8031054e100c1634015801600640148033003e000c00b859f0046005424a823504d5008e00b859f098a08d41404015802e000c2cf874326360054379825d02fe008a019c0070016006401480150006005c26f84e50602130c00f847d00620a9c16385a101ea5b24019846f28a604741c94029800e007412282bd018e10a422883c500e65d2429a813a803b001c0de4019803a006400dc00700365e0430d82631f821754477810103050066003801d10a20af400c80170f8e002c18583310062125431782f908360aec01a8029095a35a417a80010e82057a01ac007002e106c49f97d7057e059c001817905ea1114166401d8032005c00e803509e6005c005826b05ce0c2c25683310e822bec00197f5092a106cbf1897904320a2a01ac007003a0064000800b006a09ac14580030c22010c0c24035802e002c198826b095a0a2c3e69452804f092c12680070261007600382bd004e5c7400e92950c96018c227885500ba05c401b40278032000400b800b066209ac173830b0516062424280270c5e49c492788f50ca623fc14e80028033007c00b806b000601942cf801909aa1314b9781f902a9006600380170006167c31b82bd05a60d8400c88b512f25434a29878101962b8c0e389e902ce039c020828504f217040a780370fda01da00cc0170006167c31b801912ee4a3ca86800712064dcc44c88d3069e005c3d780030b3e0b4c3e3828504ca00fca3a928d0d9a00d40368497269609ec038810515c501c636683ad0f82173400b87af07321aec2d7849700db281c06c4035800e0a143d38491002e1ebc1a7978d06c20e9c68f837304f6125c2b48105140e00d200cc00726e622641a780170f5e000c2cf863705a60d843c08019074e09ec08284a9042e0a0a00cc0070006005c31b859f0f02514c3d7889911a60d3c3e383ad07620ebc00c806d0f4e099401f9475251a0dd425a856902061b64a9a812280db001c12982828033001c169836107ca0f9c2548213005e12cc09a971d003101ae0038065037a001cbfa82bd002e1f1c000872d00d61d0431984bf00da105c063807111da238c03997490a0e029c943818f05760844142981304b901ce00382bd01ce010401b87ed03a501c6003938b2a4202d4243804103d501b60038523097e005c31987410e5a5fd415e87c708d613143d797e311e625ec05a88f12a42121c0208ae32d9a0ae4214822080d7001c00b845b2fea12cc20d950d116a22641f3834f048a10a414b89ed01f90196003806d0326019415e806b00e201cc1628b7700ea09a442897d7042200041618029097a063c2918141055501d616285cf0a7e056c1a780170f8e60440004073800e0614b8397810c060004134804316ed01c600b86330c5e0b0c94a82c480db01940038017000618dc15e806b02b601b41558041090e000403882c30e820544a294071800e00045bb80412cbe000c08e81670aee24fc0a790db08ee09a2036c15b069e000c05b80170c6e1f1c34b878112f225dc47c9373251e01b4000855516ee255429e801f056a01c42bb82c5075249c41d68269016202b40088179005e0f94107407196ee000400b878112ee4a3c4bc937312f638041a787d110da4a54031864b04d212140bc819706f651e423b905b06da083a036c017000618dc05b878112f24dcc4bd88f111ce0b0c000815b002e4efc162886d04d2604c5bb406b800e00c2032c007002e1ebc018815a809b164c0488596807b005c026803d0109018600383c10d0a0e1406785f70429))) (q (ReplayFast.packedGroup 5 0xc400f803b0ffa022402b975907f100360038017002a00241e280010c2a00c40f0801f018e0f0c002800b057a113c03982b107ca003ca4587f312ca4aa400c800d000603040be809b063e54fc015813300220f0411281d080230054000861503c21fcc4b281450f8a00443fe80990026029404e803d014250f200cc0c500a1005e10280088023001c0c781850d45003e02a8bbe8013001c0048005057a003c125824d035e06b409d87c103165872007c007002a00c40f080c70012180c002800b005e03f41f284290fe6000c4b292a9001a1a8c031802d0f8235040b1400d800e00c400f800b002a1ff40434009800e00243dd81af07820014017890f02de05a40a6805500165eec037827900ce03f407482bd002a10a40018069005a3f742308273007606d43438613007100260038005057a0024020813501ce059c2dc92b1006d00260038623000a002c15e8015001200dc3e085210b9a003c02a802f047a0914001800d0062078400086150d22247440780270fe5003e0038009000a1f04b0e80fd0852001c0074009800e002c07481af005e0fdc0048011094a35dc9d54011800e06bc5b1802e8013001c0d7802f16c6001c0d780fd000a00242148007019e0e149f080a3099200b40308485059203e410a4009800e06bc07e80050d0a0024007c02d27c1002600381af003900160038009002e1754008801d000e00640048005002e175400885d9057a0f0c3db80bb00a210d4007818f00b608dc10880808033001c00497f5000a005c2ea8011057a002c0748015089e00bc3db80bb00a207fc04d818f056e016c0ec81d500020844049858b0b0208bc046861500bd00260038005002e175400885d901d20af400a80030a0a006401b800909960fdc1c2802f0f2e0f0c4ea4009800e006c15e8019006e005c0748505000600142ea8011002a002401780010786014430a800f00b64f84139401b800e0af400c8037002e03a428280030baa004422883c300a2003c02d80b28013001c20583e5057a006401b85210136005c2ea808301d214140018005002217340058015082e10d40f080010c2a1ff402480990fba25ac4b2896f26e64aa440880bf010e1a44120823f003601f4004817905665acc0ae805304f64d2c972401b927e332c1fd807a8033001c00b80e90a0a000c00285d50bb2002c00a80c702c6000401d87fd27c2185404482d90109001600380170baa00442ec80e9057a180c04880190036000c2828083000a01bc07387b7084e05f401780fd0192096406881b900960bcc1ad80690041001600382bd031e00dc00c80170b0e16242ea801b01062cbc07485050006) (q (ReplayFast.packedGroup 1 0x4001820700b61e645df4003800e00240008019078a031c00282bd017600dc14a86a30c96058a000c007001a10a40018015000218540058005028a) (ReplayFast.packedGroup 0 0x3800500120f0c00b800d086a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37863 : (runProg 6 (evenMask 217) (s37863,get4 s37863 0) p37863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h100 h102 h112 h114 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u48 Z3278 48) 64),Z7043,(R u1 Z4 1)⟩,⟨Z724,(R Z4364 u91 91),Z7682,Z724⟩,⟨(R u78 Z1534 78),(R Z5472 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2347,Z6296,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z169 68),Z3505,Z7191,(R u68 Z169 68)⟩,⟨(R Z940 u23 23),Z4644,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5668 u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u48 Z2467 48),Z6466,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z392 1),Z3718,Z7302,(R u1 Z392 1)⟩,⟨Z1125,Z5019,Z1125,Z1125⟩,⟨Z2008,(R Z5826 u114 114),Z2008,Z2008⟩,⟨(R u117 Z2740 117),Z6656,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z618,Z3959,Z7476,Z618⟩,⟨Z1325,Z5188,Z1325,Z1325⟩,⟨Z2166,Z6094,Z2166,Z2166⟩,⟨(R u57 Z2918 57),Z6875,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,Z7079,(R u65 Z26 65)⟩,⟨Z744,Z4414,Z7735,Z744⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5505 u91 91),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6328,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨Z228,Z3577,Z7220,Z228⟩,⟨(R u4 Z989 4),Z4708,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1813 u100 100),(R Z5707 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6518,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z461 u14 14),Z3761,Z7359,(R Z461 u14 14)⟩,⟨(R u87 Z1178 87),Z5053,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6719,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z639,Z4128,Z7522,Z639⟩,⟨Z1359,Z5336,Z1359,Z1359⟩,⟨Z2196,Z6150,Z2196,Z2196⟩,⟨(R u57 Z2952 57),Z6913,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3418,Z7115,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u48 Z767 48),(R Z4510 u102 102),Z7784,(R u48 Z767 48)⟩,⟨(R u96 Z1643 96),Z5543,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2416,Z6368,Z2416,Z2416⟩⟩,⟨⟨(R u87 Z315 87),Z3611,Z7249,(R u87 Z315 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4913,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1879 53),Z5752,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6553,Z2639,Z2639⟩⟩,⟨⟨Z532,Z3801,Z7403,Z532⟩,⟨(R u96 Z1219 96),(R Z5101 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2089 57),Z5996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2820 53),Z6773,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z692 78),Z4185,Z7568,(R u78 Z692 78)⟩,⟨(R u124 Z1436 124),Z5380,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2233,Z6196,Z2233,Z2233⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6938,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3469,Z7167,(R u4 Z151 4)⟩,⟨Z873,Z4585,Z7838,Z873⟩,⟨(R u65 Z1698 65),(R Z5572 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u112 112),Z6418,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3671,Z7275,(R u4 Z351 4)⟩,⟨Z1098,(R Z4973 u114 114),Z1098,Z1098⟩,⟨Z1947,Z5785,Z1947,Z1947⟩,⟨(R u124 Z2710 124),Z6606,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3866,Z7441,(R u4 Z566 4)⟩,⟨Z1288,Z5148,Z1288,Z1288⟩,⟨Z2131,Z6044,Z2131,Z2131⟩,⟨(R u64 Z2876 64),Z6815,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z708,Z4308,Z7627,Z708⟩,⟨Z1498,Z5414,Z1498,Z1498⟩,⟨Z2299,Z6246,Z2299,Z2299⟩,⟨(R (R Z3205 u122 122) u128 128),Z6996,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3323,Z7050,(R u1 Z10 1)⟩,⟨Z731,Z4380,Z7691,Z731⟩,⟨(R u96 Z1539 96),(R Z5480 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u48 Z2351 48),Z6306,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3531,Z7196,(R u1 Z176 1)⟩,⟨(R u87 Z950 87),(R Z4676 u114 114),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1770,(R Z5679 u102 102),Z1770,Z1770⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6478,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3724,Z7310,(R u65 Z418 65)⟩,⟨(R u87 Z1158 87),Z5028,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2013,Z5831,Z2013,Z2013⟩,⟨(R u117 Z2744 117),Z6664,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z622 u14 14),Z4092,Z7483,(R Z622 u14 14)⟩,⟨(R Z1337 u122 122),(R (R Z5315 u91 91) u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2175,Z6114,Z2175,Z2175⟩,⟨(R u57 Z2926 57),Z6886,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,Z7085,(R u65 Z30 65)⟩,⟨Z748,Z4418,Z7746,Z748⟩,⟨(R u96 (R u87 Z1587 87) 96),(R Z5524 u102 102),(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨(R u48 Z2404 48),Z6336,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z251,Z3582,Z7227,Z251⟩,⟨(R u68 Z1004 68),Z4716,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z5723,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,Z6534,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z472 78),Z3778,Z7374,(R u78 Z472 78)⟩,⟨Z1182,Z5077,Z1182,Z1182⟩,⟨(R u48 Z2041 48),Z5958,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4150,Z7528,(R u78 Z680 78)⟩,⟨Z1364,(R Z5353 u102 102),Z1364,Z1364⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z6920,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3425,Z7125,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z792 96),Z4546,Z7799,(R u96 Z792 96)⟩,⟨(R u96 Z1653 96),Z5549,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2421,Z6378,Z2421,Z2421⟩⟩,⟨⟨Z322,Z3632,Z7253,Z322⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4940 u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1911 117),Z5760,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2661 u123 123),Z6560,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z544 u91 91),Z3808,Z7411,(R Z544 u91 91)⟩,⟨(R u96 Z1226 96),Z5107,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2099 57),Z6006,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6781,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4254 u91 91),Z7578,(R u78 Z696 78)⟩,⟨Z1450,Z5389,Z1450,Z1450⟩,⟨(R Z2240 u123 123),Z6212,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6943,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3477,Z7176,(R u4 Z155 4)⟩,⟨Z887,Z4592,Z887,Z887⟩,⟨Z1714,Z5577,Z1714,Z1714⟩,⟨(R u48 Z2455 48),Z6434,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3677,Z7281,(R u68 Z365 68)⟩,⟨Z1108,Z4978,Z1108,Z1108⟩,⟨Z1977,Z5795,Z1977,Z1977⟩,⟨(R u53 Z2725 53),Z6616,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3875,Z7448,(R u68 Z581 68)⟩,⟨Z1302,Z5156,Z1302,Z1302⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨Z2882,Z6825,Z2882,Z2882⟩⟩,⟨⟨Z712,(R (R Z4322 u91 91) u102 102),Z7641,Z712⟩,⟨Z1507,(R (R Z5425 u91 91) u114 114),Z1507,Z1507⟩,⟨Z2316,Z6258,Z2316,Z2316⟩,⟨(R Z3209 u122 122),Z7010,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z7061,(R u1 Z15 1)⟩,⟨Z736,Z4392,Z7699,Z736⟩,⟨(R u78 Z1543 78),(R (R Z5494 u91 91) u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2359 48),Z6312,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3547,Z7200,(R u65 Z202 65)⟩,⟨(R u4 Z973 4),(R Z4686 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R (R Z5694 u102 102) u114 114),Z1788,Z1788⟩,⟨(R u48 Z2476 48),Z6486,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u65 Z427 65),Z3737,Z7337,(R u65 Z427 65)⟩,⟨(R u87 Z1165 87),Z5035,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2022,(R Z5853 u114 114),Z2022,Z2022⟩,⟨(R u117 Z2749 117),Z6678,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4114,Z7501,(R u78 Z628 78)⟩,⟨Z1343,(R Z5323 u91 91),Z1343,Z1343⟩,⟨(R Z2185 u122 122),Z6129,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2939 121),Z6903,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,Z7091,(R u65 Z34 65)⟩,⟨Z752,(R Z4476 u102 102),Z7756,Z752⟩,⟨(R u87 Z1594 87),(R Z5530 u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u48 Z2408 48),Z6350,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3589,Z7234,(R u78 Z268 78)⟩,⟨(R u68 Z1012 68),Z4720,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z5731,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,Z6541,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z485 78),Z3784,Z7385,(R u78 Z485 78)⟩,⟨(R Z1208 u32 32),(R Z5082 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2066,Z5972,Z2066,Z2066⟩,⟨(R u117 Z2783 117),Z6745,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4166 u114 114),Z7540,(R u78 Z684 78)⟩,⟨Z1397,(R Z5359 u102 102),Z1397,Z1397⟩,⟨Z2215,Z6176,Z2215,Z2215⟩,⟨(R u57 Z3013 57),Z6924,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3441,Z7134,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u1 Z814 1),Z4560,Z7812,(R u1 Z814 1)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5554,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2441,Z6386,Z2441,Z2441⟩⟩,⟨⟨Z334,Z3639,Z7262,Z334⟩,⟨(R u117 Z1069 117),(R Z4952 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,Z5767,Z1931,Z1931⟩,⟨Z2669,Z6578,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z551 4),Z3833,Z7426,(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),Z5114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z6016,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2846 117),Z6789,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z700 78),Z4274,Z7590,(R u78 Z700 78)⟩,⟨Z1471,Z5396,Z1471,Z1471⟩,⟨(R u48 Z2253 48),Z6220,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6956,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3489,Z7180,(R u68 Z159 68)⟩,⟨Z911,Z4618,Z911,Z911⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R u48 Z2459 48),Z6442,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3684,Z7288,(R u68 Z372 68)⟩,⟨Z1116,Z5004,Z1116,Z1116⟩,⟨Z1995,(R Z5806 u114 114),Z1995,Z1995⟩,⟨(R u53 Z2729 53),Z6630,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3879,Z7456,(R u68 Z589 68)⟩,⟨Z1311,Z5168,Z1311,Z1311⟩,⟨Z2154,Z6074,Z2154,Z2154⟩,⟨Z2904,Z6836,Z2904,Z2904⟩⟩,⟨⟨Z716,(R Z4338 u91 91),Z7650,Z716⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5450 u91 91) u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2321,Z6270,Z2321,Z2321⟩,⟨Z3237,Z7031,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z7070,(R u65 Z21 65)⟩,⟨Z740,Z4406,Z7719,Z740⟩,⟨Z1565,(R Z5499 u91 91),Z1565,Z1565⟩,⟨Z2380,Z6320,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z212 65),Z3566,Z7209,(R u65 Z212 65)⟩,⟨(R u4 Z982 4),(R Z4692 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,(R Z5700 u102 102),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6498,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z436,Z3756,Z7343,Z436⟩,⟨(R u87 Z1174 87),(R Z5046 u114 114),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2026,(R Z5859 u114 114),Z2026,Z2026⟩,⟨Z2753,Z6692,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z633 78),Z4119,Z7509,(R u78 Z633 78)⟩,⟨Z1349,Z5329,Z1349,Z1349⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z6908,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3412,Z7104,(R u4 (R u1 Z39 1) 4)⟩,⟨Z756,(R Z4506 u102 102),Z7763,Z756⟩,⟨(R u96 Z1635 96),Z5537,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2412,Z6362,Z2412,Z2412⟩⟩,⟨⟨(R Z302 u23 23),Z3595,Z7239,(R Z302 u23 23)⟩,⟨Z1023,Z4905,Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R Z5742 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2622,Z6548,Z2622,Z2622⟩⟩,⟨⟨Z514,Z3794,Z7399,Z514⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5088 u91 91),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5986,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u53 Z2808 53),Z6757,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z688 78),Z4181,Z7554,(R u78 Z688 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5372,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2220,Z6189,Z2220,Z2220⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6934,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3462,Z7142,(R u4 Z145 4)⟩,⟨(R u65 Z851 65),Z4574,Z7827,(R u65 Z851 65)⟩,⟨Z1680,Z5561,Z1680,Z1680⟩,⟨Z2445,Z6406,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z341 4),Z3645,Z7268,(R u4 Z341 4)⟩,⟨Z1087,(R Z4964 u91 91),Z1087,Z1087⟩,⟨Z1939,Z5779,Z1939,Z1939⟩,⟨(R Z2691 u60 60),Z6590,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z560 4),Z3840,Z7432,(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),(R Z5136 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6030,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2864 64),Z6798,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4292 u114 114),Z7602,(R u78 Z704 78)⟩,⟨Z1485,(R Z5407 u114 114),Z1485,Z1485⟩,⟨(R u124 Z2284 124),Z6226,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 Z3171 64),Z6982,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3498,Z7185,(R u68 Z164 68)⟩,⟨(R Z916 u114 114),Z4636,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1734,(R Z5661 u102 102),Z1734,Z1734⟩,⟨(R u48 Z2463 48),Z6456,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u68 Z379 68),Z3710,Z7297,(R u68 Z379 68)⟩,⟨Z1121,Z5012,Z1121,Z1121⟩,⟨Z2003,Z5813,Z2003,Z2003⟩,⟨(R u53 Z2736 53),Z6642,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z599,Z3883,Z7464,Z599⟩,⟨Z1316,(R Z5181 u114 114),Z1316,Z1316⟩,⟨Z2161,Z6086,Z2161,Z2161⟩,⟨(R Z2909 u128 128),Z6852,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z720,(R Z4355 u91 91),Z7664,Z720⟩,⟨(R u96 Z1530 96),(R Z5462 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨(R Z3263 u123 123),Z7038,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z7046,(R u1 Z6 1)⟩,⟨Z725,(R Z4366 u91 91),Z7683,Z725⟩,⟨Z1535,(R Z5476 u91 91),Z1535,Z1535⟩,⟨Z2348,Z6298,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z171 68),Z3506,Z7192,(R u68 Z171 68)⟩,⟨Z941,Z4646,Z941,Z941⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5670 u102 102),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6470,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3719,Z7303,(R u1 Z396 1)⟩,⟨Z1126,Z5020,Z1126,Z1126⟩,⟨Z2010,(R Z5827 u114 114),Z2010,Z2010⟩,⟨(R u117 Z2741 117),Z6658,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z619,Z4052,Z7477,Z619⟩,⟨Z1328,Z5189,Z1328,Z1328⟩,⟨Z2169,Z6102,Z2169,Z2169⟩,⟨(R u57 Z2920 57),Z6878,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,Z7080,(R u65 Z27 65)⟩,⟨Z745,Z4415,Z7737,Z745⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5508 u91 91),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2401,Z6330,Z2401,Z2401⟩⟩,⟨⟨Z244,Z3578,Z7221,Z244⟩,⟨(R u4 Z990 4),Z4713,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1814 u100 100),Z5715,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2572,Z6520,Z2572,Z2572⟩⟩,⟨⟨(R Z462 u14 14),Z3762,Z7371,(R Z462 u14 14)⟩,⟨(R u87 Z1179 87),Z5056,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u48 Z2032 48),Z5871,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2758 53),Z6731,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z641,(R Z4130 u91 91),Z7523,Z641⟩,⟨Z1361,Z5338,Z1361,Z1361⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z6914,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z88,Z3420,Z7116,Z88⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4511 u102 102),Z7788,(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1644 96),(R Z5545 u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2417,Z6370,Z2417,Z2417⟩⟩,⟨⟨Z316,Z3613,Z7250,Z316⟩,⟨(R u117 Z1056 117),Z4919,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5753,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2645,Z6554,Z2645,Z2645⟩⟩,⟨⟨(R Z540 u91 91),Z3803,Z7405,(R Z540 u91 91)⟩,⟨(R u96 Z1222 96),(R Z5103 u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2091 57),Z5998,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2833 117),Z6775,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4186,Z7572,(R u78 Z693 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5381,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R Z2236 u123 123),Z6202,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3105,Z6940,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,Z7170,(R u4 Z152 4)⟩,⟨Z879,Z4586,Z7840,Z879⟩,⟨(R u65 Z1700 65),(R Z5573 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u112 112),Z6422,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3672,Z7278,(R u4 Z352 4)⟩,⟨Z1101,Z4974,Z1101,Z1101⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨(R (R Z2715 u100 100) u114 114),Z6610,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u68 Z574 68),Z3868,Z7444,(R u68 Z574 68)⟩,⟨Z1299,Z5149,Z1299,Z1299⟩,⟨Z2136,Z6046,Z2136,Z2136⟩,⟨(R u64 Z2877 64),Z6820,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z709,Z4310,Z7633,Z709⟩,⟨Z1499,Z5417,Z1499,Z1499⟩,⟨Z2302,Z6250,Z2302,Z2302⟩,⟨(R (R Z3206 u122 122) u128 128),Z6997,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z7053,(R u1 Z12 1)⟩,⟨Z732,Z4382,Z7693,Z732⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5484 u91 91),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2353,Z6308,Z2353,Z2353⟩⟩,⟨⟨(R u1 Z180 1),Z3534,Z7197,(R u1 Z180 1)⟩,⟨(R u87 Z956 87),(R Z4678 u114 114),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1773,(R Z5683 u102 102),Z1773,Z1773⟩,⟨(R u48 Z2472 48),Z6480,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u65 Z421 65),Z3726,Z7312,(R u65 Z421 65)⟩,⟨(R u87 Z1160 87),(R Z5030 u114 114),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2016,Z5833,Z2016,Z2016⟩,⟨(R u117 Z2745 117),Z6666,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z623 u14 14),Z4106,Z7484,(R Z623 u14 14)⟩,⟨(R Z1338 u122 122),(R Z5317 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨(R u57 Z2927 57),Z6891,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,Z7086,(R u65 Z31 65)⟩,⟨Z749,Z4419,Z7749,Z749⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z5526 u102 102) u114 114),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u48 Z2405 48),Z6338,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3583,Z7228,(R Z254 u14 14)⟩,⟨(R u68 Z1006 68),Z4717,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z5724,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,Z6537,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z473 78),Z3780,Z7377,(R u78 Z473 78)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5078,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2042,Z5962,Z2042,Z2042⟩,⟨(R u53 Z2762 53),Z6738,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4154,Z7531,(R u78 Z681 78)⟩,⟨Z1367,(R Z5354 u102 102),Z1367,Z1367⟩,⟨Z2210,Z6162,Z2210,Z2210⟩,⟨(R u57 Z3010 57),Z6921,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3427,Z7130,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4548,Z7800,(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5550,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2438,Z6380,Z2438,Z2438⟩⟩,⟨⟨(R u87 Z323 87),Z3633,Z7254,(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4944,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1913 117),(R Z5762 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2665 u123 123),Z6561,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z545 u91 91),Z3823,Z7417,(R Z545 u91 91)⟩,⟨(R u96 Z1228 96),(R Z5109 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2843 117),Z6783,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z697 78),Z4258,Z7582,(R u78 Z697 78)⟩,⟨Z1455,(R Z5391 u114 114),Z1455,Z1455⟩,⟨(R Z2241 u123 123),Z6213,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6944,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3481,Z7177,(R u4 Z156 4)⟩,⟨Z888,Z4614,Z888,Z888⟩,⟨Z1717,Z5579,Z1717,Z1717⟩,⟨(R u48 Z2456 48),Z6436,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3680,Z7283,(R u68 Z366 68)⟩,⟨Z1110,(R Z5000 u102 102),Z1110,Z1110⟩,⟨Z1982,(R Z5802 u114 114),Z1982,Z1982⟩,⟨(R u53 Z2726 53),Z6618,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3876,Z7449,(R u68 Z583 68)⟩,⟨Z1304,Z5157,Z1304,Z1304⟩,⟨Z2147,Z6061,Z2147,Z2147⟩,⟨Z2891,Z6826,Z2891,Z2891⟩⟩,⟨⟨Z713,(R (R Z4324 u91 91) u102 102),Z7643,Z713⟩,⟨Z1509,(R Z5427 u91 91),Z1509,Z1509⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3341,Z7062,(R u1 Z16 1)⟩,⟨Z737,(R Z4397 u114 114),Z7701,Z737⟩,⟨(R u78 Z1545 78),(R (R Z5495 u91 91) u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2360 48),Z6314,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3548,Z7204,(R u65 Z206 65)⟩,⟨(R u4 Z976 4),(R Z4687 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R (R Z5696 u102 102) u114 114),Z1789,Z1789⟩,⟨Z2507,Z6493,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z428 65),Z3738,Z7339,(R u65 Z428 65)⟩,⟨(R u87 Z1167 87),(R Z5042 u114 114),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2023,(R Z5855 u114 114),Z2023,Z2023⟩,⟨(R u117 Z2750 117),Z6680,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4115,Z7502,(R u78 Z629 78)⟩,⟨Z1346,(R Z5325 u91 91),Z1346,Z1346⟩,⟨(R Z2186 u122 122),Z6130,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2940 121),Z6905,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3386,Z7092,(R u4 (R u1 Z36 1) 4)⟩,⟨Z753,(R Z4484 u102 102),Z7757,Z753⟩,⟨(R u87 Z1599 87),(R Z5531 u102 102),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u48 Z2409 48),Z6354,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z277 u102 102),Z3591,Z7235,(R Z277 u102 102)⟩,⟨(R u68 Z1013 68),Z4730,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5738 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2618,Z6542,Z2618,Z2618⟩⟩,⟨⟨Z490,Z3787,Z7386,Z490⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5084,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5974,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u117 Z2788 117),Z6752,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4170,Z7542,(R u78 Z685 78)⟩,⟨(R Z1415 u32 32),(R Z5361 u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2216,Z6178,Z2216,Z2216⟩,⟨(R u57 Z3014 57),Z6926,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3443,Z7135,(R u68 (R u65 Z118 65) 68)⟩,⟨Z833,(R Z4566 u114 114),Z7813,Z833⟩,⟨(R (R u96 Z1658 96) u128 128),Z5557,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2442,Z6388,Z2442,Z2442⟩⟩,⟨⟨(R u4 Z335 4),Z3641,Z7263,(R u4 Z335 4)⟩,⟨Z1076,(R Z4958 u91 91),Z1076,Z1076⟩,⟨Z1933,(R Z5775 u114 114),Z1933,Z1933⟩,⟨Z2678,Z6580,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z554 4),Z3835,Z7428,(R u4 Z554 4)⟩,⟨(R u57 Z1248 57),(R Z5128 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6790,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z701 78),Z4276,Z7594,(R u78 Z701 78)⟩,⟨Z1472,(R Z5403 u114 114),Z1472,Z1472⟩,⟨(R Z2266 u60 60),Z6221,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6976,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3491,Z7181,(R u68 Z160 68)⟩,⟨(R Z913 u114 114),Z4620,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1724,Z5586,Z1724,Z1724⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6450,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3686,Z7290,(R u68 Z373 68)⟩,⟨Z1117,Z5007,Z1117,Z1117⟩,⟨Z1998,Z5809,Z1998,Z1998⟩,⟨(R u53 Z2731 53),Z6634,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3880,Z7458,(R u68 Z590 68)⟩,⟨Z1312,Z5170,Z1312,Z1312⟩,⟨Z2157,Z6078,Z2157,Z2157⟩,⟨(R Z2906 u128 128),Z6839,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z717,(R (R Z4346 u91 91) u114 114),Z7656,Z717⟩,⟨(R u96 Z1527 96),(R (R Z5452 u91 91) u102 102),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2322,Z6272,Z2322,Z2322⟩,⟨(R (R Z3258 u123 123) u128 128),Z7032,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z7071,(R u65 Z22 65)⟩,⟨Z741,Z4407,Z7720,Z741⟩,⟨Z1566,(R Z5501 u91 91),Z1566,Z1566⟩,⟨(R u78 Z2381 78),Z6322,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u65 Z214 65),Z3568,Z7212,(R u65 Z214 65)⟩,⟨(R u4 Z984 4),Z4702,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,(R Z5701 u102 102),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6502,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z440,Z3758,Z7347,Z440⟩,⟨(R u87 Z1175 87),Z5049,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2027,(R Z5862 u114 114),Z2027,Z2027⟩,⟨(R u53 Z2754 53),Z6694,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4120,Z7512,(R u78 Z634 78)⟩,⟨Z1350,Z5330,Z1350,Z1350⟩,⟨Z2190,Z6142,Z2190,Z2190⟩,⟨(R u121 Z2944 121),Z6909,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3413,Z7107,(R u68 (R u65 Z62 65) 68)⟩,⟨Z757,(R Z4507 u102 102),Z7766,Z757⟩,⟨(R u96 Z1637 96),Z5538,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,Z6363,Z2413,Z2413⟩⟩,⟨⟨Z303,Z3596,Z7242,Z303⟩,⟨(R u53 Z1032 53),(R Z4906 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z5745,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z6549,Z2623,Z2623⟩⟩,⟨⟨Z515,Z3795,Z7400,Z515⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5092 u91 91),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5989,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u53 Z2809 53),Z6758,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4182,Z7558,(R u78 Z689 78)⟩,⟨(R u96 Z1431 96),Z5374,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2222,Z6193,Z2222,Z2222⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z6935,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3463,Z7149,(R u4 Z146 4)⟩,⟨(R u65 Z854 65),Z4576,Z7833,(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z6409,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z345 4),Z3647,Z7269,(R u4 Z345 4)⟩,⟨Z1088,(R Z4965 u91 91),Z1088,Z1088⟩,⟨Z1942,Z5781,Z1942,Z1942⟩,⟨(R Z2692 u60 60),Z6592,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z561 4),Z3841,Z7434,(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),(R Z5137 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6034,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z6800,Z2865,Z2865⟩⟩,⟨⟨Z705,Z4298,Z7608,Z705⟩,⟨Z1495,Z5410,Z1495,Z1495⟩,⟨(R (R Z2290 u100 100) u112 112),Z6234,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R u64 Z3174 64),Z6988,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3500,Z7186,(R u68 Z165 68)⟩,⟨Z917,Z4641,Z917,Z917⟩,⟨Z1735,(R Z5662 u102 102),Z1735,Z1735⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6458,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z384,Z3712,Z7298,Z384⟩,⟨Z1122,Z5013,Z1122,Z1122⟩,⟨Z2004,Z5816,Z2004,Z2004⟩,⟨(R u117 Z2737 117),Z6644,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z611,Z3884,Z7470,Z611⟩,⟨Z1317,(R Z5182 u114 114),Z1317,Z1317⟩,⟨Z2162,Z6088,Z2162,Z2162⟩,⟨(R Z2910 u128 128),Z6853,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z721,(R Z4356 u91 91),Z7674,Z721⟩,⟨Z1531,(R Z5463 u91 91),Z1531,Z1531⟩,⟨Z2344,Z6284,Z2344,Z2344⟩,⟨(R u64 Z3266 64),Z7040,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z7047,(R u1 Z8 1)⟩,⟨Z726,(R Z4368 u91 91),Z7685,Z726⟩,⟨(R u78 Z1536 78),(R Z5477 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2349 48),Z6302,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3527,Z7193,(R (R u68 Z174 68) u100 100)⟩,⟨(R Z942 u23 23),Z4648,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5671 u102 102),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u48 Z2469 48),Z6474,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u1 Z398 1),Z3721,Z7304,(R u1 Z398 1)⟩,⟨Z1127,Z5021,Z1127,Z1127⟩,⟨Z2011,Z5828,Z2011,Z2011⟩,⟨(R u117 Z2742 117),Z6660,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4068,Z7479,(R Z620 u14 14)⟩,⟨Z1331,Z5192,Z1331,Z1331⟩,⟨Z2171,Z6106,Z2171,Z2171⟩,⟨(R u57 Z2921 57),Z6884,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z7083,(R u65 Z28 65)⟩,⟨Z746,Z4416,Z7738,Z746⟩,⟨(R u96 Z1582 96),(R Z5521 u102 102),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u48 Z2402 48),Z6332,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3579,Z7223,(R Z249 u14 14)⟩,⟨(R u68 Z999 68),Z4714,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1815 u100 100),Z5717,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2573,Z6524,Z2573,Z2573⟩⟩,⟨⟨(R Z466 u14 14),Z3763,Z7372,(R Z466 u14 14)⟩,⟨(R u87 Z1180 87),(R Z5073 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2033,Z5914,Z2033,Z2033⟩,⟨(R u53 Z2759 53),Z6733,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z651,Z4134,Z7525,Z651⟩,⟨Z1362,Z5339,Z1362,Z1362⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨(R u57 Z2954 57),Z6915,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3422,Z7118,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z4512 u102 102),Z7791,(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1646 96),Z5546,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2418,Z6372,Z2418,Z2418⟩⟩,⟨⟨(R u87 Z317 87),Z3620,Z7251,(R u87 Z317 87)⟩,⟨(R u117 Z1058 117),Z4920,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),(R Z5755 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2649,Z6557,Z2649,Z2649⟩⟩,⟨⟨Z541,Z3805,Z7406,Z541⟩,⟨(R u96 Z1223 96),Z5105,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2095 57),Z6000,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2834 117),Z6776,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z694 78),Z4187,Z7575,(R u78 Z694 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5382,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R Z2238 u123 123),Z6206,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6941,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,Z7173,(R u4 Z153 4)⟩,⟨Z882,Z4587,Z7843,Z882⟩,⟨Z1706,(R Z5575 u114 114),Z1706,Z1706⟩,⟨(R Z2451 u112 112),Z6426,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3674,Z7279,(R u4 Z353 4)⟩,⟨Z1104,Z4975,Z1104,Z1104⟩,⟨Z1949,Z5792,Z1949,Z1949⟩,⟨(R u53 Z2722 53),Z6612,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3873,Z7445,(R u68 Z577 68)⟩,⟨Z1300,Z5153,Z1300,Z1300⟩,⟨Z2141,Z6050,Z2141,Z2141⟩,⟨Z2878,Z6821,Z2878,Z2878⟩⟩,⟨⟨Z710,Z4312,Z7637,Z710⟩,⟨Z1500,(R (R Z5419 u91 91) u102 102),Z1500,Z1500⟩,⟨Z2308,Z6253,Z2308,Z2308⟩,⟨(R (R Z3207 u122 122) u128 128),Z6998,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3327,Z7056,(R u1 Z13 1)⟩,⟨Z733,Z4384,Z7694,Z733⟩,⟨(R u96 Z1541 96),(R Z5486 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2354,Z6309,Z2354,Z2354⟩⟩,⟨⟨(R u1 Z181 1),Z3545,Z7198,(R u1 Z181 1)⟩,⟨(R Z967 u91 91),(R Z4680 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,(R Z5685 u102 102),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6482,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3733,Z7314,(R u65 Z422 65)⟩,⟨(R u87 Z1161 87),Z5032,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2018,Z5834,Z2018,Z2018⟩,⟨(R u117 Z2747 117),Z6674,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4107,Z7486,(R u78 Z626 78)⟩,⟨(R Z1339 u122 122),(R Z5319 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨(R u57 Z2928 57),Z6901,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z7087,(R u65 Z32 65)⟩,⟨Z750,Z4420,Z7751,Z750⟩,⟨(R u96 Z1589 96),(R Z5527 u102 102),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u48 Z2406 48),Z6340,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u78 Z256 78),Z3585,Z7230,(R u78 Z256 78)⟩,⟨(R u68 Z1008 68),Z4718,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5728,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2583,Z6538,Z2583,Z2583⟩⟩,⟨⟨(R u78 Z478 78),Z3782,Z7383,(R u78 Z478 78)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5079,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u48 Z2044 48),Z5966,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2763 53),Z6740,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4158,Z7535,(R u78 Z682 78)⟩,⟨Z1394,(R Z5355 u102 102),Z1394,Z1394⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨(R u57 Z3011 57),Z6922,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3428,Z7131,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4552,Z7804,(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5551,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2439,Z6382,Z2439,Z2439⟩⟩,⟨⟨(R u87 Z327 87),Z3635,Z7255,(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4950,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1914 117),Z5764,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2666,Z6562,Z2666,Z2666⟩⟩,⟨⟨Z546,Z3829,Z7420,Z546⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6012,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2844 117),Z6785,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4268 u102 102),Z7584,(R u78 Z698 78)⟩,⟨Z1469,Z5393,Z1469,Z1469⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6949,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3483,Z7178,(R u4 Z157 4)⟩,⟨Z891,Z4615,Z891,Z891⟩,⟨Z1718,Z5580,Z1718,Z1718⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6438,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u68 Z367 68),Z3682,Z7284,(R u68 Z367 68)⟩,⟨Z1113,(R Z5001 u102 102),Z1113,Z1113⟩,⟨Z1984,(R Z5803 u114 114),Z1984,Z1984⟩,⟨(R u53 Z2727 53),Z6620,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3877,Z7450,(R u68 Z586 68)⟩,⟨Z1305,Z5163,Z1305,Z1305⟩,⟨Z2149,Z6062,Z2149,Z2149⟩,⟨Z2897,Z6827,Z2897,Z2897⟩⟩,⟨⟨Z714,(R Z4328 u91 91),Z7646,Z714⟩,⟨Z1518,(R Z5429 u91 91),Z1518,Z1518⟩,⟨Z2319,Z6262,Z2319,Z2319⟩,⟨(R u64 Z3216 64),Z7012,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7064,(R u1 Z18 1)⟩,⟨Z738,(R Z4398 u114 114),Z7702,Z738⟩,⟨(R u78 Z1546 78),(R (R Z5497 u91 91) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2362 48),Z6316,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3550,Z7205,(R u65 Z207 65)⟩,⟨(R u4 Z978 4),(R Z4688 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R (R Z5697 u102 102) u114 114),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6494,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3739,Z7340,(R u65 Z430 65)⟩,⟨(R u87 Z1169 87),(R Z5043 u114 114),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2024,(R Z5856 u114 114),Z2024,Z2024⟩,⟨(R u117 Z2751 117),Z6682,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4116,Z7503,(R u78 Z631 78)⟩,⟨Z1347,(R Z5326 u91 91),Z1347,Z1347⟩,⟨(R Z2187 u122 122),Z6132,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2941 121),Z6906,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3388,Z7096,(R u4 (R u1 Z37 1) 4)⟩,⟨Z754,(R Z4498 u102 102),Z7759,Z754⟩,⟨(R u96 Z1633 96),Z5534,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u48 Z2410 48),Z6358,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z281,Z3593,Z7236,Z281⟩,⟨(R u68 Z1015 68),Z4731,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R Z5739 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2620,Z6545,Z2620,Z2620⟩⟩,⟨⟨Z493,Z3789,Z7392,Z493⟩,⟨(R u87 Z1211 87),Z5086,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5978,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2805 u102 102) u114 114),Z6753,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨(R u78 Z686 78),Z4174,Z7543,(R u78 Z686 78)⟩,⟨(R Z1418 u60 60),(R Z5362 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨(R u57 Z3015 57),Z6928,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3445,Z7137,(R u4 Z143 4)⟩,⟨(R u65 Z840 65),(R Z4568 u114 114),Z7820,(R u65 Z840 65)⟩,⟨Z1659,Z5558,Z1659,Z1659⟩,⟨Z2443,Z6390,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z339 4),Z3642,Z7266,(R u4 Z339 4)⟩,⟨Z1079,(R (R Z4960 u91 91) u114 114),Z1079,Z1079⟩,⟨Z1935,(R Z5777 u114 114),Z1935,Z1935⟩,⟨Z2689,Z6584,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z555 4),Z3837,Z7430,(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),(R Z5130 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6791,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4289 u114 114),Z7595,(R u78 Z702 78)⟩,⟨Z1473,(R Z5404 u114 114),Z1473,Z1473⟩,⟨(R u124 Z2271 124),Z6222,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3158,Z6978,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3493,Z7182,(R u68 Z161 68)⟩,⟨(R Z914 u114 114),Z4632,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1726,(R (R Z5657 u102 102) u114 114),Z1726,Z1726⟩,⟨(R u48 Z2461 48),Z6453,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3707,Z7295,(R u68 Z377 68)⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨Z1999,Z5810,Z1999,Z1999⟩,⟨(R u53 Z2732 53),Z6638,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3881,Z7459,(R u68 Z592 68)⟩,⟨Z1313,Z5171,Z1313,Z1313⟩,⟨Z2158,Z6080,Z2158,Z2158⟩,⟨(R Z2907 u128 128),Z6842,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z718,(R Z4350 u91 91),Z7661,Z718⟩,⟨(R u96 Z1528 96),(R (R Z5453 u91 91) u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2325,Z6278,Z2325,Z2325⟩,⟨(R (R Z3259 u123 123) u128 128),Z7034,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7072,(R u65 Z24 65)⟩,⟨Z742,Z4408,Z7727,Z742⟩,⟨Z1569,(R Z5502 u91 91),Z1569,Z1569⟩,⟨(R u78 Z2384 78),Z6325,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u65 Z218 65),Z3574,Z7216,(R u65 Z218 65)⟩,⟨(R u4 Z986 4),Z4704,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,(R Z5703 u102 102),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6510,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z450,Z3759,Z7349,Z450⟩,⟨(R u87 Z1176 87),Z5050,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨(R u53 Z2755 53),Z6702,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4126,Z7518,(R u78 Z635 78)⟩,⟨Z1355,Z5332,Z1355,Z1355⟩,⟨Z2194,Z6146,Z2194,Z2194⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6911,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3415,Z7108,(R u68 (R u65 Z63 65) 68)⟩,⟨Z758,(R Z4508 u102 102),Z7782,Z758⟩,⟨(R u96 Z1638 96),Z5540,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2414,Z6364,Z2414,Z2414⟩⟩,⟨⟨(R Z304 u23 23),Z3599,Z7244,(R Z304 u23 23)⟩,⟨(R u53 Z1041 53),Z4907,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨Z2634,Z6550,Z2634,Z2634⟩⟩,⟨⟨Z517,Z3799,Z7401,Z517⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5098 u91 91),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u53 Z2817 53),Z6761,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z690 78),Z4183,Z7561,(R u78 Z690 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5376 u114 114),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2224,Z6194,Z2224,Z2224⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6936,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3465,Z7160,(R u4 Z147 4)⟩,⟨Z859,Z4582,Z7834,Z859⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2447,Z6410,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z346 4),Z3649,Z7272,(R u4 Z346 4)⟩,⟨Z1090,(R Z4967 u102 102),Z1090,Z1090⟩,⟨Z1945,Z5782,Z1945,Z1945⟩,⟨(R u124 Z2697 124),Z6594,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z563 4),Z3854,Z7435,(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),Z5146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6038,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2866,Z6803,Z2866,Z2866⟩⟩,⟨⟨Z706,Z4305,Z7619,Z706⟩,⟨Z1496,Z5411,Z1496,Z1496⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨Z3183,Z6989,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3501,Z7188,(R u68 Z166 68)⟩,⟨Z932,Z4642,Z932,Z932⟩,⟨Z1736,(R Z5663 u102 102),Z1736,Z1736⟩,⟨(R u48 Z2465 48),Z6460,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z387,Z3713,Z7299,Z387⟩,⟨Z1123,(R Z5015 u114 114),Z1123,Z1123⟩,⟨Z2005,(R Z5823 u114 114),Z2005,Z2005⟩,⟨(R u117 Z2738 117),Z6646,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z613,Z3885,Z7474,Z613⟩,⟨Z1319,Z5185,Z1319,Z1319⟩,⟨Z2163,Z6090,Z2163,Z2163⟩,⟨(R Z2911 u128 128),Z6858,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z722,(R Z4362 u91 91),Z7675,Z722⟩,⟨(R u78 Z1532 78),(R Z5469 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2345,Z6286,Z2345,Z2345⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7041,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,Z7049,(R u1 Z9 1)⟩,⟨Z728,(R Z4376 u102 102),Z7690,Z728⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5479 u91 91),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u48 Z2350 48),Z6304,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z175,Z3530,Z7194,Z175⟩,⟨(R u87 Z944 87),(R Z4674 u114 114),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1765,(R Z5678 u102 102),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6476,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3722,Z7305,(R u65 Z415 65)⟩,⟨Z1128,Z5027,Z1128,Z1128⟩,⟨Z2012,Z5830,Z2012,Z2012⟩,⟨(R u117 Z2743 117),Z6662,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z621 u14 14),Z4080,Z7480,(R Z621 u14 14)⟩,⟨(R Z1336 u122 122),(R Z5313 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2173,Z6110,Z2173,Z2173⟩,⟨(R u57 Z2922 57),Z6885,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,Z7084,(R u65 Z29 65)⟩,⟨Z747,Z4417,Z7745,Z747⟩,⟨(R u96 Z1583 96),(R Z5523 u102 102),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u48 Z2403 48),Z6334,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3581,Z7224,(R Z250 u14 14)⟩,⟨(R u68 Z1002 68),Z4715,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1816 u100 100),(R Z5719 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2576,Z6533,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z467 78),Z3775,Z7373,(R u78 Z467 78)⟩,⟨(R u87 Z1181 87),(R Z5076 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u48 Z2038 48),Z5954,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4142 u102 102),Z7527,(R u78 Z679 78)⟩,⟨Z1363,(R Z5352 u102 102),Z1363,Z1363⟩,⟨Z2206,Z6158,Z2206,Z2206⟩,⟨(R u57 Z2955 57),Z6917,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3424,Z7124,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z790 96),Z4524,Z7792,(R u96 Z790 96)⟩,⟨(R u96 Z1649 96),Z5547,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2420,Z6374,Z2420,Z2420⟩⟩,⟨⟨(R u87 Z321 87),Z3621,Z7252,(R u87 Z321 87)⟩,⟨(R u117 Z1059 117),Z4938,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),Z5759,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2660 u123 123),Z6558,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z543 u91 91),Z3806,Z7408,(R Z543 u91 91)⟩,⟨Z1224,Z5106,Z1224,Z1224⟩,⟨(R u57 Z2097 57),Z6002,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2835 117),Z6779,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z695 78),Z4188,Z7576,(R u78 Z695 78)⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨(R Z2239 u123 123),Z6210,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6942,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3472,Z7174,(R u4 Z154 4)⟩,⟨Z885,Z4588,Z7849,Z885⟩,⟨Z1712,(R Z5576 u114 114),Z1712,Z1712⟩,⟨(R Z2452 u112 112),Z6430,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3675,Z7280,(R u68 Z361 68)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨Z1950,Z5794,Z1950,Z1950⟩,⟨(R u53 Z2724 53),Z6614,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3874,Z7447,(R u68 Z580 68)⟩,⟨Z1301,Z5155,Z1301,Z1301⟩,⟨Z2143,Z6054,Z2143,Z2143⟩,⟨(R u64 Z2879 64),Z6823,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z711,(R Z4316 u91 91),Z7640,Z711⟩,⟨Z1505,(R Z5423 u91 91),Z1505,Z1505⟩,⟨Z2310,Z6254,Z2310,Z2310⟩,⟨(R Z3208 u128 128),Z7006,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3331,Z7058,(R u1 Z14 1)⟩,⟨Z735,Z4388,Z7695,Z735⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5487 u91 91),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2356,Z6310,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z186 1),Z3546,Z7199,(R u1 Z186 1)⟩,⟨Z970,(R Z4685 u114 114),Z970,Z970⟩,⟨Z1787,(R Z5686 u102 102),Z1787,Z1787⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6484,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z424 65),Z3735,Z7316,(R u65 Z424 65)⟩,⟨(R u87 Z1163 87),Z5034,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2021,Z5837,Z2021,Z2021⟩,⟨(R u117 Z2748 117),Z6676,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z627 78),Z4113,Z7491,(R u78 Z627 78)⟩,⟨(R Z1340 u122 122),(R (R Z5321 u91 91) u114 114),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2183 u122 122),Z6126,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2929 57),Z6902,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,Z7089,(R u65 Z33 65)⟩,⟨Z751,(R Z4474 u102 102),Z7754,Z751⟩,⟨(R u87 Z1593 87),(R Z5528 u102 102),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u48 Z2407 48),Z6342,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3586,Z7232,(R u78 Z262 78)⟩,⟨(R u68 Z1010 68),Z4719,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5730,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z6540,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z479 78),Z3783,Z7384,(R u78 Z479 78)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5080,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u48 Z2047 48),Z5970,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2781 117),Z6742,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4165 u114 114),Z7536,(R u78 Z683 78)⟩,⟨Z1396,(R (R Z5357 u102 102) u114 114),Z1396,Z1396⟩,⟨Z2214,Z6174,Z2214,Z2214⟩,⟨(R u57 Z3012 57),Z6923,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3430,Z7133,(R u68 (R u65 Z116 65) 68)⟩,⟨Z811,Z4558,Z7809,Z811⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5553 u114 114),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2440,Z6384,Z2440,Z2440⟩⟩,⟨⟨Z329,Z3637,Z7259,Z329⟩,⟨(R u117 Z1067 117),Z4951,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z5766,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2667,Z6570,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z548 4),Z3830,Z7423,(R u4 Z548 4)⟩,⟨(R u57 Z1239 57),Z5113,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z6014,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6787,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z699 78),Z4272,Z7586,(R u78 Z699 78)⟩,⟨Z1470,Z5395,Z1470,Z1470⟩,⟨(R u48 Z2243 48),Z6218,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6951,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,Z7179,(R u4 Z158 4)⟩,⟨Z892,Z4616,Z892,Z892⟩,⟨Z1720,Z5582,Z1720,Z1720⟩,⟨(R u48 Z2458 48),Z6440,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3683,Z7287,(R u68 Z371 68)⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨Z1986,(R Z5805 u114 114),Z1986,Z1986⟩,⟨(R u53 Z2728 53),Z6622,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3878,Z7455,(R u68 Z587 68)⟩,⟨Z1310,Z5164,Z1310,Z1310⟩,⟨Z2151,Z6070,Z2151,Z2151⟩,⟨Z2901,Z6829,Z2901,Z2901⟩⟩,⟨⟨Z715,(R Z4330 u91 91),Z7649,Z715⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5430 u91 91),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2320,Z6266,Z2320,Z2320⟩,⟨(R u64 Z3221 64),Z7028,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z7068,(R u65 Z20 65)⟩,⟨Z739,(R Z4400 u114 114),Z7709,Z739⟩,⟨Z1553,(R (R Z5498 u91 91) u114 114),Z1553,Z1553⟩,⟨Z2365,Z6318,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z208 65),Z3563,Z7207,(R u65 Z208 65)⟩,⟨(R u4 Z980 4),(R Z4690 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1791,(R Z5698 u102 102),Z1791,Z1791⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6496,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3741,Z7341,(R u65 Z431 65)⟩,⟨(R u87 Z1172 87),(R Z5045 u114 114),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2025,(R Z5858 u114 114),Z2025,Z2025⟩,⟨(R u117 Z2752 117),Z6690,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4118,Z7504,(R u78 Z632 78)⟩,⟨Z1348,(R Z5328 u102 102),Z1348,Z1348⟩,⟨(R Z2188 u122 122),Z6138,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2942 121),Z6907,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3390,Z7097,(R u4 (R u1 Z38 1) 4)⟩,⟨Z755,(R Z4500 u102 102),Z7760,Z755⟩,⟨(R u96 Z1634 96),(R Z5536 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u48 Z2411 48),Z6361,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z290,Z3594,Z7238,Z290⟩,⟨(R u68 Z1016 68),Z4732,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z5741 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2621,Z6546,Z2621,Z2621⟩⟩,⟨⟨Z512,Z3793,Z7395,Z512⟩,⟨(R u87 Z1212 87),Z5087,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5982,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2806,Z6754,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z687 78),Z4175,Z7549,(R u78 Z687 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5371,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2219,Z6186,Z2219,Z2219⟩,⟨(R u124 Z3098 124),Z6929,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3446,Z7141,(R u4 Z144 4)⟩,⟨(R u65 Z845 65),Z4570,Z7821,(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5560 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6394,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z340 4),Z3644,Z7267,(R u4 Z340 4)⟩,⟨Z1084,(R Z4962 u91 91),Z1084,Z1084⟩,⟨Z1937,(R Z5778 u114 114),Z1937,Z1937⟩,⟨(R Z2690 u60 60),Z6586,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z557 4),Z3839,Z7431,(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),(R Z5134 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6022,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z6797,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z703 78),(R Z4290 u114 114),Z7599,(R u78 Z703 78)⟩,⟨Z1479,(R Z5406 u114 114),Z1479,Z1479⟩,⟨(R u124 Z2278 124),Z6224,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u64 Z3170 64),Z6979,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3495,Z7184,(R u68 Z162 68)⟩,⟨(R Z915 u114 114),Z4634,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1729,(R Z5659 u102 102),Z1729,Z1729⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6454,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3708,Z7296,(R u68 Z378 68)⟩,⟨Z1119,Z5011,Z1119,Z1119⟩,⟨Z2001,Z5812,Z2001,Z2001⟩,⟨(R u53 Z2735 53),Z6640,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z595,Z3882,Z7462,Z595⟩,⟨Z1315,(R Z5179 u114 114),Z1315,Z1315⟩,⟨Z2159,Z6082,Z2159,Z2159⟩,⟨Z2908,Z6845,Z2908,Z2908⟩⟩,⟨⟨Z719,(R Z4354 u91 91),Z7663,Z719⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5460 u91 91),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2334,Z6280,Z2334,Z2334⟩,⟨(R (R Z3260 u123 123) u128 128),Z7037,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7076,(R u65 Z25 65)⟩,⟨Z743,Z4413,Z7733,Z743⟩,⟨Z1572,(R Z5504 u91 91),Z1572,Z1572⟩,⟨(R u78 Z2393 78),Z6326,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨Z225,Z3575,Z7217,Z225⟩,⟨(R u4 Z987 4),Z4706,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,(R Z5704 u102 102),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6512,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z456,Z3760,Z7350,Z456⟩,⟨(R u87 Z1177 87),Z5052,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u53 Z2756 53),Z6716,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z637,Z4127,Z7519,Z637⟩,⟨Z1358,(R Z5334 u114 114),Z1358,Z1358⟩,⟨Z2195,Z6148,Z2195,Z2195⟩,⟨(R u57 Z2951 57),Z6912,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3417,Z7112,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u48 Z765 48),(R Z4509 u102 102),Z7783,(R u48 Z765 48)⟩,⟨(R u96 Z1640 96),Z5541,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2415,Z6366,Z2415,Z2415⟩⟩,⟨⟨(R Z306 u23 23),Z3601,Z7245,(R Z306 u23 23)⟩,⟨(R u53 Z1043 53),Z4911,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),Z5749,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,Z6552,Z2635,Z2635⟩⟩,⟨⟨Z518,Z3800,Z7402,Z518⟩,⟨(R u87 Z1218 87),(R Z5100 u91 91),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u57 Z2086 57),Z5994,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2818 53),Z6768,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4184,Z7567,(R u78 Z691 78)⟩,⟨(R u124 Z1435 124),Z5378,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2230,Z6195,Z2230,Z2230⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6937,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3467,Z7161,(R u4 Z149 4)⟩,⟨Z864,Z4584,Z7837,Z864⟩,⟨(R u65 Z1694 65),Z5565,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u112 112),Z6414,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3651,Z7274,(R u4 Z347 4)⟩,⟨Z1093,Z4971,Z1093,Z1093⟩,⟨Z1946,Z5784,Z1946,Z1946⟩,⟨(R u124 Z2701 124),Z6602,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z564 4),Z3861,Z7438,(R u4 Z564 4)⟩,⟨(R Z1282 u91 91),Z5147,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2128 121),Z6042,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2868 64),Z6808,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z707,Z4306,Z7620,Z707⟩,⟨Z1497,Z5413,Z1497,Z1497⟩,⟨Z2296,Z6242,Z2296,Z2296⟩,⟨Z3204,Z6992,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3503,Z7190,(R u68 Z168 68)⟩,⟨(R Z938 u23 23),Z4643,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1738,(R Z5664 u102 102),Z1738,Z1738⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6462,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3716,Z7301,(R u1 Z389 1)⟩,⟨Z1124,Z5017,Z1124,Z1124⟩,⟨Z2007,(R Z5824 u114 114),Z2007,Z2007⟩,⟨(R u117 Z2739 117),Z6654,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z615,Z3886,Z7475,Z615⟩,⟨Z1322,Z5186,Z1322,Z1322⟩,⟨Z2164,Z6092,Z2164,Z2164⟩,⟨(R u57 Z2917 57),Z6871,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z723,(R Z4363 u91 91),Z7676,Z723⟩,⟨Z1533,(R Z5471 u91 91),Z1533,Z1533⟩,⟨Z2346,Z6294,Z2346,Z2346⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7042,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37863 ok37863)
