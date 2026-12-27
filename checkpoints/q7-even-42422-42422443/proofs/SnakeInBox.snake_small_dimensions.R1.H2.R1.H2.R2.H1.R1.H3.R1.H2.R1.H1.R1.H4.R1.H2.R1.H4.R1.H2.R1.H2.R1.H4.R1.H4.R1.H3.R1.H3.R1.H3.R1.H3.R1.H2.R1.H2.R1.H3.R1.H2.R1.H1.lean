import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s25422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135006070465789957) (lf 155653) (lf 155653)) (node (lf 12550758563) (lf 7527109351664846848054) (lf 12550758563) (lf 12550758563)) (node (lf 12544308436063486623812) (lf 1022408385884373028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 7674737329858134196246) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476885643) (lf 1080989262411497477) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 8855446063959214129210) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034767) (lf 6789068428839538032652) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 990893083829141536) (lf 3440925) (lf 3440925))) (node (node (lf 98966248267908) (lf 9150620983040286703660) (lf 98966248267908) (lf 98966248267908)) (node (lf 55530505150531) (lf 138546787336276) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071983720075411622) (lf 7010438366023221690382) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 990906279579484216) (lf 3539285) (lf 3539285))) (node (node (lf 4228079631) (lf 16912449626) (lf 4228079631) (lf 4228079631)) (node (lf 130306155323533) (lf 1022408384407977998) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 990879888884105236) (lf 16980484301) (lf 16980484301)) (lf 918828887084204037))) (node (node (node (lf 1335443) (lf 1080966172666970119) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 100061598613558) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881991) (lf 1044959919260631078) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904835801273) (lf 990879889286758426) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9961593089371192508422) (lf 131952938975276) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416639145) (lf 1035940071327039564) (lf 12416639145) (lf 12416639145)) (node (lf 6510338137) (lf 7010456379322219577356) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 8560226086891635212320) (lf 3309873) (lf 3309873))) (node (node (lf 2214797333) (lf 117659958689846) (lf 2214797333) (lf 2214797333)) (node (lf 98531217821732469624815622) (lf 9150593984532266614870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 8559982882616152113166) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 1044956072983199812) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 7896026217641687826484) (lf 11208532131) (lf 11208532131)) (node (lf 114912858300559) (lf 1022413882368851988) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584161841) (lf 7674701299961603538964) (lf 7584161841) (lf 7584161841)) (lf 12080701492))) (node (node (node (lf 581639) (lf 113258623828046) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 9150620988537844842550) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 1044959920468590648) (lf 53332287332425) (lf 53332287332425)) (node (lf 1949918) (lf 7969849208440028119066) (lf 1949918) (lf 1949918))) (node (node (lf 82209907429036952849072140) (lf 8264961094718503436332) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1532085) (lf 1008919572671791182) (lf 1532085) (lf 1532085)) (node (lf 123709890961569) (lf 990883186882166796) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506491) (lf 990888686185218086) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (node (lf 7047159881) (lf 1135043453861691482) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 8560081961807954444302) (lf 811051) (lf 811051)) (lf 3506539)) (node (node (lf 1368103) (lf 918833286070501428) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 1022424877619511318) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 6125012669280108625942) (lf 811091) (lf 811091)) (lf 15033171973))) (node (node (node (lf 1646725) (lf 136347495596039) (lf 1646725) (lf 1646725)) (node (lf 11363716797751741415444) (lf 963872580610719802) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9150593986187843141784) (lf 1022435876628267088) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3383707) (lf 1044956070164627482) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 927836086876094508) (lf 14161191059) (lf 14161191059)) (node (lf 1564833) (lf 8855446074954330406990) (lf 1564833) (lf 1564833)) (node (lf 107598678076773038304280612) (lf 8560226075896518934540) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440973) (lf 7305793455477668479024) (lf 3440973) (lf 3440973))) (node (node (lf 156132798840844) (lf 14362001492) (lf 156132798840844) (lf 156132798840844)) (node (lf 13758980235) (lf 1022407284762116108) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 7674521155976508391444) (lf 8389533805) (lf 8389533805)) (lf 3441021)) (node (node (lf 7046766629) (lf 8265105214304626065460) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353737) (lf 972862188551864346) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566565) (lf 8191075027137100775446) (lf 8389566565) (lf 8389566565)) (lf 819754097153851444)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920777309929477) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 8264979114614571089974) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308434414017740820) (lf 1022424878559035428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147497) (lf 990910675344359446) (lf 8121147497) (lf 8121147497))) (node (node (lf 5167489035) (lf 1117018060839911524) (lf 5167489035) (lf 5167489035)) (node (lf 855785096552530070) (lf 8855473085556978401338) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510338127) (lf 7674512144379207122956) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 8191210140623480274976) (lf 3195173) (lf 3195173))) (node (node (lf 118207768879251) (lf 113261777895476) (lf 118207768879251) (lf 118207768879251)) (node (lf 97926681079912863791333380) (lf 1035953265466703956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 990874390923231246) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473751) (lf 7969930293024530235454) (lf 3473751) (lf 3473751))) (node (node (lf 6375530511) (lf 131956697071716) (lf 6375530511) (lf 6375530511)) (node (lf 8117504253868195217548) (lf 1022425976594284558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 990882087907393556) (lf 7584211023) (lf 7584211023)) (lf 94563637493767))) (node (node (node (lf 106501) (lf 1135009369605242938) (lf 106501) (lf 106501)) (node (lf 1369121227708629008) (lf 963870381855916086) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976631447) (lf 1022431476434206768) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121530463204868280) (lf 990883187821690906) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 113259295359110) (lf 7527082324569524437036) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622809) (lf 8486466156383682871372) (lf 16711622809) (lf 16711622809)) (node (lf 6510288977) (lf 8191048000041778364428) (lf 6510288977) (lf 6510288977)) (node (lf 3506485) (lf 8560289137286418513952) (lf 3506485) (lf 3506485))) (node (node (lf 5972959257) (lf 131953610063926) (lf 5972959257) (lf 5972959257)) (node (lf 8486466157489772093574) (lf 8855473100950141190230) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803241) (lf 7010483402019495477262) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424613) (lf 1044956073117417542) (lf 3424613) (lf 3424613))) (node (node (lf 12013887651) (lf 8486322028001467220020) (lf 12013887651) (lf 12013887651)) (node (lf 122609573945487) (lf 1022431474555158548) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507057856721) (lf 990899680093700116) (lf 132507057856721) (lf 132507057856721)) (lf 12483338298))) (node (node (node (lf 1630343) (lf 117653516222469) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 7600977394952135344186) (lf 12550856883) (lf 12550856883)) (node (lf 103972048137830297584074776) (lf 1022425980218163268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 15973728446) (lf 990899680496353306) (lf 15973728446) (lf 15973728446))) (node (node (lf 14026940559) (lf 7600896322462261133356) (lf 14026940559) (lf 14026940559)) (node (lf 1482925) (lf 1135020364117213262) (lf 1482925) (lf 1482925)) (node (lf 1013431976714698912) (lf 8191147079233580695564) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 8560118003799113007142) (lf 3195205) (lf 3195205))) (node (node (lf 6107389979) (lf 13690945612) (lf 6107389979) (lf 6107389979)) (node (lf 15638012103) (lf 9298240000213807661152) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 8191210130727875624974) (lf 1941731) (lf 1941731)) (lf 3359091)) (node (node (lf 819747502366670982) (lf 8855355988668131672116) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 101553901350691461164236816) (lf 124809334931478) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007267) (lf 7674539171474529533974) (lf 2007267) (lf 2007267)) (lf 15301910628))) (node (node (node (lf 1384601) (lf 1080981565829988357) (lf 1384601) (lf 1384601)) (node (lf 101716973625493) (lf 1116994970223018042) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844702937114) (lf 124809335472216) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260681) (lf 990882088712699936) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 963864884029325356) (lf 12013756563) (lf 12013756563)) (node (lf 1515697) (lf 9298194954321929224270) (lf 1515697) (lf 1515697)) (node (lf 128108474179749) (lf 8560289126291302236172) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408207) (lf 8560172052492199690288) (lf 3408207) (lf 3408207))) (node (node (lf 2214813711) (lf 16107044948) (lf 2214813711) (lf 2214813711)) (node (lf 12249124497688531386436) (lf 1022424876948422668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 6789095454835348815892) (lf 7315693645) (lf 7315693645)) (lf 3383707)) (node (node (lf 11342766245) (lf 1026919677798596660) (lf 11342766245) (lf 11342766245)) (node (lf 8855378520966094717072) (lf 1044959918455324698) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852564533) (lf 7010555464011580047382) (lf 7852564533) (lf 7852564533)) (lf 918833288956182580)))) (node (node (node (node (lf 1597573) (lf 102260219002885) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786243596) (lf 9297996782744185028662) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232775720983) (lf 1044959919126413348) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131097) (lf 8560289131788860375062) (lf 8121131097) (lf 8121131097))) (node (node (lf 81000834017446539126980612) (lf 100067101294636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515577) (lf 927853679062138956) (lf 1515577) (lf 1515577)) (node (lf 6376054863) (lf 8559955859918876213260) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 990899680899006496) (lf 3309863) (lf 3309863))) (node (node (lf 7896026202252887867526) (lf 123157382692916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8412634141899923931268) (lf 1117019159478976596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 6125012664882062114830) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293529) (lf 1044956072580546622) (lf 3293529) (lf 3293529))) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898083468) (lf 1022439170734014478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 7010555462912068419604) (lf 16175194319) (lf 16175194319)) (lf 1080958476085460997))) (node (node (node (lf 1155205) (lf 1008918473160097797) (lf 1155205) (lf 1155205)) (node (lf 11879686289) (lf 1008906378532306998) (lf 11879686289) (lf 11879686289)) (node (lf 972895731106496662) (lf 1044959919931719728) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007675) (lf 8191147086930162090010) (lf 1007675) (lf 1007675))) (node (node (lf 3288473615) (lf 8264952087519248678956) (lf 3288473615) (lf 3288473615)) (node (lf 11585104751532957909018) (lf 1035940071327088716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738332016672) (lf 7010483400919983849484) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227961) (lf 8560172045895129923620) (lf 3227961) (lf 3227961))) (node (node (lf 12416393367) (lf 113262180548666) (lf 12416393367) (lf 12416393367)) (node (lf 5436416071) (lf 1026943867054456922) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 8191075022739054264334) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408231) (lf 1044956073788506192) (lf 3408231) (lf 3408231))) (node (node (lf 55528894341157) (lf 837768492375031860) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125297862) (lf 1022439171136667668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919390896) (lf 7969930269934786052116) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 13825515598))) (node (node (node (lf 598033) (lf 123154228576340) (lf 598033) (lf 598033)) (node (lf 12550824083) (lf 8265060181606887161914) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 1022439174357893188) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121098337) (lf 7969930273233320935450) (lf 8121098337) (lf 8121098337))) (node (node (lf 11879587985) (lf 8264979109117012951084) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 8486466157483194499150) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 7674701295563557027852) (lf 843875) (lf 843875)) (node (lf 3342661) (lf 990900780813303846) (lf 3342661) (lf 3342661))) (node (node (lf 12483518602) (lf 138552156323916) (lf 12483518602) (lf 12483518602)) (node (lf 14564335817) (lf 9298240003512342544486) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 990910674807488526) (lf 1958091) (lf 1958091)) (lf 3539315)) (node (node (lf 1035927981061849222) (lf 8265069185507607035956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132505178595529) (lf 1022407285701640218) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 8559982887014198624278) (lf 1859763) (lf 1859763)) (lf 16107217008))) (node (node (node (lf 1006739467) (lf 131948912263173) (lf 1006739467) (lf 1006739467)) (node (lf 34638441930791) (lf 9150548933142830039098) (lf 34638441930791) (lf 34638441930791)) (node (lf 138553499295948) (lf 127558584336488) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 7231916398394055458848) (lf 3244301) (lf 3244301))) (node (node (lf 3556941843) (lf 8265105209906579554348) (lf 3556941843) (lf 3556941843)) (node (lf 104465954111648) (lf 117653784674388) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892455) (lf 7010429358823966933006) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 990906279042613296) (lf 3244369) (lf 3244369))) (node (node (lf 4228128791) (lf 131955757547606) (lf 4228128791) (lf 4228128791)) (node (lf 12249124497688531337228) (lf 124809334849548) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 990876590349172756) (lf 7315497005) (lf 7315497005)) (lf 3342721)) (node (node (lf 11879653541) (lf 8486511179185817124916) (lf 11879653541) (lf 11879653541)) (node (lf 5839167571) (lf 1022418281220735008) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 8191147084731138834454) (lf 16712114357) (lf 16712114357)) (lf 98962086723589)))) (node (node (node (node (lf 1597575) (lf 1008908580038639674) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 927841584434233398) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 1022424878693253158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 6789122479731647971354) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 918828891447050372) (lf 117659287601196) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11511308765289750265880) (lf 963882476215369804) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967038159) (lf 7969669056758351577100) (lf 14967038159) (lf 14967038159)) (node (lf 3506477) (lf 8560181050895361425440) (lf 3506477) (lf 3506477))) (node (node (lf 1677910037) (lf 102266795671606) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 1080981565830021206) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 7674539167076483022862) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 8560226106682844512324) (lf 3440987) (lf 3440987))) (node (node (lf 15100813457) (lf 138555109113976) (lf 15100813457) (lf 15100813457)) (node (lf 52232104501263) (lf 1022401787740766228) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856913489) (lf 8560081965106489327636) (lf 62129856913489) (lf 62129856913489)) (lf 1116987274514333740))) (node (node (node (lf 1105927) (lf 1117004865827602437) (lf 1105927) (lf 1105927)) (node (lf 16174686353) (lf 8486511180285328752694) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348821) (lf 1022435875017654328) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549853) (lf 7969822186842263846938) (lf 16980549853) (lf 16980549853))) (node (node (lf 5435957261) (lf 7600878308063751618604) (lf 5435957261) (lf 5435957261)) (node (lf 12819325083) (lf 8486529206778466173004) (lf 12819325083) (lf 12819325083)) (node (lf 123710025179345) (lf 8191075021639542636556) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 990910676283883556) (lf 3359035) (lf 3359035))) (node (node (lf 14563877013) (lf 123157785346106) (lf 14563877013) (lf 14563877013)) (node (lf 5973286981) (lf 1117018059967332442) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 7305703364793423233038) (lf 893003) (lf 893003)) (lf 3309929)) (node (node (lf 8412490009117514285188) (lf 8855274923874838855732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 1022407285433204758) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 990910675210141716) (lf 958547) (lf 958547)) (lf 14362001413))) (node (node (node (lf 1646727) (lf 131948912214021) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 8265069188806141919290) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454570696) (lf 1022435875957178438) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162371) (lf 990910675612794906) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 918828888023990316) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 1035941170838716494) (lf 1564855) (lf 1564855)) (node (lf 1859747) (lf 7674737324360576057356) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 990893084902883376) (lf 3260743) (lf 3260743))) (node (node (lf 2214813709) (lf 123159127523406) (lf 2214813709) (lf 2214813709)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 5682272796012252938260) (lf 1663147) (lf 1663147)) (lf 3219847)) (node (node (lf 3825541159) (lf 98962086985780) (lf 3825541159) (lf 3825541159)) (node (lf 132505178579145) (lf 1022418280818081818) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389599349) (lf 7010483406417541988374) (lf 8389599349) (lf 8389599349)) (lf 16644104312))) (node (node (node (lf 13624254603) (lf 1026943869403299936) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1080966172667232314) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16913244364) (lf 990869992742436876) (lf 16913244364) (lf 16913244364)) (node (lf 3162391) (lf 8191147090228696973344) (lf 3162391) (lf 3162391))) (node (node (lf 810731505810817156) (lf 1116987273641672748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14161584323) (lf 1117010363385823316) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 5682272792713718054926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391829) (lf 8560289146082511536176) (lf 3391829) (lf 3391829))) (node (node (lf 6375858209) (lf 15301640282) (lf 6375858209) (lf 6375858209)) (node (lf 121510062301381) (lf 1022399588314824718) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 6789122476433113088020) (lf 16175177901) (lf 16175177901)) (lf 11543814188)) (node (node (lf 15637815465) (lf 8855464075059188760628) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 1135043461982748852) (lf 7674701301061115166742) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 1026919677798285317))))) (node (node (node (node (node (lf 548869) (lf 837769590141796357) (lf 548869) (lf 548869)) (node (lf 837764100167843978) (lf 7600896327959819272246) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544182333624451366932) (lf 1022413883442593828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 8560181045397803286550) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624369291) (lf 1080989263820882020) (lf 13624369291) (lf 13624369291)) (node (lf 105015642841255) (lf 9150593969139103825978) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338139) (lf 7010429357724455305228) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 7674701306558673305632) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 1026943867054456916) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 7305586271203111387150) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 990910677626060856) (lf 3359063) (lf 3359063))) (node (node (lf 6375563279) (lf 131956428636256) (lf 6375563279) (lf 6375563279)) (node (lf 121509793800333) (lf 1022413881966198798) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 8191075026037589147668) (lf 15906480301) (lf 15906480301)) (lf 918828890909671468))) (node (node (node (lf 1597587) (lf 1116994970222804997) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1026920777310175286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 1022418282294476848) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905574121688) (lf 8191075029336124031002) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 79174434898054) (lf 136350985551916) (lf 79174434898054) (lf 79174434898054)) (node (lf 16711622839) (lf 1080976068271833164) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 7674539165976971395084) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 990910676015448096) (lf 3375413) (lf 3375413))) (node (node (lf 3825410069) (lf 12214550582) (lf 3825410069) (lf 3825410069)) (node (lf 7896134315035445444742) (lf 8486529212276024311894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 6125039686479826386958) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375457) (lf 8560289157077627813956) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 819754094268170292) (lf 11476967587) (lf 11476967587)) (node (lf 122609573945543) (lf 1022418280415428628) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 990896381558767636) (lf 62129454063665) (lf 62129454063665)) (lf 12214902838))) (node (node (node (lf 1171591) (lf 1026933971449659397) (lf 1171591) (lf 1171591)) (node (lf 3959873587) (lf 9298194941127789690934) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 1022424880303865918) (lf 66526963769429) (lf 66526963769429)) (node (lf 1949886) (lf 990896381961420826) (lf 1949886) (lf 1949886))) (node (node (lf 9731956877) (lf 8486322023603420708908) (lf 9731956877) (lf 9731956877)) (node (lf 1532077) (lf 1026933971449708622) (lf 1532077) (lf 1532077)) (node (lf 123709890896033) (lf 7010555458514021908492) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 8560081975002093977638) (lf 3522875) (lf 3522875))) (node (node (lf 483355) (lf 138550948364346) (lf 483355) (lf 483355)) (node (lf 13490512069) (lf 8486529217773582450784) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 7674701296663068655630) (lf 614443) (lf 614443)) (lf 3539307)) (node (node (lf 10846928731713944436742) (lf 8265060178308352278580) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 101553310987325458780586000) (lf 1022425977131155478) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 6493947550754970746902) (lf 811059) (lf 811059)) (lf 15033475168))) (node (node (node (lf 1253521) (lf 138546787287045) (lf 1253521) (lf 1253521)) (node (lf 12148170917) (lf 102260621869114) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454455960) (lf 124809335406672) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3178761) (lf 8560289133987883630618) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 7896134299634698403884) (lf 10403111059) (lf 10403111059)) (node (lf 12819308721) (lf 8855464089352839921742) (lf 12819308721) (lf 12819308721)) (node (lf 107598382910851810972958756) (lf 990910674673270796) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457357) (lf 7674728336952530599984) (lf 3457357) (lf 3457357))) (node (node (lf 156132396138508) (lf 737364) (lf 156132396138508) (lf 156132396138508)) (node (lf 13893197963) (lf 1022408384273760268) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 990874391325884436) (lf 7584194637) (lf 7584194637)) (lf 3473789)) (node (node (lf 3825606697) (lf 8412679166894570913844) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353681) (lf 1022435873004388378) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566549) (lf 8560009908611962896406) (lf 8389566549) (lf 8389566549)) (lf 837768490630152197)))) (node (node (node (node (lf 1138821) (lf 1026920779524898870) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292772) (lf 8412553067204515938358) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486509076) (lf 1022425978070679588) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147481) (lf 8560262110191096102934) (lf 8121147481) (lf 8121147481))) (node (node (lf 3020038157) (lf 1135032458745249797) (lf 3020038157) (lf 3020038157)) (node (lf 828762948696850582) (lf 9150666026733141884986) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232909938767) (lf 7969660049559096819724) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 8560145022098342395936) (lf 3309861) (lf 3309861))) (node (node (lf 118209782145171) (lf 12080283700) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681115941660810297348) (lf 1080989262411497556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 8191029986742780477454) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490135) (lf 8560226103384309628990) (lf 3490135) (lf 3490135))) (node (node (lf 6375858199) (lf 136354743648356) (lf 6375858199) (lf 6375858199)) (node (lf 8707800064226900869260) (lf 1022431474152505358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 8560027921910960783380) (lf 7449927759) (lf 7449927759)) (lf 94564040146949))) (node (node (node (lf 172037) (lf 112155823800325) (lf 172037) (lf 172037)) (node (lf 1369155862660448272) (lf 8486466144289054965814) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 122609976533143) (lf 1022435874480783408) (lf 122609976533143) (lf 122609976533143)) (node (lf 136904768684216) (lf 7010555466210603302938) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1187857) (lf 810742496564248620) (lf 1187857) (lf 1187857)) (node (lf 9150418326558640242840) (lf 9150548943038434689100) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 53332287299617) (lf 8559982881516640485388) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 6789194542823244169252) (lf 3522869) (lf 3522869))) (node (node (lf 5973155865) (lf 136351656640566) (lf 5973155865) (lf 5973155865)) (node (lf 8486466157489704943750) (lf 9150621006130030886998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063176) (lf 7674566188674247294990) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457381) (lf 8560289158177139441734) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 9150404814656219037748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131405666967695) (lf 1022435872601735188) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 8560172037099036901396) (lf 132506789224625) (lf 132506789224625)) (lf 12483354682))) (node (node (node (lf 598021) (lf 117656670355540) (lf 598021) (lf 598021)) (node (lf 12282388643) (lf 918836584202731578) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297449857048) (lf 1022431477776384068) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389599345) (lf 990900780007997466) (lf 8389599345) (lf 8389599345))) (node (node (lf 10805715085) (lf 837764094328520748) (lf 10805715085) (lf 10805715085)) (node (lf 2072757) (lf 963883575995449422) (lf 2072757) (lf 2072757)) (node (lf 1013431976446263456) (lf 8560081960708442816524) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227973) (lf 7674701309857208188966) (lf 3227973) (lf 3227973))) (node (node (lf 102264984453258) (lf 125358016593996) (lf 102264984453258) (lf 102264984453258)) (node (lf 14027399365) (lf 9150621013826612281444) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 8560172033800502018062) (lf 1941707) (lf 1941707)) (lf 3424627)) (node (node (lf 1035920284480454790) (lf 9150503893848021368884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123709085573325) (lf 1022439171270885398) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 7969687076654419230742) (lf 2007251) (lf 2007251)) (lf 15435874309))) (node (node (node (lf 1646745) (lf 1117010363385823237) (lf 1646745) (lf 1646745)) (node (lf 12148056213) (lf 963872580879171642) (lf 12148056213) (lf 12148056213)) (node (lf 12765696388194831515674) (lf 1022439175700070488) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 6789149504627947126816) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1080958476085788716) (lf 14161240211) (lf 14161240211)) (node (lf 1515681) (lf 9150666037728258162766) (lf 1515681) (lf 1515681)) (node (lf 9003074085041039229124) (lf 5534689832924518449166) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440975) (lf 7674737344151785357360) (lf 3440975) (lf 3440975))) (node (node (lf 4228128795) (lf 16643981396) (lf 4228128795) (lf 4228128795)) (node (lf 12248998395249496195084) (lf 1022425976460066828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693613) (lf 7010456383720266088468) (lf 7315693613) (lf 7315693613)) (lf 3244417)) (node (node (lf 11879653543) (lf 1080962874132348980) (lf 11879653543) (lf 11879653543)) (node (lf 8855446076609906966672) (lf 1022407286104293408) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852433461) (lf 7674638250666331865110) (lf 7852433461) (lf 7852433461)) (lf 927840484519739397)))) (node (node (node (node (lf 1138823) (lf 102263507550266) (lf 1138823) (lf 1138823)) (node (lf 11611234469) (lf 918834385582129206) (lf 11611234469) (lf 11611234469)) (node (lf 48934106488855) (lf 1022413883576811558) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 6051252716781923729434) (lf 8121032793) (lf 8121032793))) (node (node (lf 112711552835723) (lf 102266124582956) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136309) (lf 7896134317226884448332) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025162959) (lf 5903633720499123699724) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375405) (lf 8560172043696106668064) (lf 3375405) (lf 3375405))) (node (node (lf 963870386017198214) (lf 126455917625396) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1026930679425286276) (lf 1135033558256894036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487591464) (lf 6493947546356924235790) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342681) (lf 7674737355146901635140) (lf 3342681) (lf 3342681))) (node (node (lf 794657) (lf 138553901154406) (lf 794657) (lf 794657)) (node (lf 1695823) (lf 1044959917650018318) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 7674638249566820237332) (lf 1958119) (lf 1958119)) (lf 1080958477495304236))) (node (node (node (lf 1220741) (lf 1026932871938015237) (lf 1220741) (lf 1220741)) (node (lf 16174686381) (lf 1035927976699183158) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962077846) (lf 1022421581366280248) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072701) (lf 8560081968405024210970) (lf 2072701) (lf 2072701))) (node (node (lf 5435957263) (lf 9150395803058917769260) (lf 5435957263) (lf 5435957263)) (node (lf 11585104751532957843482) (lf 1080976068271882316) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212121) (lf 7674566187574735667212) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277113) (lf 7674737337554715590692) (lf 3277113) (lf 3277113))) (node (node (lf 14563877015) (lf 12482936890) (lf 14563877015) (lf 14563877015)) (node (lf 5973286983) (lf 1080987063388209242) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 8560009904213916385294) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424615) (lf 8560289163674697580624) (lf 3424615) (lf 3424615))) (node (node (lf 88255274414891845003001860) (lf 837768492777685044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781587041621250719886) (lf 1044959918052671508) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367650955440) (lf 990906277163565076) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 688133))) (node (node (node (lf 79791760605869320014184452) (lf 125351037140997) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6863008549520194945170) (lf 8855355991966666555450) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136903762043033) (lf 1044959921273897028) (lf 136903762043033) (lf 136903762043033)) (node (lf 1729450434685173856) (lf 990906277566218266) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 14027071633) (lf 8855274919476792344620) (lf 14027071633) (lf 14027071633)) (node (lf 4228341815) (lf 9150548944137946316878) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 990896381021896716) (lf 1876195) (lf 1876195)) (node (lf 3162439) (lf 990910676418101286) (lf 3162439) (lf 3162439))) (node (node (lf 102264984453258) (lf 13825114190) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638077641) (lf 9298276032309361573990) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 999920073085534222) (lf 1958059) (lf 1958059)) (lf 3252619)) (node (node (lf 1384489) (lf 8412643138097551884340) (lf 1384489) (lf 1384489)) (node (lf 132506252353743) (lf 1022408385213284378) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 6125039690877872898070) (lf 1728691) (lf 1728691)) (lf 16107233392))) (node (node (node (lf 9597722763) (lf 136347495645189) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 9298122885732774887482) (lf 34638441930775) (lf 34638441930775)) (node (lf 15034196172) (lf 5903597691702104670220) (lf 15034196172) (lf 15034196172)) (node (lf 3293453) (lf 7305703374689027883040) (lf 3293453) (lf 3293453))) (node (node (lf 3556974613) (lf 8855401020266358947884) (lf 3556974613) (lf 3556974613)) (node (lf 4765294659) (lf 1026938369496236116) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7674512145478718750734) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 8191291214212866113584) (lf 3260753) (lf 3260753))) (node (node (lf 6375612439) (lf 136353804124246) (lf 6375612439) (lf 6375612439)) (node (lf 121510062301387) (lf 1022439170599796748) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177957) (lf 8191048004439824875540) (lf 16175177957) (lf 16175177957)) (lf 94567060045829)) (node (node (lf 12416524453) (lf 8855446060660679245876) (lf 12416524453) (lf 12416524453)) (node (lf 6107603027) (lf 1022421579755667488) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 8560081966206000955414) (lf 16980549861) (lf 16980549861)) (lf 98964972716084)))) (node (node (node (node (lf 1204363) (lf 1026922976333217797) (lf 1204363) (lf 1204363)) (node (lf 11879686285) (lf 927841584836886582) (lf 11879686285) (lf 11879686285)) (node (lf 103367511432038389123694614) (lf 1022425978204897318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238745) (lf 7010483408616565243930) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 918828891648401540) (lf 11543461932) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11511308765289616048152) (lf 112156226519116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160269340878) (lf 990874390789013516) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522861) (lf 7969930276531855818784) (lf 3522861) (lf 3522861))) (node (node (lf 2214797335) (lf 112162400469046) (lf 2214797335) (lf 2214797335)) (node (lf 56630687948871) (lf 1117010363385856086) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 7969687072256372719630) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473755) (lf 990910678431367236) (lf 3473755) (lf 3473755))) (node (node (lf 123156108083344) (lf 7527091336166825705524) (lf 123156108083344) (lf 123156108083344)) (node (lf 100949364644900102929465414) (lf 1022405086275698708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856716849) (lf 7010591491709087449108) (lf 62129856716849) (lf 62129856716849)) (lf 1135001672419213317))) (node (node (node (lf 122887) (lf 1117004866700378188) (lf 122887) (lf 122887)) (node (lf 1080961228892078224) (lf 9298167919530025418806) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882133) (lf 120958627897400) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980484317) (lf 990893083426488346) (lf 16980484317) (lf 16980484317))) (node (node (lf 3288604689) (lf 819749695819005996) (lf 3288604689) (lf 3288604689)) (node (lf 12550824091) (lf 9150611993433217990732) (lf 12550824091) (lf 12550824091)) (node (lf 123710025179297) (lf 8560009903114404757516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 1044956070835716132) (lf 3391803) (lf 3391803))) (node (node (lf 12416458905) (lf 125356808634426) (lf 12416458905) (lf 12416458905)) (node (lf 7047028805) (lf 1080990361923141722) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 7674638246268285353998) (lf 892971) (lf 892971)) (lf 3391851)) (node (node (lf 8412526037914533249156) (lf 7600977391653600460852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412365) (lf 1022408384944848918) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 999920073488187412) (lf 958515) (lf 958515)) (lf 14362386518))) (node (node (node (lf 1187973) (lf 131950321729620) (lf 1187973) (lf 1187973)) (node (lf 11363716797751741530148) (lf 8855364999165921312826) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1008925627905540248) (lf 124809335324742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3416479) (lf 8191327230915257237530) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 8486421102795223040044) (lf 10134659219) (lf 10134659219)) (node (lf 12819325111) (lf 1080977167783510094) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 990900779068473356) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 8560118009296671146032) (lf 3293511) (lf 3293511))) (node (node (lf 1812111373) (lf 131955220676686) (lf 1812111373) (lf 1812111373)) (node (lf 6107553867) (lf 693631315072991244) (lf 6107553867) (lf 6107553867)) (node (lf 1071986468854513834) (lf 5903633724897170210836) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3375485)) (node (node (lf 7046766631) (lf 1026919677798547508) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353741) (lf 1022424877887946778) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121131109) (lf 7674566193072293806102) (lf 8121131109) (lf 8121131109)) (lf 16912449541))) (node (node (node (lf 10403045515) (lf 1135030259721961477) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730988573316399126) (lf 1116994970223067194) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553499295948) (lf 8559928838321111941132) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277079) (lf 8560081971703559094304) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 8855446056262632734764) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161600707) (lf 1135024762163740756) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 5903633721598635327502) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 7674701319752812838968) (lf 3424597) (lf 3424597))) (node (node (lf 1812127759) (lf 15435874394) (lf 1812127759) (lf 1812127759)) (node (lf 114912724033677) (lf 1022401787338113038) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 7010483405318030360596) (lf 16980484325) (lf 16980484325)) (lf 810742494416699397)) (node (node (lf 15637881001) (lf 9150611980239078457396) (lf 15637881001) (lf 15637881001)) (node (lf 117661905731730) (lf 1022435873407041568) (lf 117661905731730) (lf 117661905731730)) (node (lf 8121147495) (lf 7969849206241004863510) (lf 8121147495) (lf 8121147495)) (lf 1080962875541815348))))) (node (node (node (node (node (lf 286739) (lf 927841584031383557) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 837769591886659638) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 1022418281489170468) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 990906277297782806) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 1080989262411497479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642841239) (lf 9298167921729048674362) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001999) (lf 7231790286609372577804) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 7969849211738563002400) (lf 3522845) (lf 3522845))) (node (node (lf 5838921751) (lf 102266661453876) (lf 5838921751) (lf 5838921751)) (node (lf 55531042086981) (lf 1080987063388209236) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7674521152677973508110) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408215) (lf 1044956072177893432) (lf 3408215) (lf 3408215))) (node (node (lf 6375858203) (lf 136354475212896) (lf 6375858203) (lf 6375858203)) (node (lf 130306960629901) (lf 1022418280012775438) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8560009907512451268628) (lf 1957999) (lf 1957999)) (lf 94563637493765))) (node (node (node (lf 1597603) (lf 1116994971095728186) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1035927976699134006) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1022424879364341808) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905574121656) (lf 8560009910810986151962) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 927820697673220230) (lf 6715425585324827770924) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16711622837) (lf 1117004865827668044) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 7969687071156861091852) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 999920074293493792) (lf 3424565) (lf 3424565))) (node (node (lf 5972893717) (lf 123157516910646) (lf 5972893717) (lf 5972893717)) (node (lf 8486430125394151096454) (lf 8855464093750886432854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 6493974567954688507918) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 8264961099116549947444) (lf 12013838499) (lf 12013838499)) (node (lf 114912858267791) (lf 1022424877485293588) (lf 114912858267791) (lf 114912858267791)) (node (lf 7583965233) (lf 7305793440084505690132) (lf 7583965233) (lf 7583965233)) (lf 12214919222))) (node (node (node (lf 1237127) (lf 1080977167783411717) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 9298239977124063477814) (lf 12282405043) (lf 12282405043)) (node (lf 103971162662587912732344344) (lf 1022431477373730878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1818814) (lf 8191210137324945391642) (lf 1818814) (lf 1818814))) (node (node (lf 10805715087) (lf 9150404810258172526636) (lf 10805715087) (lf 10805715087)) (node (lf 2072763) (lf 1080977167783460942) (lf 2072763) (lf 2072763)) (node (lf 123709622460577) (lf 7674638245168773726220) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 7674674288259443916838) (lf 3350935) (lf 3350935))) (node (node (lf 745499) (lf 13690896460) (lf 745499) (lf 745499)) (node (lf 14027399367) (lf 8855464099248444571744) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 7969849201842958352398) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391)) (node (node (lf 10847144904496058220550) (lf 8412634130898297126964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 101553901283135817486237712) (lf 1022431474689376278) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 6789095455934860443670) (lf 679987) (lf 679987)) (lf 15033491552))) (node (node (node (lf 1384593) (lf 1026938369496236037) (lf 1384593) (lf 1384593)) (node (lf 12416622757) (lf 1026922976333430842) (lf 12416622757) (lf 12416622757)) (node (lf 12765696389844703002698) (lf 1022439175163199568) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 8855364991469339918380) (lf 12013723795) (lf 12013723795)) (node (lf 12819308705) (lf 9150611994532729618510) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076771388835266596) (lf 999920072951316492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 990899681972748336) (lf 3490125) (lf 3490125))) (node (node (lf 156132798791692) (lf 15033172052) (lf 156132798791692) (lf 156132798791692)) (node (lf 1679437) (lf 1022413881831981068) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 5903651739295679725588) (lf 7584194605) (lf 7584194605)) (lf 3506557)) (node (node (lf 7046832169) (lf 8855401024664405458996) (lf 7046832169) (lf 7046832169)) (node (lf 8855446076609906966728) (lf 124809334964250) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389566517) (lf 7674593214670058078230) (lf 8389566517) (lf 8389566517)) (lf 837768495663366196)))) (node (node (node (node (lf 1204357) (lf 918836583665713157) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292748) (lf 8486340043499488362550) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1761367) (lf 1022435873675477028) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 999920073622405142) (lf 8121147449) (lf 8121147449))) (node (node (lf 5167521805) (lf 1135039055815114757) (lf 5167521805) (lf 5167521805)) (node (lf 855785096552431766) (lf 9298239979323086733370) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6376087639) (lf 990873291277369356) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 7305793446681575456800) (lf 3162407) (lf 3162407))) (node (node (lf 819738705199775878) (lf 117659824472116) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 125907840311491) (lf 1117018059967332436) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 8559964868217642598414) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178841) (lf 990910678028714046) (lf 3178841) (lf 3178841))) (node (node (lf 6375858191) (lf 138553766936676) (lf 6375858191) (lf 6375858191)) (node (lf 8707854109071898132620) (lf 1022435872199081998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 990883187419037716) (lf 16175194343) (lf 16175194343)) (lf 1008900880973791237))) (node (node (node (lf 303109) (lf 112159112200268) (lf 303109) (lf 303109)) (node (lf 11216124826914660876304) (lf 9150548930943806783542) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 999917878962176198) (lf 124809335144496) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1024123) (lf 7674638252865355120666) (lf 1024123) (lf 1024123))) (node (node (lf 1140973581) (lf 7896017206044386557996) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 1008918473160212556) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 6493974566855176880140) (lf 6510288929) (lf 6510288929)) (node (lf 3424567) (lf 990893084097576996) (lf 3424567) (lf 3424567))) (node (node (lf 10268893333) (lf 138550679928886) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 9150666042126304673878) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 7969714093854136991758) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506533) (lf 990910679236673616) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 7527109350565335220276) (lf 1351717) (lf 1351717)) (node (lf 122609439662223) (lf 120956211978260) (lf 122609439662223) (lf 122609439662223)) (node (lf 1085498367919587536) (lf 7674737328758622568468) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 13691297868))) (node (node (node (lf 204817) (lf 6040485893) (lf 204817) (lf 204817)) (node (lf 12282388627) (lf 7896125300132025040954) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 1022435875822960708) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389599329) (lf 8191246166121964421146) (lf 8389599329) (lf 8389599329))) (node (node (lf 11879456909) (lf 7896044227642150830124) (lf 11879456909) (lf 11879456909)) (node (lf 2072749) (lf 8265105228598277226574) (lf 2072749) (lf 2072749)) (node (lf 1013430876934635680) (lf 7010591487311040937996) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260741) (lf 990896382766727206) (lf 3260741) (lf 3260741))) (node (node (lf 10403070090) (lf 131955086458956) (lf 10403070090) (lf 10403070090)) (node (lf 14564270277) (lf 9298240002412830916708) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 8560181040999756775438) (lf 1941675) (lf 1941675)) (lf 3473779)) (node (node (lf 8486322021408760414342) (lf 927840484922605620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132505178595533) (lf 1044959918186889238) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007219) (lf 990876590483390486) (lf 2007219) (lf 2007219)) (lf 15436128358))) (node (node (node (lf 1646761) (lf 123151745499141) (lf 1646761) (lf 1646761)) (node (lf 9002839869819446395028) (lf 8265105217603160948794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825607806998102042) (lf 1044959922616074328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 7010510433512864399392) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1116987273641623596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450145) (lf 9298239990318203011150) (lf 1450145) (lf 1450145)) (node (lf 9003074085041039229092) (lf 5682263785514463297550) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457359) (lf 8191246178216592326704) (lf 3457359) (lf 3457359))) (node (node (lf 6375612443) (lf 16912449620) (lf 6375612443) (lf 6375612443)) (node (lf 12249124497688531386380) (lf 1022431474018287628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 7674539170375017906196) (lf 8389501005) (lf 8389501005)) (lf 3277185)) (node (node (lf 12416524455) (lf 1116991671688183860) (lf 12416524455) (lf 12416524455)) (node (lf 8855446076609906933904) (lf 1022408385615937568) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16980582645) (lf 7969786155846221561878) (lf 16980582645) (lf 16980582645)) (lf 98961684070405)))) (node (node (node (node (lf 1204359) (lf 102260621656069) (lf 1204359) (lf 1204359)) (node (lf 11611234445) (lf 8855355989767643299894) (lf 11611234445) (lf 11611234445)) (node (lf 52232641372183) (lf 1022418281623388198) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032761) (lf 6125039693076896153626) (lf 8121032761) (lf 8121032761))) (node (node (lf 774698310208405636) (lf 112161729380396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279119897) (lf 8855365009061525962828) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101321431) (lf 6789077436038792790028) (lf 15101321431) (lf 15101321431)) (node (lf 3440941) (lf 7674737335355692335136) (lf 3440941) (lf 3440941))) (node (node (lf 963870385950048390) (lf 131953475846196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878448541828) (lf 1117024657037197396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205353373736) (lf 6789095451536813932558) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359067) (lf 8560181070686570725444) (lf 3359067) (lf 3359067))) (node (node (lf 6509830161) (lf 136355548954736) (lf 6509830161) (lf 6509830161)) (node (lf 44535523106831) (lf 1022399588717477908) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958095) (lf 990888684977258516) (lf 1958095) (lf 1958095)) (lf 1080958476085460999))) (node (node (node (lf 1351813) (lf 1080976068271767557) (lf 1351813) (lf 1351813)) (node (lf 132503030833297) (lf 1116992771199811638) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917328870719638) (lf 1022424879901212728) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436586065756268) (lf 7010591495007622332442) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731789) (lf 6863008545114027376684) (lf 2214731789) (lf 2214731789)) (node (lf 11585104749883086422042) (lf 1117004865827717196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025212113) (lf 7969714092754625363980) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309881) (lf 990906278237306916) (lf 3309881) (lf 3309881))) (node (node (lf 10805780629) (lf 117660227125306) (lf 10805780629) (lf 10805780629)) (node (lf 7047028807) (lf 1135030259721961562) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 7010555459613533536270) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457383) (lf 999920078051590232) (lf 3457383) (lf 3457383))) (node (node (lf 125906229502117) (lf 8264979113515059462196) (lf 125906229502117) (lf 125906229502117)) (node (lf 8781650092566125297806) (lf 1022401787874983958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1085497268139327664) (lf 8191291198819703324692) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1089620))) (node (node (node (lf 1187975) (lf 125353251864660) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 9150503897146556252218) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 1044942873944719428) (lf 136904298930377) (lf 136904298930377)) (node (lf 211114555015280) (lf 8191291202118238208026) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 14027202705) (lf 9150422824656682041388) (lf 14027202705) (lf 14027202705)) (node (lf 12819325111) (lf 9298122896727891165262) (lf 12819325111) (lf 12819325111)) (node (lf 1892579) (lf 7674728317161321299980) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 1044956070969933862) (lf 3211591) (lf 3211591))) (node (node (lf 102264984453258) (lf 117661569302606) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638143177) (lf 1022395190134030348) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 1044956069359321102) (lf 1859787) (lf 1859787)) (lf 3449251)) (node (node (lf 2751782949) (lf 8855364995867386429492) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595473) (lf 1022413882771505178) (lf 132505178595473) (lf 132505178595473)) (node (lf 134155586912434) (lf 6493974572352735019030) (lf 134155586912434) (lf 134155586912434)) (lf 16643981317))) (node (node (node (lf 10403029131) (lf 1026943867054456837) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 1008908577555562554) (lf 31339772698647) (lf 31339772698647)) (node (lf 16913268957) (lf 6493893502061884063756) (lf 16913268957) (lf 16913268957)) (node (lf 3244303) (lf 7674638256163890004000) (lf 3244303) (lf 3244303))) (node (node (lf 5704458261) (lf 9150548925446248644652) (lf 5704458261) (lf 5704458261)) (node (lf 13356277955) (lf 1035945568885194836) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 990873291411587086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 990910677089189936) (lf 3342673) (lf 3342673))) (node (node (lf 4228128783) (lf 138552827412566) (lf 4228128783) (lf 4228128783)) (node (lf 114912724082829) (lf 1044959917515800588) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 8559982885914686996500) (lf 16980517101) (lf 16980517101)) (lf 112159246352389)) (node (node (lf 15637749925) (lf 9298167918430513791028) (lf 15637749925) (lf 15637749925)) (node (lf 6107619411) (lf 1022424878290599968) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 7674674279463350894614) (lf 16980549813) (lf 16980549813)) (lf 1008905279020367877)))) (node (node (node (node (lf 1335435) (lf 1026922978548154426) (lf 1335435) (lf 1335435)) (node (lf 11611185293) (lf 9298086854736732602422) (lf 11611185293) (lf 11611185293)) (node (lf 122610110882003) (lf 1022435873809694758) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905641238713) (lf 7674566195271317061658) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171471) (lf 125355869110316) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 1008918473160163404) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 990906277968871456) (lf 3244337) (lf 3244337))) (node (node (lf 3825410071) (lf 113261912113206) (lf 3825410071) (lf 3825410071)) (node (lf 98530627489893313900199942) (lf 8412724221582542372950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 990876589946519566) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490139) (lf 8560262135479863541828) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 7600878312461798129716) (lf 2617548835) (lf 2617548835)) (node (lf 100949364644899552838074382) (lf 1022407285298987028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194609) (lf 990893083023835156) (lf 7584194609) (lf 7584194609)) (lf 12080021509))) (node (node (node (lf 188423) (lf 1135019264605519877) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 124809335210040) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104597410012) (lf 8191183115727181119514) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 5436088337) (lf 7896026213243641315372) (lf 5436088337) (lf 5436088337)) (node (lf 12550758555) (lf 9150621000632472748108) (lf 12550758555) (lf 12550758555)) (node (lf 123710025113761) (lf 990882087370522636) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 8560289139485441769508) (lf 3440955) (lf 3440955))) (node (node (lf 14563942553) (lf 126456320278586) (lf 14563942553) (lf 14563942553)) (node (lf 5973352521) (lf 1135033558256894042) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 990888684574605326) (lf 909355) (lf 909355)) (lf 3441003)) (node (node (lf 8412526040113556504708) (lf 918833285667848244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62127843434573) (lf 1022413882503069718) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 1044956069761974292) (lf 974947) (lf 974947)) (lf 737285))) (node (node (node (lf 1253509) (lf 136347495596037) (lf 1253509) (lf 1253509)) (node (lf 11363716797751741530132) (lf 9150512904345811009594) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117015867454570648) (lf 1022439174492110918) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3449251) (lf 8560262112390119358490) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 8855355984270085161004) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 1117005965339344974) (lf 1564857) (lf 1564857)) (node (lf 57731139018789) (lf 990906276626694156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 7674701315354766327856) (lf 3342663) (lf 3342663))) (node (node (lf 2214764557) (lf 136353267253326) (lf 2214764557) (lf 2214764557)) (node (lf 13893214411) (lf 1022401787203895308) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 6789077440436839301140) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 3288670245) (lf 1080962874132299828) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556881) (lf 1022425977399590938) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131093) (lf 7969714098252183502870) (lf 8121131093) (lf 8121131093)) (lf 16912523388))) (node (node (node (lf 11476787339) (lf 1035953267547095140) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 1135009369000984634) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7010591498306157215776) (lf 3326231) (lf 3326231))) (node (node (lf 810731505810817156) (lf 8855464070661142249516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8338874188302428700867) (lf 123151745499220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999238) (lf 6493929531958414721038) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473749) (lf 990896383974686776) (lf 3473749) (lf 3473749))) (node (node (lf 4228079639) (lf 16107044954) (lf 4228079639) (lf 4228079639)) (node (lf 130306960662733) (lf 1022405085873045518) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676941) (lf 7674566191972782178324) (lf 15906676941) (lf 15906676941)) (lf 837764092583575557)) (node (node (lf 1400875) (lf 8855473082258443518004) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 124809335013408) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 990896381692985366) (lf 8121147479) (lf 8121147479)) (lf 1116991671687872517))))) (node (node (node (node (node (lf 548883) (lf 100064484294710) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 837769592289312822) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 1022421580024102948) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 8560226081394077073430) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1117018059967332357) (lf 1155085) (lf 1155085)) (node (lf 855785096552530086) (lf 8855464078357723643962) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510338135) (lf 7305577262904345001996) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 990896382364074016) (lf 3408159) (lf 3408159))) (node (node (lf 84023517546404981246148614) (lf 112162266251316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97926090784102505085681668) (lf 1135030259721961556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 7969669057857863204878) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 990899682912272446) (lf 3424599) (lf 3424599))) (node (node (lf 4228046863) (lf 138553498501216) (lf 4228046863) (lf 4228046863)) (node (lf 8707854109071898132676) (lf 1022424877082640398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 7969732111551181389844) (lf 7584211047) (lf 7584211047)) (lf 94566926155820))) (node (node (node (lf 7158066364012550996100) (lf 1135009369000722437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695672361) (lf 1116992771199762486) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 1022425978875985968) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905573990584) (lf 990882088310046746) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 113259362508934) (lf 6862999537914772619308) (lf 113259362508934) (lf 113259362508934)) (node (lf 16711622825) (lf 963882476483821644) (lf 16711622825) (lf 16711622825)) (node (lf 6510338081) (lf 990876589812301836) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 1044956070567280672) (lf 3473717) (lf 3473717))) (node (node (lf 3825475609) (lf 125356540198966) (lf 3825475609) (lf 3825475609)) (node (lf 8486466154191170060422) (lf 9150611998930776129622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 6789122473134578204686) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375461) (lf 990910678565584966) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 8412535051706494795828) (lf 11476983971) (lf 11476983971)) (node (lf 131406606508239) (lf 1022425976996937748) (lf 131406606508239) (lf 131406606508239)) (node (lf 132507192074449) (lf 7674728321559367811092) (lf 132507192074449) (lf 132507192074449)) (lf 12482723845))) (node (node (node (lf 1368199) (lf 1135020364117164037) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 9298276005921082507318) (lf 12148170915) (lf 12148170915)) (node (lf 103972048106303450790821912) (lf 120959030550590) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 15973728446) (lf 8560145018799807512602) (lf 15973728446) (lf 15973728446))) (node (node (lf 11879456911) (lf 7527109346167288709164) (lf 11879456911) (lf 11879456911)) (node (lf 16980074669) (lf 1117005965339295822) (lf 16980074669) (lf 16980074669)) (node (lf 1013431976714764448) (lf 990888684440387596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 990893084231794726) (lf 3547567) (lf 3547567))) (node (node (lf 6107389979) (lf 117661435084876) (lf 6107389979) (lf 6107389979)) (node (lf 14564270279) (lf 8855473106447699329120) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 990896381156114446) (lf 1958125) (lf 1958125)) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 8486421107193269551156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 101553901350691461298454544) (lf 1022435872735952918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 7010456384819777716246) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15301640197))) (node (node (node (lf 1646737) (lf 1026938371845161046) (lf 1646737) (lf 1646737)) (node (lf 12416622741) (lf 1080966172667183162) (lf 12416622741) (lf 12416622741)) (node (lf 12765696389844703002650) (lf 1044959922079203408) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227913) (lf 7674584212968361459744) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 9150512896649229615148) (lf 14161207443) (lf 14161207443)) (node (lf 12819243169) (lf 9150621001731984375886) (lf 12819243169) (lf 12819243169)) (node (lf 130307766132933) (lf 1044956069225103372) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539277) (lf 8191237171017337569328) (lf 3539277) (lf 3539277))) (node (node (lf 2214813719) (lf 15301640276) (lf 2214813719) (lf 2214813719)) (node (lf 44535388872717) (lf 1022418279878557708) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 6493947549655459119124) (lf 8389501029) (lf 8389501029)) (lf 3539325)) (node (node (lf 7046897705) (lf 1008905279020679220) (lf 7046897705) (lf 7046897705)) (node (lf 8265082710607389065360) (lf 1022439171539320858) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 990883187553255446) (lf 7852564565) (lf 7852564565)) (lf 918833285130780677)))) (node (node (node (node (lf 1335429) (lf 927843783054671877) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 9150422830154240180278) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775721031) (lf 124809335046180) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440164409) (lf 1044956069896192022) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5167751181) (lf 98967589650476) (lf 5167751181) (lf 5167751181)) (node (lf 855784546461073558) (lf 9298276008120105762874) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087631) (lf 8191020978444014092300) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 7674728328156437577760) (lf 3227943) (lf 3227943))) (node (node (lf 963853893275631750) (lf 12080332852) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 918844288368394372) (lf 1080990361923141716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 5903651735997144842254) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277145) (lf 999920076306759742) (lf 3277145) (lf 3277145))) (node (node (lf 10551960982613844508686) (lf 131956831289446) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8707854107422429315212) (lf 124809334865934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974511) (lf 6789194534027151147028) (lf 1974511) (lf 1974511)) (lf 1026915279751708677))) (node (node (node (lf 565253) (lf 112156226453509) (lf 565253) (lf 565253)) (node (lf 11879686313) (lf 9298122883533751631926) (lf 11879686313) (lf 11879686313)) (node (lf 999917878962176150) (lf 1022439173015715888) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007707) (lf 990888685379911706) (lf 1007707) (lf 1007707))) (node (node (lf 2214731791) (lf 810742496966901804) (lf 2214731791) (lf 2214731791)) (node (lf 11585104751532957909034) (lf 1026932871938129996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510223393) (lf 6789122472035066576908) (lf 6510223393) (lf 6510223393)) (node (lf 3178809) (lf 7674728330355460833316) (lf 3178809) (lf 3178809))) (node (node (lf 10805780631) (lf 112162668904506) (lf 10805780631) (lf 10805780631)) (node (lf 4899528773) (lf 9298239994716249522262) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 990879888481452046) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539301) (lf 999920077514719312) (lf 3539301) (lf 3539301))) (node (node (lf 55528894275619) (lf 7600896326860307644468) (lf 55528894275619) (lf 55528894275619)) (node (lf 131406606491791) (lf 124809334915092) (lf 131406606491791) (lf 131406606491791)) (node (lf 1085498367919587504) (lf 990900779605344276) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 13825064965))) (node (node (node (lf 335889) (lf 123151745449989) (lf 335889) (lf 335889)) (node (lf 12550824099) (lf 918836584605384762) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 124809335308356) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389533793) (lf 8560181047596826542106) (lf 8389533793) (lf 8389533793))) (node (node (lf 14026940557) (lf 837764094731173932) (lf 14026940557) (lf 14026940557)) (node (lf 138550948823212) (lf 8412679181188222074958) (lf 138550948823212) (lf 138550948823212)) (node (lf 827491) (lf 990893082486964236) (lf 827491) (lf 827491)) (node (lf 3293509) (lf 7674728331454972461094) (lf 3293509) (lf 3293509))) (node (node (lf 12483518610) (lf 136353133035596) (lf 12483518610) (lf 12483518610)) (node (lf 15638012101) (lf 9298276031209849946212) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 8560226076996030562318) (lf 1958115) (lf 1958115)) (lf 3506547)) (node (node (lf 1035927981128999046) (lf 927840485325258804) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 123709085573321) (lf 1022405086678351898) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 8191048005539336503318) (lf 1859795) (lf 1859795)) (lf 16107044869))) (node (node (node (lf 7379454317793767374980) (lf 125351037190149) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1499191) (lf 8855401027962940342330) (lf 1499191) (lf 1499191)) (node (lf 139103322218701) (lf 124809469722718) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 990883188224344096) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 963864884297777196) (lf 1220629) (lf 1220629)) (node (lf 12416589985) (lf 9298276019115222040654) (lf 12416589985) (lf 12416589985)) (node (lf 9003074083391570215076) (lf 5903624714399380570126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490127) (lf 8560181059691454447664) (lf 3490127) (lf 3490127))) (node (node (lf 2214780943) (lf 14362034262) (lf 2214780943) (lf 2214780943)) (node (lf 12249124496039062568972) (lf 1022435872064864268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 7969687075554907602964) (lf 8389500973) (lf 8389500973)) (lf 3309953)) (node (node (lf 15637749927) (lf 8412724202890844700724) (lf 15637749927) (lf 15637749927)) (node (lf 8855446076609772716176) (lf 1022413883174158368) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114405) (lf 990888685111476246) (lf 16712114405) (lf 16712114405)) (lf 98964972666932)))) (node (node (node (node (lf 1335431) (lf 1008908577555300357) (lf 1335431) (lf 1335431)) (node (lf 11879686309) (lf 9298077847537477845046) (lf 11879686309) (lf 11879686309)) (node (lf 103367511432038939215151174) (lf 1022421580158320678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8120901689) (lf 6493974574551758274586) (lf 8120901689) (lf 8120901689))) (node (node (lf 918813498284261508) (lf 11543412780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11511025036863824265240) (lf 9150512914241415659596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321423) (lf 7674521151578461880332) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 990900780410650656) (lf 3457325) (lf 3457325))) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (node (lf 1026932878649892996) (lf 1008923970718351446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404901) (lf 7010456380421731205134) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391835) (lf 990906280384790596) (lf 3391835) (lf 3391835))) (node (node (lf 15100813465) (lf 138554572243056) (lf 15100813465) (lf 15100813465)) (node (lf 52232238784527) (lf 693635713119502356) (lf 52232238784527) (lf 52232238784527)) (node (lf 1974385) (lf 8191147083631627206676) (lf 1974385) (lf 1974385)) (lf 1116987273641295877))) (node (node (node (lf 1613957) (lf 1080976069681348684) (lf 1613957) (lf 1613957)) (node (lf 16174686377) (lf 1135007169977729078) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1022425979412856888) (lf 1777753) (lf 1777753)) (node (lf 16980549869) (lf 7674674281662374150170) (lf 16980549869) (lf 16980549869))) (node (node (lf 3288473613) (lf 7527091331768779194412) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124557991190806554) (lf 8855446073854818779212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025212065) (lf 990879888347234316) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326265) (lf 8560226089090658467876) (lf 3326265) (lf 3326265))) (node (node (lf 12416393365) (lf 12482986042) (lf 12416393365) (lf 12416393365)) (node (lf 5436416069) (lf 1080989262411497562) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 7231916388498450808846) (lf 893027) (lf 893027)) (node (lf 3506535) (lf 1044956074325377112) (lf 3506535) (lf 3506535))) (node (node (lf 6641602578041397330052) (lf 8412553066105004310580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8781650092016033906830) (lf 1022405086409916438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 8560226080294565445652) (lf 958563) (lf 958563)) (lf 1106004))) (node (node (node (lf 1253511) (lf 126452763508820) (lf 1253511) (lf 1253511)) (node (lf 29140480991253) (lf 927843783860142138) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930329) (lf 1022431477910601798) (lf 136904298930329) (lf 136904298930329)) (node (lf 211114555015264) (lf 8560226083593100328986) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 7674638256168252850316) (lf 918828887621337132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564859) (lf 1026933971449757774) (lf 1564859) (lf 1564859)) (node (lf 1859779) (lf 990899679556829196) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 8560289140584953397286) (lf 3227975) (lf 3227975))) (node (node (lf 2214813717) (lf 13825163342) (lf 2214813717) (lf 2214813717)) (node (lf 5302231115) (lf 1022398488668962828) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 8560289127390813863950) (lf 1859755) (lf 1859755)) (lf 3187075)) (node (node (lf 3288670247) (lf 963869282075836468) (lf 3288670247) (lf 3288670247)) (node (lf 123709085556937) (lf 828747000475746330) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 6789122477532624715798) (lf 2007157) (lf 2007157)) (lf 16644087928))) (node (node (node (lf 11476770955) (lf 1026943869269082208) (lf 11476770955) (lf 11476770955)) (node (lf 34638307581975) (lf 1026922976333479994) (lf 34638307581975) (lf 34638307581975)) (node (lf 138553499295948) (lf 7674485122781442850828) (lf 138553499295948) (lf 138553499295948)) (node (lf 3408145) (lf 990888685782564896) (lf 3408145) (lf 3408145))) (node (node (lf 5704687637) (lf 1080958476085837868) (lf 5704687637) (lf 5704687637)) (node (lf 13624713411) (lf 1080981565829988436) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 8559955861018387841038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 1044956071641022512) (lf 3375445) (lf 3375445))) (node (node (lf 6375612431) (lf 15033172058) (lf 6375612431) (lf 6375612431)) (node (lf 121509793849485) (lf 1022398488803180558) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 6493974571253223391252) (lf 16175177933) (lf 16175177933)) (lf 11543085061)) (node (node (lf 12416589993) (lf 8486529193584326639668) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 1022425977802244128) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 990893083158052886) (lf 16443547829) (lf 16443547829)) (lf 1008905281503756340)))) (node (node (node (node (lf 1597579) (lf 1080966172666970117) (lf 1597579) (lf 1597579)) (node (lf 15906218149) (lf 963870381587464246) (lf 15906218149) (lf 15906218149)) (node (lf 119311441748119) (lf 124809335062566) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 7969714100451206758426) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5301739535) (lf 126455380754476) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297269) (lf 1026932871938080844) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690018385) (lf 6789095450437302304780) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260721) (lf 8191291205416773091360) (lf 3260721) (lf 3260721))) (node (node (lf 5972893719) (lf 12214501430) (lf 5972893719) (lf 5972893719)) (node (lf 98531217785703672605851654) (lf 8486511197877514797142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 8191048001141289992206) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539291) (lf 999920076709412932) (lf 3539291) (lf 3539291))) (node (node (lf 3422871587) (lf 819754093865517108) (lf 3422871587) (lf 3422871587)) (node (lf 122609573945547) (lf 1022408384810631188) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584161873) (lf 8560117993903508357140) (lf 7584161873) (lf 7584161873)) (lf 12080685108))) (node (node (node (lf 319495) (lf 113255335444485) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 9150611981338590085174) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 120958628094008) (lf 66526963769431) (lf 66526963769431)) (node (lf 16040845503) (lf 7674701303260138422298) (lf 16040845503) (lf 16040845503))) (node (node (lf 5436219409) (lf 819749696221659180) (lf 5436219409) (lf 5436219409)) (node (lf 855786745484361882) (lf 963883575726997582) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890961617) (lf 8560027917512914272268) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 6789194543922755797030) (lf 3473723) (lf 3473723))) (node (node (lf 14564139161) (lf 131953878499386) (lf 14564139161) (lf 14564139161)) (node (lf 7047094345) (lf 1135039055815114842) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 8191147080333092323342) (lf 811083) (lf 811083)) (lf 3457387)) (node (node (lf 8412526040113757855876) (lf 7896125296833490157620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62128917192783) (lf 1022418280549646358) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 5903651740395191353366) (lf 974899) (lf 974899)) (lf 1089626))) (node (node (node (lf 1384581) (lf 136348368306260) (lf 1384581) (lf 1384581)) (node (lf 11363716796102272647188) (lf 9298086856935755857978) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117012018962432152) (lf 1044959921408114758) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3514795) (lf 999920073890840602) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 9150503889449974857772) (lf 12013707411) (lf 12013707411)) (node (lf 1564849) (lf 1135020364117262414) (lf 1564849) (lf 1564849)) (node (lf 107598678076773038304280644) (lf 8191291194421656813580) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375437) (lf 8560145030894435418160) (lf 3375437) (lf 3375437))) (node (node (lf 156132798840852) (lf 138552290541646) (lf 156132798840852) (lf 156132798840852)) (node (lf 13758980291) (lf 1022405085738827788) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 7010438369321756573716) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 3825541157) (lf 1116991671688134708) (lf 3825541157) (lf 3825541157)) (node (lf 132505178579089) (lf 1022431474957811738) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131061) (lf 990879889018322966) (lf 8121131061) (lf 8121131061)) (lf 16912539772))) (node (node (node (lf 13624270987) (lf 1035953267681312868) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 8412724206189379584058) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 7674674284960909033504) (lf 3375389) (lf 3375389))) (node (node (lf 98966046916740) (lf 8855473077860397006892) (lf 98966046916740) (lf 98966046916740)) (node (lf 1613893) (lf 136347495645268) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 6789077437138304417806) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490133) (lf 7674728341350577111096) (lf 3490133) (lf 3490133))) (node (node (lf 6375563287) (lf 16643981402) (lf 6375563287) (lf 6375563287)) (node (lf 121510062301325) (lf 1022407284896333838) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 7969714097152671875092) (lf 15906676909) (lf 15906676909)) (lf 837764097616855084)) (node (node (lf 3959791659) (lf 9298239976024551850036) (lf 3959791659) (lf 3959791659)) (node (lf 48933972254741) (lf 1044959918857977888) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 8191210135125922136086) (lf 8121147447) (lf 8121147447)) (lf 1116991672560844852))))))
set_option maxRecDepth 524288 in
private def p25422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d5a087c045021d04460228110822b011408a4113808a044a053c043014d028e02180a2814b010c052409b8062026a07ec03301f90436022810c820300cc08044ed89a613b227fc4d509fd13f626a84fc836f00d40db41bf806a06fa0ddc035037506f601a81bc862300dc188430f806e0c3a18ac03706290c4e01b8312862f00dc18b44ef89a613ba827c62d209d1cce2b987328e3b011c38e505f82923d8479c505d85ae053a32cc4970c81002632c8008a0b702fc19883c680ff028c03e807f0ab5416619384d705f61752649cc931ab6056c6df40858baa03b4042505787ee0fe401340858aae15540428fb2a0ab0e7c25a83e6a0a71724311505180fe0292827c62f0c6229f2826c5ef0a42188a825c56b0362082a275c5ef1e8e13aa824c5cb0c4d411e74884dd1cd141166698da302ba3a1a7ffc4551ffd410e0ab815d194d410609981310c4d40fe2c8903d86ba0ed281dd0370042038c0e5828ea07336ec0ae8ce4a06f0114023828e99df343c639815b19dd40d61828da8a06738846ef817b1a5d40c60098015029936a66d48e4902b6335a7b2c591079a16c21eac59107aa16c231ac5910a4e0f442d641fd8fba00dc399902d03fa17c4802823d059218d435cc2d1201918d631687790ade1ea40ff82af0d721da43ad87c90bc218d20fed00d0f3e1f74816902f03fa081416741fd806e1ccc3e4823f0bca0b44816862d006200d42b387790f5208cc11181fd1ec93d8e35c87691ec5198633086b8a05f0b643d1502d85ae4032815c56f205317948115027899e1c9c35184e104b6140c14886249ec718b47b150258bc2159c811c62d0c691a5e3a38696a04300c401b83db0721407e1ad8f3aa03b056c5e7501b9c2e35dc0ad8caca03316441e985b0a02f146c2c685aea02b0b6c80646ed8e8e1bb27b2c2af1eca1ae2802c033006a4012800c5f120011cae39587470d4d404e2a985b09eb33d642e35001806600d41229000a0230754610500f85460b54143500d8b1e190a805c2df0c85401e15186248e67134c80346eb8e661d54375500984920a1a803c5ef0a4213aa802c2a504d9400e3a3872aa0030a8c13646678ea6199c02943c7878e3fbe7f780529fe73fd47f986268cf31d5c33c4fff88ae01ba7f9c13b1fe53ff613a87a49ff708ac14c86b10d391ab63aa86ac9ff317a43a5c7550e96171a7fbc601082e3ea427a466f8eb219ba7fac13d1fe703440374ff186a2188a7b3c0d300dd21e60a48f6690ef1bdc202466990ee21e4037444b8896014c334870e9fdf199c3a986f09fdb0ba42d74feb819201ba7f4c13f00dd054616f85b0829f054400d814e9fcf08e411b806e9fcb0acc361846c9fc70a3c14380e30262043a7f0c62f048605247a284670d871b0c363871e9fbf164c32147078eaa1c1a377c7250ddd3f7609f81f71fb703540374f5f8c62051c7af4fd98d8e1b0a39ac7470e693f5e318824305a60aba7eac6310292120c2344fab89a23eaa7e9c0c701493f4618d84f49ea315c40478f509f9f023c182836e9f9b0f341d94fcb86ba0e1a7e4c34f00dd3f1e33480528d631d4c35846b58e421ad27e2c3f50831198633086929f8715dc2d64fc185d20a1a7dcc58f1f711cfe39f85449f7f163c320475d8bc6277a32dc65b0eb91c563b487149f7b019c035819a9f7716442d646478b1e191a22ec4390831116622c806b08b93ee616b864689f3134427c471d89aa13640e5465f8cbe1c7238bc75f0e2d3ede1b0835f004d3ed6011814c9f67135c26c80268dc71d1c3714fb18aca0ef41ab808f06d93ebe2be855a9f5b1d54399473b8e7615127d5c31b09f13ea639a87470e113e9e2a2871b0e8e1cfa7d2c13302193e8e232836d1f431c543b486de9f3f16942cf8ef89f3b1c543b4875a9f3702a4053801b00c6043a7ccc0c5018e0bc20e4c04703913e5e14c80530d6619a63a286689f2b0bd41924f93806a07a40d081ba9f23011c0f581c8812b00c410d80949f1f038406f85d49f1b09141444f8b806617c40804f89883a17527c3c4a90b4a0f1a74ac333067a3a527c2c033026e01ba7c1c1a103713e067c08e99065e3a4a7c0c33506763a327bfc343068a0e1a7bec35d0ab503e606e80f89ef7037409b80f8884f109c2ea4f79868a0e8c1f64f7780920d240374f758b4216947504f7389aa17527b8c21d1ed93dbe15c814a9edb00c404a46898eb21a227b5c1e9008e06840e64f69808e07ac0e746d38eae1b4a7b3c62d1ec211a415887150b763d963308f638eb618d27b0c62d0d721b04330865f0eb61c7423384690b7214e431a4f4f8c620d640a38f4f0cc21ae438a8f5f856a17142354f4f8cfe1b7c7a781608cbb06c432e4f5d854e0aa40374f5b9eb618d43ad86610d721d2415785410b8d3d6e29b853b0b8e0abc7acc74b0eaa1af27abc0db01fd197618285e7011e133c27287290cba3d5634a86e11e86150c1b74f5380c6116a3a0c6e50a8a197c3a043eb8ed21ae21f2c3e500ce0faa7a8c3bb06ae0db27a1c5711e853d0626785e90ad63d027a7c4af06d93d3638a83f3060a198437b84009e97134c2754f4983fe0aca7a3c34d0c453d160a482b68d771d7c35d4f43811e083a7a0c1b109c93cfe1a785328e771d7c39d4f3d84860ad279dc62f07e6119279cc62f02920aca296c1ff114514ae295806d0a59) (q (ReplayFast.packedGroup 6 0x29ba3cac795058a265a472c1b104b51e5649482db1fbe190c2a9859521ee12543ca48dd8ada23723cac92904920afc0a090ed0cbe1d9416082c30b7e408c2b788eb0f221e5447288ff013e23ca87bc63308e943d60a290f387e6119a878c65b204543b6233846907e60d6c56250dd8576175286bc149219d119629f84648df3101437c8704965f01cc01345bf8bca178c4ee427b88ea12cc4948495092e16fc59f8b2f15da041430283f506b6119438c86ad0e0e106c18c831b16a23f7c2c9850105a20b5c0e08a8d048609ea2dfc97d0b7e24a220cc105087610623abc24321ad16fe2df90ed21e218b486e90d521561c6438387571516299c537810508763f12878c6050bfe2cb2876d0d521da42aa2dfd0ef21aa16fa4f2c56d20ed16fe31690ab0e3e197c7ec876521da05144f28fdf05a216fc48a823f21d7179487587428b7f16fc30282b114dd43be2f882a50c4d43b616b8fdf05822796873862d0e32197c383876513ca08fc2f2874b21d714dc81149e5a1ce27544f289fd21d3041418d841aa1cf180c3028b28a1cb04b408648dd8ade2372871c4d10c061d2a870c1ff1fad1d5e0a482430ead437e0b3816b1bf543762ec85e31629436e33b875aa1b301b40348462a1934324540470b8e16106222ec3f108b9435e11f89b8a12704147e247578eae119c2a09092a1ab0fd41f98af6a1a704143028fc4a1a3090c15850cf9ec20ac2866c1330225432e169893ea193193454550c781960e2a2e3c6ab0b8d431603280690335430e03183eea183050c158421f843e156a85fc12f021906d60da90bd8afe13ba85dc57d06253fbe12082b4878b3fbc1e2407d80fa02a285cc0771ed942de341816085f30be418750b58b261902859c6c70de142c680184dea15f0c6420b50ad8a06188a855c14508cd427e2f0909e8e171c2c3a150a98bb60fd421d9026a14f11bc83750a58b260d1c851c35509f942862c9850109fa07bc29a509f8ace41da84ec1ef0391426e16e86268d8b0c1c3628052a13315ec2f9863ca12f0d1c1a48622a12b01fc1d944eb8a4613aa849c65f0e8541ce2bd9072a04f0c14813509180f6028a847c5ed20aa42361aa8626a117038c844c13102191cde01183248ddf0b74322443d83f614ba1cec1fb0a65067e1ad83f50e621cdc38b86ef0e1611b41ce817b0835027e18d858b06b60fd4317860109a2178c79d871b0e321bb439a87070e960e741cd875309f2105c04f833f03b6067c21e866b0d22070a843c3f508763cec842c41721071c1c38c46a18d4219aa840c2dd0c8541fe0d88f5aa0fb01ec054422b8cd61a841154fd18ad23f42813d0271ebd41ee2f19022a0f31c5c7af50779f3a408a72ec56f204538e671c86151cb941d638f8fd9056541ce2f98f4aa0e301a4229862b1fc2189a837c5810c793f4e03d8fd2a0db01ec052506b87960d741d8506989be1004833c6ff0e59419606480a69b0f110c07b81b11b0d418e24c8f9aa0c30fd41ac84648cb3165432c505b83c63e5a82ac5ed0c4940ee0fc852ea06f0d6c2324231846208bc037502788021bec38c4f4582923d12807c0e302193fde3358fe58d4208b27f1c1f91fc317bc2974fd1860a137a7d1c1f90a653e6e2ca86409f0f031c0534f6f85ea0c9a331c71908cd002600486629ebf0d6479d4f5b8bd2409a7a4c04120b53d163188fe49e7b18bc7d147718c5a3d6a3b7c1ff20bd01fe021807e8ed3093481d475f89a23fda3acc3591ebd1d5e1698fe08eab40dc7f144eb89a613aa3a9c6011fa11d4619e8f868e9f18c47a2474d86e641523a3c249201d1d163188f488e7f01147cd472580ea3dba159c6310565137e26784de89eb134427a41b3805a06ca184c02f06110c1e0178306861700bc185409180520242083c03d020d028601d80a0838b00fc0e241c7807e071a0e1c03f03851c0e3188f3c863f010418f432180820c8218ec041063913de26884f68df31d7c37c46778ed219da379c7690e051b363a286cc8d3f1d1434f46d98e8a1bca36bc7450db11b2e3a986ca8d1f1d4c34746c78ea61b5a355c6c70d551a6e363869a8d0b1b1c342470b8e4a1c2a37fc7250dfd1b9639286e48d071c9434147298e8e1cfa352c7550d491bee3aa86fa8da31d5439446c58d8a1b42389c6c50e251bd636286f48e731b143b846dd8d8a1b72390c7210e711a8639086a08d231c84348468b8e421a2a3a4c7210edd1b263ac86c880131d5c004468d8eae1a322e3c7510b8d1d0e3a785c68e7b1d342e346778e92171a2a2c7430a8919b639e8544818319dc06040538cda014a335c66b00a5199633280528cc7198c02942af8c620aba15bc631056d0ac631882b0856b18c415a44698c5e11a2236c62f08d91196317846488cf18bc233446b8c5e11aa270c4cf09c1138e26784e289cb133c272465d8ae21972828c04320a13e960228fa4a00b17c48024fd380863f4a81fc3cd207d3d962bb8f64a04315dc8104095819a02527cac0491f293e0e0f48f829ef700cc7bd40f9806603e27b8c0751ee1072e02381ca839b011c0e641d1808e0742193c049064d0cae024832a864b0124192432380920c8a194c0490651073e02381ce837300d40dc40998062026204bc031012d06ae26c81aa85fb135c17e40ff806603fa07dc03301f502a602180a88a0313542804f578066) (ReplayFast.packedGroup 6 0x481e5cd812517f52c262858b08a3eb09c414b4abd8a0a2af28f8d1f118a60cdc6335011a3ea40446085205825204845d5520380e6028a900cfc70c321acc14d51ff8272118a8fec0bf01622e2a8fdc34d062544fe26984d5165a44fc59351f9825a036c07d51f786fe025a8fac1e103b630028f9c02f005a30228f8c33f0676312a8f7c0b5017a2db28f6c383062931ae0098055012d09a61348c6a9827304c61881d71841304e0f281db182546fe1a391bea3d72eac2558ba8a3d32fd40ab8bdaa3cf2fe40ab8bde95c72b8c54a830515892cae5d3841317292ca626984d516462cac2868b28a3cb04d408051e382be478634186c096232c342828b1095432a945508507153d477e06e80fea3bb27e428389fc98d7134c26c8c6a968f30f430c8c68968747745a1850d168d4776283850b1689476e1f586a2a3b3006c04b51d789ba2fd28eac0bb1fed2bd6020803d17852bce26984d515ea141c57951d38b9e135426b8431085e0e8c19251c3a386184c30a8c38a387310430b8c6ca37b46f48e151d1856a473e2a1846aa39b134c26c81f5037541a62b4830520d1471e8e38bf4a3970ea489451c988fe0fd42334235846a16c28e3c4af1895471626984d70625470e5fc84a917f54706390866aa37f135426b8421064d46f625684af18c146ee1bc834b062146e613a8bb6a36f30445d98259188146d609b8100a3670d2c067837b07dd46c65b8815d175d46be60284dd1869451606791448d431a8411451ad98ce16946184ff18b920d4c7f850978b92425a635c1f303752f2e62e8c6b08262f2a8d5c1eb03953d261ca8f48a353134c26a91a780d601a429751a58b9218f2158c71f1fb20ac28d1c35b08d1468606a83eca16742cc1e1519f8afe3d2a8cec3490a61466e1a3845ea3330bd418946cd8d9a1c3a8cbc1ed039946560d081b6882f0fd420b51938a02427427e519189de07d47a5518f819a03541c550c781a6431a8c6c3f508d9462e2d982ef0c5546267ae806f0a5218aa8c3c10d086546160f981bea0c304cc23149e593ca41828c1c2d71fbd16d67f385b38b6a151c2d9475389a21d4a8c0c59f073545fe16b8642a2fb00840e4517b820a37828bcc131022545de16b8644a2eb072c143517386d20ee42d65171892a42d28b7c497216945b6801871aa2d71b943964f47862e0d3c7a3516983ea06fa8b3c34f062d459611f8676a2c70a4421b8626a2c309142ea515f83fe0aba7e5c3cb1f9545768ad8133021e3e9420f8285223d456e07280e7223f186c2ea41098042006c084911e822304448acc0e701ca17528abc0730186028a2a5c5470aa20e2a1c8c3910a960e228aac38506ee156a8a9c13501f5454609881ed05020aaa7bec313061e15f47be45a986a60fbc2d485a70ab5453e2b98530a29b12fc2d8514b8bee13ba33ec6dd0cf94526077825907fe09b44ed514780d211828a2c37f07dd450e06783eca07b165481e51418a8e15441c6513f8a0a2caa89ec06d00ca0fb21c0c50506110dd61ba83810ab5054e210845a8033006403740e981d201d415d8152a27703a42ea513981920e940525137834a06ea89ac40d08b544ce06e80faa26309f42ea512f89d20c4a896c075012d44ae13a819d038d3f961028fe4814301c4050512980e6030c05251278ba20a2a7e4c0371f91001e7e380530cf61b7408380070639277e2f385e90bb6277a20bc5fd087e11fc20b512584861dc2891c33d18cd448662c8c1d09e631b228ac66b0e42145288fd057085d44762fd87709edf0d0c7b74219843206e288dc313070d446609c8100a22f04f422d8067033544560478164a227032c04d5111825e044a7d5c0c5014d1cc603d814c8cb705ec694427b81ee097204fc2c5013e11d424a849715b62cfc13d82c11f560b0c4f5873111ee196c81550e3847e438a37cc43907e211742f580f70df13eae58c824905b643e487f8fdf0eaa161459d81c10c023eaa20cc3f10831443e2f18e5ca1f3092416d90f921fd44361ac836ea21703dc20444479f8e111a884c7150cfd441e2ea80eb07f6007c0a644478e1e111a882c5ed0c45440e071810ea2031da40e5801d029909e611f827894a7296c1dd8a52a1ff0b6c32150f98aa60afa856c437215920862f88820a1ef06b417f84eea1db018c07d50d5811e0dba855c1b10bd213823cac23f0e95027e04f826f04f60b143ca90ed093242ac0a490d508cd42ae53783f521551e5638f8fd90f2a0b4c1218a8982920ac23cac26f04f60b1449f409f92520b6432185951fbe027c3ca90ed0e321c7c7ec893f132e0b2c54484b3092a435487e90f7029218bc15a8969132a263c2a090f8a1fb0a8c2f6862695130b2c876871f1fb21c6424d8a89029218bc48a8241056a25a44ca898f0a820fcc87cc5dd0bf61d2a544c2a30bda2a242118626951317b4151900711e70a2414681ef0497092c0e54821853e189a2dfc53b2045027e3ca892905b23f7c3218595013e43b432f87650e3e3f64319814508ea12dc24a90fd0b7e408c29d90f91042207c5338a8911e6296a87ec29d05920a2414382f103d608ec0e580630042043a04fd0ed0cbe1d9438f8fd90c6624a411e82450b7e408c29d90fb1042207c5338a8914b6027c537849508e943ee0a482b4a1f30ad487bc241122943b6876814914ce407c52d48f3813e))) (q (ReplayFast.packedGroup 6 0x56c65b4e038a0a380a9a5c3390e1d4d26245901ea68f05ec6a947718c0a1dc2159c3eb0e2a0fcc0a382b2a68b011c0248500a24b17fc8925343891e407a9a0c35906d913de2c3850b0bf613da99fc02b005e102299ec23d057d4cee35184d10c0219da98cc4d126311ca603191d88b333e3c07f45638dfe1aa21b4c3050bce133c1ac856320061b8c3948fd10b320da299cc7350ea54cde1ff8ea2a66b45ac886440188021bfc3a15333804a0c3496942b388d6150c15953318dca1aa2997c54305694cb60a392f8a3a31c541f591d0a657006c07d53298d0a057a993c06b264b01a429a5109a5f244240b15323a56e4be2990c6830d314c7e38a846aa63b055c71d531b8d7a11ac29f874aa63318043a553178876101297fc59525fd4c5631887190e3e1d2c7ec8541056d4c4e1a6830e833f0c6c0cf8752a3eb125c8fa53119d5234cc0c48de2a5ff0d7497f52b987e605241ac92b91e71055600f802302a94c3e89d8154a61b170c39447958bfe1e52106c08f0ae208326c8c35706dd330e6c88e2b02b6330a985ce791c2e05fc6ea527181c649c2984cd2f1bbe0624752530787e6123c982c35b08d94c0e2478f5ea60305dc67e52ff87960ed25a6cb4d0a0e2d4297ecd9525f738bc0ad8cc6a5f30fcc97a52f79c763a040ac8ccea5eb0d6423552f380ee025a978c0cd01354bbe2a38551070d4bb62f3855f0a1a0fcc182835909be45b423552eba5a64b541874fb5803e3ed2974c1451c414b9e02986f507854b960b38e76a5c739dc6ca81571c5d4b866ce8e3b02b6333a96fc13901f94b760f681caa33701b422f50a388be466c8515095819e49ea61fc5530aae156484a4c3b987e30ec33b52db87e611aa96cc24f258a0afa96bc53309d946468c885331e954b56969806d069e06dc27644f98b160c6c0cf84f8a5a713bc8c881b69dcb3bd46ca83ff1dc940fe2bb859106ba40fc1d8922106860e2a2a2c3590a8a1ca47ec871b0eb14b4603a8098a59f08cc966c5790b614b2e121814907ea3d6486852c9954a023c47642fb804a0bec95f52c786920c8a962c01d00420532961c2412181457e120915ea58317a435f86bd20061a94270861504b52c262868b08a20344040e74001807a0002001c3330005006601b80188d9b0ce436646c5865e1b120cfc48f033d421e2fe9086a0b3012482c4f3d86b23cf2909c11b2425042602e81088833181420c50278bce409a838c06b20e14afe2c991928ddb0114376431f86760c7a04fc47d013d4af61a6845e8ea302fc3a844fb869213ea1f1c1f507c54a661a99298a47704f491d523d825a48f2912c4b9244949760fd925ca45f131491747538b161d4a050c0ad014108660f8821891bb158446e522180e648828ccc13522650d0e1a19198a5770d348e241b58bee06d27cac3431f293e0e01a8f82a5731b0432f846aa56f1b0c15a52b58a4217bc80352b386aa118a7f4c1f71fd14ac60f881b6a55f0d4c2d581f90a69001e067809a800701042098001800e000c000867b020d4ab601e811f0ccd4aae2f784ec89f713ec19252a981920ea483643e389d206ea00cc3db07c6006418752a7819a49ea952c0c721214a8e069819aa543033c1bf912ca53f04f40cd50a1a14214aa041c3a920c9020604180810ab54a7606a81f90b5608ea94dc0d307dd4a662d58fa2a47f033c91f5297875203241f34f678b220d742bb855a8ddb04bc7b346cd8d9a0c1a29ec5430a7a1bb439a839b0b3e13d294ac0c700fd4a4e1ab8368a52317b485350dba05208fc86d528f868a0c92946ca1d092e28ea945c2bd0ab54a2628d862aa4ef49dc1c350bba1760e321c4c389071a15f48cc528784920b5493c528589ae134c941c06b06254a0614e8f8ca4ff1734144527d819649ee03a8f6ca4f30a8c14452778b063db41c852758b96188a3afc31b0a0e1d7a939c42b021d49c6098827f02191c3e7e3870f089149be036806908b544ee075913a838706740e1526d86ea025a935c34700dd49a61c99128a4cf12740cd51f7819e47da932c3a901920292931c01b01454986260813d08c5487e1aa921e8cf319e4083467d820e19f4190521f827a487a92fc01b1ed91b363668444a4bb04fc31082aaa4b70d3c189525986920c9a8cfc1b7233e06ea92bc59f079149561c18096a4a704fc310835508bd49460658f6c85eb0bd41a1830ea49f0d3422d524d893247d2925c1fb00dd492624d92478b2a190a922c5210ae616ba921d159021d490603980c3012d48fe1bd8096a47b036c087523b86a21314230523981ba483a91bc00d002a01ba91ac00b002601ba919cf8f01f548c6031806708c548be1a880d307cd48b607e8f8b1f1d1b1602082f30d8948ae0fd8530a453099c7bd407780ee01e42ad52278846488a912c3510266108c22d512f869e44ba8cac1e923290c7e17984f3063d08d62bc8234a44704cc881522181863db290fc031019601ba1d0c3a10756156a90ec32f05e60c7418386c90da947d62ca8648842307648fa4209841214ec108521b896e066a90cc1330846043a35ac03f0cd719ac35a8296a42f1a440e352158852039c087521383be09cc14b5211803e0292907c13901f53d4e1d683228daf019c7a941b383aa06740d940038dae3f1c001831ca41b104c5e64fb380f63eca905cbe309562f7a904c0af1715) (q (ReplayFast.packedGroup 6 0xc1499a4f55811e15c47aa47038036018c07e4419a05606c420c87608dcf0fd4245903682c30d640a387030dbe1b9c38a868508d2129c0b0470386b2051c8d184690e3e1a147ec81610e0612bc29d9340a347051c25384a502c24d0433f853b07d61c0a240c1470902468a998d33104b94db62bb93b0a6a30cec9a853338afa4cca96cc20125b1042602b8108a29315dc9b74fd18bce3f42855c56b2155436e1489148a073179486d46b5805a1ad27dbc0650a693cee2bb85ae987f25d44c9831b12bd1d2e2b492928a6f40e475242b38566177429b864d0c961d0c9ca8c3f22ca1d2c9d58aa6987f2acc3a5c56d20464db43ad4537a72a26049ca8c3f0596243a200c5dd099e100418285691f6d11961f98465204614dc29c874b0e323cea9d4c5770b1e0f6c9bad00b0b610ace61f82b2a6db0fac9604c3f85a630fa58fc631163d0ace9ca890f26da0acc3269395059626029b6c5dd2752192c9ca937505a623ec3b888ef26da2c629d8c3db0b614eae1698770a7534c6c4c093958bba17fc9c3c3f32339150638c871f0e963f642a082b4a6eb45944be48fb8ade23ea8cdc13f23360aaa9b6c3db26cb163c967531b8bea429a857d0b526da11f485753178a16141c4fc52f5828e43ca96bc57b26c94a4e18292928e830d5c3a0529387764a4a960c24305a643028e7d1590219467616982b6a2cb12547df5125868a0fda87bc02301f543862a8838ea1ab176c12182930362457c20c86bca16f43dc7a150b188f21322849ce410c2e38d280cc575203141e61ac857121a9413e0a392f49f6f1cf430990b09ec706c42b592c09c8f16448274c3fa6ea177412193aa987742dc3604bad80ca018c1554401899e0c14200430d8afa3edc013830d070d1d0e3a182b3124909e61498278966b27d424690790e0929fe1f985ff0876420a159c2b305ae2cd41658a7e966b24e44bb82b305a217741f99125130d29fe15982d10bba24e44888243052603dc9ba825c94634e5453f49f58bfe10ec2469092856f090c317814927364c6c15b49f18af216ba4f0cf63055d23ee7b190e091e312349d444198d4a096a159c743056610649c382c5147522c6887814525ae1d6a43bc5dd262d106615985dd0bfe0b14160841913ea0a4c11f80f704ba1a8c23a8b350c5e0fcc51844198c8a3f7c159847d0c5a0b0c16085dd0c9623ec98a88770ec21d6c37d870713e213448b2841913c121de31685ff0bba408c8878537116223c411f887691f7493480688fa9663154c2a68f65079a08dc11c85ad233a30fa51cc063047528c68b28c3b236a2eb24d2c13b03350ace3a182b3127218c45988fdf147217ec5188b1f05962692598ce47056624e459884d30be60b2c2cc89e7029e03dc16981431ad52cc65988e478bfe24e42ee864508fa4ea2598d1cf201a24e43038b311fbe1434295814f05a6050c72353af81ee4e5a43bc0f710ed4c561f983f1162d447610188c18042052a159c2b30e862492159c2b305a62302232c7610eb61d2c38a8464a09f0f347e14c47a2b204521f3c35307cd0ace82782b3118211d462387430bba447451d8b350bfe0fcc0a3874b262a1af415b511d8c9617747ef911d239e0fcc892511d8e8617745188a3907e644729d6c5910b61473e8068b3285671d0c9d682b304862306542864b201a2a02159ca3b1412090415989a50eb60b2488788c0856f473c15b53ad94ea090c5185083820a12340a28fc52106119a9d5c29304f54ea616982430c620fcc0a4939b08da4e9e2a1853f1eb21d3a9cdc2d30486052498a52db8a1613d23a1d2db058a24e416c8977028e4e6c1f9864508fa119c488814707e618bc07b8742a74b08cc7b253a38876123472d53a1826a066a81fc3cd207d4c360ff856526194dee0d0937aa73f108c144539d8482097a9cdc2cb25b54e6607b8241272f06c4855872b8e56097a9cac8d10cba29428edc24103fe06c415a91db04bd47868f08162a72717f443b53918102052a43bc5dd07e210ec33b8876a71f0fac393538d848a0a7414352dba5b6261a7d3cfa7260d4b6e16c93869e73052479c86c11fb2197c3b392daa71710149c4c56304b94e1e325900d13054d5632186450b2a126a96dd0230a724b6a58fc3f301ee177412081470e8611ac2a1853f1eb20ad2570c23d26a923ee59989f315c223ec80f8f9d205527c62ee89f1163e03dc98b47438482177438c871f0cbe1bec3528fd9080a097415a860f0a821d0a96bc71521e54b560db92d525ad4e160f5823aa7070b648065381800e4bc42d8537f8aea18f2131c2630ba94df632e8b30a2e715a418283590b1e15d47df847d1ebe1c6c80186e31fa2140c8b9537b83d2072a9bcc2251ec90fde217843307ee0c929bbc5f309dd4dd68ed92c2a6e7028c1d953719a8e37f40b78e86a6df0f341ae838a862f0d2c18b530f8b8a101247fc081261d23f647e850711fd4c969598355264945962ff9164a6db164c27e5067a0ce10129b5c34d062d1d063a09292a6d317cc9b3c57b09dd4d9601b803509dd4d8e240901ea04f0fcc813531787e24c5a085c10b07f203b29b0c6ab0ecd4d7e03b80988ee3090c2f18770a6bb0d04387530da61a0ad29adc14708d54d662f1862d26af0fc498c477187e21dc29aac10303820a3a9a9c5f1053e18a29a8c4dd06114d3e2f792d2a69b) (ReplayFast.packedGroup 6 0x193c5a78b52969b19343288b4c9f8b3a8c2548e9c9f5b113c8824f0f89a2162c7874f0d86a23faa783c743130935266d18f0d07fe3c1a428c74310a123267d68d4911913eb6467848d20c623326a4c48f119d30ee293852900dd2d4602c805708b501262c8804900860d747e64b3f8aea163c9ba4b3d8b264d1259dc5ed20dd2cc628d84fc95db04fc22d4aeb9fc218aa574c0db21c92b7e024926a95b7023c61d87449513078c8ea4a4583c63fea50bc2411511280e098910293eb1254322498b975a0bc23b7c1691a911d7e1fa93048e77090407b870ba3c20ad2382c345064d1ba60a38fee8a730fd48274371891e11a21b5c3710a720daa336c4d509a614c22fbcfdf039517d62b781ff0d821d940a390230b760ad2127c1f5037108061278201057d17c603b80948baf17ac28bc0f704bd12162b6902888db01d401344178b160c6c268866d0e763eb437491810ea50c660e08035006609b20e0c70b272a11b40e087430ca212149e1840d0bea0b0418c8fdd27910c66160898b08da4f0c385939503821d0c23f90a9090a0fc420685f10bee17d42e4858f27063efc24d85171422285c0a48f651ece119c5018b310e3214043838319082d145e9e1846d0e1629fc9ca446da72a1c2c2fa846d090a2b7c32c87430ca22cfc8169383279912169ca84850e1513de16c928088db1c2c9ca846d090b19342eb874288db1c2c9ca93c308760fc44c585f50ebe145c27b8743090a19442368a8d05ae1c1228bc75f272a1c2c2fa876f0e86145c80a8a7c8edf4f0c2068fbf0726127424d475f87261c2c9ca93c308760fc4206898b0bea0acc27b8743090a194423687050ebe126c7df475f85b22912382cfdf201a2d4227bc70b272a4f0c21d83f1131617d428b84f708da11f49d944f796422cf20e0c5d70382145a236c58b0ebd070632c939527860fc438585fd0876262c2fa82c127060b649c692811642191432181c1020611f42c28fc50e121c1439a871709ee0d6c3af846d127913de57684f715d1175e28b86590e164f0c2fe93950876192c2eb82c127060b649408645020611f47e287050e2e4d24879814914b5175e9ca93c307e21c2c21d898b0cb24e0c16c8b210c8a190c23e858515b61d7c59d45178a2e175c160939527961c2a2ebd3c7272a1c2c28b898b0ace4f0c2eb876f13e9145e38593c70c9624a481689230e164f1c32589291f7e11f49e193950a2e4e544948fbf08fa2baa9e6ca7d056628da3a0c4cf0e814f0e9e193950e1617d49e693c70c9a192c3a1916512520b04159893ea79b25d4325897112420acc8168934a7970acc49b53c9948a0acc54653c7a72a1c2c2fa892d05660b044a153c385b24f1c385939527861d0c3228495201a192c4b853c78e164e549e187430c8a12542fa89749f87163c7e153c385b21c2c328864d0bea40344cb5395a72a4f0c385864d12c943ee0a490fb0b8a119a9e2c3f508db052423653958cb2254c4b1835b278a3efc23e938322ca0b0438585d71266258448f81490bfa0fd49ca53c5a7861c2c3258968a78717d44b653bf86920c92258c19309614ef616889e0a5eb068c10150f182860ad281fc2c1029d3e9e043854a9e1f0d6c7d34aeb9316159c2eb8aea965b41dc8794b2185b23f7a105c20f016e082a541c4430e8523d678781751aa523c60c981648e171c2c2f8897e8edf43c4382470b8ede17c49de898b0e1640348168fbf08fa0b442b3894106b621e23b7c5f10ede418c4ae476f8e164efc478876f11e923c61f985f111e22c849de898b0ace175c0a4907708cd23d69df85f111e22c84385898b11ea2cb45418a5d14e210e49d2902714a923d681688d48edf1ae42f888f116424ef43b785f111e22c8438588f5205a29a2590c483091a2c8247ac8b1277923c616485d70be21c2c9de8fbf08fa40341689165207e23c4816894091e31dbc47688f511e24e0c462503f8be21c2c9de900d05a245949c1902d16362bfc53d877114691d0618285690e812cb6816870a91e318144784b15a74a40fa3a0c3bb0e812bae83b92f48e1717c49e1895d0e1617c4545c65913091c2e9e193bd0be21c2c3278aea8e174ef42f88b151316133c2f885d7278a418c59683f1090e10e492382d705b22a2c3858928a78b193c9de53c393164ef42b385f10bae4efc4bf93c1a0ee4d0a9dfc5f112d52c563278b148e1718c412181050c0a1c2a0cfc601033d4ef62fa85f113314eee06a83e8952f196454b498d84760bc24c5c5f10bee262c4c685f712cd4ede9c18b0a931b17dc4c6864b13124e0c9db53b9884611629dbc92713120acc80682d712754ed61a891a0931b17d42fb898ca7670b6432253b196162c542838b0e96232c245885395a73611b25a7c50b0a0a2d3a925c4950ddd470615182d90c4e12cc32244eb8bde13aa87ac6d11fa142be11985210b6513ae2c784ea8a274704289509f81ee023c8845087890643d280fc347064d3f7616c935489d715cc2909245209a13ac2d68fdd0c493cf61a9924a941b15c40478f3c94170a8c3134a0383d6069e0d381c88a2f145c32c8a028a2f0fc421d85fd203e0d6c38c90870e0e0c6c50690af0a2e427c5055195842e46529b7c575268317b431e53358c3e107c2ea52a784364a9a8d1c251057d03f604c809b25a24bc4889801b00c603f4971502b9fa2)))) (q (q (ReplayFast.packedGroup 6 0x7542a7855509aa032c18881cd1f2a3dbc1da8493250a066a0e6c1d517862bf40ea84d309ae47b495d84d309ae496c5e58ba5181231a419880b306ca00ec26984d918e2073456b81bb181e00b40f091c523ca3ef45d7849d024a4b9a0e6cbcb0aaa0c442a7809d0766073456bc06d238907365f2814518e2134c26a84d915ae2b6428384f315ba307c9a981cc986b075460cc4d309ae47b25e5c4d309ae2f2c18a8c0986220e0c6314bf58c4e2f025edc2ed18512f2e26a83931f2a0e545e1cba50706316a5e0c54f09a6152426a852b279616c25d2c4d309ae0c52188c4d309ae0d2c1884b87a0de4712108c21118ca0e5462e4acd8a9e190226fc1d5232e4aec56691bb09bd2b465e58ad1081e10445e14ad198b210545e34acf825e440a26fc54f09a6152426a8acf15a22b542b385e120461d8c80184df0a06141428385ad20a62652236c04501c611b25b4c34b23892cbe7de91c495fb153c573d17f029d2b9626984d724b50a6e14d91c48a13134c26a8ae715ca141428483c485370d3c5ff8bfb17f2153c2a485c90e71037606e829a872f31c45e48613082644fa14dd1c500d603ea108c3970732315a0eacc4f04222e948fc8afd17b6075414d8bf5096e31440bf8bc095fb0a6c5fa821123322e9239cc6230b5a1ac6309859f1329194e0218b2e8c93032c0cd429b84222e948fc829a85cb0dfc23d429b978208445d2816702de2f6c6218b8683ab075457e8211174a0b945fa8b690c6647e49eb8bc1186a046c629829b095a47a4626429b8b92261432b86270ed64464358825505350b9609a92a283ab07542e48afd1896313425489850c4e08449eb8ba483ab2da416681d515fa08445d285550a92172431e920f0c9211cc00d91c7071626147b6910527b107561088ba50a9e15242e481d5189a04e45b4937f0b5a16c41aa81f9231e11ca0eacc4b067a10dc2cb8afd04222e942a7854909aa13642e486430b6212a48f891ab130a3064313826905ca30248f98bf503aa04a405e80530dea1ce41e4865306ca18cc23b8c4e9687134c26a8b4295fb2bf41088ba5028a2f6c91c8c4d04222e9430b922918694cae9958f6ca7b34f5c82a4b6988ea313a57ecc4f08ea313c57e8b6917ea08445d282cb23c92da6166819127b22da48e393eb86fe001a9ecc211174a05649ec53db8036454a57ec211174a172457e93d70e86261431391e9859644628d2c5492349310e02193da8e0b135426b8704984b0b2c23a4679818a066a324c5550a92454c23a847300360b341c590c71ed90846108864927da0bc4108905d23d1084610893ed184a192461a854f0a9217249f78c4e84234fdc5b480cb27d6192461a81230ba20b8462190c503361c74097813d18320a1c5e08c4d04e2084406c891f124a1abc21c8678a7ef05745fa93f585c24fce2a78642a7e30b140a753ef898613046258c4d0c4e16c42d2861713294fb69f68b6902ba0bb45fa53ed85da4a9c8f451f1807e47c29f5c649186a134c26c825504b2302410e81bc88db136426b803108d947c69e18c1898a7134c26a81d303ce078c6298c250b560d4c297424f89a6136412746498c924fac5fa4649a3e2034c1728c43134a153c25e8648a7d74fac8f8815d16d24a8462753eb97b64fac0ad8b68a7d70bac5fa8bdb27d605a45c353eb97ea2f6c8f891cb02da31428f8c02b27d6306401f93ed05d230940eb82eb17ea048462585a523e208aa9f6cc4b017e02cc05c8c25170e4f9c5b451f1865a47c29f5c1ed0e3947c626984d518960cf48f88c4d0c4248aa9f4c0730156028a9f3c07301294f665ed923927b119261688648a69302bc05d8b82a303153c2a49349230216ba9f2c1ef16a54f8e1518c0ca7bb4f740b3816916f12efe13b8bbea31f15542a4918f07164f8691a8094a02b134c26a85c9202a18929efc4d509b207ac0e651b9a3722fc29eecbb702f62df29edc03309b2135c03d80dd004d433e0a48483219d2f665dd8bcd09e62f0a5dacbd3176a09d45ec51b9a3722fb29ecc4ad189946ee26984d70b92429c18a4c4998922fda891d12306820cfc6305123a24631b28cbc4d309ae46ea624cbed09e62ffa606c4d509b2465a605cc4909ba302a5cecc0d07fe2e729ebc26723694f568eb8bfea3c3478461551cd97422fbc0ab8bd49fe707ec26984d50b9210f47f991cca7a71a6c107538fa1564e3c8af501da03a4f460ae815917314f3e0a38f0ea79b07ec5a953cb83f219b20dcc4d309b206e25f5cb5f17de081c5f553c9976a2dec0b78bcea03b40745cd53c786aa19b29e1c1eb0e394efe03380650cd94e566118c05040e2d9a601c1df03c6300a9a4c4d509b24d229bac1ef03954d2611b81caa39b153c2a485b086e30d6c1b8424f849e4732188c37b06214d1626a84d7084a0c9a982cc0109ba30627f6c54f0a923fb2893c4d509b246ac89351d7a3ae2faa392c0e30e49093e164824ea503189c295526b871611e28f0cba107fe30928c0c1ef0e39441626984d521cb019c032852ea153135426b93be842f134c26c8217037307c40dc508d981e1374627506f8aaa134c2a484d706960e3418a50158c4e0d5481d4ffba38626527d9c0e31f653fbe0f582f09fd70d542974fe1a11a14ba7e6d2311f8b0d441f64f2d85b627d25a9c3530cd92d3e7e284af095a3cb25a6cb4d132a) (q (ReplayFast.packedGroup 6 0x11b43098b92832b18645a5412d815e4fa41e98b89010a07542368b9309b2134c10c8b7f09ba00c405584d506a204b45bc86b1170213cc43f8fe9224e2e1413a8a3c825b0d440968085015e4fa41e98b8905e607542368b9309b2134c10c8b7f09ba00c4055804502663fa40378b8503d62e0427981950d9e4d441b283e9244a3efa0cac19d00a2013c348868b0e42071c0d982930a2104b605793e907a6075426c84d304322dfc018854f0aaa0edc433922500624fa426c81d509a608640578b7f07a6219c0228393171202142368b9309ba014405585d10b922e340ca830b170207ac24f806f170a04b486d8b768617021417984dd063e1b5434486c903660c2c12a83ff1eae2dda0cac1d5079e0f4417480af27d207542368b930b9218a40ca8b4290cf0e4c0578b89010a07542368b9309ba173c2698b7910ce0d441e78b8d0862104c0ca8b1c90cf02bc5bc808505e607542368b9309ba014405584d309aa2b745c691d308260c7459188670daa13cc3648b8106164f7c0f583ff224e01bc09b8b7695bb02bc5bc808509ba075402780ab09a613543588b81063e13cc36d887f0d223fa48958b848d63011c9ef8fe9224d0f4e05793e90d620e8c56e80af03aa4fa4042846d17261364269821916fe13741a286b107462e449a28b8d09462e345c9808507a60ffc8fc8b7687a7134c26a8b0307a62c2c8298b1095bb2e440b98b7890d70e94358471d810a0bfc60584f326091ac626a84d7251d11b61a984de87870bcc18e41d581764d245b280bd185207540b99129075230ba0eacbbd08da472c5ea816d185d02160ea92bb03aa134c26b925b010908462e48bf4810b075435884d309ae47b404240dd89a6136460982192021021610880dd03b60f0c435808515ba08440e9871c95bb2b746098bbb02ce2f4c0b792a517012b7624f8b9f02ba2d8a1e1c21110d602141348137202244cc6068281165e09a48088c0d050207845dc816717a1084643581d50d62021426984d704220f0c8f6813716de44cc0ac8be2878708440ea86b109a6135c5d583150706314c5b7421183aa1ac48cb8085032246f40ea84d309ae08440ea86b1232e02145b386b103aa465c891886b01ba2b741e18b69010a04a41488bb3186a2e1c5b680530dea05645f38ba724522f725f3d19717ce04dc92b8c5697cf0e4c5d48b9907920e542d18b771fa62e825b6cb69010a04a41488b8700a61bd45b64bb38d6207548cb912310d6037456e8b69010a04a426984d70056014c37a8c5323da2db60ea919724ae2db21e1cb69010a04a414881d5232e134c26b91c5062a01ac1c191ef170e014c37a83c316da05640ae8c56970f00ac0168029189e2d5a5b4cc15093e2bd25b3c0ab170e47bc039925481bb2d9c06e8b7496cf075460c86b090d7075435884d309ae2ecc5b4886b23da2dd2435c1d50d622ecc5b485c90c5202145f391972246134c26b831506860d941c18b6b16de2db45b380410c3212ac05e886b23f22d5c0158c5890d72dac0208b6f0b9e10c45ac841310d61c3a5d9cbb303ca079c0f08c23042e30125d9cc4103c6077c618821718212da65b480dd810a07540ae8159176603745f44b6996d202145f381d50d62465c8918c53010a02d401481d509a605641a1919709a6135c8e2831500d60d9462b8c5900822bd48fc8ba698b3014c37a925698af2ea48998bde98a705740424b69810a0754358919716d205748f54add95ba07525b4c08503aa1ac48cb91c500d644cc0ac920a8d6307545b486b098a307ec7e44c4f96c209a45b34c4d817a02ec5c393e718512bce5f28157175d2b962e48af30c462be2358c6b115ca0752625c5e9272d2d9605d80b516c93056020803f183530260e68c5a960f2c143258b0697cf04a45dfc12718712e1e05e9208965f2fa40b38bcc965331b49068c5e964b30545df8c32853744fc594850b0a0e2c92108c3650629021604281d505362da41084ad78b4218544ca429b83aa2cbc0ea8b870536153c25b864085374aec26984d70536496c56b429b818a480c14d4bcb8b3e46b214dc5490aaa0a6a358c5490a9e16b48298c6318e21ac46344bc3895226125a1cb4313092ec62178ba5825e066a5c3cb6903a92bf68e1898495af2e4c2a4854f0b5a414c5c686b1171516ae30989948a13134c26a85c907b61314295843d0c4d137e26984d50b5640ea24fc28118190c4624a819a85370e345d241cd98d2104c5e4408583aa2bf404281cd0622084695d829a839b00ec04e854f0aaa134c26b85c916be00a480e80ad25762ff45fd919715ba4f5c74a8bf907662fdc18a925b17e218a41ca836517fe04ac30c8508810b2bf404e81d50a9e15540e68b872576465c56e83b3179602148e291f91f7a127425b8ad10422137a042c1d5013a2e1c56e8ad7179615548cb854f076600dc2e785d10b922f0c24f84b717ce021402c91c4893f07548cb92bb1762056c5b78b6d093e2dca5d8c1d5232e4aec5d48bb11756127e1ca849e97cf2e1c5e5812f0ba2431408982eb05c21c741434bcb95ba4aec2e7842d096e2cba5e1cb6b02b62e9a56ec4d306852b5e0ea8b87232e2f7c04e8bdd072a2b5c8e2449f881e127c26f4ad797ba15540ea91970a9e0ecc95d8be30b9e019c0359267243610b45f3840f09bd0e5e2e7843118b60e5c63441cd813a) (ReplayFast.packedGroup 6 0xf4c200c2690f910f4e134805b0066017c03087d7080214d430587ad08de4c6c16687b50f3e08ec3bc80f707a63652305c4010fa21efc3da850d0abe00cc01b92ed20560c140ad8daa88031efc2ed886b0f5a45cc3da43fd8bce45ca12bc305006600d401b8f1d1b563ac462a83fd0c16095c20045458c5e1512512c5750b1e16ba43fc5750b6121f685a8495064521ae23790208fd31fa4416486781ee21da41bc58d166120a62f1856d20ee3d7a3f4c0f70fd1207607b87fa8e3b17bc38e480b8bce15ac9cc47398bd615ac9d747218cba20da38ec035006e15f427743d1806a00dc1e8470d8ae23f3a288c1930a211b6e42a880b05662072369c08f01ee3232367c6170c2a3cda358c3ff1e3d096e149823f04b50cae195838e8d23133c7fc468b9afe32d40ad8e1e8a873f542a190fa8d13060c0bd8de08cfb34c40bf8cfa8cb712cc32046539c36196c6ec46299cce3a8426e8e8e8a23121c8bd450982920ac6158846689bf36049a68e20888b3a4499b8d80885f051c8ed43d3806600c401a8c8d040e36221e8c5ef21790f3e8238ea687630e3c1c8832b86ba0fb218cc81d04d220a2172c5e720d109a62f992d683ab091414e8318839b0bcc02986dd226a0c72063c0c7270902ae161814a80a344640e09232809f0b644fa4005825a013c5db800500a202ac5bc8043248248840e68bbd017e2f141bf8bc8839b134c26a85c903f20bbc119921f250102ae02780b301622f142368bbc80a30144096804f176e00140558bc5016602fc5bc8bbd24420b345e684d309aa172417782330c4a06ce5a68b4281570144096804f176e0014055837f22260b3423d40ab809e2f22028c12d009e2edc1e9804f000a04b45db8051179a021417f854f0aaa15242e48bc501662de4920838709821ce45e34051825a013c5db805109822f22028c12d009e2edc002808505fe153c2aa85cf0a92135426b83d3178a02cc5bc9241070e12dc2179259076244a2027c005009e09a402880ab03aa12f426184c515a206cc1a984df0a12490418541b3810a17242e786270862134c8e18af9164e0c141cb83db155502ae00282690366001c1bf92210616001413481b3000e0dfc0558f6d0036014402784d309b20864236912727be4a7c0e391530e0a0f442888c3c8367013c055929f04d2071c38282e5010a013c002821b185a31a462d80b1039a2e3c920836506560ffc0d98bae86570214934921c85cb0b3413482e500090c2e61680b1171d09a602782ed000a02ac90181948373006c7b681b3859247920cad1fd170602cc614405185d6013e0968005009e0144055801b032a2fbc05880a316f9065600d809480a304b45e78005009a4f72027c12d000a013c5fc92a117f9013e002812d01664fa45be404d8062136426b8652800b06cc05b830b065611140e38705000a309c5de80b71856104c0968bef01564e8405b80ad170602ac04282ff174247840ad808d17aa48741c9906c800b111419581c70e0a06cc056812d0156021417f84d309aa11b40ca800504de4f7c1778bb716fa2fec5ff8c4917ee104c59191d7212209a480e4005a7860654222846d0656071c382812d009a0144027808503720bbc5fd8bed18922fdc1798413064219f436d8005242d06e60ca812d05de2eda0cac44506560c2c0968195224e4f7c23685c90c52071c38282172386134c26a8a3f148228b438e8b28832b449c9ef846d0b9218a40e3870523721a2c0ca81b9238626141e7827504e60b9c60b43cf859a134c26a8bcd04662d320cac5c90c52134c26a8511178e2f345ec83cf032914462e486290d121442345d12727be0b9c5924689810a0bfc26982751836308498284130c322c9a0e3c5cf038e10c2288cc3904ea30721e8c0850b9218a426984d50d122e74288912107a231b2344c5d10b9209b426984d5144628944cf871d236d144604283ff15062cac5164445836602dc05c8c29025a0bb45fc432b836602e4195812d17f202dc5ed43d189ba28f2195c30b01564a7c19543cf810a0bfc26e9305235e09d45dc432b86a206cc05b80ad025a02ac04282ff09a613545be8bef008621ac23693c317da31241958fe9006a4f5443e432b97fe2edc26a85c917e2449c31282750c2a2902185c1b3025a0c2c19584c5097e2ff2195c0b9025a153c5fc831f89761902185c5cf06161254217430b836604b4185831f079e0f441958bb707a7130c5e443d197f6130c63443cf810a0bfc2a785550a920e3c1dbc4b50c810cae24e80b7025a0134028808509a613541958bef17ee11b49e182f3082631241908aa916461b4c182870d08890cae2a784bd0c810c7e18581b3015a02e4096854f0aaa2fe45e28b8b18c612dc63283b1015605fc8368bde861706cc05680b9010a135426b870524b20cac5e28b8b18c2319c1d68c65082205fc5ef8c4317520ffc57241d5898a1c140e3c34523a506ce09693f516bd04b605a80af025a47bc5aa81b316b2071c0b38b5c838f4aa40b98b72836702d409681d523de11b45ba80af16aa4f0c5b1886b16d613cc0e380431f6606ca0e3c08509a6135401a887d09ba2d820d9c0b5025a02bc5aa91ef16ba020c0b68b72825b313426c81d509aa46ac05793e9025a2e341e98b89010a07542368b9309b2134c10c8b7f09ba13542e48b8109e606cc3118b4a8367))) (q (q (ReplayFast.packedGroup 6 0x171412f47e9805200bc6c84209a6f208223f2c02d005e1f862f084e48017002c78647dd80163fca3ebc00b18751f460058ade89d7002c27545b5801616d2186c00b06191bb600586ec8f9b002c8c447c98016415a118c00b04611f0e0058ffe8f7f002c7fa47bb80163f9a3dac00b1eed009e005802680df002c03741cd865e07323d8c5cf0b96311a3d6c59303951ea600583511fb51196316846483fb04f40fe4229816208a2217c5e9085d1e8e3a18b068f3f178c9e044198bca10623ccc5e3270d1de630287788f2b15ac625458b87722f2a0cfc58b033d0f0e24690d284f717ac13d424d865e0f0a085c24d021517e60e085f88f2704dc09c862a8f0f18c496547838c624c323bfc62d20711ad60ee86b48ef30fd4841475d8bc63ce2390d1c51ef909ee120827a8e3b17ac13d46eb8bd2476a1b4c5df0f29047e31783688007047c001401987c20062362c02f0d891a6e13591948cd30a04844463782d23422305c3051e2d13d60ba81871bb5102e2e58430880732dc74e83d186ce3a421d8cf5f22da3f42142c2850ba909b60e0826c875f108c866439b8262485489891ce86473e1c1d79294856f0e3c1c6834b01920fb214bc00b1eb9092e0058f3c83fb3ef423041d58246096414b41c383ba070a0dac06700ca14ca0a9c5fd0b120c6c28584f50dd60e6a030c28d04960a2202fc2e90c5501762ec85e50eb9016e19b833f1e290146015802918f900de09c8050806b1cbc1f5869b056a056c107403387820ef452c403199aa4bc47714011881616e4201400f801601bc7f481f90c4900362b985212555002e00680110016090c3d4400b801607543d1400d80221ea400582c90cd200c42f0856707622784007866905a21f5c806800c801f002c15280350b2e400401884db03820174007805f00c243bc312852f257e00cc0a990b4806b00d400587d105920ec40059005047a00d433480310bc2159c9de900c806b00443d44031802200c43d44033a2de182a018c669001600d401b87c903aa452c0da87a30a8e15741d882430f6a190c2f193bc80230b04005400d8c961f42005c0330f5a002c15b81fd0061002e006832300161dfc3ee400d8646002c00687210fb9003681782d900ba00340868323056e182c31b82b700c20044192803303fa017c3d887ad0f9a1eec38e831b020a1f242978e028063016c018803700c2191432185470aa2152c1c784b507d90c8e0fe87d080670adc3d8805b00c207f415b836507d2002c0188011006a017c3ee87d1077a00cc11d87790c9e192c3e187d70c6e182c19187bb0f9a0c6c66c8eb3040e3baa019c05b00c207f415b836507d21f441de803300161f741e8877f8c961f5a1e8c3d10f920c143da403383fa1e7c0198035006e017c0308eaf1b4e096477f82dd0efe3f7c29783d10a651dfe01b879f006a3abc0198da704b23bfc16e82b71e323f7c0078011006e017c03081cb064a1f3476784f31e251d2e2b090288e43193c3e142b7a48e1e7c33485e505a20b6416b90630f461ea43dd87bf0c0a0fd415b46ef8c9e192c54546db8c9e19344ca466980161f7231bc65900c20044305832500ba00340278495089e461a305c00f00220184590887d257d14d616d900883fb14d400581fd0af2151c8bf82ce8a6b40b429a93830f4514d63d487d705661ed218cc319095212b46be43199b6212bc6bf428385b2190a005c2cb001509a60ae81571939095e2f488e48017003400582c5059a095c2f6853505a20b7416c82e102961894281879f00ba0034086800b00b6028c1418633006600c401a8269063220643bf8193036233bc649817b1c2509a613487c9271e1de229ac5ed058a0a0c134805d001a003c02f8061201a19147ef86430a5e153c803862304a63e2422d42578506017403082cd08c60b143198033006a095c18c8819102620943f28d870efd095e12b87f3058a003400581430296090416683b105060174030846304d200cc15a86c10d0614d407b815f1ade2a0c25689848a6b215442f8f630f0d095e16683b104ae0a0c134814708e614d412082b50d82197c31b88510902182a31bc88910be1e644ef80f7085d182e1348031006e177c328860b22921ec2305c85b1106207421787928a6b0a0c3ff87f70c161fba1d8c1ff0ef1095e16682c5050609a402e806108c614d431b866904ae4e0c2c7900d05a20b7c2d7850307622224412938f0f310ec614182690066214436d83b1100e1e1c86a8812876303dc2218db884af0a0c02d8031006e01841d882568cd30a0c16287ff0fee1fbc3f2860b85661f8432893830ff514d631e937f0b021e7c12bc05b00c20a0c1f7805f04d214d412b888310b61c843c942578506017403084630c16095c286885f107619743cc4257806600c401a803704ae3ac46c58cbf1d6e0d9c3f4460b850609a402e805b00be018444486510cd1095e0d887990f0e095c3c143d38e963e849b1428387a60a0c200c575268217b48068fbf0b1e12d425985b105c6189a141c40107a64a442f6826900b6004402f80610c1620b442d8659050621041f48857064a14bc1de85051f5a3c9418d884a8c1710041e992910bda09a402f8061050614bc31184370c1611f43d690270f7d0a0e32c800d001e00440308593216a3f7c24a83fb06463dcc8c982830a01182e377905487a7) (ReplayFast.packedGroup 6 0x139601480b71f8d054e1de815289c7493408744a389a617bc2ea4485876242b4813445d820a1172204c51906df17bc31242af84861d3a153c1470e89097e2ba825e84c30b1416589b884bf146c80b82e920a908f637b86a30bd603dc13d91630809082683a930682cb023c3718697216e0daa0afc40521e6128c0af40118132026c00d90ec801b1f2c00c8011001a0b0c16087db0dbe05942b0856f0ee61e3c275879082cb05943fa85e520521d842af884e82cb059434287672052408c2f187ec82cb00a401588f0801b1f2c008800d02ca0b24104823d0fc6179412f90290ec2157c408425f8f9600a42b385611036097c40f423d8f9600440b282c90412050c11e425fa74a42bc399852106f2102211ec0290056058c34086a5047a1e72104c029005a00ac41388010482050c0b186810d4a0a9c12f416580220b3c3ed8777041215bc15281c1005200b410786950d261a5c36883eb0ec615cc81185bb02ca1f3c32787c082cb403431282d10a420abc40d400d8f960044014802d005600341648165106220f43c0880d0ade07fc10786990d0623c20b2c029005a00bc015816510f6209c3cd81ff0ae2083c34c86830dca19fa0b2c029005a15b43bb8165102e07fc10786970ec6443c42741658ada00a40168165041e08260ff87a682cb00a4017802b0d321a0c372836b095e4452006c7cb00220594104847b001908f62f2872e841321ec3fa8209102d00363e5801102ca00341678485047a0dbc1308563111912160178085005200ac2f7857f090a13b410e8c8d0f2648b2242c57f0bde00b4292848518d6087427791b31d6a12bc2548e69243e3ae2242c029005a00bc65e84e919ad10262bf85ef1e9613b48038f951ed6087466d8cc109e6339a006c2cf0f9600a41198579081208f4399800d0a424ad49228f6b043a16446608ce71f2a13cc66d4409805200bc2b482610e5a1b44372876106d61fa481283b9275a211a11ec23d103509862b9856909ca200211ec88b0ff208262f2848526c21cba0b2c831107a1dd43f3880d0bca1cbc32786a7106a400c275857310650046014802d00560b3416582c50412004411e936f268242642ae872b04c207fc10786950d321b4434186e502ca138c204882a89c700bc3fa8f4110e9102601780290b8909864068817103e0dbc40d423d8c7600a4016802f109e20ac3c287ed10223d542b881ff0da213947a188530d321b943cb836b1ea221641dc86fd107d0046166802d005e004440687e30efa17ac2af8f5480230b34016802f005609842f582410abe097c35486ff00221b843408029005e00ac0b284090f1a08f43c04409805600a43408165005a00bc7aa84ad10610986014802d005e00ac3f3877b0fea3d540ff86fb1e86004434c86830dca059411ec4ab06d5082616685ed04121fc43f684e30fc508262918029005a00ac104823d04c221643c288110aca07fc0a3820f2642058a130c5eb0abe1c64843423d805200b43c58815109a21c42b281ff0bd6083c2af86948413148c11e82610c5e08244088849028e16e4120847f07ea4c643314209805200b4017802b07e617ac204855f0e021a5438c86ab26c6097c120880f04121df2291c817109e138c436423d84c208f440b84e3109d0986016802f00561e2c40a884d048217ac12f86a70d52400c37f8f410022148c437423d805200ac11e8785102207fc0a382410e1508f60178085005a00ac1f985eb0abe102438c870126c61aac12f8261047a090411f82910baa203c4018627083a4ad458a436f86de45ac3cbc029005e1fca37ec5211f7519fe0b285c5895e0daa2b9c02d005e159c3f0455f805a00ac2e24523886e4132271c0290056051c2dc867f02c50dbe2af84e280330dbc00c87da880f033411d42a78bd6218a00cc7d50f2e006415387cb005e021432c87c70bde401c3118625086e115422782a5065215cc3dc87b30c0218b4268802f010a00ac2f183f1080e1bf437b87350cee08f42ea8523100a08fc3f54523805200bc015831b0ea6369464382f90b3e0dec6d642a78f8e148c2f787cb005e021432c82a70f5e140c3dc819f0f7915ce7c792de854f19643cc40198f9600bc04286590032140c15385ef0a4614842b98799889e013c24a83f72082473a2b9c659108a1f2c434819f10e10a9e421888122ca21940cf886e80331f2c00c888110a64594816938310ca21bc40d88090c021e6200cc5ef0c46189422b82a70f9e1ccc2b9858f003216b23cbc36f0dbe1f6a397c02d00564e7236fc5670fca158e368876120490dbe014802d005e158c1b7888705960b343fe82c50f2e3d04411856b0e5e07fc9e9436f8be60b2c85382cd0ffa20e442e836f10e5158e016802f00560b342b186df0f160b2c16287f1109a3d5440a85eb0d4a4e7236fc563059a1b7c165802900561fb41629109028e1f8a36fc36f005200bc3c28571221a0b1436f88110e2a0fac0ff875886df0d64014802f0bd61fbc37e86f70dc61c541b78571058a4cb43be4563a52200b4015882f05960b143f3882b101a09042b1472b805a00ac3bd878f0efa17a4120872b09c9138e016802f0a0a138a3f9c3c106d5158e1f985eb267e158c12f44e5805a00bc2f484e48cff1a041f986fb267d16e62dd85b9005200ac0a3816323a219fa3f7c3f3267d171637d86a5267e)) (q (ReplayFast.packedGroup 6 0x134402446a78d721a8e1b5853d0c620b74151829100620b2c2b281ff0c863f7c2ca86a30d4e26a44ce93cf13451a9e322847d0b2a3f7c0ff8fd70d7a1c1c4898909121a182e1f8860521d10dae16688970a7a0b7401882cb059a190c2ca860b2522258c4a9836b12c9182e4a281ff1216090428bc9630a2e25822e2cd6b1c360574650453d858a171449944178a7a105a2e2c2dd05460a4401882cb058a190c7ef8595120a24d449e83f1123224c411f871d0dfe1a9c28193388b133a1c6d181571c850c9e081903302ce05bc68e4039a0b200e419344a5894a129c70e43cd85960f34483451787ea051c95b904e8963266c12189ac8783056c0ac8d7a877705f46f042538286051453a411f99ca397c0ad8dba8063047c1b285ed0062190c4fa84730a8e18f2018c031059a225c1628031023e24cc16882530286064c56d42538bda0b74313844f0062259208fc11f006225120d4c1a90406006c129411fa0c64a440188965006200344b4803112c6047c01882cd12a60dae0a3858909020d6c38d871f1fb21e0c44b411f8b8a00c616584b10dca241c372811f09621b7c165800d059a17b428b8f470dfa418c24e83e507760f04047830506d600c437085a121e90eee24e83e5060a021413089d5011e18c40ff83bb0e8233543058585013218ec03b46fd8dca1b7c16582c5001a27e44db872713d11b9637e811e8d7703dc3754517823e12742588516823f12c416582c5059a047c37289b50a2e28c208fc5ed0d76047a351c27b0d460fac395c1ff048243c2393c08f0aca07fc1ac932d028e1c6c38f86e30d2e3f641b6820d0b361e0a08fc6df03fe12c416587270e56270c23989e721324cb44f7811f0e351cae25886df0bda11cc84c830f26fa2ab2393c2cb001a17b44f9830f166512c61629291096224e4258929112ee12c494882cb0bda0c3c4884723808e07bc03744b185960b1437e84b105d60b741518193029e24140a18e1b05a6240a258c6fd0bda0b2c0068915121e189c21b8483210e1c5439184b1077e418c4844717a7ae189a385c0f70e011bf637e80f7058a24dc380c193210e0514994871e8dff03dc2f585ed20aa188c148843727151bf607b86df048207fc375c1930286478c87846df859a17b435c86df058a0b3444946e58bda1aea36fc89b061f09041f9814723a208f20d2c03925d60c3c0d246bb889e492c31346b985960b3444746ab8cba299a354c9bf0ef2266a34cc0f70dd51a562f38f4d25f11a4647b8b37271e29e2340c0c9212119de12181ff0e9d18d6033806d047500ce0198a53150100ce0198a51077e29222f4c145119d16462c885a50b42395a2c8ce2d0b3e38ca200c5a11de500d60d88f5b215600d43ca43cd88020904006894d079a457c1f585650bda41fc4a5851788e642620d2c1a509dd1006162892e879b0b3444a43c5a136403212fc1dd1fed0036200800c8423133c31888a9116e236c46b88d9048217a430183f31eb2285a024c67704790036006847326dd00260798008802f023c455400d8a2e136c35c860704be003416282cb0aea165c1668365002e0e4c31a80491eca0f347238b1505d20bb416f87bb22d2045c2c880851866301c5f993c30422311409691bf182a077c19b83c48b2316447b385f12292496c00f8025040516ee2dd84ad095e3c222ddce8509523a0a00bc0170b4f0b7480640398046009412940178a2e136c16682cb0d0245a4293852926de4a44303825f001a0b142ba85970bda3efc34a81010d0a40342d382df0b76126c2c7862710fe10841b9837f07be01bc91a80170072080c2ad808517e22e8c6118c37000a30149ca812103ba0cbc7fb468585c240322d3cfbf0b4e17b494886950d02149c29482cb201a0b7c34282590b1e21fc1ef87a100dd1a162ba929126de1a042f6869505be16ec16581010a4e14a416282cd029e163c43f837307be01bc91a80170406156c5ca8b9b02ce2e622ddc0450fae0f7c2dd45a78a2e136c16682cb0d0245a49b79291058a15d42f686850b4e2cfa342c23907be1a122d3c6950a4e14a403780170b4e0dcc34846958936114c31346918a4e14a40a780a709364e0c806862705c2114c1d792350406156c9ee8bd08d0b15d42ddc58f0b6116d66e7816f1a3d15167448dff02ce391228bc685059a227428b86b912f2051c15386c10cbe3efc806847d05be43cc234835906b62a7c7b28ac28a4307fc2b88544855f269c4f482af1389145e3408521058a24ec28b82c50596241228bc6810a06171416282cd0bda145c2dd90ab0e4e1c54348865d1402429c2da46918d02140c16682c50a2e16ec855872d0dfe17142f390fd086e03dc98787948b774e0c45a4517847e1a0429085030b8a0b1412f893d059a145c2dd88ce8a2f08fc30185e709a218bc1f986770e4e42ac44945158cee1a8c28b44dd89ba0cec28a46858a421a06512867f85be4032331c9b3047e281a2e2c2c5126516ee39c893a8b7303dc21745b59412421c50345438d761c5c2a142afa65a1b0c15743e18332065c1f087d708aa13142da43e18332065c3e687d707c2462a2bfc0a9014e007403281c8853f070414f86248ae70b5c4fa4569804a00841fd4563a01a3f7c7f086248abf01ac861455d83ea07ec136452384821a4228cc9df13f617ac58644ed84ca06da274c07724d9) (ReplayFast.packedGroup 6 0x4f445ab815716b91f3e64d815d1ac51bfe1e190430dfd1ee66ef8e8702fa388211ed1bf047907de0fb81750f811e863d08f311c0a3c043dc82731f2d1f367798d3b031237aa3e5d277012d1ce6286850b15710d1e73081571b79046639c81188653361465d815b1c49087e1a383288427084c10f47c782b632ca3e0c15d18f1068e0d181bc8f7b165c98b850d13ed1ee619d83351e251ece6be8e7f04b2399a3d8c01d11811ebe83983550ca51e9e015802f005232123c3d19f226e1e1a375c0410dd5046608c8d5b023a35e23d0c041007a38023cec79d02ce05b4708479d9ba205cc731479ba7aa2fac44e47999a66378c0c38e8a80b70cc402d47858f0a077c0f38eba84ef09dc77d8df904ea3b2a13bc2771bea09c46f2427784e609dc762479784e609dc76343fb84e609dc73543cd87f60f323a2c7451a551e563728d208f2705dc67c46538a6614ac0fa9366879b194c1e68d0f030e36fa3c8c2711ba51e3e6e1816d1be11e360b3817102e6391239cc1210e711e2e3c58ee9065e3bba3c5c33b066a3b823c3c4d90ba91e1675681e11e091e0e1fa919c8f0339d471681671bd51df63be8e2b030e370a3bec18102f637a23bdc701133219444c346df83ce1b7a3bbcdcb02e239023bac6450c86151c19141198246048408c8dd687f70f341fd817502e233e23b9c59f1be51d3e69d859f1a811cb6665859f198902ce3968d25015a32b2057c0af01661d3a27ac4f51a5502ce05c80b318e51d3e65980ad1a5502be05a80bd015e31da37fc0350dfd1d166ed81891d3d13d627a8e828e8305bc0b98d3e8e73049c08d8d5c8187010c061806e8e6700d40d446e19cea167c73d46b99b32167c6c941f78dc21ae467541f183e207dc136472f9a4a37540c48e788e5b02d40578c748e3b18143c347018c96193c4c2432b86560fba37fcced1aca05bc6ac46fd8a662cf403746f39a3205bc6e445058a1a141448046eb8076340a058c0b1016e31ca372c17702de3842370c16f02ea357a038ccf700e2324236fc34124011ae60b88cf08d53169467046a7930a1b6c52346a38b4a36da348c5ef1e951a2609e924e8cfb15242aa838a83b3076433e81e503ae3b2233ec1d91d7e076c76d41d983b2079c0f18ec28ad339bc0ec8e808a4b10a43d845179e0e2c12258c3591e8912962d08dd088cf168469043fb9b8e386c0b78d16879b0f340c0816b02fa33ea1e6c65302d2059c6804285883e0a1201ac3c3006a059c0b68d0a87870f0c01a867c8787343c6df81891c450ece54a8aa3156e4d8c55943b19b8a35740ad8c9486d72a648318a9085f70fd484286e685cb17ac88542af838213548b0424b8276034c12542a787ea123423342638382098a005c043001506de0d181b6847b15542a783b284230314104cf53075a48420d2c13d08b50126182889c807324a41498994806b05a4344403180d228e2006c049034a0f0c16c82e105a20dac2f68627086e423c01882cb058a0034166814f006a4a4436b803911360c3c4528779115900e60ff8039028e0a9c18782090d82197c879847d1f360fb425289d08073243c0ff824101ee457c1f5823d0dd64c5201ac569034a0f0c16c82e105be0b441b5804920aa140c2f68627086e00c416582c5001a0b340a78039214e0bec10881ff055e00d418789788423227410883cd07e60b9217dd119086e164c85a865b08fa12e497182fb113a0f341f9814707620c3c25882b0879b23bc46c83f105c90bee0ff82af01ee0c3c6d985a50d210abe48792b90d5100e62f6800d058a00c4024862720aa423c1e182d9029e0b34165836b05a2069488c86d708b601a48d38593216a00e431e85811e8e026c1e69035113a07fc36982ae8353344c70b816f1b8506961b5804920aa140c16585ed0c4e423c01882cd034a01a4292845b214e06a20d2c2fb07860b64024908f20aa17b4313803105960b1400682cd034a00e432042fb86d6012482a8503059617b401882cd0c7a42642c081a9921609040d488d7006a2a7a0d4c89703fe145a01cc5ed0c76196c36b845b235201fc24d847306ba156c0d485d500720bec1fd85c78042006c101403986ba00e429783b326660de41fd8021269d14462ea845d8352156a0d2c0490bda189c1e1803105b243341709055211e00342c9863f0a5e258422e90a70349117648f851112c90f0e024908f0bda189c018800d059a190c3228547268212cc36b845b00d204f44c6436b858a24cc16582c5120a012401882c5059a0f0c49a80f720aa140c2f68627086e0dac1f888cf113a0b9446392910e0223421b5c3f101ee17ac2f68627086e24ec833836a878717ac02485ed0c4e10dc847905500620b1400682cd0812149449e856925221b5c22d823b027a0bc416c80f7078629b43808a6a87870fc430084050dee1bcc22e8a750786282222ec4870e0211745034569a1320694239453d9ac235f40b78cf2834b42642bd84d30092423c01882cb058a0b342f691c1034a175417c8569269d0ef61de8a0c86d742ac2819054806b07fc120856b0069012601882cb001a0a4415182dd0a7a01247ef892921ce263c121863109a225a44b8891504f60fc42f585c6809314f431882dd05460a4401882cd0bda0dac35186a70bd609047ef8049117a230c13d83f12675012644c83f10c0a227c12085eb0c62))))) (q (q (q (ReplayFast.packedGroup 6 0x11e426486fda0ca0c9a379c59707ca20aa173c01901d6186c32282e700323e6c91788310d73130440b41118fc605640ab8c8081d703ac08884bf0982006432282df07d311842d282688223006432080eb08ae11542a78f9b0c8a165c29e84c907d2032416c8111064d14f600c84f585c21912075c82d01d511862308d6d0ffe3872230c4610ffe056464444618f8e35f2075c0190c82153c7cd86450fce03aa191c03507861ccc2d0879481d314f43a2815d01d10aee2d282318f1e4c2a075c59707ca0b8416f86f310221fda00cc019247208c202dc1b70ab5006602d8019046203ac3f9927a81d708c4161814e81d3325c0b78c7680b703a411884b900b612cc1c8834d029e0064075845f027e0b5c3f987ef0b2e0bc4161823a84b307dc370421f8dfa37aa02dc05b029e08c20fbc6a902ba1a8a075c4bb03f9016e2cb801901d212ec16b80eb092e12cc2308231244e41f402d40eb9fbe0d547d186b880b70b5c02d81f7208903a622c8019846200640a740af894647ea00cc231064612e4259801900ea4a9c15c80e9029a190c075854f223e205a00cc231029e0064118861f05720aec321854f220d00661188019029d016e3cc859f09e9006611892270646125c4238593043e41f437584bb097202bc30380190966151c8a0863f08aa165c17882c305824b147da92b126264d3c81d8785023241143d0805b1f8e1acc2cf8f051d763a9c70782591b79211e5738230908b17248d4862490033f7c4794389a54e0bc2191c23120ba4d52118c231064612e42598389100200da41fd2bd0721207672b8d21072a393a3fac54f006d0e261918497107e44a425c84bb07120b6486687f4871320741188323092e12ec25c84b3107e1fcc3f791290711210e00d921887130f3490c8133246e0d341c448418fea0f3240ec231064620fc25984b90976205416f80cd08ae115432192ef103a07e49f0481d812a0ba400f881d0c4920fe19184b30976137a1afc3910b0242641c6835f062520762f783128feb0b7c14f432386460d442cb86d71f8a0ea422c81a5244a003423a832687134bbc321432386461b5c93785970712086c11d4389a22e1164191915724de207414f43618b0608542ad432388b249bc40e86d716a208c488b832324a60a5c1a6854b0c860b8c3964323a22e1164937881d0dae08c42cb8361202a08ec2c183230fe90d8622c800d06c208c2134c26920350d8636b849b102611d42ca835d06aa0e241b09372902711d440b480d8dc216444068157102511962f18464907b4f749e440b1817602c241dcdb30b4a365241cc54721c120d64078dc91a32061c71f480f906a203c6824835830205ec6fc481da432433401080e505460b6440e48339a6638940bd8de2906306940068355105711c440b4823950a194454746a78e0228ec2cb86a6903f34f46f7817b1c5d205697185a50f59003e066800e8f03007c80f472d8dc216440b3872d0ee716943b9472d8dc21e042d088148d531cb42d086a88dfb1684703423184621bf425984588d4f1944353481d8bee0a1a37ec23108b2125c37e8f8708b212ec3f78327243204cc866802101ca117c85281cb05be3f023fac2df07991bf62cb823108c2116425d86fc8de71bcc74e46fd8fe61fbc2cb881706aa1bf409987f488c30d4425c855f08c11ae67ef839d05e11a8e35c85a10d45206e04b822100ed20660e082670c49205e411881e8de7169473b42af985a16946314231801a08c214fc1a91056205c40e86f28463206422b8455096612ec24b859710363e1c19380452432433490a80e521f2128c118829f055e40ea118c231059d20be10d92f09037206425984b90976125c40d873f0fe9206e40c84b3097212ec40d82d9219a0c9a40dc64305e2153c929861f0dc216443f3881a90334d5416f84731031208e2d288229033165c36b882f222e3f7486687f590321fd474e482f86a20fba40ac8150b2120b6006847a905716940d448279a7616846a7481b903a206a412c5a51a69208e2cf8ef6903f3bc42d08f30903b05a40b385a51a09205e2d28816835306a440dc81b02d2059c67e481b9a4a05ec6ea48198b4a37bc9728e2e902f376c695817b1c3920560b38e0690271ae42d186a28a130fd428444df8fd6137a3d6ce531b66055c74e4637a3ce2ea2193c7ad064e18dc81948118b4a4b8a406c5910dc220340ab85a11b6d203e0be8d428a3f147c037458ba35a162c2d08c28901b38b46c981571ce920266d98cdd02b6394a370cf750dc1201e72f81671c1920168228803208a05c43e748039bbe061c69747f59ca6059c7024363a44216541da903d06c60262372c6e50fea3432400d2bb070d0d861c8801f06c242ea3fecdbd02ba339a3f2c7fd1ced1f6e3ed88011ae909a63f2826902b231fa400c15d19551ffe0ab815d19451f063e08cf48ffb331c0ae8d94870f15242aa8386871f15242aa838e8ff7378c754817f1c491fe62fe85ff0bf628aa3fbcf2f02e63812375c03d0dd51fd60b98d568fdf01b43f74247848e09b23f9c06700c6117a3f8c3550a661fbe034845e8f5b0c9c6e641a183421eb23c7c78f02e6059c71847ed9f8a0e2a3f5d0431ae2056464647e9827e0aaa3f3c1332485096612c92128fcb09a46b347e3993e05746b447e180da451a3edc15702b232423ead01d16be) (q (ReplayFast.packedGroup 6 0x1094211872d081a0d941be83790d221e9c038878b012207dc05887f10c4a0704113812703523be40bb8d40835307640d441278242049c6c741a98082199402986c90dba06a2113cee702ee34da0ecc1e103ce07647c98eaa83ef165c0fb40919dda05dc0fb8d3880e31e9c34884250846107c22984510c0e165c20680bb0b42167411882bb03ee0af419782f301220c841b7822703ae077403886710ce61b2c3a483070612179c27086d10ec2408c32b84891d7a3b5c1318f9286df0244179832f008202ec3628fc70cce19943b686710d9201c418482070bce138436887612046064c32b4321817609340e686d5044e19bc038409199d205dc63d40718122057403842bd9e4605dc6a542bb8242049c3f88d9e84633cac0bb81f71a99073602081cc83ef1e7406483ab00fd06a61798381064102ce03d84230e5a100433b817702f207dc8ab8725104a209a03dc0e90b2e06a4059807b0dc102ce0d480e90b2e08c403dc82d0bda02cc1be879d075601ec1d09139057a10d42e588fe846306a4074821f02e617b420041a98b2e0aec370836f0b4206a43a2823086df0dbc3a2883288cf168465d42bb81d211442cb86770f1e0aec0b3816f08ce1e7406483ab07de0df403f42bb8b2e1e3c15d81690b421dca3c7c1a90e8a1e3a3b9c36f0e8a3432396c8192231087e3b9821e8bdb107423a85ed0fed03a607482af01d2165c1a89063010a0bfc8a1838f07c903a62cb80e90e5a1f1c09e82e11fbe06d40cd47c78f8e1cb41aa80e90b2e4acc034813f0a660bc415c90b505b21ec421092be8f8f03a4396859724624acc09990631f9a029c42047a381964a7a3a2c3a90f391ce63d189848e5b205c07486498b2e12968318fcc81d31924074841f008a1cb431082f10c36129486291f9243e1fdc39c40e9894a1924396862105e2114c0cd80c501d2186c3fb841d0c8903a640f85a501d11cb6252800d102519de37085910e5a05b421184008c930b84252803720ba2052142c13322b20a140864035828200d229ec2d30ced07560ef81d48453075c11444f98c0213e21dac0cb0a7908f611e83b489db125c97f4135826a19220f4c1f309d906860f481a0872f414c1cb46818c5e3c3a252c4510b2e129483183e522861f1a252c453094a1d148fc92a30d021fea3a2c4a50846114c3f891f925460bc48ae905d25c6168475387451cc11cc669a8cfd02fa344a252c4a508a64a8c3fe83a9074a10d41fc87308ffb114c95183270fea053c30f82b905e11fd6193814f0fee0ae420e87f48e631cc43c047fba2ae137a3fac7f5261205e40b98dfc894b165c1f287a108a2450c3ce8453094a1904322883905b20b5c1a391cf1f4a17bc01191fa894b107421184a50c3e0c9c3fbd0dd029d129621184a505e11fd647a8ea48fe3187c229933504fa473a3f6c15916e11f9e0b687e382ee34721b0c07706c11f3e5d6927a817b02ec05e8ef08f8f4aec1c742f99b5e392c0ad8cda85eb0be417a84348f430d4417bc0d307d90ade3ce82b707220bdc8fd479d81923f121dac5550a9e0ed23ccc27304e2379a39cc83b1012169497d436186c23db2200cf9f08023cca372c7390dc9168e7298e2f0b4639821e8c3d1196d1e5674e8db302ba33723c2ccf518f2056c68e47818f02201c0b681731b991e067108ddf02fe3a92372cabd15751ae66aa8f110302398229ed1d922a500961aa91910a55006601280190fea1902012c02500321b92012c019015e009229bc3551f45009629e80250a6e455c00c90b50b2e1ae23a0c2c324f514de00c8f9b004a44a4320854f0a7a165c3a085370f0202cc03a861b2276053229bc37f0a6d1e0600c8f9b004a44a429e829e8e83006429e8f9b004a44a4397c645094b0b5c1a3c14f064d0b9e1a38ea681d3203c72940e78b4a3e7c3a781891be5009600c8597004a129407481330c823e6c22f834d01cd03a62528025003242d422c87f301d2029c05185950f0241aa074c2e7004a116425f84c10032165c07442e78032009425284590e821cbc1734741827a48ec41f472f89920f2c83246ff8312209a379c7fd1d4d129600c84a50dcb4ecc86646b98fe202ca282c223059d129600c8f9b004a1ae43728597094a00647c380e9a16a1fc4282859f01d11b9617686b9803242d401285970fe61fc405380b30032009422c8597216a1fc491d86b88d133aa469983991d3102ce05985a10a0b1b9498844a586a24eea1f1c50511390dbe3ce87fa857712946e140eb9a9e381c0bd8e56804b006432286410a9e00940e087e71f36165c075868901ce0b0416f814f05760de483286fe8577053c230814f05750c8e1f982b0804b006401280af85be1912012c0190b2e3e6c32080eb01ce02bc344864505ba0b5c00686410aa6151c7cd82cf04460dbc00f802502aa0f8c054832286df47ec897836e81cf15442a38839071612fc07340b38de61cba058c0b10165039e36b8fc4815f04cc087802301ce039405746898aa2151c3a086d70d121fb23a0c4c1098a4502075c0eb0e67003423c4537897e0f92075c01901d6488c7cd853d0a6d1bce3a093011be114de83e82e78a6e4c240b987ce81d700647cd859701d617b417386f30e6611549dd90b08e8b05b40b48d568e670b9c07585ed08e2137a379c2e701d6006430d85ed1f36191437982d9219a) (ReplayFast.packedGroup 6 0x28635180a10d510e661cc8544894f10fc70d818b1b7d128611989f08887021417f867c886b10d422143ed80d6018c1f644439532110c555448983b2351c6fe817b1c8507660ec8d1d02fa3422200c4011c3e3a140be8ddc88cf119c2448dfb02f63512244c17d0302341a238c08505fe0e3a1e1c3c31d0a0f0c70f81811a59119e68d8e41030e372a212c175030238821ccc4250731119628d937488a30d3c39143b386660eca0b5c45102d61dba228ce4502ea347a212c4250f1a373c0bc8dc6887f05fc0c28dd8886b10fc21c8aa4884b05ac0b38dfe8803437c3bb43c3878639040b48d44878705ac0ba8d1a81eb03d4331417182e2200c9b843bb80d2440a1d9c3411d310eae067800721720dd21ccc3bb1c450e36067912c8717019c7db4381838245821b7c12b0dbd0d2e1a58443087225ca1a5c96b087e25821a2c5e30bc217944ed4323854618aa17ec34b068a0bf2190c55b00ee4bd218ec6310a450c3e1ef83d900dd0c1e18384a1094e3a8a184c1e109b90c1e79a84ad1d490af636d89968577152c47f42b787be035a146cf8720ca16c2142c7c11a5d098e1ba85b084b3368c721815b19a508c616c8fdf00c23fbc146421f843e360c65c815b1c45089e66f8db502b6395210fc21f1ae60564647421f82ba055c65442138a9e15245e085ac83ef163c96641e99c1a4d1c72f41d98302061c6e641cd9b8a34540b78e18824f049c3dc4171839a05c40b78d46839b37f40ba8d08824f049c0b881671c85049e6e6816b1bf903ae0758e77016e32da075c0bb016a331a048c35506a216ca005c00d01d602442e481270c4a14a42a784d30a92114c2b18fbf05be0b8421185b10016417441e41278c423fb2075c09101d6153c8bf40eb88a202448e284d3004a10dc0758b0516922d145408b330bc6159c1f990230ec21bec2028b051666134c5a28085060a2adc23a8387071e03dc0a389f317ca0b2484a40eb812211d49fa819317f902ce81883cc8123003423a80910166114c22880eb08460bb43dd804320620c9a075c0b3012211d4229845105da1eec02280430e5d03a66a981691cbd024600680910166114417682df01d645fc83186450eea468421180e88123024480682df0167003483180b301d6163c7df900d08460b84238803720ba049c96783272442137a093c4710df903d61218241134503ae831800d004a024416182d70c8a11f44cb896911ba178c811875b0e2a0ecc414897c812300340128997012225a2059d063001a02cc012896901d6418c0068453012245fc16182d70a8e191496c842308ea03d417886210c3e07a43fa92ab24420ada07ac3110f42032c8a04091804a003423a8983029e003407a82c90122049c49482a305b2401c32285cd273d049e4be87570906049c2328fdf0c061c2c4fe4091801a03d4164814f0c36188404881cd12520b6440041cd92fa1d5c24184650c06049c7ef89fd061e24f2093c2e103264ba207ad063059e070404884f7125222842f1856f11f6296c3cf8a7881d7418c0068025132e02ce2c78fbf201a15dc79d85b108460b8430d906508ea1fd203dcb2f17fd0096012807b0157153c805407b815600942cb82cd001a01ea055d063015501ee31a807a8157009416f8775004a02ac41782df05da1914211847b006e2012055c02505be0ba40558f99014d02ae01282df05da02ac05984230c8603a61e685510a8e4a9c23a838c816702bc01240ab804a0d442cb9063234101ee018846280e3060c694402580e203a495d80250b2e162c1a89145016603ac166800d09a6136416581bd01ea049c055807b08c5049e1a892608157134c3cd80ab165d03d61a8906081671cb48ff404d809a20f2012c59701d201c495d85c90a921354059802480e301c4093813d01ea4aca0d4ce3f19a2056c6d041738efa1cc2093c0f500e2049c959807b827e01ea093c59700e20d540748127228a03d4959813322ae2102093c07106aa03d42cb8127264a139c0b992b300d214cc09992310b2601fc14f412782e601c407a92b30b2e04cc992923101d211cc2be838b024e21020b9c0f50c9100d601a83c30b6a05cc3c941a3a2ae0a7a093c35d20a103d600680eb88ea03a2073c149064502ce00684748123108c04840ab8b4209a2048c2850c8901ee82e82f080e3165c03d8071094901ee04880ab0f4601c4918867701c601ec93d40ab812201c48fc9231253e0962050c15b0b21024604880e9083a01c4918929f0cee11d431c87f6812301c4200821f24624a7c0b986e080f701d4055407188a601c4951807100f60244211840101421d3c170818d1dbe167c76e40a18b421694413818d05c23c2a048c21f01d201c403d809101421d3c2f6817b0b210286074807100f602442d085a50bda03aa048c21f080202443e6859f01cd02462d286fe80f7114c33c407188a61144074840d00f6107c211842500e220b439685970dc24514028836506fa0dcc1bc86911f02024405880a11cf635dc73c8e731ce234941798399063a487436a86c9061203d428781cc8143119c2d08e991d2634cc344824d0d8e19d405040918dc2165c3ce800b07560e4c0488e7b1ce639c41d082f3049a1b5436493511cca098c10981a28123074c0288467016e16846c28e991d26487407a81cc80e303a4416859708a203a4059914500f6))) (q (q (ReplayFast.packedGroup 6 0x4440f182d90b2e28947b2887f07b2126c3a68379081a109c28887a70a4a107408c86eb02ba185c4c28655088e1dac220866686571a2c1d8817d030e34520b0c10b004e053c9d082cf02c20cac1af92f722320d845a7855f02010d860a7898504a6185c72c435f829e009c08582cf02c211cc195d3a11eae160407f81010046006c03580a3107a16642f9863906260cac1af4161a7420bc431f810b059e053c512887f02c20f9c1cf8473234a16a42e380fe82c33d5c7b291190936419436583268217009c0a782cd02c211dc085836109be4b8497e80d3018a07dc40485a5132a18541708fdf036a1ae21b0c1cf0217009c166816108ee053c08584df25c243147de929f06c20fbc1a3853305c23f7a1b0c4df174a3ef40fb92970269042e01382cd02c211dc0a78f57274208c417892f70cc60b440858327077e029c2d283a90a45042e178863f03ee128408583e682c3009c166837702c2034c170847506c10efe49480390eae27ac4f989ff219e26e21bbc027059a05847de8ba505c2403423a836105ee0ea43794361a282190a0b0c02702c20b34173c14f04c711d426f416182c2073e031810082c33d5c2c18027059a053c9d082f10c7e11d4238807f064d04d6170848882170ea41934027829e04d40139221059e058417582dd1fbe073c5d680cf27064d5408581b50c86153c1e6839b243218e41b041cf82c20b7401381351eda026c3218fdf003a4b7480682cf0b020bac0a7854f0b2a4d5413181cf21324b8c31e852b0b9a0a3c9dc83770b420b9a1bbc9950d52064c36e4361969e203428b41cf859e48840a781ce84c70b3c2c080790036007c131863d0b9609f484486a3086109f67bf832484c70bac91081cf8c7206ae1cd83cc82c3009c167814f02c243147de80cb27ea0b8494f8ba5222649447ef900d0b0201840e7853300ee165417b81ab0b22094c3288143077d06ae0a7809282c3009c1679221026a053c17882d90c7e058404d8099000e018c00d887f021a20f403b863b0af64b8c0d587ac82c30bc431f8027059e04d40a7858102c242648d292e3075601dc3d6887f1eda06ae2d292310716024a0b0c027059e1604178863f026a053c9f5863907060ddc43f8161246206ac8828418835748c40a7832109de0e2c406809282c34fac910836109aa134c295880d132a470c9dc883c804f0b340134093932a1aa40498131828a050c53c40939c7212a430b8e36804f04d40a7816105d60b74013847724821624212866e804f058416e82eb042a087409a84750c86053c2879157201a0f341cd9151008a024c2a8859526aa04c4085827d0356009c2fc4131829e0f340988423055607ec89e880d169e260a0b0c16101960b845d291570de505861108135010e053c17882d90c7e098c23b92e30cae143c97980cf046a1eb42d28929007227244f589f302c226e2131c2150442053c37f92e30cae143c1ba82630f5a169401c82bd13e51bfe0a786ff22a91b3e06589a4868f1b3c40b8994826b13a4166915708ea04d47ab83468e4b006c07f41b7836e3ebc0df46ff88ea143a37ec10f0226008407291748de7053c23a84888dc30e9c1d5469d807224a416989b88d1f03dc884465d93da2bfc32e88f88d17366c666815b1c6910668de8afc8453106448a415d82ba1a2a0e2c1d704520714347869c86531f6c19446df8c2a1bca36ecea30c263a9a36dc54d20251b560ac8ce28d9718e40e38598888f12b4223833306723a32364c4af095a055c72844e9820203fc031925e88bb1e5c3cc8df68887033c2744427a152117421341a7834e140215dc44321ba0aea358cdbb0d623cd2363cdbd1e6e0ffc79046c59c863a1c0ac8cd28d531d0c58246a3a1b21fa230cc61926b918a63148e7e82bb057464581591add05760ae8157194918a631487b313f63a6c30c8ea0877f0efc13b8a0e8a3f229c45588b30566229228ec51d0a3d1a4e3c88dd6877f26541df8a5c861b25b449682b312850bf649f8969056624a2013c7c9004e0c3417e91428833265c4948989114208fc20c469180561c3a084c10101fe44640844689867a112233ed1dd1329016e8b481f50afa016a33cc1b10ad6083a33bc15b1b7119d64ec89b30566268a339cdb91d460574671467183fe023c2b88f4e8cdf33d469781571a39197659c865d1569199604c809b000e20bc9c0801f003a019c03285b30b1a4bac29846639cee38bc0ac8cc68caf3a0498e8d9c8c933674740815d199d187e3b087650df61a0c172816305fe3e9a20bc31b082d14fe302853e8c371d9487544cf8bd6133a301d29d0c55170e5148af105662c6a106c1ff041a1a4c38a83eb0eb114861ac846b0a4116de12085eb0a81145626885ec899f133c0d885148a8b17f42a2446b8b6e11aa2e0c293022116f62f185d914d111ae2e085bd0b86150423545ed848217b22a2c3f5028e122c2b185448bdb03dc9c945c587ea17f4245831b206e0bec38d87350c261d4a0d0c1a104d916d6302877e8a7f1794811877f0eb614fc98f4419852610622ced2dd051d158e12085df0a8318c42a04545828e1d7a270c03105e1044608884e08a473a74729815919b9143e5798bfc89cf158483d43c18b8a0f046588157190513866bc8caf02b638621c2ce311992056c6cb436186c2206c04d4361870a0d8226ec3550349) (ReplayFast.packedGroup 6 0x1cc03b92210216069c0b982e905be4a9c04a865700360f3490c83c300c21eb43708635228505ce03b8073244201f40e6807d25c601dc039810b034e007c165863f075605cc3d6410b80e601dc91092d1105e026c04c80630036042c0e6c01f038206ae0d582f082170b6408541b7a19624a203bc01f184a01da03ed03f003d01de00f82c1029e137a019c01f00e6070401990b900c648cc03980330a9a154c2f8801f038201dc03e839b05e101f6039801f006601f403b9221079901de2a9854d00ee156416082dd064206da03ec0730066154c2a68077003e0b0488e4033803e00cc8fc82670aa6153416082cb038223fc01b847525ee0c9c03e83a9169e0d82019c01f058201cc1658475006506de12382028067154c2a6803309bd035e0a783cc8117338c33b8e5880e70b2400f406d810a0bfc9689095070d007e036854f22fe007a036c08b003e0b0c27480d7003e0b5c045807305864fac8ab90f9031e069c03680cb05da2e94058809e80db007c04582c305ae035c87c818f034e01cc7ef93eb036e0bc4036839d101a027a0dbc01f01160b0c16b80d721f2063c0d39157036e0252039c01f05ae0b0c06b808b22ae43e40c781a700e6025417681b78062006c0dac10d079901ce00f808b05860b5c06b90f9031e069c7ef9157036a3ef486286cf019614cc94f90b900e605d20dac2f1175a3db400d90890799069e2c78577075617c42d8418fa226026c978898a8217043419340d78116007c06b82c324f901ce039837481af042c045801f05ae035a085c08b00ea007c16182d524f601947ef87690299035e16187cf0711022e08591e502163d5c06b801f05ae0f3416b92470115042e085801f058a0b8423a80d7003e43e432185530b2a0afc7d58251217e076412c410b8216035c00f84df058a1dec04f4169839a05a4693817b1bad05a60b4816719fd05862ce828881af05849f980d6830f46c45fe41618572007a06bc01f058a11d408580d705d60bb48628fbd003e0ae47ef853300a205840bac3471db23c0c0548f0482c3007c16182c51f7a4a6c03982f706ba43fc945857d0ef608a44ca410ba05a007a06bc10b01f23dec06b801f05720b0c270410b803e0b1423a801f058a035c15c82c31fbe05843ca817505d21924030810b1fa612640c38b4f0e71061e00c85370dbe26520bac7e502e716944ca89970c9a260a0b0cfdf208a4aa4142817102ea489c071811920c6190c89e83e510721dec79f86dd1329046650184e1021d042e339922702e1035e00f82b92019035673e82751cd903462bc858f25e6033c11a40c1894a1162054c5a10b55016e02d823080db01ac03682aa80b70b64150805a813b1dec15e4093825e1bf2045c0a90e06029a040c6d51d4501e62d9914f0b6101ce1d382f680c3185c5e14051a4624a7a01cc58d0a6100ce9c880810042080a013c2950455007e01382e9003e0bb4013401f8072024c0198027029e007c0888061059a0144039815d08464922039c14f0c2e261425484612492418c31a91a080a3024c03082cd1fbe00e40a7801f078204440198027023208c434e805102ba0096012801880a308940a7847d0c2e261425484ad08c2014464980d51ef24a6401e827306520ecc5078a35118a079c7cb81870a86022c06040618072053c131801f8066009c04a882f0436007c03c82cf0b02018484c91a50be2165431a91a1223501860138033019a024c10d82cf007201844178581012a007495880730036053c31c93eb07064b4c04e8fdf0a56053c018927309c603444c282530e862b043548b091039034618c86c90c5212a41e1409d812a01cc1e64061a1b208ea01cc027007203449d0403980c2009c019803880c3009c049809d1eae00cc0a7822f059a3f7c030847502161b1204ec21b09d1024e16f8026807300c408040338cfe009e0a780270072024c06b82dd05d6137c13487d5013a0a8492490630c860b9c1668639073600cc83283cc8067151c7ef814f08c216944ca83cd014e02a403381b5003e007419492d511fa0c4c2a58033130625f4338894c813b009c049814f00720bac3ea826909be0b741e080d7021618e41cd816108c2027489e83ed055505865d683c10b4a24a40b0817302ba12a41698a8082e71f843f44161a0c6029c1e6410b82161a9c38082d31045042e49482d321922a3206bc5a7007102761d483cc812746d401c405b8bee0a3a01cc027029e042c02d816102e60b3c01c80d305c23f7c0da9231012500e6032847d05e2044426f82690faa0b4416c863f0c7618e456b8329036a0e2c01c809d07ca0e7c1d181a70ab502761bc8373036e13ba01cc26908c2035c2d2809d007209844f589f30a86051c2578687031d05ce0b0805b0216009c0a782cf0aea0f54806858f051a0b8426f82b708e505860e7805a816305cc2d2883480b7016c94f8ba51f7a43140b08027029e02c41708fdf0a66024c17b83a909320cac1af89850696119a1afc61708cd024e0a780a1012502c6342805b82c2009c0a784df08e6042c1678161029e009c26f863b05e218fc16c8269022202c402d815d08b200944ca80391252098415989dc80b71f5426f8617130a265425485a108c20ca47bc837906e60d4c850805b26ed02c60138161029e1f54178863f02160b3c26f863b00fe02c4319863904d2)) (q (ReplayFast.packedGroup 6 0x3c26a84d30a5601f406ec4bd1f7d033e00784d509a614ac24e84d7019e459492c40cf802231a403e808518b60bcc366840d159e3022060c01124822e3c01d8c6900fa0ed45d78125010a444c10283390b2e00bc417821d185a0c2c12f8c0e8157003c86c80aa817f004460f803f185a0214017822a8157003c9e340a7801e134c26a8aa0813b0044637800f09aa134c2958c7118d2173c2168c5b081e0a6a026c00f09aa134c2958011010a31a46388baf07fe013203ec0110a9e190c82e807d23f22ff45f28167179101f6008850e80f743145a94075801e4efa008cacd0022003c019405385960402008c0110a9e0eda008c0a70021013600784d309aa2c44067401181ba0134237801127ae014c16591de80a747e4029912727be01f410b80050156132c23e82cd093a003c26984d50596040403593cb0426470c06089950cba01ec1f983e30b3e28343724011809a00449f887d4802311bc166801125a20b34978800f01360194033866d017e01d4910809d093a021401784d509ae014c2c58637239a04dc01d80ed093e304c1e38f4907260c945fb8ba702ae2f72076c2cd001e174426a84d905960b740b0818e809b013406ec2eb05da014a067c00f09a613549d840c1813a003c042802f09a6135429591c3202226542258c610b3e31b2026c0c1001e01349eb805304360334995806b00d2084c2034053801e153c269854909aa16c4295858b1ff50136265800f0a9e134c2a484d508f2013495385b10a56162c04f814e809b155c2e8804d042e086c174826d01f101361b28075013a1274007808505fe153c269854909aa16c4295858b132a470c067804d093e0374029803f110a4c146104053801e1354269854f0a9216c4295858b017e021401780530dea0f2431b404d8b9e1744076804c8017113c00540f9859e0b7c15f40cf810a0bfc2e784d30b9207cc1328786817f04b45fc80bf17dd02ae0858bbf17f5027604283370672318203ad205240d01b65808ac91626067c57d400f80da01d4007800b0b920bac26e862480db01d4036813901560d440b9406d80ea003c05583510016049c5768187019e143c7b8806d040a0274616808509aa135c80f8c5b065e116c0998af5000a045c042802f108a165c8c080f91fed02ae2e480ab0c4a153c8404173801e002c22d40ab80ea003c0058075001e153c269854909aa49bc7f580ab0b6101d62e480750c4d03e60d380f880eb01d415291b480eb1724313807502e6019c02a80d30fba414a0b9c00f0b922694313407580ea3fc426985c90c46135431383c5087901d609381870a1e01b404282ff00ea15543e5854f0b92188c11a9104826f2dec5be815716ed049e006800f08e9042e095812917e103e66018c228183021417f85550a9249aa007c00f1599004600882cd08f1029e2a7865a80fb00fc01e8bba801f029c00780f90966030403e40f98b92189c0938137021643bc07c41278b92003c053808505fe173c2a481870faa12d415d8732801f021417f854f09a615242e48127096646fc22b845509720e1c6359241001e08f42d88c6318b62e3c157839515c5049e093810b8aae042c2e885c90c4e0b7415f4127814e05cc03a91f70b92188c085854f0a924a9c2d891050e81042e2e481750966189c08585c902ea12cc31382e90b9205d42598623096a049c2a785490b6206548829291059a026a0cac5c902ea12cc31384d30c4613542a784b50a9216c421e909716d20cb4053814f239a049c24e8085005e4f8c877824f059e455c1028195034e06ac5fc8b9b16fa2fdc5fd85a5024a3d220d5c085005e481435041a783ba075c6004175829e049c053808505fe05d425c83872482143c5f291f927b905d62a784d309aa172431184cd0c4e0d4c0fd846d019e10f49b68c6b1f0a143a0b9c54f09a613542e48623099a189c1a9846d071a4db421e4127814e053c03e84b30faa172438b410ba1de46d203ec07d17f903060c385c9247248a431340a789761724175862680e72f945b8815b175d00ce01993f500e502760c392a70a1d02562a78549012a16ba03ec7ed17c901ce04e803309a6135403e852b003e0b2c2a7864305ba0b641d791c300e50276019854f201600cc26984d500fa14ac053801f05820b2c2a784d90b1613dc321892905ba07440a78bb5013a094a053c033003e01f42a7864309a6135429582cb05ba01cc06091c280fb01f48064095a79a16c203ec01f006617442a4854f05be16bc2d88b530aba0d4c034807d23f2118c0e3407d806617442a4854f05be16bc00f85b116a615740348065247a01f40539133107901f601985d10a92153c16f85af003e16c45a9855d247a0b2c1d48f6520ba11dc1934033806601f404a84991f55025600f803305c20bac03e809505820b2c0e086f3025e473a04ac38108523e3203ec03305d60bb4170801f05963f7c03e8fbd218a07f404180790a6611d40ba407d80660b8400f82c1059601f203cc58f00f101f67ee91110de501de64c8ddd02b2372a039c09d130901868fc8126806701f400f803304ce0b0416591f9006e11d4193915725ee0d840418b4e806701cc03b9221003e0b040a7803305be20bc0668095034e006c11d803103e209140da4033803e0b040a7807700e648840e081ab003e018403b8033059618fc8aa847a80c3) (ReplayFast.packedGroup 6 0x7d428241cd80b60f2c23c41c781c6403c84490708373396c30b8e3c800b001422140d1800a03420dac005075506ce00283808357001492141a7800a4d7a0cac0050ee900de0028036830f001494a4181800a0e820bbc005245905d6002915882e700148ad4141800a457209bc00506e901fe002807e813f00142ea405b813e016c4c084cb029e125424b8963028204dc16c816b92fe055c21d896e82af0f0c39f8400826f248c24a81368283258c265849502d6248c09bc96f275624da04fc05b130204dc02d847905ae3f7c2658495092e258c0a08957013e3f0c281892312f625bc007c00f1f521d4a04fc2c1013e05cc3258a3482830b5c7ef90ef22fe40b42a9809f0ac2055c0b98a291466268c1f880f72052187c3b08141267a4d620b9c97b0ac205cc8879029058622ba0b9c7610e0e003c4b741579596286c56c89cf07e2055a09bc2db026d05ae16c8b21270643bc0b991c082af13442da4137a5b2092416d8f2d21f23f7c08cc75502c20eec0e5405da1fe43e416d82490b264b143aa92dd02ad016e0a284cb08fa125c24a805b026e1c6c39a816b00ba04649c18b21015726644cb8993187e02aa08cc30d1331017623e8497028a04dc38c8707092a127416b8fdf25b2046402e8aef15aa2b2453f928c82d7132c23e8497028a04dc38f8fd9092a43bc0b58177270605d20bbc943258224b20b5c47d028a04dc38c870705ae3f7c96c811912be01764ba896d1326003c496405b8996125424b814500b601740b59365270606041b8865f0eca061c2fa8176830f16f472e88d5119a232c53f88b482d7125424b816b1642061c0ca899512e217144c74195828a0dc432f87650c96139c4b5418792b6192c4ae416b892a125c0a2816b030324c44ae891d0566254a060c145018205ae1b8871f1fb205ac494864b125505ae9608941126a29fc49940c1926224744aa877112a501762658495092e11f416b92d9023205ac9b282c100ba051406083710cbe1d9472e81779146224444b8a7f1131030606088b911622862060c0c10ade239c4708a7f11c505ae04f8495092e0b0402e8561028a192c811875b0e2a0a9c1b88ad280b7132c24a849708f243bc02d816b26ca0b3a0b5c4cb092e43bc24a805b08fa05ac0bad1c116420b640b9c2a30bde18ac11882f1059e469c11786fc82d70514317816b05a206dc7ef856102e905ae0b581730a76158482f893e82e705141b8865f0eca0d6c43c9029120905ae0b5853b0ac2417c52d405b88fa0b5c8bf902d1fbe4b6404f805b02e505d60b5835b06e21c6c32f8765205205d4481416b828a05aa0b9c561028a05cc1b8871b0cbe1d94814890306b618bc0bac90d1226181420b4173828a030450c899d07e603dc30f90288183051406085e31659030655f80c1139905ae4aa8909018224720abd3750c5504de1b890f3159104b61b88f9d2051049e171862a82334e0c02d410b828e148207cc085057d03b621d887701de057206ec15d0c2e044206dc74705460b54315820108c902ae2fd80aa819f0514153837108d20d64549405b85ae0b0c12490f900b6038c08c40c187ea14fa05fc601082d02ae2c392da814f2034053882f0651029e2cf880d105e118203ac39900ea129c3c68dc6813b05e4253407180e202740c28179031a343a04ec07102d6388c0c08d3080e3027405380711c35029e0b681771a2d02760b58e88812b044c1e6407da48201f401a40858b9a189a03ec1130e52045203dc0050c3a0e6a03ac16d087d01ce016830880b30b4c38e404d8be61eba008c48b05f5003e248860a800b003c008805900ae01cc2318004802300440268c71000a01cc03e854f0a92469403a85ad0b5e0d4411b87be80eb003c26984d50365013603980ab000b0044039807d010a0bfc2aa8549000a0e3c8638075009a06e48a9404d802231a40428baf07fe013463882ff071e003c2a784d309b23cec10c8613211a2c3203ac08505fe00441c3807d001e01ea002c01118d201f40078085005e01d4638809d23ca47e41da8255000a2f245b8803d019e0d9c63181c70e0a0dbc61e82ef012a0e5a04ec011014e2dc46348085175e0ffc0268c71001e027430992c8814f013403e9113013b153c2504075802201cc03e8075013a4e845d7409d802202745b8800f09aa134c2958597010a31a419c8125014e0d9c631846d16a64f9461681d3016e02fa053c01118d202141ff807500fa003c2e78a9d086a00cc5d8409d801e1354269852b0b2e02140088c69067201f4017911324820ed41028233171e0c2c5d78c2d007604947fb81e3012a30f2039c07d0022021417f85550a92135426b807318e2030405383871f9612f41ed827d0139030603e854f063d029e042807d002203045b880a722a6466406d8be51792033c1b38c63097a05fc63740cf802201f48f2800f010a0bfc26993d704d62d1c8468aba814f0044634807d010a2ebc02683ff014e0d9c06e8c62818301f41da80c1009901ce008808505fe033c076838700e5033e00784d509a614ac03e84c506aa084a039c00f09aa134c2958597093a00440428c69067203045b880ed18c60d9c05c83c90de2004400784d509a614ac060808518d20ce403e802f00e6454c8f280db17924ab49eb826b187a077c6074073802231a40428baf00e60ffc09280ce81db)))) (q (q (ReplayFast.packedGroup 6 0x3ee0098015008601140a68134812f08a40b84047a706025c022805700aa066c80680150026010c816814b0f56050c02387c5032636fc16e8ffd02d1011e0238043008a05ec6e0816f1a21025e00980550b1e00540a68043008a094c1e682df26da025c0b5863308f2015c00a80fb09bd094e1708253096e004c00a814d0086011424442539f72094c0218015002601140a5803484a70b84323417b808e010c022817a82d740b40b5800d0fbd05ae9c187a502d61eaa0bdcdd31a4605ec70a425189a2105c39e424f8ba60a7401b826c849b17ac9ab424782920fd412182d30561027625b809c847b38240b3816f1cb24a946a842379fb21d9c2738964846b48c400586d684671f4427e41a580160692117c3530e4508ae0fd87b484530ae4193421d8ada0d148114219a06200d210bc4950359080e57b9063158907f64ae875f12e507c6302878282eb05d47d241e7a0c6125c00c81ac83b3125c26441d38c9e250a0e6c64d127106b602c84c6834f2504325893e834326143a1896482d71f6415987b682c70cc41b390b30499057600c90ee82af002c313415389ee0b64141938d048a0a7491e81a081eb0034165801f276503b6285819e81a3070415290ef0c4a114c3eb409d8966016203cc09100f101f62278018802329bc53c8a5b002224f203bc5cd050d01d61cc809d00e9004618d801080b715b42b38aae80b301dc02d815d08de01f403b805b02ba01640a980d100b245940a7800d01da4e0c2e140ed828618c41659383059a03b421d867517c217b2076c9ed02c623e2068c05b02ba053c02c846f0aea034403b815322ca29ac1659383001a26cc07a8a0714f603dc2f58293271203b20a9d16514c62bc41659383001a27645108aff05a617fc96081050d7a1ab413c407780b6057402c807708de45940a98157001a4e0c23782cb059a084c0d681d282af11bc16582cd02ae235a0a9ca4b149a4e0c0068a0114fe295203bc05b02ba016403b805902a6053c9c1816a81a3163c068938082d74cb438f8fd90e321bec0a385750b1e459423782cb059a00340d381cd02d603b44d0816311790736169853d142e147a0b5c9ab02c623120a9c14f2706051c2ba858f22ca11bc16582cd001a069c0a9816b13ae287c474829305a6023c64f82dd194105ae0a383f50a7217f40b58563133d05ae2fe83f50ef218448ce415391da289c57c81ff05a60fd424684b080ef01dc0a292f90e321bec38d86e322ca11bc16582cd001a073484f81fc80ef18bc2ba858f22ca053c2378a6105964e0c166800d028a0fd415389b1140a232c0d38a690e32023c5ad836880b30164237807700fb293c54d8631001a2ad41598a1305962c8402789c115621454553407780b2053c03b89630cb2003416c804f02d501de237805900ee01f40a182cb02a60acc33a8163059a22fa0b1c08f03fe1cea0a9c00d028627b451a80f725821b043418163011e033e16688f880fb288400682d315fe17fc165867525861af4356827902060414578849520c610cc26590b5224901de53c8a63001a29ec16580770cb24ecc590804f14ae11f449e8a6b06ae054a03bc9b301ee003453d85dd140e03d4149807714ae01f416688ce80fb4cc47d84077940e053c24b906300fa29ac0ec8105087601da02cc46f00b2033c1658157028a003449781ff035a272410985650cb22c844dd8681138d06b60ff83f301ee0904374842f0d7a1bec35282e50bae0bfc0d693691295055e0a28a4b137a07fc37486c10cbe0a9c1b8836a819f016423782cb029e0514067810b03fe161414181570e4e4c8c3ab892882af08340ff810b028a023c2b8815703ce14f4374899e83cf0d6435f86c10dc6197c1b683710b362b120abc49720c601f44b0848d1951033e0a2808f0ae20d6449983f325f21c6c371836d0772132c23e84970d1e26e41de89ae80b30b2c02c800d029e11bc0a281e70cb24ecc16c804f08fa055c067820303e226f45528a910a8a2a62101ca4b14aa10ec52641e7801a079c101894f0566246a109c99b0566272a101c2cd11ad079e16688c680b3053c16580590cb2053c23793b305b2013c23e800d028a055c06787190df6079c10181f1859a0fcc38f8fd90e321a9410985b704f607c43744213916610ec4564203801a0b340fec8d5114e219c46641e7801a24cc16688ab11da23842a288e880b30b2c02c81e7028a4be400682cd0e3e3f6438c86a50df60fcc28f80f70bd616dc13d86e9080a07c6307852c83cf051497c871907e6003431782cd0a3e235445a80f705260da45cb91b517ad01660068359059a051445d851f11da232c11f85df05a6430423580590d8223a432f906306e2254a0e9c8b70566237a0e6c359001a0b2c453808f0e1a41e44db85750be604443328ca507fe44220aec2c500b504467da92c525d503067268dcf0826396a02dc0c1039a016c0e984b520ca079c0a78071006a47e423c837f043e057416e81110c2e2d042478aee83cf12d48bb40c1839a016c25a81d31f7e12d4832847906f20f5c1be837f0c8a42d416882d905ae053c060864107ee154c8fc815d05be09a405483290a5614cc8c881f503821412060c0c1006a076691e917901b90306060897e83a7016c25a90b521de19147df864105ae151c2a9847907ba0f5c1bf82970c4e18ac2f7852f2076) (q (ReplayFast.packedGroup 6 0x45e766845d1bfa09d477e40b7828617a2030c0b700c20112083ce6902b232f2077cc9b02b2377a06cc3550e4502de02280c5274247d49ed80a4808b137c062804505c209640be80b7025e036413792630219036626f8045018a0bb497e82eb25c20b8412c817d016e04bc0cd849d03c603bc045861702560a6435986b70db21c4c0838809097a0362083c7510d120e4c206873e81df137c02280c505c209640be80b7025e066c25d80d9830a047a05bcd6302b6326a022c0d91ae2329c05684df018a0bb417592fd25c2011405b8e6106aa0d3c1a9808b1b520e4440483ff06ce251205bc4df194e35c405682ed25fa0bac9708123016e041a022c12303c602dc02281171c4e075410386af0d661a3434f81c3045a38a42d080ee822f07d473081078b42185452240d99ae2329c05684df022e04bc09d8dcd25c200f406c8125020e19ec09e82ed030e4bf209ec4df027a022c19e83331ca60be41d29064824b137c09e808b025e3734035840d0822104c72f821105f103be3918e60815b021c07781cd0f0a02b409241cd81de021c26f815b018a0bac17081cd25c209640cd8273025e37320e6c0ef010e09bc26f815b05d60b84970825904e637344fa9110824b09bc0ad80ef010e137c3c281e7024a022c25d811f031a0732092c0ef010e056c13781e70f0a00ec26f81d3024a1274077808709be056c01582ed05d60b840cc819725fa4b8412c81e30c2e1864138934b1cc238a42288da883cf1e1426f90c51f7a0b8412c8489031a44443768e5f025a108c40484a90115074e206826f020a44446e641cd85c209620e5cae903663d5a0d6c28103da45f433440e381c619a20d2c1a5030605fc68041a59a2e06246e3418783c61392096c12d1306163c320812d130612644bb8959028a0dc438f8fd9270640b449292c1127104b60d28561030e25dc06a9063028a0b044ac812d1221061e0c381a5834200344c341878ac2061c24c897712b21e7c4b24187828619149d982d1124a08dc868417b89860162059cd711cb20ffc30b8e49016638ea0b7c71507d64cbc0b7417387e60b920b7c3f326b5054e82786c30dd104de24693c4821317742ef85db13b5036e88c91e500b1030624680c081ab03540b7813681ab0354084893902a6042449c80db126a121c06a89050bfa03d448c81050df224ca0b7c0d5021207320a9c64d128504260a9892f0212036c49a80d50596250c2ec8937091a27920a9c10901b624d406a86072636250c0d383db0aee163c7e1936d0a06061c16f84ed1fbe24c449e819f126d043e0a282a682132414084810f092e24c2087c93708fa036c49a80d506b605148c687190df6219c499410981b624d4084848d126d042648280db126a035449b814f1266051407b93a3223235ca06dc10f1272125449b8659126624c424780db120a04240a7814501ee35ca06dc0db026f0b2c4a1410f81b6250c06a8607093a043c093cfbf0596007a087c651127d036e06a8607034e03543269165127103564a0807d80fa24c4831807d1262036c49f865901a9036e02a893b00fa24c480689370cb224e449a847f126610e4813892f05be3d9203ec93701b624e403e8fbf00aa4ea423e893b125e24cc981848507fa197c0e089430eca087203ec93300fa1d6c38a9343126d01f606d8939127e01f400690ef12861d2c48240db81b624dc49993630e3212741c9900d1f7e015449d83d3125e15dc24d810f202e20dc28d8421024d043e49980551276179c49b83f3127a4e0c2bb858f201a24dc317891905be438c2d8890507be034206ac0d51271036e49f80d5801a074a066c215026d031e30a8d74813b47e401b810101fe10c4035873680ff1ef448b406f809e054a02bc5530a9a032403f4047a50e1d1c15182d50586011c02b82f103d601bc301405781a604bc117832306a213140d2404780ae011c0cc8235054618ac04e80470492412425190e505aa3f7a023c747250e015c02381ef0646002c56790f8808f4a1c02b812f0e8e0a8c16a8249008e0afc1008553039604d41198322808f04bc5d280470c5604d4880409d85460b54943805704920274567800b25121d1c06a90c52201027615f82ed0db5015e943874705460b5417881eb013a015c191800b018e08e43e888370df9031e02b82d505460c8c005809d250e0b043a382f103d60b0c06380db008e033408784b3220601c2087cf572206137a06dc2d50546015c191800b0e8e0bc40f582c30dae08ea02bc09d250e015c0058173021d015e15182d505e21d1c161809d00ae07ac11d82490546412425182d505e2027402b8fdf21c9015e11c8056813b1d1c15182d505e207ac94382c300c604cc9c280db25124402037c13300dd004e009809c82d7004c0d641698026079a0a6c013042d034600980d080b3004c02c414b8026092a09ac0130a3903ee009830e81ab004c1f040b380263142037c0130f51015e00987d680ab004c275404780261f0a022c01300dd010e0098296802b00541fd80d4802b1a4c6ec401380ae0154023819b0086011405982d7008e004c23a800d008e00cc09a401380ae0154023819b0086011400a801302960c9a023c13501f6004c00a814d0086011402384b5064d011e0098015029a010c02283cd008e0b7c14f87d281f704d425b80fa826b13d402180450431) (ReplayFast.packedGroup 6 0x161411281650772166c43f899480930b2c0068917059a23b446f83f30a5a054a00bc2cb002e027400689170482036437b8173059a012446f409d83fe005c1f9800d0596245c2dc81531575005e0068b0d059a4b2447682cb002e245a04cc145028629da046c44f02d5022e23980088113053c0d48cc30b4a26540989092810f0b140a78385044e16944ca8131037101fe0a782c70221019e0d2818b031a061467c40659a3a06246e6405b92c61234247820280ab01fc33e4053802600ca01dc059099900e628092c709fd009e1658009128a0b141668963028a053c59d9099004e0bb4170803b0072242a01dc6451fbe4034044852b0b2223aa01cc2c501aa0b2c0048945058a009c17082ed21322cec4b18145029e1cac12086bd007600e43228fdf201a02242958591161500ee39586bd0d4a1afc34b9003048207fc430885d161a15ac0d88017085e42ac7a0904b04ae082c05680f30676416a013d099059600244a28b3b058a0b34013814f09be021c01d891711da2c3400b8a6880770b2c84c82cd0076242c44b81b112cd00ee165890b059a225c162814f004e137c0439099007629940ff872b0d7e1af434b86a5041e02d42b293b7144500ee162814f004e137c043801701a900e636886a52156185412b4027859600244a282c5029e2cec8f28037004e131c26680ff00364994014d1e500a500261668008804f068400f830680130b14165814f001a00240c9819106ca068400083271eae1fac00380990992210c266401783fe1cac3308678801300e400493f12132023c44e808d010e00a41b282cb001a0bb402d859705d6479402a80c925fa4b8481a8da90076078c00b88ed0606009a02dc2ed001a0004165909900b623ac03280d300ce347471785a11cc245a4993852b1c4e08bc2788e29033a0712044c4bd003d019647582ed00ca019e16280b680cb38bc2d28e5280b70bb40069099113a0d94165830523ca36a497e936b22ce0c5c0458817015202747304009858a00e404382cb0012000426f80539eae0c9a004c2cb001a426401c808f113a021c1b281550f6206f4734831508063a441e78303060a0c049578e7703ba023c044808d0052005c8ef8789035e3604078800880730d9401c8053196e4b440a18e2080a70ab4889814f0286329a01cc3650596426401c805b00ca444c1768cc7001a16842d28ce719ba052c66793272546131425e8ce3058a339430b88c900a6245c3698a6880cb32dc00380fd0b4a3a7201cd09906ca4dbc2ba80390d0a32da01cc00725e2026c9c085b300ce019401c409d828a23da02dc2c50596426446989b90d562a1a02ad167062e16ca021d00d05c240b406a800d008626040218fbf08fa40341689383001a24b412180e712d9010e0218fbf08fa4034168938300aa05240688f6121a2246a02ac9630086015402d809d1f7e178c81187630dc625bc4bc8499092a255c4bb9293129102760218fbf08fa4034168938300aa003404e80cd01a2258c3b8892281a315b41ac8878819b3efc23e900d05a24e0c00680cd0a12090c49640cd801a260204ec9511236252c4a485e103e1010e33f858f0aee16c41ef8f3b0a4e010c29480fb202e4ea47df8f65201a40b4006905d08ea126c22980d120920b3c04e80cd09bd03660a3816e819300043c240b985be065205ac5df04b502968b281268147042428c4083897e05ea040c62d0c3501ae49681b70c9e2492031c9dd056626e2030c2d301a9015e22e8116808b05140a18a7a803b00042444003821a044c1fc80e5013d00068ab80450246015c02291f91b9a329c710806104aa09ac1338e271c76018c000857f04de419472981df016a046c01e80290cd60cf4035400180ae011403082671c7609ac71381df23f20004001806a8003015c0008063008a01841338e3b04d6389c71091f91b9a046c01e826f0102007401090ed0145020602b8e531c42329c0148f91213a198c73085a3040e0cfc544400180c6015c022806104ce38ec1358e2703be47e406483a5000209bc051801d257e0742000cdcd0752397c1d28e4b082a03241c98ca71c4202d408d80030002396419a813901b23982031c057008a01841338e3b04d6389c12a91f900c601ae01b8e5880c73734714827503be329c71080b50236000c03190651ca5018e19e86b51f0e38ba001cca71c4202d46e683930006392c1d6878080c30114392804501fe015c022802301c2037c083926500c2018c72484cd006605dc251928280c7015c08392651ca638840308e590956011465380b523f2373403181cf0149018e1c983ad1c96104c0b14061a232011202bc06105ba0474041806300ae049405c8b4f0259018e02b8125023a00cc05c8081008a47e40778083025601ac03181590826082409e4159969e051458b412b9f16189a08ec125020f01148fc8780817300dc0224057824a01140958125008a47e402b84930f01015e092815900ae0eb42644057824a015c97b804523f203bc08e81590a460e4c01e849d027a0cc40ad8413010205f40b392f7196e00a405c83d125ce041c2b4417d827215342a3834d21ee1c820adc14512dd0566022812523f20ea43c0413d9d2e056466d405780ae04ee09280450257419401b84cc80af04940ec8057030104960228123818a498c8a9410783be078c083869b0cc5))) (q (q (ReplayFast.packedGroup 6 0x9c4914017932a003e01c840d002e1c04007804d091a016c137810500aa47d424b816905ae44440a780451b9d015601c804d091a016c123800f00aa03548c1899080ab005c01c804d091a016c0828605001e01544ae405b807201341fa848d081a005c380800f00b6019c590806f122e17940318149048207f44c886010a81018e00b800f0e02019c03789170bca2c8416c8039081a0134031805b07ea12342b0862d14ba24f41ad860100aa13e4570825080cf003c495405b8dde005a026c00f12fd00e600b8701001e165c4b990630ae627d4027895d034e0b44495897f0486123c86b4017801e005c4cc4027828a41dc153402380260002007c05b0012192c0078023009e0ab4186402380b6003c004864b004e125c033806d13263f7c16f814304de164c011864b12ea0414156804d00f1008e089811500d2008c01081c9007101e62c980191b9637b40aa87b10b4200e495f84fb1c1501362ff86310c2201344c0406d804e016c00780670566125c004864b09e2142c03640678012192c4ba807900ce264a03ccb211259019e24b898101da257a013c01900b6003c15680090c964ecc85a816b033244440cb8027148628bc2858143146e053c24680c1037208ac7314027a766016c00c816b2222003c004864b055a050c0a78975004e2602031cfdf00cd003e004864b001e01e47ef805b0c960024007807913ea018c517806714e5018e02d864b0012003c03c89f500c501e616c82d71421018e325800900b6003c8fa807900c628740338a5e80f328dc53e8067849243e496c811880c712442cb814506b6463438d87350155003e02d80090c9603542b982d712ea47d47ef895f1326142c007896c80b719440d0405586b60fd42b0862d063602fc384841a809b090c16983f5274e04dc1fa939a8093440c0349100806305fc0c18d08805300043f18e20804f04142468dce8023107c0d9400d88ea002602482cb004e0d9401880090026015402d86410b0a020c85a82c50052053c16c82df00220034166863905c20164226817505ea01343298099113a16440858a8680ab0b7c2ba858f229a015202dc2cd004e0d94018800901b60b140a782d9002e0034170805900321fcc3f7892900c6026c3f485c08063009c1b2800d13ea47d4004809d059a4fc400980db031e191c041803100b6130417591111f56019c043405b80b2466c178401180b647d44fa802706ca0b1400b800d0012027416693f10026036c0c78647002200c617686350062117c02c401189b63f7c00986470a56020c4fa8011014201640db82eb0111016e26d802700520b1400b800d05be0b640a780090026036c85a807f00f24064041852b059a0d8c050892900b6299c59a8a6e80ff009c1b28009002642d406d82c50052053c16c84db002e003405280830a560b8402c80a7086e04c402d869514cd01e6013800900260b140a7800d05b20b7c00b801100ab0b8402c4011a16a1fe426d8437097e00643f780791fd6016c0084049804e0d940454029804e0024014802706ca11ca014c027002e00a44b182b30012004c9d9892280530b1406a4027858a00a4165808f01aa005c00680490566009c23781a1029e050c03f89628093005c00680490be64264853809d029e050c0d0807f124501261668017001a028c0248927113a03d416c93b3013a07fc85384950cb22c84013814f013214ac05489e913c627dc02a819f13a502a612080f7056a1af4352825d052249fc8fc80c6811f035416582cd002e2514159808f213202744cd88b70e561af4352827b1426183458f409d81ea004c9d9408f802e0acc1668631138a227449382410e5603d4590804f0d7a2ae4126894680ff007c24181931c46014417581b880530b1406a84db058a005c006807f00520b2c04782cd08de009c0a782b3013a24a409893b3164211f429580a907e643cc730871923ba182418e40a993d61a6447b409d8a1a053c26d81431cc214ac993838b22e2164c85181010165023e16584db002e003407a801f034242d4295814f0ca2016e85a892902620acc02d8b0f0a0e398a014c07f0596241c0148017059a023c24a8947128a17f4120863107e22c7c26788d8811f4ecc0474029802e00340d080f50051023e48d82d321aa225203fc4db009215d433f858f0b5e140c9c182cb002e00344a282cd0566084c40588b6809319fc2c7887f0aea16bc1a982cb001a029400b93a908b2007c85a86470a6248ac166905d05c201a40da810101b900a64a282b30ca2285200bc017058a00341658917008a00a42378985009201fc12081ff011e1aec4b1408f922e090415a86c10d06197c35e86fb239212040478af920c62b1a047c5eb01ee0fcc0af407f94d21c2c53d4049801a005c166802908de2614165891711f21c2c4764029858a0b2c0a7800d008a245c01380f71ae200040144017858a012400b800d14aa0b2c0068a69001229ec02292f90e321bec0a783f30026245c06d85eb01ee10146b98437091a016453882e113e9012600b800d058a11cc0048a54802f005c024800d019d01260248017001a023c1658963122e07fc15680450e75012600b800d1569005e0068017059615ec2f9909908e6245c00980db009202744a2814700fe03dc6b9848f152d027600682cb122e07fc2f9857b001a1ba4085820d0d7e) (ReplayFast.packedGroup 6 0x663fd800100b20064010400180620034000803e802f010c0ae80090005002e164800a80230704008817480170b0c001400585ae000e0a78003001a0012001c0030046007c002800b00b2020c09f802b0052010400b81fb24ba030c01a827f00e100a60158005003e016488c808300522032015c2e9001500a60058005003e0164310800e8017001402d80830052007c002805b0046086c0419157000600d41788059223220340a0800e800b007c001802322ae00fa001c01f0046016c10a821b0442000c24a80270c7e001401e80190075000e011805b0442086c00f803300563d5c01780030346002a017c0330046016c1108215005d00ae019802300b6088410a802b005f000c31f80048057008c02d821b005e016c011821b003e003440a4023803e011426f8023003e011402d84df043e003423e84df00b2020c014802b0031008e0098022808b007c7ab8039003e446402c800c8047007c00684de803f007c02b8030803f007c25d84bd0026125402d82e105da06640cb8049004602c48888817009604d4022404b803e016c00780488047008c00f404985da12f4017401f803e0b84001402b811a003a005c02b0015010e021800a80830244005403da59a002a017c1f7001500a69b2800a80433efc005401b87b6002a00bc5b300150056816800b00130024007400b92d200544ca800305b224a416b807d00060b44005824300c6433c4be401580161934031400b8016005c00a8b18802f260c01382d9002e00540318929275629e200bc049130500564c18049002e260c01382d100c6043c32f876501aa178c00a4017801625c200ac5bf0eb9002e4c1800b005e26542b982fc8017013c4c1400985ae000e001802726a9000e00d80030c86165401e80090016005417585bb20ca035a00ac027002a40347ef804b05e1002601e900d004e005c004401b804e04b2001c6450846010401e86430b2a154c2a3900d1fbe009c096800d00a2012c5a7913d07da04340018021003607042f7805b03760054026822300f648fc0148445079e259a028c645004e00342118027025a40347ef804b169e0a8c026403d808e191402884230c86154c8068fdf038e00f407c4051804e3f7c806804b00164b6432185950aa6151c160801505860bc402a82bf0b9a174c31184310692014202ac02720fa003404b40518c4610c421e8f95269d012e00582eb1f7a43145758156802f0a8c00a82f100a20c8c00b9279025e282c2f786451fbe011487283108013018400440318096066c097800d000200c2025c2e1018a032c006804b23f200c2025c00d0192047c0c68258802f1734178808502ae017200ac0af002a181c01940158cfe012c00b82df1fbe0ba417686430b2a017c005802500aa08c47b48929002a12bc9da827680ab3f7c099926f0df9012e16f82e905da261432180b9009600944c1404b9fbe189c025862b0bde07e4872852f234e08ec1a7821b025a152c37e805502e1017e313804b0c562d3c2f781f921ca14bc11d834f0436152c02a405180ba015c005805080bb445c02bc2e1004d012616b802680833d5c4108ae8806307a40188064807f00fc7108d2f03063a9201fc7e701d100be013844f005d009e013803f00923f7c96c82490082058201fc14f004f015c024900d0c8a004c0138fdf13ea47d487c805d097625f401f8045132901764be80d50292390c2128d1c80af191400991f5225241f409d4049a3ea27d47ef8027201a24a44be86450026439c03180490582256c4b889150dce0fd411f865f010101260db814f0262390a01fc98f12b617144b8402793ea006400785970092017432185530c8a004c8fa803f004e015c01e817080af191400984cd1fbe0132013c00f0c8a004c02489f5003201748888fdf25b2074417586270382015c4908067004e240a024c00f0b2e191400989f500320124266814f23ea00fc7ef804d05520a8c04a404d85e2012e315862706a63f8a024c00f029e47d44fa8019007e19147ef84bd05da011488880b0808b0a8c1918a0b010a0a2403b81ef012501064fa8a031fbe012429a403f808a3eac02c403da116468c844402f85c20532016c2e1003900ae2c781508053188c2f781c1005e49d431586071eae00f4015805f095a04a4206804d005210ac0d68ed11daa36347608041066607943484029885a0d0c358817902da35249388028805700bc256803d0c4607047ab862b0bde00bc206860700be00fc094804d00d2075c035802b005a012c6de8d89089216840f981bf1fca1c42035c70f26ba0ccc36383431e5101a601f8ef71b2a0d040ed8690809b02ec05e80eb1dca0dec18b403d805e12b44b28495098d00be31185ef038218ac3038f371d4600bc78d834308163c9c7ab8041066a36e40d6802b02423b4c279803d00be3bd201ec0bb0b420132017cea31e6e188c2f781c124ea18ac303803d1c12072c6dc812100be3bd42d0802f008200fc7938ed30856038c79a816d1cb100be05d833b005e01a4035403d8c4607042f78f371d4618ac3038103007a08f477a403d823600f419d802f00d202ec2d0806b80e6475475c8205230901a60f081db1d723e4c7694009801201aa033c0091259018e004899680b700241674055801211da026c1e50a2501168328fab099900e60008326804f010c49485e50ac2)) (q (ReplayFast.packedGroup 3 0x444400e400580220014004803b001a13241d78038800b0014001800700360022002c00509be00360298000800b001400c800d000900260198000800b0044574802d0071000e0018005001e125400b4003801e002401290ef00050046008800580420b0400240218016005402d40118022005403780028023002c01980470546000c0e0824521de004404f828b049e4dec2048f82803f00cc002401980260002002c14f0003000401382e1000205ac00c80350022001400140118266070400881aa800b0064038803505aa43340088004803300040b5803722ae00648bb8001000605ac008807509be0b7c04183e90041) (ReplayFast.packedGroup 0 0x15029e002c0018043000a0b8401082c1003e004400084950026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25422 : (runProg 6 (evenMask 217) (s25422,get4 s25422 0) p25422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h23 h46 h64 h78 h79 h87 h94 h96 h106 h109 h123 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4305,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1067 117),Z5419,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2157 u46 46),Z6350,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3013 57),Z7272,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4677,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1375,Z5568,Z1375,Z1375⟩,⟨Z2403,Z6737,Z2403,Z2403⟩,⟨Z3454,(R Z7440 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5184,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1718,(R (R Z5766 u106 106) u109 109),Z1718,Z1718⟩,⟨(R Z2665 u123 123),Z6908,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3715,(R Z7719 u46 46),Z3715,Z3715⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5290 u23 23) u87 87) u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨(R u117 Z2787 117),(R Z7078 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4141⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4407,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1122 94),(R (R Z5465 u106 106) u109 109),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2220,Z6442,Z2220,Z2220⟩,⟨Z3098,(R Z7303 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z5069 u23 23) u87 87),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u96 Z1425 96),(R Z5667 u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u64 Z2460 64),Z6770,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3550,Z7477,Z3550,Z3550⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5213 u23 23) u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1789,Z5799,Z1789,Z1789⟩,⟨Z2703,Z6930,Z2703,Z2703⟩,⟨Z3756,(R Z7813 u46 46),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),Z5318,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2007,Z6122,Z2007,Z2007⟩,⟨(R u64 Z2877 64),Z7139,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R (R Z4192 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4514 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1242 57),Z5500,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,Z6526,Z2253,Z2253⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7365,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z358,Z5095,Z358,Z358⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5710 u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2493,(R Z6814 u46 46),Z2493,Z2493⟩,⟨Z3595,(R Z7574 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z599,(R (R Z5232 u23 23) u87 87),Z599,Z599⟩,⟨(R u4 Z1838 4),(R Z5835 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z6980,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3808⟩,⟨⟨Z917,(R Z5355 u109 109),Z917,Z917⟩,⟨Z2044,Z6202,Z2044,Z2044⟩,⟨(R u57 Z2926 57),Z7175,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4225 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4579 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1314 u30 30),(R Z5542 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2293,Z6654,Z2293,Z2293⟩,⟨Z3341,(R Z7393 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R Z5138 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5734,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2582,Z6872,Z2582,Z2582⟩,⟨Z3674,Z7660,Z3674,Z3674⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R Z5268 u23 23) u87 87) u106 106),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u117 Z1907 117),Z5974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z7047,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3876⟩,⟨⟨(R u4 Z986 4),Z5383,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2073,Z6273,Z2073,Z2073⟩,⟨(R u57 Z2951 57),Z7199,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4345,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1097 u30 30),Z5424,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2161 u46 46),Z6370,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u64 Z3057 64),(R Z7283 u46 46),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u14 Z237 14),Z4682,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R Z1390 u123 123),Z5577,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u15 Z2410 15),Z6742,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3489,Z7458,Z3489,Z3489⟩⟩,⟨⟨Z523,(R (R Z5197 u23 23) u87 87),Z523,Z523⟩,⟨Z1735,(R Z5774 u106 106),Z1735,Z1735⟩,⟨Z2670,(R Z6913 u46 46),Z2670,Z2670⟩,⟨Z3721,Z7782,Z3721,Z3721⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5299 u23 23) u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1972,Z6074,Z1972,Z1972⟩,⟨(R u53 Z2809 53),(R Z7091 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4151 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4414,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5473 u109 109),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2228,Z6470,Z2228,Z2228⟩,⟨(R Z3102 u123 123),(R Z7328 u46 46),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z5076,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u96 Z1439 96),Z5675,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u64 Z2471 64),Z6776,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3569,Z7486,Z3569,Z3569⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5218 u23 23) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1816,Z5807,Z1816,Z1816⟩,⟨Z2710,Z6937,Z2710,Z2710⟩,⟨Z3778,(R Z7828 u46 46),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z854 65),Z5322,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2012,Z6146,Z2012,Z2012⟩,⟨Z2897,(R Z7148 u46 46),Z2897,Z2897⟩,(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4553 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1274 121),Z5521,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2267,Z6602,Z2267,Z2267⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7373 u46 46),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u68 Z367 68),Z5104,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z5715 u106 106),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R Z2504 u128 128),Z6826,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3633,Z7586,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5250 u23 23) u87 87) u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1854 68),Z5848,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z7006,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3833⟩,⟨⟨(R Z964 u87 87),Z5359,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2056,(R Z6218 u46 46),Z2056,Z2056⟩,⟨(R u121 Z2932 121),Z7182,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4230 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4605,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1328,(R Z5548 u106 106),Z1328,Z1328⟩,⟨(R Z2319 u46 46),(R Z6674 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3355,(R Z7407 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R Z5148 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5745,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2602,Z6881,Z2602,Z2602⟩,⟨Z3682,Z7665,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1945 u46 46),Z5998,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),Z7057,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3881⟩,⟨⟨(R u68 Z999 68),(R Z5391 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2079,Z6286,Z2079,Z2079⟩,⟨(R u57 Z2955 57),Z7229,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4381 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),Z5429,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2196,Z6394,Z2196,Z2196⟩,⟨(R u64 Z3064 64),Z7290,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z251,(R (R Z5058 u23 23) u87 87),Z251,Z251⟩,⟨Z1394,(R Z5653 u106 106),Z1394,Z1394⟩,⟨(R u15 Z2419 15),Z6746,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3505,(R Z7464 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z543,(R (R Z5201 u23 23) u87 87),Z543,Z543⟩,⟨Z1761,(R Z5780 u106 106),Z1761,Z1761⟩,⟨Z2690,Z6919,Z2690,Z2690⟩,⟨Z3730,(R Z7792 u46 46),Z3730,Z3730⟩⟩,⟨⟨Z758,(R (R Z5304 u23 23) u87 87),Z758,Z758⟩,⟨Z1976,Z6090,Z1976,Z1976⟩,⟨(R u117 Z2835 117),Z7109,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4173⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4485,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1222 96),(R Z5481 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2239 u123 123),Z6486,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7340,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z5081,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1470 u30 30),(R Z5682 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2476 u46 46),Z6784,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3583,Z7544,Z3583,Z3583⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5224 u23 23) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1825 4),(R Z5817 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,Z6943,Z2716,Z2716⟩,⟨Z3786,(R Z7838 u46 46),Z3786,Z3786⟩⟩,⟨⟨Z882,(R Z5330 u106 106),Z882,Z882⟩,⟨Z2024,Z6158,Z2024,Z2024⟩,⟨(R Z2909 u128 128),Z7158,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R (R Z4210 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4562 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1280 121),Z5525,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z6618,Z2276,Z2276⟩,⟨(R u64 Z3281 64),Z7383,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u68 Z377 68),Z5108,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1553,Z5720,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6850,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3641,(R Z7614 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z5256 u23 23) u87 87),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1862 68),Z5864,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R Z7027 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3841⟩,⟨⟨(R Z969 u87 87),Z5366,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2062,Z6238,Z2062,Z2062⟩,⟨(R u121 Z2943 121),Z7186,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4238 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4633 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1346,Z5556,Z1346,Z1346⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6694 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3375,Z7426,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z446 14),Z5158,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5753 u106 106) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2613,Z6892,Z2613,Z2613⟩,⟨Z3691,(R Z7674 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5281 u23 23) u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1950 u46 46),(R Z6014 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2763 53),(R Z7064 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3892⟩,⟨⟨(R u68 Z1008 68),Z5398,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2086 57),Z6306,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2976 121),Z7235,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4281 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4394,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z5454 u106 106),Z1114,Z1114⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨Z3072,Z7296,Z3072,Z3072⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z5064 u23 23) u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1419 u32 32),(R Z5663 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u127 Z2444 127),Z6759,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3533,Z7472,Z3533,Z3533⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5208 u23 23) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,(R Z5792 u109 109),Z1765,Z1765⟩,⟨Z2694,Z6926,Z2694,Z2694⟩,⟨Z3737,Z7806,Z3737,Z3737⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5310 u23 23) u87 87),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1995,Z6106,Z1995,Z1995⟩,⟨Z2865,Z7116,Z2865,Z2865⟩,Z4178⟩⟩,⟨⟨⟨Z88,Z4501,Z88,Z88⟩,⟨(R u96 Z1228 96),Z5489,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2243,Z6514,Z2243,Z2243⟩,⟨(R u94 Z3203 94),Z7348,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u4 Z347 4),Z5091,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u94 Z1476 94),Z5693,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2485,Z6790,Z2485,Z2485⟩,⟨Z3589,(R Z7557 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5228 u23 23) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1833 4),(R Z5825 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6975,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3799⟩,⟨⟨Z913,Z5336,Z913,Z913⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7163 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4217 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4573 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z5535,Z1302,Z1302⟩,⟨(R Z2289 u106 106),Z6634,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3317,(R Z7388 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R Z5130 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5727 u109 109),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6863,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,(R Z7639 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5261 u23 23) u87 87),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7037,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3868⟩,⟨⟨(R u4 Z978 4),(R (R Z5374 u106 106) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2068,Z6250,Z2068,Z2068⟩,⟨(R u57 Z2947 57),Z7193,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4244 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4652,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1364,(R Z5562 u109 109),Z1364,Z1364⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6727 u46 46),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3422,Z7431,Z3422,Z3422⟩⟩,⟨⟨(R Z487 u78 78),(R Z5169 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5758 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6901,Z2639,Z2639⟩,⟨Z3708,Z7685,Z3708,Z3708⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z5286 u23 23) u87 87) u109 109),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1961,Z6034,Z1961,Z1961⟩,⟨(R u117 Z2783 117),Z7071,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R (R Z4122 u23 23) u87 87)⟩,⟨⟨(R u68 Z1015 68),Z5404,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2998 u106 106),Z7259,(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z4289⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4313,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u87 87),Z5420,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2158 u46 46),Z6354,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3014 57),Z7276,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4678,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1378,Z5569,Z1378,Z1378⟩,⟨(R u15 Z2405 15),Z6739,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3456,Z7455,Z3456,Z3456⟩⟩,⟨⟨Z493,(R (R Z5193 u23 23) u87 87),Z493,Z493⟩,⟨Z1724,(R Z5768 u106 106),Z1724,Z1724⟩,⟨Z2666,Z6910,Z2666,Z2666⟩,⟨Z3716,(R Z7723 u46 46),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5294 u23 23) u87 87),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1968,Z6054,Z1968,Z1968⟩,⟨(R u117 Z2789 117),Z7079,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4409,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z5467 u106 106),Z1125,Z1125⟩,⟨Z2222,Z6450,Z2222,Z2222⟩,⟨(R (R Z3099 u123 123) u128 128),Z7304,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5070 u23 23) u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 Z1427 96),(R Z5668 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2461,Z6773,Z2461,Z2461⟩,⟨Z3563,(R Z7479 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5214 u23 23) u87 87) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1813,Z5802,Z1813,Z1813⟩,⟨Z2706,Z6933,Z2706,Z2706⟩,⟨Z3758,Z7815,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R Z5319 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2008,Z6126,Z2008,Z2008⟩,⟨Z2878,(R Z7141 u46 46),Z2878,Z2878⟩,(R (R Z4194 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4529,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1248 57),Z5501,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z6570,Z2254,Z2254⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7366 u46 46),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z5097,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5711 u106 106),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2495,Z6820,Z2495,Z2495⟩,⟨Z3596,Z7576,Z3596,Z3596⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z5233 u23 23) u87 87),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u68 Z1848 68),Z5838,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z7003,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3809⟩,⟨⟨(R Z938 u23 23),Z5356,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2052,Z6206,Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z7176,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4226 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4581 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u94 Z1319 94),(R (R Z5543 u106 106) u109 109),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2294 u106 106),(R Z6658 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3351,Z7395,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),Z5139,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1637 96),Z5739,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2583,(R Z6874 u46 46),Z2583,Z2583⟩,⟨Z3675,Z7661,Z3675,Z3675⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R (R Z5269 u23 23) u87 87) u106 106) u109 109),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u117 Z1913 117),Z5978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R Z7049 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3877⟩,⟨⟨(R u4 Z987 4),Z5384,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2076,Z6274,Z2076,Z2076⟩,⟨(R u57 Z2952 57),Z7200,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),Z5425,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2162 u46 46),Z6374,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u64 Z3058 64),Z7285,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u14 Z242 14),Z4685,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R Z1391 u123 123),Z5581,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2412,Z6743,Z2412,Z2412⟩,⟨Z3495,Z7459,Z3495,Z3495⟩⟩,⟨⟨Z535,(R (R (R Z5198 u23 23) u87 87) u106 106),Z535,Z535⟩,⟨Z1736,(R Z5775 u106 106),Z1736,Z1736⟩,⟨Z2671,Z6914,Z2671,Z2671⟩,⟨Z3722,Z7785,Z3722,Z3722⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5300 u23 23) u87 87),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1973,Z6078,Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z7093,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4157 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4473 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5476,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2233,Z6474,Z2233,Z2233⟩,⟨(R (R Z3103 u123 123) u128 128),Z7334,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z334,(R Z5078 u106 106),Z334,Z334⟩,⟨Z1444,Z5677,Z1444,Z1444⟩,⟨Z2472,Z6777,Z2472,Z2472⟩,⟨Z3570,Z7501,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5219 u23 23) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1817,Z5808,Z1817,Z1817⟩,⟨Z2713,Z6940,Z2713,Z2713⟩,⟨Z3780,Z7830,Z3780,Z3780⟩⟩,⟨⟨Z859,Z5324,Z859,Z859⟩,⟨Z2013,Z6150,Z2013,Z2013⟩,⟨Z2904,Z7150,Z2904,Z2904⟩,(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4554 u106 106),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u121 Z1276 121),(R Z5522 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2268,Z6606,Z2268,Z2268⟩,⟨(R u64 Z3275 64),(R Z7379 u46 46),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z5105 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5717 u109 109),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R Z2505 u128 128),Z6827,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3635,Z7599,Z3635,Z3635⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5252 u23 23) u87 87),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u68 Z1857 68),Z5854,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z7014,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3837⟩,⟨⟨(R Z966 u87 87),Z5360,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2058,Z6222,Z2058,Z2058⟩,⟨(R u121 Z2933 121),Z7183,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4233 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4609,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u94 Z1331 94),(R Z5551 u109 109),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2320 u46 46),Z6678,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,Z7412,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),(R Z5153 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5747,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2607,Z6884,Z2607,Z2607⟩,⟨Z3683,Z7667,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5274 u23 23) u87 87) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1946 u46 46),Z6002,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2760 53),Z7059,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3889⟩,⟨⟨(R u68 Z1002 68),(R Z5393 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2080,Z6294,Z2080,Z2080⟩,⟨(R u57 Z2956 57),Z7232,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4382 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1107 94),(R Z5446 u109 109),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2198,Z6402,Z2198,Z2198⟩,⟨(R u64 Z3069 64),Z7293,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z264,(R (R Z5059 u23 23) u87 87),Z264,Z264⟩,⟨Z1398,Z5654,Z1398,Z1398⟩,⟨Z2432,Z6749,Z2432,Z2432⟩,⟨Z3527,Z7466,Z3527,Z3527⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z5203 u23 23) u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1762 u106 106),(R Z5781 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2691,Z6920,Z2691,Z2691⟩,⟨Z3732,Z7797,Z3732,Z3732⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5305 u23 23) u87 87),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u127 (R u117 Z2843 117) 127),Z7112,(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4489,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1223 96),(R Z5483 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2240 u123 123),Z6498,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3158,Z7341,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z341 4),Z5085,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1471 u30 30),(R Z5683 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2481,Z6787,Z2481,Z2481⟩,⟨Z3585,Z7546,Z3585,Z3585⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1827 4),(R Z5819 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,Z6944,Z2717,Z2717⟩,⟨Z3787,Z7840,Z3787,Z3787⟩⟩,⟨⟨Z888,(R Z5332 u109 109),Z888,Z888⟩,⟨Z2026,Z6162,Z2026,Z2026⟩,⟨(R Z2910 u128 128),(R Z7159 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R (R (R Z4213 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4565 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1282,Z5528,Z1282,Z1282⟩,⟨Z2278,Z6622,Z2278,Z2278⟩,⟨(R u64 (R Z3285 u63 63) 64),(R Z7384 u46 46),(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩,⟨⟨(R u68 Z378 68),Z5111,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u15 Z1565 15),Z5722,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3642,(R Z7623 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5258 u23 23) u87 87) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1863 68),Z5866,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7031 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩,⟨⟨Z970,Z5367,Z970,Z970⟩,⟨Z2064,Z6242,Z2064,Z2064⟩,⟨(R u121 Z2944 121),Z7189,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4240 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4637 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1347,Z5557,Z1347,Z1347⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6716,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3378,Z7427,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z452 14),Z5161,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u1 Z1663 1),(R Z5755 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩,⟨Z3692,Z7675,Z3692,Z3692⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5282 u23 23) u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1952,Z6018,Z1952,Z1952⟩,⟨(R u117 Z2780 117),Z7065,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3902⟩,⟨⟨(R u68 Z1010 68),Z5399,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2089 57),Z6314,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2977 121),Z7236,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4397,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1116 94),(R Z5456 u109 109),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2215,Z6422,Z2215,Z2215⟩,⟨Z3092,Z7298,Z3092,Z3092⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5065 u23 23) u87 87) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1420 u32 32),(R (R Z5664 u106 106) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6760 u46 46),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3534,Z7474,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5210 u23 23) u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1782,(R Z5793 u109 109),Z1782,Z1782⟩,⟨Z2697,Z6927,Z2697,Z2697⟩,⟨Z3738,(R Z7808 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5315,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1998,Z6110,Z1998,Z1998⟩,⟨Z2869,Z7119,Z2869,Z2869⟩,Z4181⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4502,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1231 u87 87),Z5492,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2245,(R Z6517 u46 46),Z2245,Z2245⟩,⟨(R u94 Z3204 94),(R Z7349 u46 46),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5092 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u94 Z1479 94),Z5695,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2487,Z6791,Z2487,Z2487⟩,⟨Z3591,(R Z7562 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5229 u23 23) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1834 4),(R Z5828 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6976,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3803⟩,⟨⟨Z914,Z5352,Z914,Z914⟩,⟨Z2032,Z6182,Z2032,Z2032⟩,⟨(R u57 Z2918 57),(R Z7167 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4218 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4574 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1310 u30 30),Z5538,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2290 u106 106),(R Z6638 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3331,Z7389,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z415 65),Z5133,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u127 Z1592 127),(R Z5728 u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2560,(R Z6865 u46 46),Z2560,Z2560⟩,⟨Z3649,Z7641,Z3649,Z3649⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5264 u23 23) u87 87),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u53 Z1885 53),Z5965,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7038,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3873⟩,⟨⟨(R u4 Z980 4),(R Z5376 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2070,Z6262,Z2070,Z2070⟩,⟨(R u57 Z2948 57),Z7196,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4245 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4665,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1367,(R Z5563 u109 109),Z1367,Z1367⟩,⟨(R (R Z2400 u78 78) u106 106),Z6729,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3427,Z7432,Z3427,Z3427⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5174,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1700 65),(R Z5759 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6902,Z2649,Z2649⟩,⟨Z3710,Z7699,Z3710,Z3710⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z5287 u23 23) u87 87) u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1963,Z6038,Z1963,Z1963⟩,⟨(R u117 Z2784 117),Z7073,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4125⟩,⟨⟨(R u68 Z1016 68),Z5405,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6330,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3001 57),Z7260,(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5421 u106 106),Z1076,Z1076⟩,⟨(R Z2159 u46 46),Z6358,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3015 57),(R Z7279 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z225,Z4679,Z225,Z225⟩,⟨Z1379,Z5570,Z1379,Z1379⟩,⟨Z2406,Z6740,Z2406,Z2406⟩,⟨Z3458,Z7456,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z5194 u23 23) u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1729,(R Z5770 u106 106),Z1729,Z1729⟩,⟨Z2667,Z6911,Z2667,Z2667⟩,⟨Z3718,(R Z7728 u46 46),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5295 u23 23) u87 87),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1970,Z6058,Z1970,Z1970⟩,⟨Z2806,Z7080,Z2806,Z2806⟩,(R Z4149 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4410,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5468 u106 106),Z1182,Z1182⟩,⟨Z2224,Z6462,Z2224,Z2224⟩,⟨(R (R Z3100 u123 123) u128 128),Z7305,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z5073,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1433 96),(R Z5669 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u64 Z2462 64),Z6774,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3566,(R Z7483 u46 46),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5215 u23 23) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1814,Z5803,Z1814,Z1814⟩,⟨Z2707,Z6934,Z2707,Z2707⟩,⟨Z3763,Z7821,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),Z5320,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2010,Z6138,Z2010,Z2010⟩,⟨(R u64 Z2879 64),Z7145,(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R (R Z4196 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4537,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1265 121),Z5504,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2264,Z6578,Z2264,Z2264⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7367,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z5099,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5713 u106 106),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2498,Z6823,Z2498,Z2498⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R (R Z5248 u23 23) u87 87) u106 106),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u68 Z1851 68),Z5839,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z7004,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩,⟨⟨(R Z940 u23 23),Z5357,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2053,Z6210,Z2053,Z2053⟩,⟨(R u57 Z2928 57),Z7177,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4228 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4597,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u94 Z1325 94),(R Z5545 u106 106),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2316 u46 46),Z6662,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,Z7399,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),Z5144,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1638 96),Z5740,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2585,(R Z6878 u46 46),Z2585,Z2585⟩,⟨Z3677,(R Z7663 u46 46),Z3677,Z3677⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R Z5270 u23 23) u87 87) u106 106),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z7053,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3878⟩,⟨⟨(R u4 Z989 4),Z5386,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2077,(R Z6278 u46 46),Z2077,Z2077⟩,⟨(R u57 Z2953 57),Z7221,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),Z5426,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2189,Z6382,Z2189,Z2189⟩,⟨(R u64 Z3059 64),(R Z7287 u46 46),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u14 Z243 14),Z4713,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R Z1392 u123 123),Z5582,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u15 Z2414 15),(R Z6744 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3498,Z7461,Z3498,Z3498⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5199 u23 23) u87 87),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1744,(R Z5776 u106 106),Z1744,Z1744⟩,⟨Z2677,Z6915,Z2677,Z2677⟩,⟨Z3725,(R Z7787 u46 46),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5301 u23 23) u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R u117 Z2833 117),(R Z7103 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4161⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4474 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1208 u32 32),Z5478,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2236 u123 123),(R Z6478 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7337,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z5079,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1447,(R Z5680 u109 109),Z1447,Z1447⟩,⟨(R u64 Z2473 64),Z6781,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3575,(R Z7518 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5220 u23 23) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1818,Z5811,Z1818,Z1818⟩,⟨Z2714,Z6941,Z2714,Z2714⟩,⟨Z3782,(R Z7833 u46 46),Z3782,Z3782⟩⟩,⟨⟨Z864,Z5328,Z864,Z864⟩,⟨Z2021,(R Z6153 u46 46),Z2021,Z2021⟩,⟨(R Z2906 u128 128),Z7152,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R (R Z4206 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4557 u106 106) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1277 121),Z5523,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2273,Z6610,Z2273,Z2273⟩,⟨(R u64 Z3276 64),Z7380,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u68 Z372 68),Z5106,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5718,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R Z2506 u128 128),Z6830,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3637,(R Z7601 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5254 u23 23) u87 87),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1859 68),Z5858,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z7020,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3839⟩,⟨⟨Z967,(R Z5363 u106 106),Z967,Z967⟩,⟨Z2059,Z6226,Z2059,Z2059⟩,⟨(R u121 Z2934 121),(R Z7184 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4234 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4621 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1338,Z5552,Z1338,Z1338⟩,⟨Z2321,Z6682,Z2321,Z2321⟩,⟨Z3359,Z7414,Z3359,Z3359⟩⟩,⟨⟨Z436,(R Z5154 u106 106),Z436,Z436⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5748,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2608,Z6885,Z2608,Z2608⟩,⟨Z3684,Z7670,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1948 u46 46),Z6006,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),Z7062,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3890⟩,⟨⟨(R u68 Z1004 68),(R Z5394 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2081,Z6298,Z2081,Z2081⟩,⟨(R u121 Z2973 121),Z7233,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4389 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1110 94),Z5450,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2207,Z6406,Z2207,Z2207⟩,⟨(R u64 Z3070 64),Z7294,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z5061 u23 23) u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1410,Z5659,Z1410,Z1410⟩,⟨(R u127 Z2433 127),Z6753,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3530,Z7468,Z3530,Z3530⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5204 u23 23) u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1763 u106 106),(R Z5783 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2692,Z6921,Z2692,Z2692⟩,⟨Z3733,Z7801,Z3733,Z3733⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z5307 u23 23) u87 87),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1984,Z6102,Z1984,Z1984⟩,⟨(R u127 (R u117 Z2846 117) 127),(R Z7114 u46 46),(R u127 (R u117 Z2846 117) 127),(R u127 (R u117 Z2846 117) 127)⟩,Z4175⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4497,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1224,(R Z5485 u109 109),Z1224,Z1224⟩,⟨(R Z2241 u123 123),Z6502,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7344,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z345 4),Z5088,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1472 u30 30),(R Z5684 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2482,Z6788,Z2482,Z2482⟩,⟨Z3586,(R Z7553 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5226 u23 23) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1828 4),(R Z5821 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,Z6973,Z2718,Z2718⟩,⟨Z3789,(R Z7843 u46 46),Z3789,Z3789⟩⟩,⟨⟨Z908,Z5333,Z908,Z908⟩,⟨Z2027,Z6170,Z2027,Z2027⟩,⟨(R Z2911 u128 128),Z7160,(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R (R (R Z4214 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4566 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,Z5529,Z1288,Z1288⟩,⟨Z2285,Z6623,Z2285,Z2285⟩,⟨(R u64 (R (R Z3286 u32 32) u63 63) 64),Z7385,(R u64 (R (R Z3286 u32 32) u63 63) 64),(R u64 (R (R Z3286 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u68 Z379 68),Z5112,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1580 96),Z5723,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6857,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,(R Z7628 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5259 u23 23) u87 87),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u68 Z1864 68),Z5954,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R Z7032 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3861⟩,⟨⟨(R u4 Z973 4),Z5369,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2066,Z6246,Z2066,Z2066⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),Z7190,(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,(R (R Z4241 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4649,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,(R Z5559 u109 109),Z1349,Z1349⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6719,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3385,Z7428,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z453 14),Z5162,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1689 65),(R Z5756 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6897 u46 46),Z2634,Z2634⟩,⟨Z3696,(R Z7678 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5283 u23 23) u87 87),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1954,Z6022,Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z7066,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3926⟩,⟨⟨(R u68 Z1012 68),Z5401,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2095 57),Z6318,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2979 121),Z7242,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4398,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1119 94),Z5462,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2216,Z6430,Z2216,Z2216⟩,⟨Z3093,Z7301,Z3093,Z3093⟩⟩,⟨⟨Z281,(R (R Z5067 u23 23) u87 87),Z281,Z281⟩,⟨(R u96 Z1421 96),(R Z5665 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,⟨Z3547,(R Z7475 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5211 u23 23) u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1787,Z5796,Z1787,Z1787⟩,⟨Z2700,(R Z6928 u46 46),Z2700,Z2700⟩,⟨Z3739,Z7810,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),Z5316,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2003,Z6114,Z2003,Z2003⟩,⟨(R u64 Z2874 64),(R Z7124 u46 46),(R u64 Z2874 64),(R u64 Z2874 64)⟩,(R (R Z4189 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4505,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,Z5494,Z1235,Z1235⟩,⟨Z2246,(R Z6518 u46 46),Z2246,Z2246⟩,⟨(R (R Z3205 u125 125) u128 128),Z7350,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z5093,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u94 Z1481 94),Z5699,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2489,(R Z6802 u46 46),Z2489,Z2489⟩,⟨Z3593,Z7564,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5230 u23 23) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1836 4),(R Z5830 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z6978 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3805⟩,⟨⟨Z915,(R Z5353 u106 106),Z915,Z915⟩,⟨Z2033,Z6186,Z2033,Z2033⟩,⟨(R u57 Z2920 57),(R Z7168 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z4221 u23 23) u87 87) u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4577 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1311 u30 30),Z5539,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2291 u106 106),Z6642,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3333,Z7390,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),Z5134,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5729 u109 109),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2576,(R Z6870 u46 46),Z2576,Z2576⟩,⟨Z3651,Z7654,Z3651,Z3651⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5265 u23 23) u87 87),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u117 Z1900 117),Z5966,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,Z7042,Z2753,Z2753⟩,Z3874⟩,⟨⟨(R u4 Z982 4),(R Z5378 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2071,Z6266,Z2071,Z2071⟩,⟨(R u57 Z2949 57),Z7197,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4246 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4674,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1370,(R Z5564 u109 109),Z1370,Z1370⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3430,Z7435,Z3430,Z3430⟩⟩,⟨⟨(R Z490 u106 106),Z5179,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1706,(R (R Z5761 u106 106) u109 109),Z1706,Z1706⟩,⟨(R Z2660 u123 123),Z6905,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3712,(R Z7701 u46 46),Z3712,Z3712⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5288 u23 23) u87 87) u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1964,Z6042,Z1964,Z1964⟩,⟨(R u117 Z2785 117),Z7076,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4133⟩,⟨⟨Z1023,Z5408,Z1023,Z1023⟩,⟨Z2140,(R Z6334 u46 46),Z2140,Z2140⟩,⟨(R u57 Z3002 57),(R Z7261 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4330 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5423 u109 109),Z1088,Z1088⟩,⟨Z2160,Z6366,Z2160,Z2160⟩,⟨Z3052,Z7281,Z3052,Z3052⟩⟩,⟨⟨Z228,Z4681,Z228,Z228⟩,⟨(R Z1389 u123 123),Z5573,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u15 Z2408 15),Z6741,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3462,(R Z7457 u46 46),Z3462,Z3462⟩⟩,⟨⟨Z517,(R (R Z5196 u23 23) u87 87),Z517,Z517⟩,⟨Z1734,(R Z5772 u106 106),Z1734,Z1734⟩,⟨Z2668,Z6912,Z2668,Z2668⟩,⟨Z3719,(R Z7772 u46 46),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5296 u23 23) u87 87),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨(R u53 Z2807 53),Z7090,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4413,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R Z5470 u106 106),Z1195,Z1195⟩,⟨Z2226,Z6466,Z2226,Z2226⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7316 u46 46),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z5074,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u96 Z1438 96),(R Z5672 u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u64 Z2464 64),(R Z6775 u46 46),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3568,(R Z7484 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5216 u23 23) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1815,Z5804,Z1815,Z1815⟩,⟨Z2709,Z6935,Z2709,Z2709⟩,⟨Z3775,(R Z7823 u46 46),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),Z5321,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2011,Z6142,Z2011,Z2011⟩,⟨Z2891,Z7146,Z2891,Z2891⟩,(R (R Z4197 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4545,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1270 121),Z5506,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2266,(R Z6585 u46 46),Z2266,Z2266⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7368,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z5103,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u94 Z1535 94),(R Z5714 u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2503 u128 128),(R Z6825 u46 46),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,(R Z7584 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5249 u23 23) u87 87),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u68 Z1853 68),Z5843,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z7005 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩,⟨⟨Z941,Z5358,Z941,Z941⟩,⟨Z2055,Z6214,Z2055,Z2055⟩,⟨(R u57 Z2929 57),Z7179,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4229 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4600,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u94 Z1326 94),(R Z5547 u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2318 u46 46),Z6666,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3353,Z7405,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),Z5145,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1640 96),Z5744,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2598,(R Z6879 u46 46),Z2598,Z2598⟩,⟨Z3679,Z7664,Z3679,Z3679⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z7056,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3879⟩,⟨⟨(R u4 Z990 4),(R Z5390 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2078,Z6282,Z2078,Z2078⟩,⟨(R u57 Z2954 57),(R Z7223 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4377,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),Z5428,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2194,(R Z6386 u46 46),Z2194,Z2194⟩,⟨Z3062,(R Z7288 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z5057 u23 23) u87 87),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1393 u123 123),Z5584,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u15 Z2416 15),Z6745,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3501,Z7462,Z3501,Z3501⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5200 u23 23) u87 87) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1760 u106 106),(R Z5779 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,Z6917,Z2679,Z2679⟩,⟨Z3729,(R Z7791 u46 46),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5303 u23 23) u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1975,(R Z6086 u46 46),Z1975,Z1975⟩,⟨(R u127 (R u117 Z2834 117) 127),Z7107,(R u127 (R u117 Z2834 117) 127),(R u127 (R u117 Z2834 117) 127)⟩,Z4165⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4481 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1219 96),Z5479,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2238 u123 123),Z6482,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7339 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5080 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1469 u30 30),(R Z5681 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u64 Z2474 64),Z6782,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3581,Z7540,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5223 u23 23) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1822 4),Z5812,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R Z6942 u46 46),Z2715,Z2715⟩,⟨Z3783,(R Z7837 u46 46),Z3783,Z3783⟩⟩,⟨⟨Z873,Z5329,Z873,Z873⟩,⟨Z2023,(R Z6154 u46 46),Z2023,Z2023⟩,⟨(R Z2907 u128 128),(R Z7154 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R (R Z4209 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4561 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1279 121),(R Z5524 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,(R Z6614 u46 46),Z2274,Z2274⟩,⟨(R u64 Z3278 64),Z7381,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5107 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5719,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6835 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3639,Z7606,Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5255 u23 23) u87 87),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1860 68),Z5860,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z7025,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3840⟩,⟨⟨(R Z968 u87 87),(R Z5365 u109 109),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2061,Z6234,Z2061,Z2061⟩,⟨(R u121 Z2942 121),Z7185,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4237 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4625 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1341,Z5555,Z1341,Z1341⟩,⟨Z2388,(R Z6690 u46 46),Z2388,Z2388⟩,⟨Z3373,(R Z7419 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z5157 u109 109),Z440,Z440⟩,⟨(R u96 Z1649 96),Z5750,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2611,Z6886,Z2611,Z2611⟩,⟨Z3686,Z7671,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5277 u23 23) u87 87) u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1949 u46 46),Z6010,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),Z7063,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3891⟩,⟨⟨(R u68 Z1006 68),Z5397,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2082,Z6302,Z2082,Z2082⟩,⟨(R u121 Z2974 121),(R Z7234 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4393,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1113 94),Z5452,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2210,Z6414,Z2210,Z2210⟩,⟨(R u64 Z3071 64),Z7295,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5063 u23 23) u87 87) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1415 u32 32),Z5660,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u127 Z2435 127),Z6758,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3531,(R Z7470 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z546,(R (R Z5205 u23 23) u87 87),Z546,Z546⟩,⟨(R Z1764 u106 106),(R Z5789 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2693,Z6923,Z2693,Z2693⟩,⟨Z3735,(R Z7804 u46 46),Z3735,Z3735⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5308 u23 23) u87 87),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1986,Z6105,Z1986,Z1986⟩,⟨Z2859,Z7115,Z2859,Z2859⟩,Z4177⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4498,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1226 96),(R Z5486 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩,⟨(R u94 Z3202 94),Z7347,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u4 Z346 4),Z5090,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1473,Z5689,Z1473,Z1473⟩,⟨Z2484,(R Z6789 u46 46),Z2484,Z2484⟩,⟨Z3587,Z7555,Z3587,Z3587⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5227 u23 23) u87 87) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1831 4),(R Z5824 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6974,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3791,(R Z7844 u46 46),Z3791,Z3791⟩⟩,⟨⟨Z911,Z5334,Z911,Z911⟩,⟨Z2029,Z6174,Z2029,Z2029⟩,⟨(R u57 Z2916 57),Z7161,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4216 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4570 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1296,(R Z5534 u109 109),Z1296,Z1296⟩,⟨Z2287,Z6630,Z2287,Z2287⟩,⟨(R u64 (R (R Z3287 u32 32) u63 63) 64),Z7386,(R u64 (R (R Z3287 u32 32) u63 63) 64),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨Z384,(R Z5128 u106 106),Z384,Z384⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5726 u109 109),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,Z7630,Z3645,Z3645⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5260 u23 23) u87 87) u109 109),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u53 Z1874 53),Z5958,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),Z7034,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3866⟩,⟨⟨(R u4 Z976 4),(R Z5373 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2067,Z6249,Z2067,Z2067⟩,⟨Z2946,Z7191,Z2946,Z2946⟩,(R (R Z4242 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4650,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1358,(R Z5560 u109 109),Z1358,Z1358⟩,⟨(R (R Z2398 u78 78) u109 109),Z6725,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3393,(R Z7430 u46 46),Z3393,Z3393⟩⟩,⟨⟨(R u14 Z459 14),(R Z5168 u109 109),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u65 Z1692 65),(R Z5757 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6899,Z2635,Z2635⟩,⟨Z3707,(R Z7683 u46 46),Z3707,Z3707⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5285 u23 23) u87 87) u109 109),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1959,Z6030,Z1959,Z1959⟩,⟨(R u117 Z2782 117),Z7070,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4121 u23 23) u87 87)⟩,⟨⟨(R u68 Z1013 68),Z5403,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),Z6322,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R Z7244 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4405,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1120 94),(R Z5464 u106 106),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2219,(R Z6434 u46 46),Z2219,Z2219⟩,⟨Z3094,Z7302,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z5068 u23 23) u87 87),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1424,(R Z5666 u106 106),Z1424,Z1424⟩,⟨Z2459,Z6768,Z2459,Z2459⟩,⟨Z3548,Z7476,Z3548,Z3548⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5212 u23 23) u87 87) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1788,Z5797,Z1788,Z1788⟩,⟨Z2701,Z6929,Z2701,Z2701⟩,⟨Z3741,(R Z7812 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z825 1),(R Z5317 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2005,Z6118,Z2005,Z2005⟩,⟨(R u64 Z2876 64),Z7126,(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R (R Z4190 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4513 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1239 57),Z5496,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z6519 u46 46),Z2248,Z2248⟩,⟨(R u127 Z3257 127),Z7364,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u4 Z353 4),(R Z5094 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1499 u125 125),(R Z5708 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2491,Z6804,Z2491,Z2491⟩,⟨Z3594,Z7567,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5231 u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1837 4),(R Z5833 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z6979,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3806⟩,⟨⟨Z916,Z5354,Z916,Z916⟩,⟨Z2038,Z6190,Z2038,Z2038⟩,⟨(R u57 Z2922 57),Z7173,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z4222 u23 23) u87 87) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4578 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1313 u30 30),Z5540,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2292 u106 106),Z6646,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3337,(R Z7392 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),Z5135,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5730 u109 109),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2581,Z6871,Z2581,Z2581⟩,⟨Z3671,Z7658,Z3671,Z3671⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z5266 u23 23) u87 87),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u117 Z1903 117),Z5970,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z7044,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3875⟩,⟨⟨(R u4 Z984 4),(R Z5379 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2072,Z6270,Z2072,Z2072⟩,⟨(R u57 Z2950 57),(R Z7198 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4248 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4676,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1373,Z5566,Z1373,Z1373⟩,⟨Z2402,Z6736,Z2402,Z2402⟩,⟨Z3451,Z7438,Z3451,Z3451⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5183,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1712,(R (R Z5765 u106 106) u109 109),Z1712,Z1712⟩,⟨(R Z2661 u123 123),Z6906,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3713,Z7706,Z3713,Z3713⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5289 u23 23) u87 87) u109 109),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1965,Z6046,Z1965,Z1965⟩,⟨(R u117 Z2786 117),Z7077,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4134⟩,⟨⟨(R u53 Z1032 53),Z5413,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2151,Z6342,Z2151,Z2151⟩,⟨(R u57 Z3003 57),Z7262,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25422 ok25422)
