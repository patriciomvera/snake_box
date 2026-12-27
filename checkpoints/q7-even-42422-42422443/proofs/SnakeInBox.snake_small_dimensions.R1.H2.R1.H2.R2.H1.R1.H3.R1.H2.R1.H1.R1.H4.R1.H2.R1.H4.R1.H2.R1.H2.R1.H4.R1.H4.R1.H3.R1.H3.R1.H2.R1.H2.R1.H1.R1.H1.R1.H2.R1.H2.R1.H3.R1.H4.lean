import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s22911 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16107044869) (lf 90117) (lf 90117)) (node (lf 3020251147) (lf 1022424878559035428) (lf 3020251147) (lf 3020251147)) (node (lf 5436448785) (lf 8191210149419573297200) (lf 5436448785) (lf 5436448785)) (lf 16980549861)) (node (node (lf 13624369291) (lf 113261241024556) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 140754334580840) (lf 12282388627) (lf 12282388627)) (node (lf 16980353229) (lf 1153043564356943952) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 18656452614) (lf 119860458373196) (lf 18656452614) (lf 18656452614)) (node (lf 4228259873) (lf 7231862348601457147924) (lf 4228259873) (lf 4228259873)) (lf 132506789404901) (lf 3342673)) (node (node (lf 122606352326807) (lf 1022424876948422668) (lf 122606352326807) (lf 122606352326807)) (node (lf 6107537483) (lf 1153012774809681952) (lf 6107537483) (lf 6107537483)) (lf 909415) (lf 126454441500774))) (node (node (node (lf 1597603) (lf 102266796490810) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 1022435874480783408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586627) (lf 1153049059767681072) (lf 6107586627) (lf 6107586627)) (lf 2056411)) (node (node (lf 9961593089371192508422) (lf 12483739706) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1531963) (lf 1153024868095590412) (lf 1531963) (lf 1531963)) (lf 140202699514015) (lf 3326229)) (node (node (lf 50031738707987) (lf 9298185947122674466894) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 1153035863748902932) (lf 1613893) (lf 1613893)) (lf 1007727) (lf 3473761)) (node (node (lf 8191210140627843104910) (lf 124809334865934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535388921869) (lf 7674701306558673305632) (lf 44535388921869) (lf 44535388921869)) (lf 132507192074417) (lf 131953610252400))) (node (node (node (lf 1237127) (lf 13691502668) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 1022431477373730878) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967054487) (lf 1044956072446328892) (lf 14967054487) (lf 14967054487)) (lf 9335178535360133824700)) (node (node (lf 5436219409) (lf 1080989267109216356) (lf 5436219409) (lf 5436219409)) (node (lf 499771) (lf 1153011674090078222) (lf 499771) (lf 499771)) (lf 1876069) (lf 3375405)) (node (node (lf 10805797013) (lf 125358956118106) (lf 10805797013) (lf 10805797013)) (node (lf 12027736542807803314182) (lf 1153025968278323222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1859787) (lf 3457393)) (node (node (lf 12013887651) (lf 1022408384944848918) (lf 12013887651) (lf 12013887651)) (node (lf 8707800064226900869260) (lf 140752253616160) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818463007429755056) (lf 927853678659469319))) (node (node (node (lf 1646745) (lf 1144034162723766362) (lf 1646745) (lf 1646745)) (node (lf 401453) (lf 124809335406672) (lf 401453) (lf 401453)) (node (lf 14564262040) (lf 7674737355146901635140) (lf 14564262040) (lf 14564262040)) (lf 141304291885296)) (node (node (lf 10403094675) (lf 1135009369000935482) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 1153035863346249742) (lf 516155) (lf 516155)) (lf 65428391796839) (lf 3359043)) (node (node (lf 12684796045) (lf 9372081023002843512934) (lf 12684796045) (lf 12684796045)) (node (lf 5973352521) (lf 7674701303260138422298) (lf 5973352521) (lf 5973352521)) (lf 16980517101) (lf 3539325)) (node (node (lf 819747502366670982) (lf 140752723329050) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912858267791) (lf 990888686185218086) (lf 114912858267791) (lf 114912858267791)) (lf 2023651) (lf 1106004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135039056553410672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 1022439172210409508) (lf 3959775243) (lf 3959775243)) (node (lf 114912858317001) (lf 1153030368069730352) (lf 114912858317001) (lf 114912858317001)) (lf 17114783975)) (node (node (lf 9887797105876965343236) (lf 8855419034664868462636) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 499749) (lf 8191020978444014092300) (lf 499749) (lf 499749)) (node (lf 8523604059) (lf 1153043564893814872) (lf 8523604059) (lf 8523604059)) (lf 3244301)) (node (node (lf 10671546515) (lf 8855473095452583051340) (lf 10671546515) (lf 10671546515)) (node (lf 401441) (lf 7010555462912068419604) (lf 401441) (lf 401441)) (lf 132506789388457) (lf 3490133)) (node (node (lf 105014032031895) (lf 124809334849548) (lf 105014032031895) (lf 105014032031895)) (node (lf 13893214411) (lf 7969786161343779700768) (lf 13893214411) (lf 13893214411)) (lf 16175194343) (lf 1294343))) (node (node (node (lf 303109) (lf 139650191835262) (lf 303109) (lf 303109)) (node (lf 103915460059301) (lf 140752723509296) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 990899682778054716) (lf 1728659) (lf 1728659)) (lf 14020088513050675347516)) (node (node (lf 927820697673220230) (lf 1035940076695896140) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 94905178124558541550600218) (lf 1153035863212032012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6376005665) (lf 3277079)) (node (node (lf 10671579283) (lf 139651802185806) (lf 10671579283) (lf 10671579283)) (node (lf 97926090784102505085681668) (lf 1153043560330412052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811051) (lf 3391845)) (node (node (lf 270353) (lf 1022405086275698708) (lf 270353) (lf 270353)) (node (lf 12249124497688531386380) (lf 990899680899006496) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132507057856721) (lf 139650191646846))) (node (node (node (lf 1188989885118201860) (lf 1026933975342153806) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 8707709976289488437388) (lf 1022435875822960708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161600663) (lf 1153029269497610302) (lf 14161600663) (lf 14161600663)) (lf 14093884496544902398014)) (node (node (lf 14026940559) (lf 1135039059707527280) (lf 14026940559) (lf 14026940559)) (node (lf 8389107771) (lf 7674638246268285353998) (lf 8389107771) (lf 8389107771)) (lf 107598678076773038304280644) (lf 3457327)) (node (node (lf 10403094669) (lf 9371981937213971415130) (lf 10403094669) (lf 10403094669)) (node (lf 13893165251) (lf 1153040261929697302) (lf 13893165251) (lf 13893165251)) (lf 9224444023323630321834) (lf 3391859)) (node (node (lf 6778363941) (lf 140752723296278) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 7010555471708161441828) (lf 1695823) (lf 1695823)) (lf 958515) (lf 1135019264605519877))) (node (node (node (lf 1006739467) (lf 16107421808) (lf 1006739467) (lf 1006739467)) (node (lf 132503030833321) (lf 140752723771472) (lf 132503030833321) (lf 132503030833321)) (node (lf 12765696389844703002650) (lf 1153035866970128452) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3187075)) (node (node (lf 12013723795) (lf 9371927876426256826426) (lf 12013723795) (lf 12013723795)) (node (lf 105015911309471) (lf 1153049057485979662) (lf 105015911309471) (lf 105015911309471)) (lf 135805324288167) (lf 3162439)) (node (node (lf 846764701211852940) (lf 139654889193596) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14027399367) (lf 1153030366593335322) (lf 14027399367) (lf 14027399367)) (lf 15906676941) (lf 3441023)) (node (node (lf 1035927981061849222) (lf 1022420480244023328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122609439695047) (lf 1153025969352065062) (lf 122609439695047) (lf 122609439695047)) (lf 2056403) (lf 1080983766396960858)))) (node (node (node (node (lf 1204359) (lf 17046741118) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 1022424878693253158) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579145) (lf 1153035865627951152) (lf 132505178579145) (lf 132505178579145)) (lf 16577781943)) (node (node (lf 11610988683) (lf 9371972904725949218860) (lf 11610988683) (lf 11610988683)) (node (lf 11363716799950563344404) (lf 6493974566855176880140) (lf 11363716799950563344404) (lf 11363716799950563344404)) (lf 17114587355) (lf 3211535)) (node (node (lf 10268893333) (lf 139651667968076) (lf 10268893333) (lf 10268893333)) (node (lf 97322144410151951708749891) (lf 1153018271562596372) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1049465172316979368) (lf 3391835)) (node (node (lf 122608365592731) (lf 140754333827084) (lf 122608365592731) (lf 122608365592731)) (node (lf 13893198019) (lf 1153018272367902752) (lf 13893198019) (lf 13893198019)) (lf 16040911055) (lf 139648581034110))) (node (node (node (lf 1351813) (lf 981886983952089146) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 1022425979681292348) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327403610133) (lf 7969930291925018607676) (lf 64327403610133) (lf 64327403610133)) (lf 141304224719069)) (node (node (lf 2214731791) (lf 13825917006) (lf 2214731791) (lf 2214731791)) (node (lf 105016045559963) (lf 1153049057351761932) (lf 105016045559963) (lf 105016045559963)) (lf 827491) (lf 3244315)) (node (node (lf 12550627475) (lf 1144039658134208596) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 7231844335302459260950) (lf 918844288368394372) (lf 918844288368394372)) (lf 1941731) (lf 3457383)) (node (node (lf 1335331) (lf 1022424877485293588) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 990906277968871456) (lf 114912724082829) (lf 114912724082829)) (lf 141303419314353) (lf 12483338298))) (node (node (node (lf 1646727) (lf 126454441230420) (lf 1646727) (lf 1646727)) (node (lf 3288653839) (lf 140752723673156) (lf 3288653839) (lf 3288653839)) (node (lf 999917878626533526) (lf 8191291221909447508030) (lf 999917878626533526) (lf 999917878626533526)) (lf 141304358756543)) (node (node (lf 11879587985) (lf 112162668904506) (lf 11879587985) (lf 11879587985)) (node (lf 8389107757) (lf 1153024868229808142) (lf 8389107757) (lf 8389107757)) (lf 134705812644005) (lf 3440955)) (node (node (lf 14832328845) (lf 9372081016405773746266) (lf 14832328845) (lf 14832328845)) (node (lf 1646665) (lf 6493974574551758274586) (lf 1646665) (lf 1646665)) (lf 7584194605) (lf 3187075)) (node (node (lf 774711505958748292) (lf 1022420479841370138) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 52232238784527) (lf 7674692301558441803812) (lf 52232238784527) (lf 52232238784527)) (lf 811091) (lf 1080977169327194190))) (node (node (node (lf 2885804043) (lf 918834391085056044) (lf 2885804043) (lf 2885804043)) (node (lf 131953275011216) (lf 140752723837016) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610379350171) (lf 1153040265150922822) (lf 122610379350171) (lf 122610379350171)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 131953878499386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015844192414) (lf 6051252713483388846100) (lf 105015844192414) (lf 105015844192414)) (lf 9076870068535266394278) (lf 3342663)) (node (node (lf 990895282450497676) (lf 1022399588180606988) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14564270277) (lf 1153043560733065242) (lf 14564270277) (lf 14564270277)) (lf 15906480301) (lf 8926167047)) (node (node (lf 11879653541) (lf 1022431475360464928) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125297806) (lf 1153043561538371622) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224480056518695862450) (lf 1035953267681312868)))) (node (node (node (node (lf 1335435) (lf 1144052852877934716) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 140752723427366) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080978823360118928) (lf 999920075367235632) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1007707)) (node (node (lf 13758505101) (lf 139649520484396) (lf 13758505101) (lf 13758505101)) (node (lf 1107989974220161174) (lf 7674638245168773726220) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 140202699612319) (lf 3178773)) (node (node (lf 14563877013) (lf 1144027563506171982) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 1153025968144105492) (lf 13624729795) (lf 13624729795)) (lf 893027) (lf 3539291)) (node (node (lf 122608365592719) (lf 1022413881966198798) (lf 122608365592719) (lf 122608365592719)) (node (lf 14698504331) (lf 7969840204539308245024) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510992464) (lf 102266796302394))) (node (node (node (lf 188423) (lf 1144016570537721914) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 1022439173821022268) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564352199) (lf 990910677894496316) (lf 14564352199) (lf 14564352199)) (lf 139104127525053)) (node (node (lf 3288473613) (lf 139650191573076) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150619963546) (lf 6493974567954688507918) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1876195) (lf 3178789)) (node (node (lf 14698373275) (lf 16107044948) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649892996) (lf 1153018271696814102) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1958115) (lf 3457387)) (node (node (lf 11476967587) (lf 1022439171136667668) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 8191327234213792120864) (lf 130306155323533) (lf 130306155323533)) (lf 9445818464107210014896) (lf 1144016568389681157))) (node (node (node (lf 1253521) (lf 1026940572411920474) (lf 1253521) (lf 1253521)) (node (lf 7449600039) (lf 1022439174492110918) (lf 7449600039) (lf 7449600039)) (node (lf 1108007568218308758) (lf 1153040264614051902) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 9408965512754617893054)) (node (node (lf 1543675923) (lf 113262180548666) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 1153025967741452302) (lf 16980091067) (lf 16980091067)) (lf 9003074085041039229092) (lf 3350935)) (node (node (lf 14832378005) (lf 139653278580836) (lf 14832378005) (lf 14832378005)) (node (lf 7047028807) (lf 1153009475872096282) (lf 7047028807) (lf 7047028807)) (lf 8389501005) (lf 3416479)) (node (node (lf 1026915284316102788) (lf 1022431474957811738) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912858300615) (lf 1153025969217847332) (lf 114912858300615) (lf 114912858300615)) (lf 2023669) (lf 1144027564110495822))) (node (node (node (lf 10403045515) (lf 112161729380396) (lf 10403045515) (lf 10403045515)) (node (lf 417827) (lf 1044959923018727518) (lf 417827) (lf 417827)) (node (lf 9224362949183415074970) (lf 1153040265822011472) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761)) (node (node (lf 83572884127876) (lf 8486430127586663841868) (lf 83572884127876) (lf 83572884127876)) (node (lf 516157) (lf 7969714097152671875092) (lf 516157) (lf 516157)) (lf 62129454243941) (lf 3490125)) (node (node (lf 105014166282395) (lf 1022408384273760268) (lf 105014166282395) (lf 105014166282395)) (node (lf 15638143177) (lf 7674584212968361459744) (lf 15638143177) (lf 15638143177)) (lf 7584211023) (lf 112160790339660)) (node (node (lf 1400875) (lf 1044959918857977888) (lf 1400875) (lf 1400875)) (node (lf 5436465229) (lf 8191201142220318539824) (lf 5436465229) (lf 5436465229)) (lf 1024117) (lf 15436128358))))) (node (node (node (node (node (lf 90119) (lf 16107217008) (lf 90119) (lf 90119)) (node (lf 352291) (lf 1022431475628900388) (lf 352291) (lf 352291)) (node (lf 7583965257) (lf 1153025970023153712) (lf 7583965257) (lf 7583965257)) (lf 16913440996)) (node (node (lf 7453250302387237781643) (lf 9371873825534146887724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1152999579327774732) (lf 12550824099) (lf 12550824099)) (node (lf 138553297944780) (lf 1153049061915164752) (lf 138553297944780) (lf 138553297944780)) (lf 3326217)) (node (node (lf 100615582834835) (lf 9371927886321861476428) (lf 100615582834835) (lf 100615582834835)) (node (lf 499761) (lf 7674584206371291693076) (lf 499761) (lf 499761)) (lf 128108608659625) (lf 3375445)) (node (node (lf 105014166282383) (lf 1022425976460066828) (lf 105014166282383) (lf 105014166282383)) (node (lf 6107553867) (lf 6936768493214165762080) (lf 6107553867) (lf 6107553867)) (lf 8523735119) (lf 131951999639664))) (node (node (node (lf 7158066364012550996100) (lf 113261912768590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 124809335144496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586579) (lf 7674701321951836094524) (lf 6107586579) (lf 6107586579)) (lf 2056379)) (node (node (lf 113810124955787) (lf 1144016572148334650) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638710399003) (lf 1153025967607234572) (lf 34638710399003) (lf 34638710399003)) (lf 1144036915530023070) (lf 3162391)) (node (node (lf 50031738707979) (lf 126457662455886) (lf 50031738707979) (lf 50031738707979)) (node (lf 55530505150531) (lf 8191327227616722354196) (lf 55530505150531) (lf 55530505150531)) (lf 909387) (lf 3490145)) (node (node (lf 8191210140627843072142) (lf 1044959917650018318) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928820162629) (lf 990896382364074016) (lf 59928820162629) (lf 59928820162629)) (lf 141303419363537) (lf 1491077))) (node (node (node (lf 1368199) (lf 1144026466142371916) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 124809335259198) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564253847) (lf 140752253845564) (lf 14564253847) (lf 14564253847)) (lf 2089087)) (node (node (lf 9731956877) (lf 15302312036) (lf 9731956877) (lf 9731956877)) (node (lf 4094124077) (lf 990883187016384526) (lf 4094124077) (lf 4094124077)) (lf 59930430971973) (lf 3440941)) (node (node (lf 10805797005) (lf 9371972930014716657754) (lf 10805797005) (lf 10805797005)) (node (lf 12027736546106405347334) (lf 1153029266813255702) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1859755) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 1022424877619511318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 1153043561135718432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974965) (lf 981896874993221637))) (node (node (node (lf 1646761) (lf 15302115428) (lf 1646761) (lf 1646761)) (node (lf 925745) (lf 1022439175163199568) (lf 925745) (lf 925745)) (node (lf 1794139) (lf 8560181070686570725444) (lf 1794139) (lf 1794139)) (lf 17249059056)) (node (node (lf 12013707411) (lf 1144016568389894202) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 1153040261392826382) (lf 8523341883) (lf 8523341883)) (lf 65427989127239) (lf 3195205)) (node (node (lf 14832279693) (lf 138554572243056) (lf 14832279693) (lf 14832279693)) (node (lf 7047094345) (lf 7969849208440028119066) (lf 7047094345) (lf 7047094345)) (lf 16175177933) (lf 3359103)) (node (node (lf 1035920284480454790) (lf 1022407286104293408) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131406606508239) (lf 1153018272770555942) (lf 131406606508239) (lf 131406606508239)) (lf 2023635) (lf 139646433132549)))) (node (node (node (node (lf 1138821) (lf 1144046255808168048) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1044959919126413348) (lf 11611234467) (lf 11611234467)) (node (lf 132505178595533) (lf 7969930285327948841008) (lf 132505178595533) (lf 132505178595533)) (lf 2089207)) (node (node (lf 81000834017446539126980612) (lf 119858310889516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 499733) (lf 1153002877862707212) (lf 499733) (lf 499733)) (node (lf 8523604047) (lf 140752388325470) (lf 8523604047) (lf 8523604047)) (lf 3260685)) (node (node (lf 12282159251) (lf 126457528238156) (lf 12282159251) (lf 12282159251)) (node (lf 1441185969645944864) (lf 7674638249566820237332) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1080992019110461640) (lf 3211609)) (node (node (lf 122606218076311) (lf 1022439170599796748) (lf 122606218076311) (lf 122606218076311)) (node (lf 13758980291) (lf 990888685782564896) (lf 13758980291) (lf 13758980291)) (lf 17114734831) (lf 1294471))) (node (node (node (lf 565253) (lf 918836589168787514) (lf 565253) (lf 565253)) (node (lf 95119232770189) (lf 140754334122032) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1153029269363392572) (lf 14698569923) (lf 14698569923)) (lf 1711436586065756220)) (node (node (lf 927828394321764486) (lf 13691699276) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 94905178115550791936065562) (lf 1153040261258608652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5973352481) (lf 3293463)) (node (node (lf 10671579275) (lf 9372081009808703979598) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 5903651740395191353366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 614443) (lf 3424613)) (node (node (lf 10805829785) (lf 1022407285298987028) (lf 10805829785) (lf 10805829785)) (node (lf 12249124496039062568972) (lf 8191237162221244547104) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 141303419347153) (lf 981886982408585274))) (node (node (node (lf 1187975) (lf 13825720398) (lf 1187975) (lf 1187975)) (node (lf 3288686631) (lf 124809335308356) (lf 3288686631) (lf 3288686631)) (node (lf 14966907031) (lf 1153030369009254462) (lf 14966907031) (lf 14966907031)) (lf 14093884496544365527102)) (node (node (lf 10805715085) (lf 1144046258962284656) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860077) (lf 990888684574605326) (lf 68723570860077) (lf 68723570860077)) (lf 107598678076773038304280612) (lf 3424565)) (node (node (lf 12684845205) (lf 131956025983066) (lf 12684845205) (lf 12684845205)) (node (lf 15503777987) (lf 140752253534230) (lf 15503777987) (lf 15503777987)) (lf 7584194661) (lf 3424627)) (node (node (lf 10773348923200854310916) (lf 140754333909014) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535523139599) (lf 7674638258362913259556) (lf 44535523139599) (lf 44535523139599)) (lf 974947) (lf 981897974504865797))) (node (node (node (lf 1812045835) (lf 16912728188) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833297) (lf 124809335472216) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765696389844702937114) (lf 140752253911108) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195139)) (node (node (lf 14161207443) (lf 125356808634426) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866551) (lf 1153003977911222292) (lf 140200551866551) (lf 140200551866551)) (lf 128108608413863) (lf 3211591)) (node (node (lf 990879889287708812) (lf 124807724097604) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14564270279) (lf 1153035864151556122) (lf 14564270279) (lf 14564270279)) (lf 15906676909) (lf 3473791)) (node (node (lf 11342766245) (lf 1022421579755667488) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297862) (lf 1153030367398641702) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795) (lf 14630838362)))) (node (node (node (node (lf 1335431) (lf 17046683655) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 1022425978204897318) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 990910677089189936) (lf 132505178579089) (lf 132505178579089)) (lf 2023607)) (node (node (lf 13758472331) (lf 131952938975276) (lf 13758472331) (lf 13758472331)) (node (lf 100617327796375) (lf 7674566187574735667212) (lf 100617327796375) (lf 100617327796375)) (lf 14967070879) (lf 3244303)) (node (node (lf 10805780631) (lf 9372081008709192351820) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 7674692292762348781588) (lf 13356277955) (lf 13356277955)) (lf 1080992019110232232) (lf 3440987)) (node (node (lf 105014031999119) (lf 1022405085873045518) (lf 105014031999119) (lf 105014031999119)) (node (lf 14698537163) (lf 7231970441589584003104) (lf 14698537163) (lf 14698537163)) (lf 17114718415) (lf 927836086473162759))) (node (node (node (lf 1613957) (lf 1026922980225876026) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 1022431477239513148) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623812) (lf 990906279847919676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141304224719037)) (node (node (lf 3288473615) (lf 126456051843156) (lf 3288473615) (lf 3288473615)) (node (lf 105015911211163) (lf 5903624714399380570126) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 3277083)) (node (node (lf 14698111123) (lf 15435874388) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 8191075027137100775446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056429) (lf 3309929)) (node (node (lf 2617548835) (lf 1022431474555158548) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 8191291205416773091360) (lf 121510062301381) (lf 121510062301381)) (lf 132506789224625) (lf 12482723847))) (node (node (node (lf 1187973) (lf 1294420) (lf 1187973) (lf 1187973)) (node (lf 7449485351) (lf 1022431477910601798) (lf 7449485351) (lf 7449485351)) (node (lf 1108007568621060246) (lf 1153035866567475262) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 9445881521099734106334)) (node (node (lf 14027071633) (lf 9371864826031473524794) (lf 14027071633) (lf 14027071633)) (node (lf 8389107757) (lf 7674701296663068655630) (lf 8389107757) (lf 8389107757)) (lf 128108474179749) (lf 3473723)) (node (node (lf 14832607387) (lf 126459138850916) (lf 14832607387) (lf 14832607387)) (node (lf 4899528773) (lf 6936696432321592819738) (lf 4899528773) (lf 4899528773)) (lf 8389501029) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 1022421579353014298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232104501263) (lf 990895283120865316) (lf 52232104501263) (lf 52232104501263)) (lf 811059) (lf 13825515598))) (node (node (node (lf 9597722763) (lf 12215222316) (lf 9597722763) (lf 9597722763)) (node (lf 131953274978448) (lf 124809469722718) (lf 131953274978448) (lf 131953274978448)) (node (lf 9224371956933029675210) (lf 140752253927494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (node (lf 139650796044470) (lf 6493974571253223391252) (lf 139650796044470) (lf 139650796044470)) (lf 8781695141208057757862) (lf 3375437)) (node (node (lf 990895282853150860) (lf 1022401787203895308) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15638012101) (lf 1153049058291286042) (lf 15638012101) (lf 15638012101)) (lf 1957999) (lf 1089543)) (node (node (lf 15637749925) (lf 1022435873407041568) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125265038) (lf 7674692308155511570480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007157) (lf 15301910628)))) (node (node (node (node (lf 1597579) (lf 837764099294576684) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1022420481317765168) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823360086160) (lf 1044956071641022512) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1007675)) (node (node (lf 13758734477) (lf 9372080991117006307372) (lf 13758734477) (lf 13758734477)) (node (lf 1107986125593821334) (lf 990888684440387596) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 17114587343) (lf 3195157)) (node (node (lf 14563942553) (lf 119860592590926) (lf 14563942553) (lf 14563942553)) (node (lf 14161600707) (lf 1153029266679037972) (lf 14161600707) (lf 14161600707)) (lf 893003) (lf 3318163)) (node (node (lf 7010483411371519295630) (lf 1022424877082640398) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8043708269824413548682) (lf 990895282852429856) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13577312605488510992432) (lf 125356540469348))) (node (node (node (lf 319495) (lf 927853684028194892) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1044959920737026108) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564352151) (lf 8191327249606954909756) (lf 14564352151) (lf 14564352151)) (lf 9445872513900345131228)) (node (node (lf 5435957261) (lf 14631223386) (lf 5435957261) (lf 5435957261)) (node (lf 9224218816401005428890) (lf 6936696425724523053070) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1892579) (lf 3195173)) (node (node (lf 102815008776339) (lf 1144046255204073556) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 1153024868766679062) (lf 1630279) (lf 1630279)) (lf 2056431) (lf 3285391)) (node (node (lf 12013838499) (lf 1044959918052671508) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 1153040262600785952) (lf 121509793800333) (lf 121509793800333)) (lf 8892402629997261095088) (lf 1144016568389681159))) (node (node (node (lf 1384593) (lf 1035947771666677850) (lf 1384593) (lf 1384593)) (node (lf 11142328850567661961254) (lf 1044959921408114758) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1777753) (lf 999920076306759742) (lf 1777753) (lf 1777753)) (lf 141304359002353)) (node (node (lf 1812111379) (lf 9298086856935755857978) (lf 1812111379) (lf 1812111379)) (node (lf 16980091053) (lf 1153029266276384782) (lf 16980091053) (lf 16980091053)) (lf 9003056068993060733092) (lf 3375425)) (node (node (lf 12684894349) (lf 9372081021903331885156) (lf 12684894349) (lf 12684894349)) (node (lf 5436416069) (lf 1153018271965249562) (lf 5436416069) (lf 5436416069)) (lf 8389500973) (lf 3441021)) (node (node (lf 1368103) (lf 1022435873004388378) (lf 1368103) (lf 1368103)) (node (lf 122609573945547) (lf 1153030367264423972) (lf 122609573945547) (lf 122609573945547)) (lf 2007267) (lf 131950455947348))) (node (node (node (lf 11476787339) (lf 9371864818334892130348) (lf 11476787339) (lf 11476787339)) (node (lf 417811) (lf 140752723886174) (lf 417811) (lf 417811)) (node (lf 9224371956382669815962) (lf 999920077514719312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211529)) (node (node (lf 1237015) (lf 113263388508236) (lf 1237015) (lf 1237015)) (node (lf 4228358177) (lf 8191075026037589147668) (lf 4228358177) (lf 4228358177)) (lf 1621353597059760200) (lf 3457359)) (node (node (lf 122606352326811) (lf 1022413881831981068) (lf 122606352326811) (lf 122606352326811)) (node (lf 8560262142083443769540) (lf 7969732118148251156512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 925807) (lf 113260301967438)) (node (node (lf 368683) (lf 140752723378208) (lf 368683) (lf 368683)) (node (lf 7583965263) (lf 1153024870511509552) (lf 7583965263) (lf 7583965263)) (lf 7852564565) (lf 15435874311))))) (node (node (node (node (node (lf 548871) (lf 16107044871) (lf 548871) (lf 548871)) (node (lf 483371) (lf 1022435873675477028) (lf 483371) (lf 483371)) (node (lf 7583965201) (lf 8191237171017337569328) (lf 7583965201) (lf 7583965201)) (lf 2023543)) (node (node (lf 1155085) (lf 11543412780) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 5903624713299868942348) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 999920078051590232) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 10671562903) (lf 8855464088253328293964) (lf 10671562903) (lf 10671562903)) (node (lf 499745) (lf 990882087907393556) (lf 499745) (lf 499745)) (lf 132506789404873) (lf 3424597)) (node (node (lf 122606352326799) (lf 1022431474018287628) (lf 122606352326799) (lf 122606352326799)) (node (lf 6107521091) (lf 7305703374689027883040) (lf 6107521091) (lf 6107521091)) (lf 1040495) (lf 1294341))) (node (node (node (lf 106501) (lf 119858982535258) (lf 106501) (lf 106501)) (node (lf 103915728511147) (lf 1044959919931719728) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794259) (lf 8191210156016643063868) (lf 1794259) (lf 1794259)) (lf 2072701)) (node (node (lf 711647915559436422) (lf 927853685638807628) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 94905178124558541550665770) (lf 1153029266142167052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6376071249) (lf 3211543)) (node (node (lf 1270046982567772170) (lf 9298194954321929224270) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 46734412161093) (lf 1153040261795479572) (lf 46734412161093) (lf 46734412161093)) (lf 909355) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 140752723230734) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388872717) (lf 8191210140623480274976) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363505) (lf 1491079))) (node (node (node (lf 1630343) (lf 113260301549646) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 1022425980218163268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577667223) (lf 1153043563014766652) (lf 16577667223) (lf 16577667223)) (lf 14093884496544902529118)) (node (node (lf 10805715087) (lf 15436529766) (lf 10805715087) (lf 10805715087)) (node (lf 8389107771) (lf 8191102044336818536462) (lf 8389107771) (lf 8389107771)) (lf 59930430971941) (lf 3457325)) (node (node (lf 12684894363) (lf 126458467762266) (lf 12684894363) (lf 12684894363)) (node (lf 13893181639) (lf 1153030366324899862) (lf 13893181639) (lf 13893181639)) (lf 2056363) (lf 3539313)) (node (node (lf 1351717) (lf 1022431474689376278) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 1153049058693939232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958563) (lf 1080976069815566412))) (node (node (node (lf 7379454317793767374980) (lf 1144039660281905252) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 1044959922079203408) (lf 7583703085) (lf 7583703085)) (node (lf 52232909905947) (lf 1153030369411907652) (lf 52232909905947) (lf 52232909905947)) (lf 17249042672)) (node (node (lf 14161191059) (lf 119859250413626) (lf 14161191059) (lf 14161191059)) (node (lf 1040447) (lf 140752253468686) (lf 1040447) (lf 1040447)) (lf 57731273252903) (lf 3227973)) (node (node (lf 14832607381) (lf 139654083887216) (lf 14832607381) (lf 14832607381)) (node (lf 7047159881) (lf 1153025968546758682) (lf 7047159881) (lf 7047159881)) (lf 16175177901) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 1022408385615937568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 122609573945487) (lf 1153024869840420902) (lf 122609573945487) (lf 122609573945487)) (lf 2023603) (lf 139646433132551)))) (node (node (node (node (lf 1335429) (lf 16912523388) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 140752723410980) (lf 12550774955) (lf 12550774955)) (node (lf 114912858316945) (lf 990906279042613296) (lf 114912858316945) (lf 114912858316945)) (lf 17114783927)) (node (node (lf 9887797121270128132100) (lf 9371927868729675431980) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 303125) (lf 1153003977374351372) (lf 303125) (lf 303125)) (node (lf 69825364451407) (lf 140753059414120) (lf 69825364451407) (lf 69825364451407)) (lf 3326221)) (node (node (lf 12282224791) (lf 131955086458956) (lf 12282224791) (lf 12282224791)) (node (lf 1597507) (lf 990888684977258516) (lf 1597507) (lf 1597507)) (lf 1080992019110461608) (lf 3277145)) (node (node (lf 105014032031887) (lf 1044959917515800588) (lf 105014032031887) (lf 105014032031887)) (node (lf 14698520779) (lf 8191147090228696973344) (lf 14698520779) (lf 14698520779)) (lf 16175194319) (lf 138549069406332))) (node (node (node (lf 1155205) (lf 927843788423544890) (lf 1155205) (lf 1155205)) (node (lf 103915460059277) (lf 1022421581634715708) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 990900782289698876) (lf 14698569875) (lf 14698569875)) (lf 1711436586065690684)) (node (node (lf 1187857) (lf 1144026467752984652) (lf 1187857) (lf 1187857)) (node (lf 94905178124557991190806554) (lf 140752253452300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 193520355442768) (lf 3162395)) (node (node (lf 12550660251) (lf 14630469716) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943860034904068) (lf 1153006177068728342) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 109412288176133264657432618) (lf 3457381)) (node (node (lf 10805829777) (lf 1022413882368851988) (lf 10805829777) (lf 10805829777)) (node (lf 114912724082885) (lf 1153029267484344352) (lf 114912724082885) (lf 114912724082885)) (lf 132507057660081) (lf 1080966174210916410))) (node (node (node (lf 1253511) (lf 1144027565653999694) (lf 1253511) (lf 1253511)) (node (lf 3288686607) (lf 1022439174357893188) (lf 3288686607) (lf 3288686607)) (node (lf 16577519767) (lf 7969930293024530235454) (lf 16577519767) (lf 16577519767)) (lf 115457101795695841518534718)) (node (node (lf 11879456909) (lf 16912924796) (lf 11879456909) (lf 11879456909)) (node (lf 499757) (lf 1153018271159943182) (lf 499757) (lf 499757)) (lf 107598678076771388835266596) (lf 3359035)) (node (node (lf 14832328853) (lf 9298239996915272777818) (lf 14832328853) (lf 14832328853)) (node (lf 15503843527) (lf 1153043560464629782) (lf 15503843527) (lf 15503843527)) (lf 8389533805) (lf 3252619)) (node (node (lf 95119098552483) (lf 1022405086678351898) (lf 95119098552483) (lf 95119098552483)) (node (lf 52232238784583) (lf 990888686051000356) (lf 52232238784583) (lf 52232238784583)) (lf 974931) (lf 981897974504865799))) (node (node (node (lf 2885787659) (lf 17046945918) (lf 2885787659) (lf 2885787659)) (node (lf 97318323159184) (lf 1022439175700070488) (lf 97318323159184) (lf 97318323159184)) (node (lf 12765696388194831515674) (lf 1153043563551637572) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227907)) (node (node (lf 12013756563) (lf 9371972912422530613306) (lf 12013756563) (lf 12013756563)) (node (lf 140200551866527) (lf 5903651739295679725588) (lf 140200551866527) (lf 140200551866527)) (lf 135805189808295) (lf 3227975)) (node (node (lf 990895282853200020) (lf 1022395190134030348) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15638012103) (lf 1153040262198132762) (lf 15638012103) (lf 15638012103)) (lf 16980484301) (lf 3506559)) (node (node (lf 11879653543) (lf 1022424878290599968) (lf 11879653543) (lf 11879653543)) (node (lf 8191291231262545068174) (lf 990906278371524646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1859763) (lf 1135026961925505114)))) (node (node (node (node (lf 1597575) (lf 17046757502) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 1022431475763118118) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080978823360118984) (lf 8191327243009885143088) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1024123)) (node (node (lf 112711552835723) (lf 9298239971626505338924) (lf 112711552835723) (lf 112711552835723)) (node (lf 855784546461073558) (lf 1153009474932572172) (lf 855784546461073558) (lf 855784546461073558)) (lf 140202699612367) (lf 3260687)) (node (node (lf 14563877015) (lf 13825114190) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 8191201126827155750932) (lf 13624713411) (lf 13624713411)) (lf 1080992018976014504) (lf 3473755)) (node (node (lf 122606218043535) (lf 1022407284896333838) (lf 122606218043535) (lf 122606218043535)) (node (lf 13893197963) (lf 7305757417884556427296) (lf 13893197963) (lf 13893197963)) (lf 1974385) (lf 1080958476085460999))) (node (node (node (lf 1105927) (lf 12483543098) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 1022435875286089788) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308434414017740820) (lf 8191291220809935880252) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304224653501)) (node (node (lf 5435957263) (lf 1491028) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150620029098) (lf 1153002877996924942) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811075) (lf 3359011)) (node (node (lf 12550627467) (lf 1135033558256894036) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 1153009475603660822) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941707) (lf 3359083)) (node (node (lf 87650737709102135901454371) (lf 1022435872601735188) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912724033677) (lf 1153035864554209312) (lf 114912724033677) (lf 114912724033677)) (lf 141303419117745) (lf 12483354682))) (node (node (node (lf 1384581) (lf 138549069316180) (lf 1384581) (lf 1384581)) (node (lf 4228259855) (lf 1022435875957178438) (lf 4228259855) (lf 4228259855)) (node (lf 1108004269683425430) (lf 990910678028714046) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 9445881521099734106302)) (node (node (lf 14027202705) (lf 8043708259921224646714) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 7969849201842958352398) (lf 12685107373) (lf 12685107373)) (lf 134705543946405) (lf 3506491)) (node (node (lf 10805747853) (lf 131956697071716) (lf 10805747853) (lf 10805747853)) (node (lf 5436416071) (lf 7674566195271317061658) (lf 5436416071) (lf 5436416071)) (lf 7315693645) (lf 3375485)) (node (node (lf 1026913085091496068) (lf 1022424877887946778) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028197523471) (lf 8191201135623248773156) (lf 61028197523471) (lf 61028197523471)) (lf 679987) (lf 13825531982))) (node (node (node (lf 11476770955) (lf 102266124582956) (lf 11476770955) (lf 11476770955)) (node (lf 1080961228892078224) (lf 127558584336488) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9224371956933029675162) (lf 1153043563685855302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 1243039678052057092) (lf 139650460008506) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 139650796044446) (lf 6936696429023057936404) (lf 139650796044446) (lf 139650796044446)) (lf 9076870067985174806694) (lf 3391821)) (node (node (lf 88521357615255) (lf 1022405085738827788) (lf 88521357615255) (lf 88521357615255)) (node (lf 14564335817) (lf 6936714450018637217824) (lf 14564335817) (lf 14564335817)) (lf 7584211047) (lf 12215107719)) (node (node (lf 15637815465) (lf 124809335013408) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092016033906830) (lf 7969840213335401267248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566565) (lf 15301927012)))) (node (node (node (node (lf 1335443) (lf 918828892587393068) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 1022424879364341808) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080978823225868432) (lf 140752253747248) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2072827)) (node (node (lf 7527046280383705464964) (lf 102266795884602) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974220062870) (lf 1153018271025725452) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14966972575) (lf 3227925)) (node (node (lf 972865490711134356) (lf 9298140911126400680014) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161633475) (lf 1153030366190682132) (lf 14161633475) (lf 14161633475)) (lf 892971) (lf 3375457)) (node (node (lf 8191075032088930599054) (lf 1022425976594284558) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679437) (lf 8191201133424225517600) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824) (lf 126456052097126))) (node (node (node (lf 581639) (lf 112160789921868) (lf 581639) (lf 581639)) (node (lf 130304812884109) (lf 140752723607612) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967054535) (lf 1153040264479834172) (lf 14967054535) (lf 14967054535)) (lf 9445872513900345131196)) (node (node (lf 3288604689) (lf 1144034164334379098) (lf 3288604689) (lf 3288604689)) (node (lf 9224227823600260169882) (lf 7674566188674247294990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859779) (lf 3309861)) (node (node (lf 120409073901723) (lf 17046683732) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027628456416746422278) (lf 7674701301061115166742) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1958091) (lf 3375473)) (node (node (lf 11476983971) (lf 140752723279892) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 999920074293493792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445818464107209818288) (lf 1144016568994218042))) (node (node (node (lf 1646737) (lf 14631026778) (lf 1646737) (lf 1646737)) (node (lf 11142328850567661961230) (lf 140752723689542) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5973385289) (lf 140752253861950) (lf 5973385289) (lf 5973385289)) (lf 141304291885296)) (node (node (lf 1812127763) (lf 9371873833230728282170) (lf 1812127763) (lf 1812127763)) (node (lf 138551150198956) (lf 1153030365788028942) (lf 138551150198956) (lf 138551150198956)) (lf 9003074083391570215076) (lf 3522881)) (node (node (lf 14832377997) (lf 138553901154406) (lf 14832377997) (lf 14832377997)) (node (lf 5973286981) (lf 8191201130125690634266) (lf 5973286981) (lf 5973286981)) (lf 7315497005) (lf 3473789)) (node (node (lf 1324114368157466630) (lf 124809334964250) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912858300559) (lf 1153035864822644772) (lf 114912858300559) (lf 114912858300559)) (lf 2007251) (lf 1089620))) (node (node (node (lf 13624270987) (lf 8412643133699505373228) (lf 13624270987) (lf 13624270987)) (node (lf 12550856883) (lf 140754334498910) (lf 12550856883) (lf 12550856883)) (node (lf 14832853197) (lf 1044956073788506192) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 152833659912198) (lf 9298086866831360507980) (lf 152833659912198) (lf 152833659912198)) (node (lf 516145) (lf 8560009907512451268628) (lf 516145) (lf 516145)) (lf 1621357445551800392) (lf 3178833)) (node (node (lf 88521357582479) (lf 1022420478901846028) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663051) (lf 990882088712699936) (lf 1663051) (lf 1663051)) (lf 8523735143) (lf 10604306516)) (node (node (lf 3020251171) (lf 1022413883442593828) (lf 3020251171) (lf 3020251171)) (node (lf 5436448841) (lf 7674701315354766327856) (lf 5436448841) (lf 5436448841)) (lf 958565) (lf 15436144742))))) (node (node (node (node (node (lf 548875) (lf 16107233392) (lf 548875) (lf 548875)) (node (lf 352267) (lf 124809335046180) (lf 352267) (lf 352267)) (node (lf 101553901283135817486237712) (lf 1153029268558086192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523800679)) (node (node (lf 9887652990688889487364) (lf 1144008871808499756) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837769598262853778) (lf 6051198665889813790732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6376087631) (lf 140752254074968) (lf 6376087631) (lf 6376087631)) (lf 3195149)) (node (node (lf 12282175639) (lf 125358016593996) (lf 12282175639) (lf 12282175639)) (node (lf 4094042145) (lf 8191093040436098662420) (lf 4094042145) (lf 4094042145)) (lf 132506789388489) (lf 3473749)) (node (node (lf 122608365609119) (lf 1022435872064864268) (lf 122608365609119) (lf 122608365609119)) (node (lf 6107521035) (lf 7674638256163890004000) (lf 6107521035) (lf 6107521035)) (lf 909391) (lf 1294469))) (node (node (node (lf 172037) (lf 1491102) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 140749300326448) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1153025970828460092) (lf 1728707) (lf 1728707)) (lf 1711436586065756268)) (node (node (lf 7600770206283894702214) (lf 981896881167351884) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 94905178124558541550665754) (lf 1153030365653811212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6376071201) (lf 3227927)) (node (node (lf 1270064574753816586) (lf 131955220676686) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 55531042086981) (lf 140752253517844) (lf 55531042086981) (lf 55531042086981)) (lf 811083) (lf 3375461)) (node (node (lf 1318945) (lf 140754333843470) (lf 1318945) (lf 1318945)) (node (lf 12249124497688531386436) (lf 1153025968949411872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507191877809) (lf 138550680019068))) (node (node (node (lf 598033) (lf 981897979068366926) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 1022431477776384068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14967005335) (lf 1153049060572987452) (lf 14967005335) (lf 14967005335)) (lf 14093884496544902529086)) (node (node (lf 11879456911) (lf 16107618416) (lf 11879456911) (lf 11879456911)) (node (lf 4094124077) (lf 1153012773601722382) (lf 4094124077) (lf 4094124077)) (lf 57731139018789) (lf 3359023)) (node (node (lf 14832378011) (lf 9298194960918998990938) (lf 14832378011) (lf 14832378011)) (node (lf 15503794375) (lf 1153035863883120662) (lf 15503794375) (lf 15503794375)) (lf 1663147) (lf 3359091)) (node (node (lf 6778298403) (lf 124809334931478) (lf 6778298403) (lf 6778298403)) (node (lf 8707854109071898083468) (lf 6936768495413189017636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958547) (lf 13691314252))) (node (node (node (lf 1138699) (lf 15436333158) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 140751447810128) (lf 7583703057) (lf 7583703057)) (node (lf 12765696389844703002698) (lf 990906280384790596) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162371)) (node (node (lf 10403111059) (lf 9298140900131284402234) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 1153043559927758862) (lf 8523341883) (lf 8523341883)) (lf 108203214782563297027211302) (lf 3342661)) (node (node (lf 14832607373) (lf 9372081028500401651824) (lf 14832607373) (lf 14832607373)) (node (lf 13490512069) (lf 1153029267081691162) (lf 13490512069) (lf 13490512069)) (lf 16980484325) (lf 3408255)) (node (node (lf 1035927981128999046) (lf 1022413883174158368) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405666967695) (lf 990896382766727206) (lf 131405666967695) (lf 131405666967695)) (lf 2056419) (lf 1035947770123173978)))) (node (node (node (node (lf 1138823) (lf 16912539772) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 1022420480646676518) (lf 11611234443) (lf 11611234443)) (node (lf 132505178595529) (lf 8191291214212866113584) (lf 132505178595529) (lf 132505178595529)) (lf 2023655)) (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4093943829) (lf 1153006176397639692) (lf 4093943829) (lf 4093943829)) (node (lf 14967070927) (lf 1153049062854688862) (lf 14967070927) (lf 14967070927)) (lf 3162383)) (node (node (lf 6715326495144419672198) (lf 138552156323916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4765294659) (lf 8191147083631627206676) (lf 4765294659) (lf 4765294659)) (lf 8855486620552901755048) (lf 3359067)) (node (node (lf 122606218076303) (lf 140752723214348) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758980235) (lf 8560081971703559094304) (lf 13758980235) (lf 13758980235)) (lf 17114718439) (lf 139648581017726))) (node (node (node (lf 1220741) (lf 102265185271866) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 1022424880169648188) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 1153030368875036732) (lf 48933972254741) (lf 48933972254741)) (lf 14020088513050675347516)) (node (node (lf 1140973581) (lf 981897980678979662) (lf 1140973581) (lf 1140973581)) (node (lf 105016045559979) (lf 1153043559793541132) (lf 105016045559979) (lf 105016045559979)) (lf 193520355377184) (lf 3195163)) (node (node (lf 14698143899) (lf 15301640276) (lf 14698143899) (lf 14698143899)) (node (lf 125907840311491) (lf 7010483406417541988374) (lf 125907840311491) (lf 125907840311491)) (lf 1958125) (lf 3506533)) (node (node (lf 88521290481808) (lf 1022420479438716948) (lf 88521290481808) (lf 88521290481808)) (node (lf 121510062301387) (lf 1153030366995988512) (lf 121510062301387) (lf 121510062301387)) (lf 141303419314385) (lf 12482723845))) (node (node (node (lf 1384583) (lf 119857371365460) (lf 1384583) (lf 1384583)) (node (lf 4228259879) (lf 1044959921273897028) (lf 4228259879) (lf 4228259879)) (node (lf 1108007568621060294) (lf 990906279982137406) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 141304358887615)) (node (node (lf 14026940557) (lf 17047142526) (lf 14026940557) (lf 14026940557)) (node (lf 1024061) (lf 7674692289463813898254) (lf 1024061) (lf 1024061)) (lf 130307766132901) (lf 3391803)) (node (node (lf 12684845197) (lf 139652607492186) (lf 12684845197) (lf 12684845197)) (node (lf 8486430125394151096454) (lf 1153049058022850582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194637) (lf 3449251)) (node (node (lf 125905692565667) (lf 1022413882771505178) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535523106831) (lf 1153018272636338212) (lf 44535523106831) (lf 44535523106831)) (lf 974899) (lf 1080977169192976462))) (node (node (node (lf 1812062219) (lf 1144052854421438588) (lf 1812062219) (lf 1812062219)) (node (lf 131953275011240) (lf 1044959922616074328) (lf 131953275011240) (lf 131953275011240)) (node (lf 122610379350227) (lf 1153035867104346182) (lf 122610379350227) (lf 122610379350227)) (lf 3260675)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833759) (lf 1153006176934510612) (lf 140200551833759) (lf 140200551833759)) (lf 9076870068535266394310) (lf 3260743)) (node (node (lf 990895282853200012) (lf 1022398488668962828) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14027399365) (lf 140752253567002) (lf 14027399365) (lf 14027399365)) (lf 16980484269) (lf 3539327)) (node (node (lf 15637749927) (lf 1022425977802244128) (lf 15637749927) (lf 15637749927)) (node (lf 8781587041621250719886) (lf 1153035864956862502) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1728691) (lf 1144034161180262490)))) (node (node (node (node (lf 1204363) (lf 1144052852273938439) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 124809335062566) (lf 1417261) (lf 1417261)) (node (lf 941365585509941392) (lf 1153040263674527792) (lf 941365585509941392) (lf 941365585509941392)) (lf 1040507)) (node (node (lf 11611021453) (lf 9372026947921477763116) (lf 11611021453) (lf 11611021453)) (node (lf 1107989974220161190) (lf 1153011673955860492) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122610245034143) (lf 3326223)) (node (node (lf 10805780629) (lf 1135020364117213262) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 1153024868632461332) (lf 14161584323) (lf 14161584323)) (lf 909421) (lf 3490139)) (node (node (lf 122608365592727) (lf 1022408384407977998) (lf 122608365592727) (lf 122608365592727)) (node (lf 14698504387) (lf 7674692299359418548256) (lf 14698504387) (lf 14698504387)) (lf 62129454063665) (lf 11543814188))) (node (node (node (lf 122887) (lf 1135009371282964538) (lf 122887) (lf 122887)) (node (lf 130304007577741) (lf 124809335242812) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967054547) (lf 1153035866433257532) (lf 14967054547) (lf 14967054547)) (lf 141304224522429)) (node (node (lf 2214731789) (lf 138550679928916) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150620029082) (lf 1153003977508569102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 811043) (lf 3457315)) (node (node (lf 14698111115) (lf 1144040757645852756) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 990888685111476246) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941675) (lf 3391851)) (node (node (lf 11208532131) (lf 124809334915092) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 990910676015448096) (lf 121510062301325) (lf 121510062301325)) (lf 9445818464107210014928) (lf 1135009369739460666))) (node (node (node (lf 1646725) (lf 139648580960340) (lf 1646725) (lf 1646725)) (node (lf 4228177935) (lf 124809335324742) (lf 4228177935) (lf 4228177935)) (node (lf 1108007568620961942) (lf 8191327250706466537534) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 9445881521099733975230)) (node (node (lf 1204243) (lf 8412643141396086767674) (lf 1204243) (lf 1204243)) (node (lf 139100906021037) (lf 990896381156114446) (lf 139100906021037) (lf 139100906021037)) (lf 9003074085041039229124) (lf 3522875)) (node (node (lf 12684894357) (lf 138553766936676) (lf 12684894357) (lf 12684894357)) (node (lf 5973286983) (lf 8560009910810986151962) (lf 5973286983) (lf 5973286983)) (lf 7315693613) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 1022425977399590938) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100949364644900102929465358) (lf 1153024869706203172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 111830139851395718072385586) (lf 1135020364855738446))) (node (node (node (lf 13624254603) (lf 9297996777246626889772) (lf 13624254603) (lf 13624254603)) (node (lf 483379) (lf 17181728988) (lf 483379) (lf 483379)) (node (lf 9224371956933029609626) (lf 990910679236673616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 10268876947) (lf 9372080998813587701818) (lf 10268876947) (lf 10268876947)) (node (lf 139650796011678) (lf 7674566191972782178324) (lf 139650796011678) (lf 139650796011678)) (lf 1908841) (lf 3457357)) (node (node (lf 88521357615247) (lf 1022407284762116108) (lf 88521357615247) (lf 88521357615247)) (node (lf 15638077641) (lf 7231862355198526914592) (lf 15638077641) (lf 15638077641)) (lf 8523751535) (lf 102265185689658)) (node (node (lf 1044931881915957412) (lf 1022439171941974048) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1712209) (lf 990895283926171696) (lf 1712209) (lf 1712209)) (lf 8389566549) (lf 1144039658738401380)))) (node (node (node (node (lf 1597587) (lf 11544018988) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1022431476434206768) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 1153043562209460272) (lf 6107603027) (lf 6107603027)) (lf 2089211)) (node (node (lf 1171471) (lf 981886985562701882) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 8191201122429109239820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587295) (lf 3277077)) (node (node (lf 1269787) (lf 125358150811726) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8191291198819703324692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 909411) (lf 3408225)) (node (node (lf 8191210140627843104918) (lf 1022431474152505358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388921925) (lf 1153024869437767712) (lf 44535388921925) (lf 44535388921925)) (lf 132507192074449) (lf 126456052113510))) (node (node (node (lf 1171591) (lf 981896879556739148) (lf 1171591) (lf 1171591)) (node (lf 6936768500368374268044) (lf 140754334220348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16577716441) (lf 999920076172542012) (lf 16577716441) (lf 16577716441)) (lf 9445872513899808129212)) (node (node (lf 5436088337) (lf 1035953270835429476) (lf 5436088337) (lf 5436088337)) (node (lf 1548349) (lf 1153009475066789902) (lf 1548349) (lf 1548349)) (lf 1859747) (lf 3309863)) (node (node (lf 8043618172539877081226) (lf 1144052852273938516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217785703672605851654) (lf 7969849206241004863510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958059) (lf 3408241)) (node (node (lf 12013854883) (lf 1022405086409916438) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 1044956070567280672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445818464106941382832) (lf 927853678659469317))) (node (node (node (lf 1384601) (lf 1135026963469008986) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 1022435876628267088) (lf 1450033) (lf 1450033)) (node (lf 189121973354568) (lf 1153043563148984382) (lf 189121973354568) (lf 189121973354568)) (lf 17249059068)) (node (node (lf 10134659219) (lf 12482936890) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 990906276760911886) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3547567)) (node (node (lf 14832607393) (lf 139653412798566) (lf 14832607393) (lf 14832607393)) (node (lf 7047028805) (lf 1153024869035114522) (lf 7047028805) (lf 7047028805)) (lf 16175177957) (lf 3506557)) (node (node (lf 127005875298467) (lf 1022439171539320858) (lf 127005875298467) (lf 127005875298467)) (node (lf 122609573945543) (lf 140752253648932) (lf 122609573945543) (lf 122609573945543)) (lf 2007219) (lf 688135))) (node (node (node (lf 11476885643) (lf 8486430109994477797420) (lf 11476885643) (lf 11476885643)) (node (lf 12282388643) (lf 140753059471464) (lf 12282388643) (lf 12282388643)) (node (lf 16980353243) (lf 140752254009424) (lf 16980353243) (lf 16980353243)) (lf 3260681)) (node (node (lf 152833659912198) (lf 13690896460) (lf 152833659912198) (lf 152833659912198)) (node (lf 516129) (lf 1153009475469443092) (lf 516129) (lf 516129)) (lf 1621357445551784008) (lf 3244369)) (node (node (lf 105014166282391) (lf 1022421578413490188) (lf 105014166282391) (lf 105014166282391)) (node (lf 5302231115) (lf 1153011675298037792) (lf 5302231115) (lf 5302231115)) (lf 7449927759) (lf 119857371734106)) (node (node (lf 3959791659) (lf 1022420480512458788) (lf 3959791659) (lf 3959791659)) (node (lf 7583965261) (lf 990896383437815856) (lf 7583965261) (lf 7583965261)) (lf 958549) (lf 1135033558995271782))))))
set_option maxRecDepth 524288 in
private def p22911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187431f463d8c3a18f231dc61d0c751cae018872a9abf18846af4d33808634ca333c667001136ee052807b00fb01f42a4489584c6098444a4db98be203c46d84db78a86084c10885f11b6b109c21480229b672e7c61b84ab187936c62a18541010634726d7cb9f06122fea6d6c3d906320d3a6d5c557039208826d4c04508a12ea61848bc296fb2ea42638b7c9b4f122c244891c9b4b0e540518082999316341c483f08e57013c00981d48dbf163420585bc8daf1b5c36f872a8ec7185466446cd8c2a1d8a33bc6770d9918be2fa85530c2a18ba6d1c5f50aa618a630a86288d8b1d0c3624da197ae0a3458b4d9f870632726cec20d048d18ae30a862a994f08146534225844a1522676c2eb1b251d8e3148ced0ec51bee3a186fa9993332436646c383921b0a395c76f1a751b0e2fe84b10aae09840fd82cd09960884395874f0d85366e29f85bc9b331b2436946d18da2175a363c7650d8d361e6c380489b2f01246c3808e9b2b014c02a826c9b27162c32a4d918b1213c238ec49f1a551b6e66186da8e1f1c3c3b2871d095933d667a83a68e5b1d0c3964669806e19a233ec74d0cfa012237fc6ff0091363e395874f0eb5363621e844303451a8e3a886a28e931d643a485d69b1710bc33fc67f00911a6e3a9869a9b1301240438d878d0e19ea07fc0d901fd361608a810e8e971d3c3a585d68d1f1d4434746878ea61a1a6c1c10d0535360608d8d7f81a201926bec6870ea61a926bdc0390d4a03fa33fc67f01ea1cec34f46ff8cfa1d3437f4d79819201926bbcd5f08f21524216842b041e35d610580229ae7034c0d78061083535c60968ca385aa328a6b7c285050634a26b6c6d70dbe1c626b5c0d1035d35a606a80649a031b7c36b47318e861cc2296c52d1a021b4a3b1c7630d9a191e30b86470b9e0a926b3ccc30ea9359606a841d04eb018c13a4d638c4618f42ef82b49ac3181c2be86449abf15042f584789abb13e42cd4d5b88160fba6acc389077934b63118c950576325c14182851a591ab63a886ac99d333a40244c958c46151c1088213192913ae27585108cef19dc36047238aee1c8a6abc5770c891ce639c852c9a57162c3294d238c16194a3abc6230bde0a0c1428d2b08f519c633887569a0f09f46834d138c320e042ac8d128e4718643138d230e45352e0968d4a9aab0c1461f4d518ae235426a9c20d05aa354604d82449a471c3c32286770b86348a68fc7650e1d1c8e30c846b08d2148c68f464b8c2e192a388c5830c95189e30a87630ece19dc33887550e22189a339c6730e45189e23584690a36171c3134d4f860a2f0a67fc62304fa33fa6a6c4810785352e311827d05d20ada6a4c62305da1962138c1f504d909be138805b04dd351e39e859c88af184c14f445188ae178c2284d458b1a15226a1c3950722008a6a0c6170c4e34fe6848d3a9a7b0d341fa83eb0192029269dc6170c0e15f432344e78966139a69cc4bb0b220d3430784f49a2b0e2468a4d378cb6195239ac6770e6a14b269ac52d0eaa1d9439a4d33897612fc0f147178ce61c5a698c48d0706160c30b85c30b8e191420c84669a5f1d643884d2d873234ae1cb80229a530e3c1c580229a4f191420cc4190e210c76040831d01de008a692c2d70ade0902691c7550c4d3486132859a9a3f17343224d1d897a12fc0114d1b884a124c23d46f78e861bda68cc7570eb21cfa334c6690d1e028268bcc9b0e7934562b88cce9a271d9c33887110ec619dc3aa86270b8e119a688c6170c8d343e132859c9a1b12e4300856709b1342e25c856b199d341e3098d069a1333b43b14d07821a0a62682c20504b51cde39b852c9a0714b438a8d018e861ce267fc2e905690f5e04d8246849b1474295859d049a0f5a67ec54d19f718543134cf986e2118267bc4250c26124c08684588c8b185c3224cf58e1e1d943794cf387f61672678c20504c6096a677c70f19db1d943aa46c98e861b22675c0df01f1078602181e099d31cec33f4ce7850217c4075829899cb0c4c1a74ce3806207ac0db81d499c3010c0f681e099bf039407185f099bb184c0874cdb836e074266cc0430416078a66bcccf0a92188409f4cd583da07ac1204cd3837a0852668c36706d20ef2667c623041a1522666c3890a9100060038001085e0ca2665cbc50b2e2ed235dc7530d751ba63a886e8999319dc317c7550c5d331e106824702a20aea662c61d0ace180431e452986ee019228cc5190c5e1d5433b86cd0e8e0a9429485d68a33146428e85d7054a1b463a5874f0da1330e3b286cc998332cc25644198ce21d9a20ac41500ba106265fc3f906fe0ea2649cc9308f532f61a48022997711fc097861d092632e6212847489af12e426b4cb78c2617c265ac6170b0a0b9432546dd8c2e160c1c186450b9a119a33ac6750db932ce64d871c996318b428e82a4995f1884212848f072611ca654c621084a123c1c9847a8d9f185c65486770eaa329436786710ece192432585c30a2e18a2652c2a70b923292656c76719571d643674ca98c2e1b343b182a70b9e1922653c27705493296154851d0c51328e10682b8994309f417b4c9f8a5a1d9c39bc7590e6d327630c841f08cd326e3b287629933156c168862c992f11e42f782ba992b11e4649c42b085a008a648c60d0cb1143602c805f04e9142e28580630a19) (ReplayFast.packedGroup 6 0x1a64743c6a301fd39fe0348e7e9d0b1a1c3484e83869a102c2894e7f814239fc3484e8181ba049c07e86a70d6139fe34380889cfb01ac04381270d5a1a1273dc0730186029a323cc9b1986191a73cc5ed0bc20a6a73bc61b1cee1bc4369876b0c8d39de2e585d31ceb3444739ccad054939c61c9849708f532f66da8e53089e042465e4e6f83e20752722cd431c8939b672f80dd0d261a9c07e4e6b89a60ce243bc2cd058221da734c073013930c661d8c3109522e62368c6d10e39399e2e782a49ccb187430f865e9cc7037407e4e61816602c45c34e5f80de028272ec0bf016a2ae272dc027005600a45804e598b0a08143664e5786c2299272acb8b182612ac6064e539b6a114a728c20504b9393e11881d29c9b031c1364cb38c9632cc2574e49841a392471f4e4b8c4609f465b4e498bbe0aea723c59103be13d2722c5910a91388e2aa8e228d171a2c34f42ad84ee0ab2721c05904e539061c083aa8e1b33a4386845e9b6f36dc15a4e3f8ade0b5c31e4e3d8ab218b271dc5cd0a46119a71cc20d05aa0ad271bc76d0ebe192c32485170b8633ea32ac60d05d6195271ac56f0c7938ce13e85f09c631644307834d09dd38be1bc85149c5b07242fe84ca9c570b2438e4e298b0a192a713c5f70c55389613f81e288d3107c2344e23864e1332710cd430a91387e6db82ba9be716446f945278a4e119a70ec0730045386e30784f49c33044408747658b0e1d9270bc2130571385627b84f09c2717e43154e118bee24e2707c67d0d253836031805f08c1382e2a382449c1313dc26c4e0784de098460c4e058236118402e81ae9c07016420e4dcf85aa373a700c113021d365e2fb8d9719de1d4a6ffc38d1bdd37f62b782db0c8137ee1c6847d08f137e62b8809b078d1bfe37f84069bef154c2fa8cfa9beb12043204df3869a0faa18bc317066137c6304858f0ca537be2b8809b07850b462ad82d10c5137b62ff874a9bd7326c23385230c8937a638b84689bcf34243144de583760742380c7010ebd378e1938433074e1bdc3834de18b1e18241b5837909dd2ebe5da8baf079e2afa6efc1ef03c137762178b289bb717dc6cb4dd98652375e36c80489bab159c300863a9ba71d041f747498e921d9a6e1c5671b85374603c80a49b9f083415d4dcd9b9211aa5d4cba9183d324e2aa8c929b9732743a94dc999de18a26e3c0fd1b8b1a8c3374dc38c02135a6e0c079014d36fe2648dbb88661c043974d978ab233ea6bbccef0c5534f606480aa9a6f164c6914ced890215b431f4cdb8ada120431d4cc78702119a658c1f103b1329e0fa850e994b0e0c2334c9d88661b8c3894c978ab23502649c32709910ab610282ac8ecb07ec37843ed8a7a0fb23acc71708cd1d4e1c08c9c8ea3164469e474f804a365a3a6c6211aed09362c3824c8e8f188c66345198c2a14623a1c61519611d0601f8dba8e77188464947398062336a399c61519491ca63118c968dbb123436e47258c3e33b238ec61b194d03fe01c80fe8e37187c38e43d78ae20f5a384c61f1a6d00061ae80008553186c15444c9896213220e5c02903950cae015832a865300ac194408b804a022a046c0250119021e012808681130094044408f804a023a080c039020103f601c80fc814300dc05041dd80760772196c02b065903d601380f4867f00f419f4341807a0d0219ec03d06790d0e01e83428c93185c32446f58eb21bd2382c7590e51175e3b285d686231d9418846818eca1a02004c73b00111a2e39d868a8d2b1cec34a46ef8e761bba336c74d0cd91b963a686e48d4f1d34353469d8e9a1a72376c74d0dd91c0639287088df31c9437c46f18e861ce20dac74303691b9e3a187408d971d3c36546e38e9e1c1236cc6d90dcd1b8636c87008d7f1b6437846bd8e361cca35bc71b0d7d1ad638d86bc8cd71d4c33546af8ea61b8a341c7530d5d199e3a886668baf1d1c2eb43118dc20c420dac6b703691a0635a81b480931a0c024467b8d02012233cc67b009119be33c8048801319bc004466d8cda0022335c66b001136f619385550bf60eac0428247038a1332388c6170e210a9630d82a4855b186c15642a78c360a9a155c61b055518b630a862c8c9b185c326446b8c3211aa233c61908cd11a630c846888db186423644cb8962132a266c4b1099936b60228dac9b0b01046c24d938c3e364a6c8c4bb1b2133262058cc88dbf158c36f4d538ae2354a651c623194535c63118d709a57187c6954d238c3e348a66ec04119b933ae0178cea99cb01146724d25841a349268dc6211a3532e63108cb883c7010c0f141e5808607920f4c04303d10d3e022834e8caf187c32b46558c3e1952329c61f0ca5196630f86589923187c64841e78086079a0e9c03103a511de310847688eb188423a42bd8c460af223dc62108f511ce310847288f3188423c41c3897e070a18fc4bd063d02a601f80a889eb12ec27a40ab807e02aa052c03f0149029e01f80a6813b00b404e40f9805e03e2087c041021d136625c84d889b712e426d44f3897613ca278c4bb09e113be25d84ee83a300c40e841d9806207620eac03103a9075e01881d6866700cc199433180660cc219bc033066d0cd60198334867300cc19c42b58c460ad215bc623056d0ae631182b88577188c15d4c998c2a326226ec4b909b9190630e86408c7f)) (q (ReplayFast.packedGroup 6 0x3d06018802d048d3cfe05b8f3d80d6021a79dc4b9097e39ba79cc11908c13cde06080b3133d26ae79b89af051226aa79bc28b1e6b0a344ff4f33946612ac51a4f3186c60d7c5234f2f87760cda796c027005626c2795ca65095629ba794c073015127de79489f313ee12944f84f299e52297c2538a629e5312ac2548a6c936b26d425589b29e4f0dac2304f258d5203f2791ca610b2e288a499c4b9097624e449784f912653c861f0834e9e3f131c4f64f1d8bc217ac25d84bd08aa114c1ef834e9e370de42884f198ca2198a78bc9f51e2b29842558a6a9e2712e425f81f303a936fe2aa83271b7d39ee1f28e7a9e2312e425e83349e1f1af433d4f0d8d0e021a785ca7114d212ac4fd4a0b87660dbc19949bb94160a344dd4f0986de033c1da841c9e0f0c245124f0593ea0c245114df1819e37c274bc0cf082d35fe4fd8309145134ae0f681e28a1f12e425d806100be143a571c65b1a552b1e1bb85b3134f035420d49a585b61dce30086408ee304dc099802289db164c2508c9089d70db427540e9807203a455b40eb8ad6135a074c03d15ba110c57180eb02222ad42768adb062603a2276c111156a03ac01e8add08862b8c2258ae700762b1c21787710082129c2528abf15c2044c069806503d60a3456044eb83de13aa226c313066903ae01e8add08862b8c2258ae706d2129457040e981d21f7c217828d15b62b0426a833481d300f456e8443089a2afc089803b158e00f456e8041134e269474b80e909da03ac087834702fe2b6478282fd159a1dcc6bf40e9807a2b744d389a51e0e03a42244f07822600ec563803d15ba269c4d2810f089205fc0df8ad903ca3c160f682fd15993a5e01d8ac7007a2b744d389a505261122675c58d04e511366758ae28893112422685f099d700f456e84a708962b9a66eccdd1d2e043a088c11119d50ad614182110569377e27a8ddf09dd3c0e26e81f309ad3c062b882469dff033406a83c09dfb04e423e8d2c9df716b42d385489df3010401f81a49def04f4779c7571de53bd677882ba9de704f477882bc8eaf17bc3ab4ef18a8e0844109873a9ddf0bac64844c9864e1322776c38d08e53bae32d8ed09dd3045423045c19bce19122dfc5c10a5e16fa773ccfb19de3292772c59309423522771c70f19493b8624886589bbb2e1c17e8ba08eaf11ec1cc875699130d34307844e98db31b46ee8c889c67188c7194edf871a346a738c13d1ce13b7632d863c9a4313e42ba8d209db707c41364ed9893a04342284ed784ca088276ac27d056934862a88d209da714042c485b69da3162c6914ecf8e5a1c52264c4c9074e3b3637c872e9d9707cc0ec4ec986e60ce2763cca50e2e1d7c3164ec583fe0a92382c7050e7d3b0e08d8ec181a606ba75fc4f909913af62fc8ebb859218a275cc12d1b9d3ade2fb8cfa9d6b105420e80c907e903ae07580e90be13ace19e86978d7e1a5a758c17d01490f1e297853d07810efe1e38535077d3abe141821105751a861a9830f01ea1a841944ccd866a0cc42b48ccc9c37118402f8e1b0a253ab601280bb0cdd3aae29b85470785000600080888b3f0ddc20e85a90b3e15221f9c42f061e0ca21f6c3ed07e53a8e2c7865891470b9417088a29d1f12ac6444e7d8b2a09ca721c6d90d1937fe06a841c9be30edc20e4d73819e106a647c05f1c852e0623e8dfe91f314bc29e83c28d431b64350479396421d1606d8e7c8807098c20146bb8b2e323a33ac06300b6106a202c4f90655100e30586571a6e165420184151d420e7460f8d73182e0dd420d80ad0192033c5668a9d00d2022434486850d4e1a3c05083d31812110c0808b388807182c32b8d371be216547518793080602b42028273176a017c0d7818315c202bc554815d18fd100e69b860b0cae37c475187930d76165416f8d230ae6100c1ff854f176a1674068874504e619d40f8830b05122f72334c06f0cd11aee2ca83fb19022ed424380d104e6017c0d78179030605fc5b58ae1168e01bc74044038b2a1e4c1378df11a6e3a8c691853d0a7e14bc2018bc11bde34dc305865701a209cc02f81af05de2292201c59504de100c068815f02ba09cc0f88246880716541378217176a100c747827303ea07c40f68bc516fe2e040d9803b0052085c33c874f0d762a540e5809b09f223e2747c0cd018e2a547478abe8f2737c469b8ea31a4614fc2978c1117220fec20283ff080630740ae8a9d183a057c1228c1d0f26057c1668bfa8f271e4c3a74ea39d463a9e60f8ea589523042751c1a90b2a09bc10b8ea504e6018c0fa81f103da3a9c2548c8317ba2fbc1828029007630dc1198ea3155202a400d8067069e021c63786891d530d6433e4ea7842e06a46408bf107fe100c182803b0e9e31141198aae9d4b03340638ea319022abc57383fb07fe3a3e0348e8f01413a8e25484a715522b8463f8c7900d2021c34486850d4e1a3c050848707a631bc2218b4701fe3a04590814d16d535ce22d84a7172235cc069817f08360da42284ea181aa106c74fc06304e53a762a685f919f50ee629a854704810a761d883b90a910a5614e85e5052939a60618e6881db03b42f84e9b81920f840544e9983760752268c4d103a93a5e14985f09d2b134c19a4e9387660cc2748c0db01e93a3e742808a9d1b01ec0544e8b8d3603d2744c0d901ea) (q (ReplayFast.packedGroup 6 0xe041d45031a0622ffa81fc1b7053540f60db81e2a0770bac71c503985fa0c245d150378ad2135a81ac027005610d2819c26f17ed383e1b18e0ea02317ec2a79011192540c617f8b8a85530b8410282a8a05f15fc39a502d8502008a815c46d0a560aa2814c335077d3f7e02f85148e0b1c142cc4e159fbe404a12dc6c90dce096c2cd81db1c29409e1b88330811b01ac0465025806200b411f50238132024c05250218742167280fc3890785407600f813e81db03b409f501b80be01641365019819a027280bc55d0de1405615e853f0a8e19642f1847aa01f17ec193900f2027107c8094dbd8e5a1bdc6de5013870211b2808c7050b35403e76784cc862b0c5419b500d86e20cd2805c57b0b353fee7fa8ffb0661402618a8330a00f0bdc15b489784c2098c44b5005823203e2801c0450696008a800c53d08f53ffe27c89609a43152c27c8d210e0a38b26e9c53f0a86151c6e94ffd85fa0bfc5c444e9883e11b226cc73909d213627fdcff500c60dcc0e884d89ff304b415b42238aa2088a7f9c12d1fe53fde778875705793fd626e8f0303a13fce13e82e905793fc639a873c9f2315942de4ef5827a3bd2265c5530bea132a216c57b1f210e661cb877108ea11dc2168399004510ae0ef81c2872f10ac1cb84729fdf0e3404d8fe78ae20f12780c565041a090276ac2cd04c207ec6d54ec58eaa14947f34ebd841a3b526aec2631ab939be2b88f011cde09126e6c3811b99358e2b7820d1ac5379e6f38d109acf3af46b38e2a858f09dc1638ec49c8709f47214e1b86f2386a722c4bb1c8932f624e8cbc9c3f188c70f4db78c4636da64fc617193d01de1a980769d8f121c7634e8386da3a0a196c35b06593eb61b2867c9f2315347d64f6185863d827b4c0dd1f21372e20f8dca9cff15847f744b7816a3da2045c0b9011512d60578e7e87e70d5c1f94311896a0c420dac4b703691a0625b8680826f15a409b4fdb8c123f6a7e4c1f31f9113460f984d0934b159c4d24ed38abe3b4a724c2d71c91391e3088e469c9f07c47274e61816a398272ec0c11cb91c6e305871a8e13162c38447258c1a1c92746c0c71d1903a601b80e8889b0d9c2264f2981863ca2276c2ef09d93a8e1b88f109b5b18247514d7586d236b2672c36719c9327e2598c9f1a7535be1758ed48e9b34a46b78131057504de24089a48267026c25c838d0e9a0f142a48133026e0cbc6ba4fef85b6196c31f4fed85b618fa7f5cd010ec218aa7f4c1ad035601927f3ccc305493f961c6847d08ed3f8e7bf84ee9fc312342354fdf9ada0aaa28bc5170a3a39d27eec61109e93f6e24f8ea29fb30ccc00d809c9faf07c40e84fd586ee16cc0fa85149f330cc47cc83349c87373c136432d81760e941968e43011d3f4e01c867c9fa3018c02e826c9f9f131c0e5c1b303953f36031805d19d501f606380a91d1a01f27e5c49d08a1370606483e5031e3702735c3731cd53f2626981d4800b00ac372867d000a0ca27e3c53f0a8e0fd27e2c52f0a7e09020e0c1c104293f0e06480a88a5307d4294407f810201fc2a44fc181a61072749c3131d253efe06484169f7b16341c485630a913eee2ac8381074d3ee63058d929f6f373c6678fb5826a04c468e4fb3818e1d027d8c37f074d3ebe68c859c9f5b098c2cd4fab86d20d3a7d4c57b04b91dce2b387729f4f1dbc3254ebf8a963afa7d2c425092211ca7d1c58909dd3e861988f7f062a0faa7cfc6871ef13e762af84d881df017c02d81ae81db03bc0764f9b80d202bc0444f998ad213627cbc22b0a913e561878f749f270dac0324f6980de3da27c8c025017e3e3e01c8dc69f1b0e747bc4e7b832a39ea7c5c6bf00913a1e743866e9f130e740444f878b2a10527c2c06b0176361c7bd4f838b521452124c11b08c108fe11f853704911c2e1bc8460808f01a402386870d36022419280f488bf117c745870a9f030dcc19a40eb83a203ac0ea4f7f86260d9c1984f7d876a105a7bdc0bb074a02227bcc06b01113dde305849b1ec93dd61aa833c9ee7046c06281ae9ee305ec0d74f6f80d202bc0504791861e0cf23c7c7910f1e0192754c03d1d513db602c805d08c13dae1ba80d3082d01de01e830f1bb101d603a80770a913a561b98e948e7307ac39c4f69879e028233fc0270cfd37460c68dd087bb0f741f385489ecf0dd420e4f658b2619627b1c2c105c21c720f0c2ef03c13d8617181ff0c8d34de24d8d368117086c0454f5f8042007419a806101f13d7602e805b066a3d6e01081d49eb300a401c836519d13d5e0738d848a5303542944e9386de3a4a516c30505fe28b266accd503c53d56182830914353d4e4c284ab130d3d4603c8d1c9e9f02c473649db93b612ac4ec4f4d8082010c73c4ee3883e3b8a410c82905c620827a5c59713e13cc6028804d08c1283e507856f0bb60b6c3208f3102ba058c4f4828b13513cc62b7854305b63d2c1224a0f8ade0b6c2a18a0f1e623d2e79d82469e930dd42304f478dce1c527a2c4f912153cc62b785db05b6283c3208163046226aa796cf31149e0d6c5324d8b8b62142a507c4b90ade176c16d8641090212f419b85431e820914120809102c63c4c5074a358972338a507cf2d097212fc0ea872b19c6018c02f8d1d08c2035c1828a3b143626bc5178a0f146a02f41af803b1b153d0e06180730149) (ReplayFast.packedGroup 6 0x447480546cd897612e428845c98d9a44e42e48e72a27334442e186cca26f153431451138e2e1db438c8d011ccd43d60f981d285070a0c10882bc9c1318d4704859a8b83181c2e04fe187063f82762c5950cc5145e2ea85cd0b8e0b14171851721ea3b14314475187121d42626c4a9189940061c491129de3400432c42b385663bc2766c5551d9a324a89ac3bd02ce0f02644ce311912438c87b4deb89162352246cd1f1bd5106682e8419091944ce275829a8ecb155c3b2513186920faa733c2e31ccd4436684864a9d9b3b348864e47a1ee0d346f98e470216350a733c64b0c921494733502388160e242c68cc907d6408c2268e2c886b107c193843489fb0e042aa83270c2e12c43a987150e5a1bdc3788c9307560e9c2be8363017613f2897c4f910cd33d62a5832707021d4c1ff8cf4a25b15dc325512b8cca34da894c41f1dcd449e32387551c4d396617382c51cb141ee83d84992001139e01e803b09cd406e1a484589e1f406c6b5448d8b061234322442d8eba1b9c2164e3789f2255a27ecf0f09f934663a98ecf1c4512562c983ea88e70e4c24a84729a27344c71b86490e2e173487c40ed80fe03b21c3cd1920c50e161c283870011343e1fd8d0ea1a30bbc868512589263bb2693c4891a4d448e0978ca899d70dd41f64345868a0fb2063c5bb0b7e158432f40ab818e3ecc67580aaa243305c588842f180d38fe5d68bbb085e2bfa71cc65f0b71325671f85df05ed1ca61c4840b07791ace394847f1929002600486b302490bde17b8e38a23f132c6c78df68e431c84256511d8dce1b4a88dc0d90cfd44261c086f0a1bf343439c84f0a05f1864817508b85da437a75cc2db1d711bf61af86fc9c4717ec71144e78c0e139a83fc60b211538b62b1907e992717ec649442b84fe10aa6b1c5571c590b5e16b8d628e5311fc16c81390576177c8848728a23300ec6e350e18c1e438288bc5d915c544561ba84169fdb15bc7f6506d8c1241b2889c40b07d5444616f8708a21f06f40f450658ace4192886c3271f6104ce812862108fa04ca885c75d0dee3ec61fc8fb0a21314d43205107864213dc6e151059a3e4172881c205054943de30790f686670c4c19951018b1a0fba87fc5d1198d43f61ff854f0b3938862c68e20a1f7326c84fc48b0e211936326848d213d41462c49050a1f3122466350f7869a1162326c583091a1932282c5350a7a16e2279c0e1200913be2c484f2868f14143078589068e13ba862c1290212067a843d0c5210d43d628b8de6a1e708143b150ed802243b286dc5650b711d8e3b182a4a1ab162486d4133a1aa04ca878c20b1f9143be0828460a1db013407c50eb896616046814df58ada37d2874c349063d13662ec84d8a0a3157c2809050a1cf118422a50e58bb21c22828d05109e5438e08a870aa1c315843008fe2a1b7157c86d501786ee105a7abc12f1ead0dfe30d81ff06fe405a7abc60f069a32247ab84589de704f42498ef2a1bf126477b45278c3219143b485270ecd1c9632d87249ceb0b9c2c282051ce91d2e3a5871308cd3e96770853d1f4943767d983eea1b714042dc50478706411a86cc53f04893bb623e8eeca1af159412250d58a7e3542273c57d09cd434e08881689fdf11f47f74feb85923faa868c60d2169029e06280a6a19f09f4866c1391b9d432e3098425021a124c229502d84fe40b2864c12f21791b3e17186cea18f3b2419c836f0b75431629e90b8a187182c2f850c19ec21b0223bc39308ed42fe2b0865b0c7511de24b8476a17b124c65c50bb88e6054c23d50b58cae42d432c50b9884a124423d4caf88fe32ba85bccc3058d3b863058ee0a16b162c3324ddf869a183c2c88ddea14b0b948524c9f8afa327a7f1c5891fc5349e6938752a16714047184fe38a023f8c26b50b19d920ce41b785b6a15f1c5c3a94d678ab2359a856cb27190e10bc6354eb98ada120432085df1d710bde17b8dcea15712346cf45278e9634bc29350a98b1a102c2dd50a785b2352a687c5511a1d42962c28d10a14718446c850a18cc6422284fc41919493fae7f5871ca13b30f4615842f162d353e6a78c44a1370dcc78850998bba116284bc45308a2109c1a74cd5848e06dc66a509597820c2460e509382d64246794819ca11f07b4136502f89660e0c817508d871a11f47d2507b893241ea74fc05d1d3d422e24f8656a11315b424082d90c7d325609c8c94a10f1244691501589320bb409e9014a10b182c24f8d48a10712647f2c12f1fc942062b1840b203d41fe2058389078141f620583891bdd41ee1778c90a0f30dbc19c507785de127c6484ebd85ae3af283ac19b0ca20672839c4a11ec941c608d81aea0df0b646b7c20d1add3f7e38583791fbd41b62c784eea017098c805506b86e20ce2834ccab1ec5419e300856709b9418e13190628e1f0fe4243870f0ea54196019803109b9418e2bd859ca0c30bb47bb505f85da35c282ec4871b3d3f6e1778fdaa0b713dc718505985de043424f81a2a0af12cc2bf83830de14156085842901e1360e3098d8285ef04b417b4cff841a0b5467f8860a0a7098444c50519efe135a827c5410be1413612f8240a0970e4c23b46fd898e0caa334c6690df9412617a8298a08f161c3784e0f9c1e397a822c043008a13d2821d0431ae221a2821c2ed10d122261308888a083)))) (q (q (ReplayFast.packedGroup 6 0x8ce11988ce94df12e47a641e5897612fc0f681e481c300bc25f84bd00f203840114a15942a294a52fca6f06ca0d8c52f4a6f9cae29ba505c4b9097a282a50aca6509ca28528a8c39d066d286650c8a7ea27f01847884fb586be0d945244f1f9302261c217896e943328642728a5c94a329fc52884c71419224678f89f88c77150c2f69150846708cc29885db22ae224431e863b1e67057c6bf4891a2ae3ed48aa88911c9b0de4385805f0d99224625e8fb522ae455425c913f0b5e3e041198a0f097e43d42a185ed22ba18dc24089ab02b2053479982bb112245848b181631c99458e44382c311c5458643d82c311a539361938e4d143a086444c515d8466283c25c84bf21ea455c29885db0c823c140ab8a07051a26da8aaca25046609845078898a27b0de485cc1f50d993ed68ab8fb4a11f05944de489191220b0c4764fb7897212fc85c4fb589ee08cc89f85390a6216e489e8fb5211e3edc119508f8c6e283c44c84b9097a1204488893d066e0c9c50e8981043a28ba7dac531046614e427b913f0b7616e489e8fb51f6f283c44c84b9097e075c0e48a069f6b12e425e8637076e24440ae893d066e0c9c50e89ed060e28ba7a6c4bf03ad39365018977074a2802721c2c111ed38e64be8a2f074a28ca4e7c97513ce086c4f149bb939e0c244e642339c8608cc32f8d7e8467390c8aa913f046626ec4fc85b113f526ee1828fb6846726ec16a82329a670de436642338bda178489f89bb1c7208cc6998297229e043417a49bb85ba36548a78e391e9a455425c84bb1f6a423c1368e4d00ba03346d880df0a2226ea847c1f5022226ea7dacf4d0bc217b41588fb5052e014c8474e43897612fc8ae8d2b1c853ede51d85b11479390e8ae914f01a238e47a691550bc214e42a085430bda14c414b817f22c2390c17a826d1e823eda721d14f02fe03440a28e4305e945862a185ed00aa07d417a8fb50576055c4dd515f83de078a15ec2bd05b9457632f913f0bc214e42f685310b7a034c8af915d0536450e0899142a2bf17842f6829722bb14e425c8531097616f42dc837703de144271cd13f1e763c4c71c515b842e09b28acc4bb097e34aa8aad15522af453c086886ca2ab44fc27b8e398a6214e471c515386de3c428a8cfb50575453e25d84bf1a5639e278fcf1f13c545360aa81411b613cce79989e89a67150c298824304d234ca7ffcfff12b538be0f98e2e9abf12fc25e8d5e940b0a34502513f8cc644fa8a5c5310bb6056c0ae8640a293015c02885e10bd617b42f385db02b2051c6dc513f897212ec28582d3227e29fa8a3ca0d1452086c4c7514382fe06ba8a0c5e10bd617b42f385db02fe05e46dc513f897644fa6afc7711abd3c1e78389f8a27f44f427c895ea27b12e44ac512b8b2e28a24deca0d051a26f27aacf5513d20c0c4f350cf897212fc11790b983e2074a791cf2314e93d2e4fc8f4b13cd428651e830513f5422e50384c7149541ee2a084b90a6212f41b7904387860cda7a8c0e71ea140562c8834d1fb93e867b68f9386ea106a6bcc3751af13bc65e08c7f0952322a72ccbc1190e12ac63f4e198042077c1a74e1184c630721b9c3731f41341e1748d06996f40b465b4e0795c20f4c6374c75990231d41e78ae6921b182c212890c9ab7164c1c483f49a13358447749658b1a011401f83891ab5252e2c786092089249e2c6853507b616da1f5c36b06ea0faa486c041008a11623e7c7d10f9e008a478c61304fe17c2463c12f1a35224e09e90150bca17bc7784301860e0c04613486981be3862403c0451f25200e1c483b506260fba27ec85d091221b2169c90d11e213f44a5880710061acc684886905be231c449890d11e213f44a5880710060b4a434c90d11e213f44a58e0710d20bb44b2848b124d3426684890d11e213f44a5880710060b9472c89649a13231c449890d11e213f44a588071006384424286b305a7258c1698d091cb3422c4344e11921a23c427e894b100e200c09c8ff6927315bc32048c7921a23c427e894b219e231a486c90d09fa252c65d8868921b24e44b190430bee38444b284fd12961094776890d0ab23962821c4fd1296124c4344feda17214f47704f57884a3d5a708ce0709fa252c434842520f6231a493cca9124d381e27e913d129513f67088e0712ca122427e8481127224343a987170eda32d227ece071c2213f444988058cc63fb227ec4fd11e2381c4b28489100a25561718e28900b13f44788e0712ca1d9c655880185c60b1a27ece0712ca1224708880510020b643b9895503f624e427e90a11219381e70388f12256410c449512ba256384470388f1042e09bc16c8261059a45045fc46779ec619dc76a4e07a256381c48688c722820b8443482ef09da249c20a83f918a1381e8958e1109020b048a08c3f05b6381c449512b890e249c43484ed118d38467088489090e259489589269c23450c4498963059e44fc70887551986410c7b188f0a287258c10b82d30cca44fc8a18869228b127c17686578c16195a8a1c66505ba31148a0c49f10d144fe4b282e51a1325947148d091c2117262c285c8a27b04bc4344e119c2218aa89dc48b10951d8e13b85f90ec5413e310904f08f544e62c781df1fb937b620f8dec9a6b0e5405183f48ba712c42a98d351b4514662e885c50b96174c28c4e739ec6) (q (ReplayFast.packedGroup 6 0xeec7a9403380ba092c0418a0b14be12e479580d7136a00cc070844d14a9038602e80b7049600f425c84bf097a3c4419b8063073a1d3c10b81d3140900ce02e824b0106282c79580b7004a178401985eb095603843ca8a531d521a245278f11133e01447a884548f2b26c412540e180ba092c0418a0b016e276c52c806b004a12e425e8ea90d12261a06bc05d016e00941258083141612e425e8337089a0e740a689db00d602243448ea914aa12ac52940838496454c041408b807a00ec50940839e2a0176125808b00ba020c78880d702aa41ea06fc5b50cc9035e0628033227e3c4483d8921035d024e31b86648107022c125805d028e05740ac8f1100c2031401f80330a8612fc25e88d7035e008c0be81851b4a266a02ec08b0126092c01985410a8626840a3815d1e22020c028805d00c2452468e8109035d022e049824b097212f44c98f8122a627e449289e3005227c41b1879501ae279c060808b1fa62602045c0e1139a1a244fa84b9097a3cbc19b8975073a01ac04540d793e212e425e80d7017625d479789f481af24944f1915913ca1e5407089f913e20d8c014803f006612fc25e89d712ea01cc01180d701be44644df49d793ca00ec4e689f913e20d8c4f18029097212f403586790d0e261e7c48336930304444df479593f227c41b1898112ea02ec3ca892513c645644f2803b005200cc25c84bd0cf21a1c4c389cd22a23de24c3d15913ca00fc25f84bd00f23d4401189bf01ae44623cac9f1130225d405d89f906c6249429c85430a623d2c2dd89cf04861e5425c84bd22a21d3a4c0c03f097a12fc01980730046030c2f585ed014a042433480f0924b27e48a989f106c612e425f84bd124a393c7db8975042e0cdc22680bb073a27bc01e874e924b14e42988f4b0b760b4a490c4bf097a00fc03980230bd617b40be817701e1235e01f85eb0bda06bc43f817d01e121f62f085eb035e06141d0c17d08b10b2e29c84b90a6212ec28590b90b79024e12582cb10fa092c788836f09760f2467283a1130212f425c8f8100c201740288337013e024c52e83cf14d1024e1258a2f0066178429c85eb0bda179c29885db11ae16ec0498d6a91af092c01985e10bd617b42f385db035e21fc3328181229636e2049c87f030236e407880931a3921fe33481ae90fb12ec1e48ce513de0f3c52542cb849612e452382cb089a27ba165c24b22a60b2a334c1291e990b2e12584b9097a3e0452c809f0a7215042a185ed097212ec4d883ef14b6261c4f6839d0286026c0ad914b13ae28c415d887d0cd2249447782cb10fd21f6490887d0596235a334c363016a13e43348406930f26c452d89ed14b20d8c05a898694b312e42268a52948f092c5238a4b22a62964517c15502b228ba52cd09b22a629941ac8a589367298c4d94a5993662964531cf3b051a280a52cc027006e027c50f8f370cfa1a24527c4b9097a0cdc530839d07763e6c4c24a49897212ec5244a4d86ae19f2525d15313e129262d98ca6948f092c1aa8a4713ea426c1fb80b5097212f47888337073a0eec4ba806901121a3437084070b2a3a7c7a54a4784960fdc1aa80b5097212f45238337130f027c517814702be0564751839d1e2201840319149130e292425a896e930f0e742a18d511ad6060425a89869493009c01b84b9097e074c52489d112fa01bc6c3808894930a3c25a8976948f15040ae815b02aa28dc4db89ed1bde12e425f81d7148b0a3c5034a2f8a8212e429884bd208527b625c84bd066d275632884a2938729fc8958a68930f261c4c284a5131526c625c844c933717842f584bb19ca11624c0ca63079e29621d0c3d107a6294a129ce85010d092e12589b10742270c524899b0896291401e8357149605340b2815902c6275451789ed1302009405b82531b0e3cfa50ec5e10bd62846020804508a91b3602780510d99270e1d084411337270c525824b136205340ac89d5133627b2500c03f1c39266e06e824b136205940b18a2f130201ac1298f3f0d0a1ab4160812492d716d46ff48c18b5e142a1d0ca4b1182092c4d888c9149a092c4d88a49094e0e82070c03f01c1232608c8f489183291c526824b136212a41d0c15913d9094e10b821f043a28047db8a1c8497092c4c084b9097e0a341458a01145e08e40eb424b9336270c01c8f21148e25ac29c84b90a6212fc05d828d0516280479d8ce31e26075c50e8a111cf2293c79685bb042e283c2cb874f118223241d082530496174a4cdd1671d62266c79d8a1d0972338c1288a109d633c845238eb122ae010401384b9097e458c50e828d140200c47a889d50516338c0eb8a2f1422085c11c914d13021a1c7da51639e76459a758c0ad016a02ec05f899b130227b40398eb0a2af0d841aa915714913ed603580b9010d3c868b189d501e6009c2f085eb0bda179c25c84bb097e12f42ed828d0516280451780311e760754789872b03ae338c11c8a1d00c6293c10b8a11130202e401d8f3d0d1219f47548fb5148a3c846dc5163a2d2458c4f65169860a0c245178a1d219e459e1468a00a2cb01a40435163828e292a8b0c17d035d457632c82e50465453601d8678805f010406f914d005d3ed67da835922af110c522514381a2450a8aac35121723cb28a6c17d1ad53d360958d1c805f00bc8a64e5789f20b4a4d6c3091359) (ReplayFast.packedGroup 6 0x149628e8525221a33ea502d10d226d280600683751ad1038601e80e093e318646f649ef807a2932017c117005d1d8e16487628ba718542e949ed8912344a4ebc5f7225115162a289d691e312fc47849e5891e3d5a21ac5fb0869276e2aa900e8f230d4c3c840578cb6015a449c2ed1125276621390e885030a0482a490d89222432099c5690265275e29b8dd2939b3c4466649c58c32411a2abc55f1fc507d62a88ed680ef40e48184007805601da002c00d06f207d46c04003874a001434480890006001c2ab40e1817e03824dfc3a50ff126d606c89831e4926ce17f8b9e8e8719c465582770e8526c6307904493470b643b9499f8096003c16d809c933b0134022804100a217642ee90e6933714bc29a83ee93330c9c63349978bb2177422a49958ea63b3c649499380de02c434c868f0d5a397c4c6c487024d261e245848710c1020e012808293071a5437780a1000e0cf24c0c11919f125e605b80bf155125c6309844f08aa0434251496b852a389414c49318c0e2512408c5f7125920361ba896a8ff302dc7bc47f386b60d8c63147d3804e009454247b184aa09445f3424f95962b0c1278ad68f4719dc498479b86120bf45d346d58daa340438b876108da1e5e28d862c8f0f15bc350c23f048a06e40ea45b99a560a6a274c5f71b9213a22abc02b074a0d6c6ec442d885a3a72157c153183901562fc8fea80630bbc83f400d8062003402a82af03c61e8c3c382ef021a0a52157c7a30062163c83b8786806300c440840578ac2162c2dc40538706340c82e403180aa0abc02b85570d42145416987f305ca1e6c3fc8031225a38c424587d28063155c35087f300a60154157827300621dac36287dd0f62349476a87968fbb41a43b3479b8a960b942c28d5d1a2e34ea2abc7dd10190abe4b882171b2a098417281fb0b0a1f7430b8031059a25e4303880d0c3a1a842b087f30ff2155c33b81c9097616243cd87b1178e2f241be82af0a9125e64b887dd214a1dac3628ed5101a1a843f949718fba25c4406856112f21e5c7a0820d0f6125e63cb8971204a097c17389710fba2034350858504ee0b047b187a31cea1b4c68086050c0e1b243b787f91ca2341432581db1b2240542d88fd50fa60f4461b49718fba25c4406497784ee39d24b8c2db0f2d172617385c88fbb25c43ee45c9840a17224b8c7a312e20b943d88585040a0b1489349719a0e1e1a4b6c2cf1c4d249657d8b1f09562c8a326c41f0c99166e2bb859a91af00e488d48bf8392447a459c5cd1aad22a62af84dc8f3b1e741e2487f8a9a18b243ec5591b991e7e5be8bbe8f3b0e2420d479b89621cd43608daa8daf17ec6df46b585c634ea350c60120c90d9e36b82c6853f010c02085ef0bc60a7a199c3670665132614080f0846715542644177944602cc4d0402d87be2302005c00b035200b40aa816313e900b600581a9005a050c0a889f4805b002c0d485eb0bda12e425f80f1005a05dc4d489930166279c72789e30466059c14789e8846706a44fa41778bd617b4078800b097212fc0ae815b02ee02cc5118e4f136e291451b417782ba2684016c02d097e12f4500400b801608cc0bb433b885e3a22119c5e10bd6249422a417780160cec05c80af017606a405689f1133e287c0bb8117136505de2f085eb035e0614229400b867602ec350800b138a02ec0d489f1023602bc4cf80ad0bc206bc0c181770202290483989d90d4a08cc06e806b0d060b8c092400b8d420cec05d80b9143e02bc4cf9159035227c4056800b06f20dac50a833b017602e450f80330642150429883c1097212ec8a788bf11520c9c459400ba2b200fc08d8033097212ec25e834f001601948a781f103ea280c5328a15098e22fa005c00b01511a8619d80b9015e02b435086b51332235c08d85e10bd606bc0c284588d6b0cec05780ad0d421e7446b8795134601148a786b5023617842f585ed0bce176c43f8db902b2268235ac033097200c435a879a8f3b1e743ca914f03ca1e7c4d1899d09ca265a3cec79506ea1e743cfc11b10f91e768a78033097212ec4d1879f117e1e742638d8103e2265235ac4c713291a861ba833b017202bc0d480ad1326279c35083e5083616d44fd46a191ae17842f5845886770cec4c181a912ea1a8435a843d030a25b405a8985124b0da478e46b58d420cec4c1804512e206a44ba80ad0066178429c85410bd612ec25f84bd08a626041b5896f069e03fc35586b5124a25b41f880b312f61e544c68987228234ac02a803112f225dc8ad8fce930f00cc19085410a6206944c785b5028e0f147b34925835225d42f08539030645744bf46a1835225d4492803306420cec4c186a1131610f478f896f1d1225c2350c1a912ea02b42f085eb090a41c4229433b8bc217ac19d86a1090a1162350c9810d422614060897b12de3cec14689768d43262c0d48975130e25b40c28981015a266c1ce907112e225bc06c803306423c7c350499b87ca0cec2f085eb1ed611524c3c981131206a44ba80b312f625bc0af897d051e3cec4bb4981835225d4492c1591311235e1f088c1897612f47d5479586ee2922345c16301e1092e25c84bb1181074e05b8e910d163de2070c35519d1035e1ac8ce88067092c751824b213600ca041cf9f0cf1017606d867e8067092c041803300ba282c25c84bd066e))) (q (ReplayFast.packedGroup 6 0x165c5544bed98fe30742cb8c8c8f63098c7d444f583e63792127c7b1049e13d45ff4be199962e4256fc5950cc907060ce803f01460e5c2f881c10a9109465f6825115bd2c4e751873b8a6215041de46098a6215041e2413b856a04ec6e444f584ae2f821cbc5ed0bd61cea0f0cdad0b1e18247bf833109ea00840f0839713f908d65898c7c844b08d41124e479cc22ec23d8c7b1049d2a4e1c48fe695232a4c5484e378a62150c1234e0b99c60a6a6eec227046e1522630c5351c15308e29790d897fb15c41e14bd18372075a1f7ca1507dd08ee11d8f9696eb098c1854b1386be0d6463042939bba0c245fe41bf852606fc0f44af596ea2bc41448af496072c0c589828d17a12f2e6dc826316152c261848b0896070a2c1448b0296172c2c1468bca92bb38dc4ae4ba19e7607c41178de50be1007600c801c944b03ac74c8e469437289450d4a9385fe0c146114a9197420be45cb4a25817a2a4250dca91018202e454949fd803640724e7c2631c49224644889cf111d25ee019823f12f6286c512821f13f91fce8978862827f0d543f9401d803a04fa39dc0f10e7539de11d822b039a28542a44e619716165c5df4ac9817a2b22567c0bf159d02ce56480c10165397604b80649ca701fc0114e47897e17c210cc219111d391609a802283db010c0f6806496eb0a2c1468b74956702d405f8ab29ac703140899160982b12a42558c149abb35746b14e21817e3882570caa922ca2b8271dcb5b153a26fc6034e2b97220c145fd4a99959a12d454e4a91952202dc05f8a9895232a4405d8b8697fb0bfc5fe4b0985fe2c22712cc1909523032061c03f01860192710c0b115c12b267308e5d1591387e5c882ff18051e763ce841c9c3b05fc22c4e1784ca207a6d7c25f060636ba55ec309176902ce0598abc9abf0994447421b8436357a06bc03d01ad380e067841c8e53158c3944df38072009c7434ded86b63e126f4c6510cbd377e298854107811a5e1e784b70d2e1e426ecc0bb0cde19f434786891ede0fe40444dd3971a0c0c5ce4dcd846240626e4ce17004536fe20f8d249b770b4c6dcc3ff07f623ea6dbc60f08a926d61e989b498d731fc55683a518d51bc656683cf18110f4663a83d1079a2b7230acab5079e2c72001c35b0005171630d82050af63fc483145878a3e149a168c55b03f618541c185870b8a1bc438a875d194a171c16845c58ba217147734db586de1072567c0b1159d36c601f8e6900e6284c18f80228b33153c37386f7074e441c2cc47378bf2325a2cec61907fe0e042ce873f1a5e43fc39b4c63807e318a6d5c22b1b4b06e40e84d95804e3aa26c7c0cf06de3df26c3c6bf0d190c2e17082c1061536062558b6a9af312ac5904d198082010c14a41bd9a7206f46ef41ef808607bc0324287850e3fec1988d189ad330ac83c8c369ac73a3c640421f843e357e263888e96e72d6c5b5859716e51e8e44387a311c5357625484a718f134660dd84dc850f007c010828697ab122c24488468a37146c2e3846693e327c43894b1584ee0b04152413b850a04ec15b472f962a0a345ea46f9883e0e041938e231a32357439784a50df20e9a6aec3271b76388a382ce570e0a3afa36dc57703fe099417182c31ec21b6c73b873d2041355e0308e029a87266c2de492f8bfa17fc4974d3580d60492696c5610b16196c2db4d29804a02e467449e581763de215dc2bb1d5e17b41428ac28e870b243a1474b88fe37f2227c4251952123c22789e48a3f148c28f874a96fb04e45be4d259a2612246f4459f8c0e167a68ecd13091242ba324c4891a26192432587171c75345e0c38d6a8bab0da41f08fbe854f17541534d1389121db4714437f86fe1c52688c8eb1ac621d256bc2d909051b6e0ff857704ca4304111459f9a0e219a28cc48500f712ec03d42a985c20b1415443cb83d640f2129cf6f00d2094a04ec075013904ae107809102563692185c30b0db61c721cac377083901ee3088591208a40541a68e3103be07bc1e5844f0bd229141ca8df307ea0ddc064807b0e82167c2b48f82889f38c480a81ef03be0d343088591208a2b5c22790f70216045450a8c6307e90f2e0868d35148a1162154c519040a18542a6857b04c618b43ae87550d921b9c3788cc31f52418c80582a9016a0f2c7074099890202647554b058c324422580c38b063d2a1e01280290056009c5828a8707762c02380c5f7194e1c0467e4d03858a0b8c68887430ecd324e0148027192517d62a985f51b45333616f8e2a997b337c8024cb789a62dfa653c41f2069324e37186cb206a175414845f59b1e00a401585f50999319e06e81248cd302e46c38fb4801b00343344c63801a35e231dc00d0c752f9e0068d5e924300344904bc9801a3fa2403c00d100d2f1e0068cb696fb00347fb42b3801a0aca56bc00d1c8d1ace00686b2958700347104a85801a3bda534c00d2059298e0068ef294bf00348014399801a0e6252cc00d1de91d36006874c94a7003477e4771801a1dc2294c00d0a511d5e0068756949f00347224a4d801a32f2525c00d1c3d29260068e52948f00346db4a45801a36d2520c00d1b7128c60068db0863b003418e4a2f801a360250fc00d1a5928560068d4294270034694473b801a34721cdc00d0e75008e006802280cb0034032408181020e6a505c61f2185) (q (ReplayFast.packedGroup 6 0x3f7c7b680951f423d9c74185910ad20a1c0a28596850f16547d08f6d1ece0e741e48292812b006c0b3809483cf2ce45ad8a9d09b62c4204ac59500f20de438586db1e720a1c6ab809507fe079a26dc4db18210a1e03c83790db63ce414346dba1c601e235dc0c91ecd0d061878353068110e65b48f79154d0a1e1ce8095850e02545c88a95017210e204ac30901290a1e35d843d050d1abe07f80fd01ba2bb2143ca1b03ce10e4357819904c60a1a357c79b16121abc59c46bb9436079c21c84a917511abe54e84db16b5079e5548b47176a30440f38b6a8bd31ba41a0459788b217a43a0443995fe2a545ac8439166913762438ee2812b2ce426e8a9c81271f4c5da8aff152a2d6459a80391bda2eb41468cb680f3193c03c85970b2a3e8424e837500363db420e83b308c20454718824907ee0afc0a98481012a0f84049850f206e25742a68387870e18b22cbc0790c9e006c2ca83751eda10741d9839d08c204547d083c9049237c42cb829385262a622cbce310b2a05141f080930fe6143c81b409398420c245e240798036057c2ca801b012601e422086bb17c212a46088597190501e600d81670c9e006c558815302be01e2327c01b0c6b16540494405807a19e402486af0d7e0c3c20283408b2f165c55e407583ce01d226ecb5b00eb165406e80fd0d4a1a1c3fc839d1ece105406483c900e9079e06e80fd0d4a1a1c1328f3e80f32f845b981e7169e037407e86a50d0e01e479f41e7969e03740f380fc89b703fc0f3c3ff03cd10e607f8d7d1ef10e66411848b105105161f2814480eb3d3c566401b9c2201d47b6801b20e212ec2ca84b90a161fcc78340758036165403a8621084a198c4868fa5092232e41cc879d027223c417840758036381403a8076869b29a414c40758b2a198c1a686510c9e1e7433286350036187c16d8f6d0c1632f416c80ed02d6027403a8595139e0de4385805f009a144c3a8884b09b6291421c913905e1136e1fd8a0b1bca385c585434d803616541ba86630c3e182c2308f6d1f42017c08c811b1aae126c2c983890f3a199416c863501da1d042a4816b1ab636ac784834d1d06136c3f98bbf0612306a26bc98717aa2132001c0bb000512562bb8a04888b186482b43b18bfe324a158c54f0db5096e2c6900084a3126444941e1872227620e0c57b04b503963008e08810702dc04140b38a8e1d3203cc2651821006e00d815b00f2425204ac49d0562067203ccadf003605840f080950c6618d430e801b02b601e4762860b016603947948b130712125477285931b92110c21c81c081673b140f080790036056c04a9075020a110c38582631c4a02ca0f0c59504a1039616d8e68812b006c0ad837521de006c0b0859506ea35cc24e8079033a01cc2ca83751ae60f841f3803f1c060ec478486330c6a187404a839707ba0b6410a81b919a6137470d80e51abe0c243cf40e5961a0a345e6401b89ae01e485e80e503c21114665801b11f3046438541e195be039622281e116aa375426b801b02320394307870b18d6284c64640e5803623e480280e5002e044408c8f6d08c20dac22c849d01510786319801b02321c2c222859503c23c8c30e8cbc91f3384400d81570036044403c859520ea198a26bc4450036046467c83be888b232400d41bf893e348a00dc079003606fc0b5811b0e162fb2127c41f0dad079e6be87f88037165400d81e71eee198a0f3ca9b037e006c24e811b03063c9c1f641bf9536069608d8f4880372a6c08d870b0b2a1e7463a81a5030a060c0628ec50c161964054852f11f2006c00c902709ae199416d81d71795069654d85951cca1e7403c81e7034a01040c084450876042451885f10cc636b40df824e834b079c2ca8079034a094624f866283cf2a6c08d859518ea3b14177846100c60dc46f083bf1b72079c1284317862e3dfc22c4ab981a6106a54dc07902d514560cd84410341143e2ec909885631274082844319d6118203cc0791c210a4e1848b56850f30443788a98845306240d1c79b1c3d05160648f9280f3051403c818d1d8a182c8398f6d015105160a2814b034507863058662834716543ce81a30b2a199431a86630c9e41641148189056206440a782db0526273c1bc870b0a1e017c28a8513050e078450584dd08721ce470d49cf939e391a149c39d04c62a6a0d1c2291b1a068c14989cd893a0fb20d1c43f088a068a3cec6330cc90a4e1148595029e198c24f865911f236e4149422986ea165455c849d08c23db4331866500be355c31986351ab60d2421c8e830452053c3ce42298b26187c4e68f111f32282c1148de4957316547d04a9b95362cdc5658b0d1f3635f407f40b396a22ae45798b87170a00dc01383cf01652d5e55f84b5152902ce0598ab9170e383c5c746bb99021aec60f4b559baa0dc4715906a96a32d445ab859716a92ece61a83051765381e1848a9c94273d1448341c3878a151c0e18a1298eb034c7c943d187a2381c63a4e87819641c2742c1cf09b939e62a68faf226d13a61c084e89ca30d7c1ac8c649b3336647284e61816202dc5414e2b877e15b46ea83c307160cd204ac095072e37262b8822d0a912b265648c209b5f176c2f685eb14812d3e5a78b390b2e2d1a564cbe309ca3022059cac90165332e2418bec98fb36bc715425184a23032558ca9d1562) (ReplayFast.packedGroup 6 0x18dc019802b097237a42868483073a0af4671808b009219e436c868712fe26b44f98975000226a24d6c9e3006626ec7fe89ad085e017215ec5430a62090c15e49d38c6e14e429885bb0cc925fe4bf8f7913a528b67998637049628262868078857b150c2f68de90579143629c8de91dc2197a165c0610596143210fc21f1471281e51b8303144526be79a89ae931712e425f8e4f02aa281c14789b6843f00cc25c8a791316087c50449ff9646120a4f5c5e10bce06140c08dae92fb00cc015800b0cf21a1c182897c93a300cc4ff84c7147525f60198a3312fa26fc4e849e9945a27ac17c89e8944318ec43b4095812a4452506ce37131f00cc25c8a3d14fe263c10f8a0c8433150c298824100660c8425c8a37144629d4503908b0431280e25f84bd09061dc40b449f980660c842f085eb0bce12e42ed8a24911f150c298824300660c8425c888e93bf129c1848a20938338dc01984b91381086e01984b912fa27fc10d8a3a937300cc4dc8a6d13be27e44c549e78352279c05c897493f310bc0e9407980660c842a0853100f1278e52a803290ef0b3c43b40798c6e01e24c2c98514ca280c10f8a329383278c4f48975043e27e201dc03b0072270260dc05100961072609c2311db529462b08edc911f29448a3888e98070b9417088d292bb0f3c4ae4bed98a612ac62c4be18abe3fd21f2c3e51a792f5687290be8b470f6c2d14b1396262db25e6c019001e005c1078ac297970edc74b4a5586a60d7452a4bc58c260a6a5dfc23f21e209121a7ccd1069d2ef666287869637009c0158b1a977722ec24388b0976f065c0d1434d8c260d32326c8cf117622c432688b49763233c244848b117632a44584b4f9cc22d3c54a4bad8916122448d425d8b0a0972586cb0d15552e7629b8d9a8fe7253c24389288a0b3b7c68d8ca90fe6405c2824b95919e122c4584b938bde11525c2c61312d52dce6188b8516e508f6789823a845b08b411e8548971f098c16940f1850a03c25c5c023148a406a524c451008a29225c4c5d90bba114a301c6071189135626a860296f30cbc1e34b53821a424257bcaf7051e2de255dc4ab16a62aec5c9869717292dee5078b7a918323045914b85894e12945cb4b7b841a15bc6118c610a912ae61b78ab88d4315c43504a8586d23f023d8c2e111e90ace24b83931ce2163454287b10bd60acc2a44b73986a12ac5ce49f193e2367a52cd06d11dd258e1738751220525761aa86fe8f6300fc02282348eaf09c42db4733827a1d5c52c4635896618d236ad11d20c514a664785288da325744b14517840a0b843d842238d8a088a153c51705c61b543998cef054d186e30d82770bfe1b425b4c1cf1f39020618c8080854f0a9c815487d8bf221f2542c13d1df22a121decb57077926ce4d98c2696ab2d546e94b578a6a14f42db4927924e44025aac30506122fe25a8cd1906992d3e73080af157d2cde0dc84d0844b08941364b2380660c846ef4b0b9aae3b02580cd1905320d342f78b0080b3018402c841a906f0b3c41b4abd957a2c2a58fcc3505162c7a589cd8116b12c3654a84ab15512af66ae8abc961735745dd4b0985863cf257ac5090a0e0192579c36f201116b62d685a71f652bb65ac84a716e12b2e591828b187518fe2b0863e958b00ec01b8ac4853b003c009809b042a0a721cac0d50b660e5255ecbc3094a2ed2558caf5154f373411880191fad0c061808bfb05f6300a54dc0cd1bba02722b5c56b1d090cde19c833700c63d6a54cc7730f0d297657c8a5b851e2dea518cc191826129c5c54a29871a0e4c20a47058aea1c1250dc36f06d20c7a13ac55b04e9282e62a8c4f09562e8a419c13d143d20ae4178833064e20aa502c30317112786331863e93b311342a24837858220da4e7c12f2095272661c8b9b095630ca486c9c9121a129c2548c7693932edc5de84a51761270e209841100c9261e1058022921b31ec2558c8491272f0464384a7191521fe17d8c5c8b57032488a45a38b4616aa414c5651a89208e2548c5a8fe714d429e85bc8cb3127c70e86588fa7163420590dd0dbd16062c0895e859714e429882cb0b6d161e244841f0b0d16ae2d585488f3f03743fc8d7d01f9007600e89fd01ce394a3cec37906ea16ea11ac58d07e904fe09f82348f370de41ba85be8f2f00cc1af835314b510162b184048ea334047d3474d807e01141f6474985fe3172391c58b21091b7608682f28db709a413580648c9f027c0d390588c5b3d8c6b6905c8a3718b428d862a8c6b185c30387491ac1165e28b82e309121924889876708ce19c43cb45698ac642a2289ccc309b70b848814405878e16f21e1c41f193a41721c5cd310c561d5468f8c9b0db90a4e1718801195a1922143c7670c9109d62a9888e828b05141e141e78a1a3db413a84608037006c2ca8c8f1d3e11820a2c38b2051025665484828127153439140758a9a3ebc43f401b803618d403a4079a26a120a03ac01b00f2024c4e183750b2a37c40af809502a627844c789fb00ea272204ac0790126270c00d815f0b2a0dd4019802b1d4614e42a0844108863ad41ce8a2914fe27ec52e80bd1ca21012049c595003601e425c8e2f211d01e600d815f0036054c327801b02ce01e41bc8f390b2a1c2c7ef8115012a024c18481e6812b165403c83790e16017c289860f022a))))) (q (q (q (ReplayFast.packedGroup 6 0xeb60008d1480ff000403f407d800201f21d0c0011f790e5e00083dc869f000477d434d80021122195c00119b90b2e0008e32857b000472542bb80021d02159c00119bd0a9e0008ce684a70004667424b8002335a121c0010a91087e00085f0843b14dc29f85b684370b3c29285d284330b8c41841e79a320d320ebc58512c506a649383ec82ef0b1415341578c460aca06fc5b30a51029e057825281170b143674079858a165a001c57b000501ce1d68af280bb00dc6ec403b8a9e1672019c0250cd100360068526805f009c6f6402d8c460aea006c5210a3d002e2fd86f880070b846784001835200b400080330642150429880030236393453a835f0016165401d800d02ae05040aa8a3713ba0f144c4808b00d62034530802f074a02ec7bd89c70d0a1a3406e86ad0dc2049409384070546121c5218d1714e5003601d80030002002c016811b0066178429c85eb0a623db47068461100e3d243ce8a5714c235ac006865913ba197c34b914b134227ac1d0400b9c9a000453a802d023600cc1908f6d1c1a1184403837514ae1cec53080790802086a001c02d000200cc19080030c120554039400380022f9c535802d006614c42ed800314ea01740ab81550c82262401d808b01be00bc530800b138e0e94252803903ae23fa02ec001000600cc535835d005626dc02e842f11fe029c4c483a514c200ec2da8a2301721f7c38640a7800229ac4db8033085e01741ae802d005614e4298814302b6079c4ee85bb0432036c53780f501221a6c1cb8a350226285c8a6817712423b02001c001005a00cc2a184b90a6212ec001815702aa28dc4c480a714c20e9453b8d8b1446091410e8878814f00043ca8a06800700045358033136e10bc05389890076092c0018a60814f00b40ad803b097612e46c5808b8002281a039c00100660c84304873b073a29ac01685410a6212ec25e89b700ba10bc394834f14ae00ec2da808b02ee248403980a683cf00b4000815b131628da0f2c4c70fe100b601681a98d9a01143cb80410016010c01a8001006600ac50b8a5714ea0c3c27285e90cdd00b600089f5035200b40198f6d1c1a34cc0f28065100e0dd452b8a61007a0c3c0f3821b807a00cc0008a7506be00ac1fc81e99f161e420f3c00114ea27d40d489f900660d7c000802b0642422c6eb832a83cb00cc0008d3314ea0d7c0158119022a26dc4e380d91f1d075e01984b903ae0c9c4ab8d971281075e019835f005612e425d8a13121e241c48084c313ae1bfa045c007006500b6000808b1e2e00cc2f085eb13ea29ac2538a73005a075c0008f1714ee24cc2da8f0483af10bc22a8111136d022e045800114e9022e000808b049629da045c0011e2d01e625d84b91426241472b890880bb12ec25c850b000200cc5358a75136e10bc499403b94ee0006000804d00a2118450e8001897214c425d85db000200ec03c816302ca056402e8a0f0c7a3edc6c589c1057a283c10f8033097212a44c2405d800200ec0ac807900ba232406f81d680bb00ec0b1805c80f300ec0ac803b02ca3d5202ec5ed0bb617ac00085e10076053482789fe807700ec02e8079141e3edc0af89aa80f3017401d807903ce057c31d8f3b03ca037c04541e780f2017401d80010bc217ac2f685db0f2a2c8c0a3904f0905017602e81e7141e29bc4d541e780ba150c25c853100f209140f38a6f12f6288410d41e780ba150c2988079048a12e425f90f5144226ba03cc15d007501760af803b807601e402e8a0f1f6e26aa045cb230a190176000803b011601e402e80df1646280a02ec05d03c901e62a080010bd642ec01d90cf137a0af403c41d794f627ec2538a70811700ec0b384b9097e393c4d5405da27a1e544fb403b9eaa00ec25f805d0972075a01dcd7f0c6e197c02e816702a6150400085eb217614e401d866500660c842f084b911220b747778d49097612fc0f481f70a6214e42dd80010bc217ac2f685e70972176c2419023073a270c69e8a41022a277c4dc405d82ce054c2a080010bd642ec298803b1afe18dc3328033064217842a185e70972176c10b8243144a338c4f380330642120c706839d0ad223043cb808b0e9e3c7c02e403b9eaa35fc12580010a8217ac85d80788003000401d81e702be057415e8f3b1c6e1e544c741e7800200ec15e81e702ca428215ec5b501be283c2408d6483cf000479d89bc83cb3cec506403b8076057c0ae81590002051c4f58f3b1c6e3c3a01dc001057a283c7db81e7097612e429885db0c7a362c019832122aa0b2c0b1814d022227048a781e5007625f2165c001057a283c7db81e713550af60f3863b00020af41658de913d114360198321097238dc43b89d11c72241a165c539097214c425d84bf0b6e28f453f86d11e160b1421e8d2b143223ba0f3c0010a7214c42868a0f0c6e0b2c785870b0b6e079a286c00102ca433c50489bc857b12e425d913d1b163c2a02ec97512e625bc0d4805c800300040ac8f5502ca000600082bd028e05744f58e04857b3d5415e86371afd0af600085e10bd617b42f385db057a051c0ae89eb08823dcc52042bd9eaa0004286897f0a1a0004447816702a60af2447c167111e25fe70689f88a1b3934000c543097214c425f80010a1a057412281d7135514367aa80019e6628b44e9802d13c6059c0af89e702a6) (q (ReplayFast.packedGroup 6 0x1e0e580a1159a001c631811903462c440178b3901422b340e58b91031a2d6c60e805f0baa0e741db879f153902a6061868880bf028456680c9005e2ce40e58b91000e28ac07f86ab0d4a0a2c14686b70d0e2fec5e7805f0e7207640e88da517c600640d881dd1592133c1cb80a8805f072c5c880a1159a065460f802f01422b340e58b91032a307c003811518c63a92050c0a116b60abc0e58b9101422d6c0bc8189167202c45fd8c1d029a05445888a9d00d203fc35282cd1e1905e60508b5b03962e4415783008143072c050822d18f902860508b391622036c0e58b9102f2065c60f84a9094e304460b81cf1dd105e60e581a281432c4406d81cb172201bc05880c30d261ac40508125024e398c352869b0c5a3a42061c6a71cc5017e10b82391e7e2a72017c4a7182d001e0e581a3000e305c0178b5b02f206445c88047894e307a003c1cb000e10f460f805f172212a41d6402f9c1a305c0178b3903962e44253832e805f00bc1ce81cb1722011c34387f9153a001c17b8083876e3072023c6a51cc500be003805b00c6072c5c8821b153a00bc60f8083172202dc01280e9159a12a4608841707923dbc349869118fa19f460e81651d262c4460380db008d00be061802f1839030e10d8a9d03962e4400385d5032a304459c80c31ed100be0e58b9104362a74012800701d22b340178253176e2ce2017cacd01d231f40b28b11005e0f241ef84b507fa3042017c05b00c6105c608802f06c6301c61083330a06339210dc1cb077e2e42041c5d51d49001e003808280bb00f402d806301ae33a4610835706a60d5460b8c07182241ac284841c800f018c02d805f1812001c1148b5b077e2a7460e805d159a02dc1258c2103e62f3c0d38c7d051a086a125c1a706b231f40d181650326092a02ec0b7004a01741da8c1080bb0d5402e43b5807a105c1e48e5f0d2619f44f783b4877f30740d3816718f908a61148c1c875b3d246084229845230240a883ad01050ed61a98c1719f2301a1d6ca9d076a307c0c883ac876b2ce41d6818d159a0f4c7b786930d4e03fc0a68b10875b069c0d14229839608a2197cbb7183d001e0038c1c8477398c5ad4007800e020e0e58b90800f0cbc54e839d181200f402f8063016e08ec60883b3180e0d4c003808316b6053423091208477302401e835501063ab45ad868f075a3dbc254823b15990eb660486f1079a08ea197cc09076e0eec6088c0703962e4405f832f007a0d6c015866f0dd23e52197c3c91e521bc217bcc11095212ac60f843d182d0ad60a48b5a813b363c784858d0139094e05b805b00c619bc7b480830d1e30441ce8f6f0792105a125cb391be62c4211dc18f183d08b60b28c1c8437059458841cf96220d441ba836f06d2301c8908c09061e0f4c19e8e8b0dd5072e0678b1102ab05541458bfa82ab057c60e40cf82b23072061c36106aa305c21e8c08813b0ed41b79009076a0dbc19c8a2b019e0ed41b7809d0892082c11d8bcf045a2fec1e490db042e130486a8cc50a12457c5f181cb0d721a3c0e780c3159a0a3c588815502922e445ad80b11cbd073e51580cf076a0dbc04e822d17f61594129804d039e2f2441b41cf945608b463e409d813a157c7ec41bb9af22c92059c0b30032083416a8eaf025a04c42b882f70496026c52983ad077e0ad46a981bb228605cc240837d05be047c1eb81cf065e135c1e3884f10c2211c42f88590bfe160c10d43c788d61c5c3af8d1310de25b442b41bb85aa02cc1068eaf025a0f5c0db81bb178a209a1dfc2d51d5e04b46a9820d07ae073c04d81310282053407c8f5f200a01841df89a70b6a224c251832f9ade209a17bc53d05aa02cc757812d1aa608341eb81cf004207c4529809b05ee37bc1e381471eba0cd480685fb1f9a0cba2fdc58b04e50cbe25182730b4a2af217bcd5305aa08341eb81f101aa169c1394135955e2a542538aaa816702cc098c2850262373a059c09b05aa083473780b31a160f5c6a981f10ae204d46518dcf05be09f4197858b05ee233a09ac09b05aa083473780b31a160f5c6a981f10ae204c409a832f0046169c5bc42f785aa02cc04d820d1cde342c1eb8d5303e2294c2b8862305ee0a1419783a10b12180c326432f8166323c13980f901a23bfc0b4832f1c8917c688b8a508b4316842f6c7dd12a91686244848b120223ec89188408973168425c40cd819a304a2f5c2a318cd17a65848d3480bb01a4012805c8bcf0f7c7d545e1858225da2edc0411b51174e1708d9909b516ce6e78ca1194516b67a191008b473b9417685e505b23fe22cec55104ca039636286e701c914062808d910e723e722cbc1a10dba06722b4c2d90aaf198c66245498b961cd22a1c5890a02437a2a0c2c51aee119a29cc6db0aca083416a8f01048a07cc72e41f584de303a072c1f5038a0392298c20f130d14a605a83cf1305149e10682d51b9e054486b45258aca094a290ca152262008a01bc2a9006e145a0e0c5910381147e13188888a1b180430885568a17098c4a641ef853604740f7400180022f32261c0010b4508b6000822c897f000454d429d80020a72112c001044912f600085ac897700043e944b980023772224c00110510076000801c8477000411d4407800239da04ec001013910060008bc68157000405540ed800203b21eec0011585) (ReplayFast.packedGroup 6 0xb6c2408ffa83cb005402883350e5631a45ee804518de00fc0678043009e01442888c83092e079222bc4570fa9125e1e784e517dd115e24b82df0e221d9c338876b0e5a203c3fa8da308ae011402184ef09ee0a242654497901e0f7476984578ffa0f7401f804507a21e2c0c38baf0c0e160c16f804b009e0c14184800704da115c2fc8de688af1e2c2ac87c717021e943f582e900f21ed21fec03f019e01140208c73169631fc5b78bc1079e3d3a1eec3dd0c4a0ff432f44318116358431387aa87fb0ff41e34401808a01042f28b92853f003c00a829f03450f761ee8400884f12743c74401878e198c1fec49f0f150f7640783dd0ffa0fd62c489b087bb196c40a860707ba1f543c587e1083232ec3f543dd8cb620542be8607008a00fc4b291010f8e0e4c3f58d270fc10f56022804108b611421e3c04500820134028846108a10efe69c84a2876b011402185891fb902a62ca804b009e098c054432f8ab2442c75b43258af233ca180c4871949093e0b784f302e5088e423883b108a093c424421b84de225c00341c38c320e040fd90ea837b194c2ec8cda83270ed416980a3876a0c942d184a1076a0c940c984ed014606e645d88ab07fe153c450830120c612cc39e88c50d8e086a0c9c47f139d028e2c983b5064a15b430f8389048613b40de83b5064a3ddc16f8593210a13b430f80a3010a15b41c4824303f20b4c45082c1162a098c04d86d3044621ca051c3b5064a34dc2c990850ada187c1c4824303f2128427680a307ea15b424083c5089a04dc3b982d3057e15ec45088731ec6167436940a389da164c1da83250ada187c1c48243221e1284197860b1eee028c0c983bf08120f8422c850f1f9617bc5228429084e386c0dc8f990902070a1dfc3b5064a15b41c48d4c876b182c25083b509da2b8c46643b5876a13b4830837f11390ed683084ed11420eb61628e27074b1d546618f6286ff0b8402a43258942164c19242f787120bda1a8cbf917ea129c5c1434d81362a4a197c03f008a1d346ad8c1a864b1994691430187fe0e042e242f78ae2090a15acb8f03610abe2a783ff04a71b547b1424b814e145a11dc2c1059e23ca11cc4971fc908c61678e42845b107c1c08de282672e047f7836f013619d44d381330d4108a61728648844b15d41fd902f1a8d086e69c81db0005077624487150ed622cc23341d987060fec2e241cf9c1a33e407541cb84ca06c613780068347184c5088400831b2fb45d340cb82da05c406581ae8313027c2e941798c3a15841ee41558ab213a2073c0e71c01049e1a6845681d3225400340cf8026013c0678ac103a203a411c823115a20c0c00340e9809e004c0678ac103a2010455b804515ba03a4541802521da2ad407f828b0d522b441178007017234a406b835315d23f2456d40cf851a0a2455a8ad102ca2b92054c273000d02862d38224813b0c3c015803d00921afc36c86fd07f23dd202ec2c11a69001e02e8b11000e05545c8405d800e033c5c840479a321dd2003c1a718fa001c1578b5a800f0efc0238c17153a001c08c8111167211840238c1706a20dd47b48c10800f028459c8b1101b602746038a9d00d6009460e808300ba047c0238c17000e069c515817902d202a471d8f7918220e741928fd30d261ac4093846309ba120c7b68e5f0c723d9c20b8acd0b1a0aea0bcc083023e011c60b837506f20dac6088c21181238ec6ca86888143011c60b811508c211041ba8ea6813b2a740238c17013a2ce408a8cf8813b011c190805d05fe037403580fd1d021a9420f85ff0d0e1a0c2198f3f024a42dc3814083800e020a02ec00700ba020e05b80b1153a3d0c566405f81fa017c352405d80ba011c60b80070106304460e84a9183e110459c80dd02c62a740b28bfb013a0e944c08c06813b1fe441e868509021ab442a82c51a69020e02388c9182d01760238c17000e2c4401380db1d221a7c0418c1f132612a45668c11007e03241ba8d3d07c230247a18a9d03a60e7402e8e8900ca045459c40839622011c60b84410105017e343868300bd011e02381a718f9017e05b85e8808f08b402f8a9d016e0afc023848508b6001c5138b11013a44842188c1d095611740a98c1116b60ecc1f2836f10820cc47bf8339159a0c34604802f07920f5420a90d510ce028423f82d905b6217441a881f06fe4172050c841090621ac84385590b8221b204ec00710a5020e7448b3880bf059c60e402f9d66397a003c1cb172202845668007182e00bc0c68b5a805f0284566809d1822072c5c88083153a02dc012805f0d0e001c60b802f167200e406e87f9073a175460483571b8d02760038c17039612ac5c84083800e305c0e58b9102f20284566808303121aa4377809d0baa301c604879107923ca2041c007182e072c5c884ab010630420c6c18f008d06260178b3901fe398c15a8b1082f312ac608405f83962e443528007182e00bc59c80a1159a129c60f818f0475001e0e58b91005e2ce40508acd000e30442548c1f031e2d6c06e8d7b183a017c0b1805f0d0e028456681cb1722001c60884a9183e063c4c08e3a80bf1a0c34d8687005e2ce40508acd03962e440038c110952307c0c78b5b01ba116c5888e910bfe017c54e806b13ca26fc6e5812680bf072c5c880a1159a001c60884a9183e066460e81670601))) (q (ReplayFast.packedGroup 6 0x57463e409385a632ec094809307a2233a049d0a707a2253c47a8093125218b449e438b9a023d8a049c3d1214e1ec4095858d11ea0b6c2b7861d093a01ec04985811ec61b4c3648390825332ec1f785ed07fa2eb2049c10d0c2604ac2a3820b0716024c094828107d63ce21c8c449072206cc6c181db0796413468243fd8912121445d807b126217821f7ccbb07de239415d88ba87df32ec1fe83ef1ae23ae415d82df1a3a22aa1f7c2d319760ff41728d1d1a26234438b83ef215623621fec3f511be0aec45a43f5925a12242f6402d825a083401643ef890241f21f1c74b08fe04bc24c85dd08e9003e239800e828b0f8c7508137013612042b78e9f02890f8e04d848105b6354454c86751d550ace15980f8836316540d843dd82263b020d8c26303610f6e17187dd1a750f561c083ff0b310f4632d871a878f15e468742bb85d235c2064c0c90575085608a82148397002423541338b2a072a007c00f026502ce00780b282f3003c0bc43b5801e14c21d1c00f0a410e7e00785388737003c1f7438b801e2e2a19fc00f0e65037e00780de863b003c57a429f801e20ca00ec00f00390a7600786da8277003c09d4273801e101a116c00f16f900b6007802c842b003c5004005801e00120f2c00f0d6506ce0078a688353003c5314177801e1dc2054c00f149d024e0078a4c8117003c5254077801e291a038c00f14890196007831c80a3003c517404d801e287a025c00f1429011e007839a8047003c0114045801e0192021cc151815010601f8c570956314201fc4a71899005662788231745004e5a48b3509562d1a008c2e51a39003e3d280130096014402680151d82011401f80410c0e15f41fb800f0efe12241ea8070801f004c0258051009a00547608045007e010430e83f7090a35843b68673001e1204256845b0efa1dfc3bc80471a39003e01f804b00a2004c02680151d82010432184a307c60f6c00880f902da05ac16c800f133d010602680430022010423f80f902da05ac4cf8dfb0bde178c14d4045802a0144022878080e3330432240519e62010c2008d82809f1224659404b802a013c03b80450ffe0144025803e80a3013c3c6404b8c0e42943b38cab1ec61edc1748d18808b012c022804300a23f741da807080ef013c3d340718b22106a027c7a5009e1e2c01f804500f233dc3f5404f8f4a34643c582e90f69011e0228041132e0b7c14f877480271e2c096812f078e121408f803f0026011c3d5808b0fd9011e24280470f6e024c21887ad11de0ed43cc404785c6344c38b849d008d004e1e3878b032201c400a804d1e9201da007c61d002a012c0078013009e15b420584810486085414e827305b62a6203bc0150096011402080511f96267420d841719b612042da807680e301340258f70808f3f840bb87d6807f205401f8071002a01347a485db0ca2011a038c04d002a3d240228041093e1142024c555045900fe40a80150096014469b8427083500d60e48bde802b0f7401a8049015201c401f88090c3a202c008800f002600543e7878319761fa44ce8cdb0f8a1f6c3878d1d08b60b7c14f87a0807f202c0228011001e004c00a803f00e21f3c1e88783019e124c3f440cf859e0e2a038c74d093a1e0a024c03507ba01c406780490fa1033e201849b093e1dea038c3dd006a011401f83d10152127c3c140498e9a12843c1403587ba06a41fa80351f7201340258045007e013c02880490b1a350c03880cf05ca1e3a067c04b009e35c41364071807e01140248071139a1dda038c03f008a0124026804b009e014417189cd0f1d012617287d8806b0f740d48fb9102a06a41ee8c53008a312c01f80cf016a01c41fa8595006a012476990ed1632009c4ae8045189601045a08355007e033c05a89b518be06cc3498e5f16ca27b462e84710e6e1f9a0d9c027006a19f2024c01500a21cac5ec8049066a3122024c029008a312c01f80cf00822d0401a830f009243b458c404986aa02d446b804912ba17dc35f8c97067d01c61fa81a90b2a0f740268045008600d40088015007e010402880cf08ae15840f2849701f21cac19a8e5b07fa2d046298be918962c645ec8c49016a0d5406c81b3061e19fc024867912ba19ac35f839f064e0e8c038833f193e1fda1fec45703ca0b941fe44579a321e9a1fec04d0096013c02882e10f521ef4853878e87eb01141ee81a9007e033c1ad825707f90d6e62983cf189507962b08497009e01444a585111a5906a60d48485078d06a61ee804f00a206a41ad83f508ae252c0f287d70ac234b424b851083cb0fd40f2880e88af20640f287d887fb00fc067804500862fac1e78bee87eb06a422b804d0096013c028878f008a0f7401f81a906b6115c3ec83d1019e01040c38191175e388424987ef07fa0fd41e78b4716d601bc73180dd0d4a1a1c3418125058a0b4461b816715c10fd6026804500a20fd4637445787ba109e38d878a87eb12ac1fa435b83521d3424d804d0096013c028842683530f741ad8965007e011488083930352203c3f087eb1b2e1f1a0d4c03f008a06a44cd8043009e014424b8d390a210d6e22b87d503cb0f742b0849700a2005419a8011009a03e401f80cf008a00d402081e5016a0f3c30a8b4518ca03641ad867f085e0fd62308c7083cb0fd40f24497802600546628dd50c02) (q (ReplayFast.packedGroup 6 0x18fc66282f51c161d1a00cc0010722024c16982db0c3a196c00f801900c6016c13480c7082e008417a8b7b04d204c41398f008043196c13480c700c6007c02d841705b609a40108d0d0672012c11f802183d60a5200cc2d301260e4400080190cb6008401980611bfa05442d9803f0cb637f40a885b302c605743a58091003e006416d856f0c3a3d0c032807f0c26010c2dd80cd097e343418a83e90102027455d8b96813b2bdc05486af013a1aa45788afd15663d62054cb31165e2cac151882a813b0cec1478b7681032be452d8b9880ff196c00c801f0e96019416d856f0c3a184c229845105020d2452485ef1efe0ed45b481270486338c1ec8b7300fe2bdc2528a5c80ff24945dc8b3306762eaa032c4a309ae2ee45998afb067611447bf8baa80c317642ef8061007e0a62030c1e51d7a018429240338032196c16d803303ca3af42d9852502a224e4030cb89132e0fa44ea4033807e0bfc019404b8122184c077403f8cb60bd2019c0910032196c2b7861d009600cc24284d7007e184c524845104160f64121404b8e9601062ec85df053100ce0d380910032196c2b7861d0066315c59f84a30c260f2402185bb141602ac0a88ad51e9e2d8a019c1a70122006432d82db0ade187425586130066128c1e480430b7602ac5058151008202c4569404387be130c22a820b00e1010659e8b611cda2b4a019c041184a16d41838c0080430b4c04980010722196c16d80210c62007c2b7861d00660bd414a80430c2214347d181df054e15bc16d804319c6091c1078a5e8087336466a40338cb60b6c01086310ade09f42d985250e8e184c13e82cb053606dc032402185b615bc49c89a50bb2177c14c829b05ea338c6ce401f8cb60b6c6fa80b30bb2177c8244019803211847a48371003e12046fc401f8c3a15bc00c84610f3a38340558371068e3db44038f490c26381432d82db170a0bd4098820d04fa0a6c2dc81b7048e1d1c07c80428033184c7028e0d0cb60b6c2b7861d023200cc0108019041609fc00f81e7053616d405581b705ea0f5c1238747204e010c21e8ab11aaa12a45814043827e2ac41828bd3159e30cc6148c41013a30b2019c11900c238147b68e0d0cb60b6c2b7801d013600cc20b8e31008604c4025852480870bd45c24033812201c404d86131eda38342b7861d0b7612fc01982f5170a079c1a58fa28067079409885b30196012c040401d8c2618740b9816908fe18c403f80ed00e20af2000c39101260b4c16d856f0c3a02a432d85af0b6200047068e050e16045408c8613003e00745bd8a99006605a200fc20b04fe40fc120401d8122026c3098f6d1c1a1874038801d003e010c2ef874b01963dfc52f83191e3608f445440cb88b2128c2a2817880870b6c2b7861d043e0a6c30084d109d6431c1dc831e803b079c011813105e900061c8801d01960b4c04983910152196c2d785b1003a000407b80338b62196c16d856f0c3a11fc318815101da435c11f861105ea07cc66c8294800316cc309800106da11542f790488003032c240847f0b660b6c2b7861d0066128c00080430c262efc17a80ef83c22d42021c0cb02c6010a065c61305b624e44d280ee8087024404b861305b6010c19c80cb127203be2ef9133132d032e309847f02ba128c0f781e10365010e04b89a5063a057408e40338c260b6c5c4845108a637d46fe831b0bde10a41da829b21ae13ac0b1850d0c260a041359096803b0b4c05485b10b5e196c1c8809305b615bc00e81e50e9611fc5c085d90bba177c30090c705ea0a5c67184eb0772090418f8479041605da00ec11105a602a42d885af0cb60e4404982db0ade085c30e80f7003a010c0778d63022606bc065809709021e1c86b8c61177e13042868cd90066128c225910080670fc426b8b1f158a2b2c1b0812916ba2a7c0198bf8825304a41818c05161e10bc196412985162a22021c0930c3a15bc054811101ee007416985b10b5e196c1c882db02da05a42408631012e02440948b730446068c184804284d715bc1b98f030ad622a46d58178844728141818b8d094a2e1a0d1c4ab094e0c0c60741298946041c223831d0346431c0f040f785a616c42d7865b0722024c16d861d04fa16cc5bd8527028627241818e5481530e4404982d305b638d408180a900c20de41bb836d035e36cc4cb8111060a0a2c57f40a9820603dc054410385b6016c1358097177903de16d8e350bbe176431f847f198a15bc39287470b66149c1cf8ce303e6051c7ea829b0a2204541df8abc815315bc30e80f704860b6c71a85dd0c7e11fc6628ced0446040c14e812902c6054405441039f2209041ec8ce303e63f7428840a984d20a745538511085602a408184c8844715bc30e80f705b618fc23f8ced198a38d427b90170b7a0a74094816302ba0b6c676847f1c6a17cc0838cc5023a116c429822307de41741e18719071620aa094c5df0bb2091c1f58e0a81ef0b6c71a85f30bbe17742ec863f08fe15bc6768cc5216213dc30e8547041a083c105812904d23f5425c829d0a220fac14d829909d60bd42a2831f0be2008c24280f71b6e0a0422d811f10a60b7c66283ef083e11a438987190dc6340421982ad10550fbe6628223107e3b3442c43eb82260074869412985b638d459b863f025208fa1e8c5a111a10e4604988268253) (ReplayFast.packedGroup 6 0x181401684c1096218641c085550e6a138402d800b0083010449f405b8aaa186425883810e6a15cc68f8277005a13dc2fe82c91c7a11b42fa875d0eb60484091872d0d96388c26682910fca24dc19180f509e21a640ed81b50ccd015e1508c02808b015c022887b0cee234a022c4c100ae01143d1405792220114006404b8eba1b1476a4045807e2262021c3270aaa0e042fe82cf0c5205543ae86f707563eec03583630176362201fc5550392002a016c03f005a010c000842d1225010e361887a807f00b401f85fd07020ffc119403f805a1304020842d127d00b62fe803f11fe1554021893f117e0b3c314875d0e5a132c0e288ff059e18a43aa8cc30eba1bdc49d888710ae15947b188e3041a0b5401682471232021465f4043807e1304020c00d00021e8a01fc911083e17f41c089950dae1294119403b8002086a019c637000d00562bb838107aa0772007c2df1a4900364298d0711690026445800180020024837905f104d00060008595100a003400480010b2a05443318e48801b002409880010b2a0b6c30e8b7b191e03e474f820d0ade091c0f8804501a205a409680d504be00342bb80b3002a198c7b68ce305ae2af400782df090a38a43b586e721fa284c483854b0b350036004800d192a3b14000400d801200042ca82db0ade09f400681c50075003600080090066429c2d9811f002a02cc0f2859505b61874402815116f6097c00640338012429c2d980010b2a0b6c30e803f0066097c5bd8151100900fe004827d0002165416d856f00771d1c40240338012429c2d9801519c6003e00480b303ca00042ca8663100a0efc00381471d3e323c6ff8461157900362bd800d125a240c4a1901109f22522006c8571086276c43240098012003423f84810002240415788e4801b0b6c0068009000224e44d285dd0be600ec007803308e60f8c2ca84151b76210401f8c33058223aa01fc54b0b2a0c9c4cc8c330e0a3dfc76482c114b100ce48088e512820ffc1608327186641e4614400f85b624e42ee800d00021654007803280770034004892d07c6214a006c009001a00042ca8805090211fc48182af11d1008682e8f4706490026004800d00021654010803b100a1204488403b88c6000401982630af609dc1608b750ba6069c4558841013e4162019c0010b2a0b6c2b78481013604dc0a280330942407c1a68409066a27f40b78171022e3b02010c00d0012008400085950076234424d814480772344019c0010b2a0b6c2b7861d0902026c09b8df5028a17642c9901f069a3d9417b840d089a3f1c0648dd1030605ba010c0010b2a201424088d28013003400083810a9e00841ff800911c6418c39f86f5074e0c9c00a88ec80130004010839d08c61ecc3d78009090e236441a84ed037100262a783ff20c61cfc69782630af60e0401d8cc708d6080c103842108460022010c0010a9e085c1ff857b04c60814831803b0e7e1cf424386f50d8e092c820401f8eb2344a00ed0fb0e790066234838508cd003600c800d11ca237c00086430b2a00744688481100900762448577070233d40ee83d511d5003600c80010aee0b6c2b78277003a122400f83810a9e0ffc0ee86f70dce0f541d490fd125e021412f824503f22c142e885cb0019007e00086430b2a201424085a0803b24b400086430b2a0b6c1608015100a198c4a0848107a20ffc1938d68803311fc00086430b2a201200ac0010b2a0b6c2ab400185a6024c1c88001002a16342c582db0b4a18fc23f84d70946006400f8d4e803316342c582db0b4a18fc23f84a31c6a09a42ee85d90b1a162400c845308b2078c1b58e18802b16242c582db18463f141e58015003237f40a885b305ea0a5200cc5df1789005616d8c23012e16342c58107035e005423f84d709460b6c5aa401585b6308c04b8107035e16247e283cb0b1a162c49c85df0c260a5c17a81e509ae128c5aa40018722024c16982db0ade000400c86130216041c00a83dd004218fc49c89a51cfe16d47a481110bba177c00e809b012e02448638033041609040e681b7008a0a5c1b4840f05ea07944b840338046078420b806303aa00ca010c2d301260e440008019002a008486d8631020e3d2402b847f07ba042c30982db0ade1874088801d012205442d982f5007e01c419590a3008208ac0fb80328083187412181791aea25c201fc20b04fe2da41208ce3052d007616d856f21ae082c00e4033847e09041dc80970122082c1da804500e2286a010c47f0902024c00c82d30722000400a810705b615bc13485b5042a0a7471a8cc521620da420781110bba25c48378853213a0b0441a4015820e042c2b7861d1a5a16ec2db8269015635ac14e80150882112c223837b0222008423f8631094623c41cd402185b615bc30e89a502e6026c18a84be802b041c6b5861d0ade02ac16d834500422434088824f013600cc0f282f5007e2a44254801505f22e6a01fc2f5007e300c1728bb307f2213201fcc5110462e92019c2db121a093c04d84d7154e2ac4182872e80430d1416d847f09ae044431881070c3a00845b9872f087633e447880ea804318c430e810705160a244928b07087623c40e7401f822635aa00cc0010722024c16982db003238d402082db1c6a040c2b785b719da007c69b9115082e0da44cb401f8ade0b6c71a85df0bb2)))) (q (q (ReplayFast.packedGroup 6 0x5c61e802d186e01142528c44805b005c02280d300822d7c62183dd02fa056458b803d01b603d434e80a9008a31140be802d15a101060ba83dc807b4274039836f076636d420b8f7f046900b603786930d6226347b74017802e00b40848ec2805b005c04c8113021e05f40bf8c2700fe2b441ba80f3005a0954003402d80a2368200bc09900822d7c2218c2f008a311461b8355002e05f456880b5096e1a5c016869118560c343438c4302ba2a847c69026802f01146228443185e30dc1e68355013200f40898d8510d2005c58b8027014a450c00380c119f207a461540a5988a195c1cc83ed018a0292054c15d1541029605283ec81330434743810d013201945af8aa100d6110c6178045188a0f340548c2b0f22361c7bd40a9822633e204ccec3186d01162208045030202a404c8aa101760f7461b40a981522a8404cc099008902a6054844b185d02a60548b5f00d6009461e803d06ae27bc33d86890d7a3cf40448217073a02ac0888b17213a0a345eb8e6b066e1ce462384c117ca139427d40ab987a0d5c012803d19d21a7c0548b5f008a3a4403f40a980ca011204ec309000d018610b8132808b2e7c0548441089630bc088809d008a2a8461e8357007a36cc6218c7d07ca02ac568839d07663e6c615909d0d121b9403040ab962e009c61e839501aa311c33d870d0d7a427483c8db50982165427f404582222c5c0138441187a112c6178357007a2e7c0548db31cf6310c56883b702a22d7c06d830917f60e546238fad08be1a4c84e80451cbd02a605f80b7016230dc5508e7b15a102760cb89b280c70d741b2835700c6129c6158c47185e31141d9833307be179c1ca90d508290206069841d01262a8401283e1185e0f9c51f80dd01fa1aa404084bd000e02e406b80c90b52311a040c3c907c230bc06e80fd0d521bbc3c88c2b0306309c04e8395188e0d6419e830d0101027617e80068127024c04cc15d1885024e0498c7c812f129c61e40939cd228fc0494091947e02fc05e80b1186e2fec56880911cd2024e1138237072e3ca2048c0bf186e0edc621408186de0cc203fcb1700e30564621406d9ede2b42032c1471885018e1ab835d185e0c4c6154061861e0d4c194405b8b2a355a028c1f100a1012e746834e808b0f246c7404182ea039a016c3d3005d008e4ac8dd512d1002e260800b005a0114025840b0046187424083a10e5202644ec40238982002c01680450096008c02082310bfe21bc2a986290eaa330c7b188388047102c1c485630c460e8481180230976151404c865e8047188c1d08213042201c42058563089a0d242258d591c5a008c0b1815101e1012e005802d008a130402a804a80af102c2c685630eae1b7a02ac62307420844109812d081616342b1849d00e2096c1d1844d050a04246ac868b1c59014e5e883a080971304005802d008a012c4b488f50f620152025c4810e52113424e825a808b21b40228049009619dc47a404ba14e233a024c0011131011602085ff00160114024892b1932154c3148883059202cc46e4049801601040228df70706010420f800b0962186418087150e3234040248765113501260598f6311ed01163aa8cc30096011444180b31ec62372022d1050ea9010e30c8052805b00b4005803b0cbe086c05988f48077198c01d402d805a19dc44c402d808217fc016800112ce152c13b82a10462010420f84c10962076449582e1040a136c131861b1ce61b4c30281c11ffd01062608041001a238c2fe802d8aa60b2413b82e121e5002e022800b0052238c01682bb10ad00b645c8029808a00044b485fd122200b402280290092329c10b88130085012616a820d00020c9c2aa838109ee1c1c38186e30e5a1bdc6de8d1f0eb6388c720852f0aca404c0e28085023e08fc6e78eaf0bca09f467084f1009213e446540499bb62582014c911008a000400588f7005a1ee410b87bb0085002e022802d0bfa002c26280490eaa00a40008ebb122500a602487550e061bcc016800b098e13140148277008a085c2fe84c10702016c020841f1c8210d421983a701760a3c1b280570cf21a1c79e808700da385202bc001102d0126016800b098e071c2628029008a085c2608d1f12220e0402487e500ae0104164805b10fa331c3ae812102461084030405780921f9401680450016244466184c7038e13140148277042e17f426084b10c32015c2eb842108461194020838104ee0b2402d82ab0eba0824030c6f70cda0e9c1d586890176021a02bc7e50702347c2e6804100b611b43ae812102461bdc1d383ab06c602ec0318f3c8093015c01680450016244468f90130246048413b85fd0962186420f85d70ea60e0426381c7098a00a410b8061009210cc1b187070dc61bdc3ad8e4100b602ec79e881700c71a24376866d06220f34271834280c300b400584c5098e244468f875300ae0e0425283a70dee1d7402d896880af0004022400b840a1304005841f11fe015c3aa806080af002c20f88ff0aaa0e043f187e50846108413b85fd098212c430c8cc30e6a010416487630c520aac3ad81230d960a4407a86990cce0964340400b84ee17f4258861900ae002c2eb4057808a1304393875500ae388c030c04100b70b2471e405780ae00044894057859218ba005c277008a330c005800112260b2402b82a48017) (q (ReplayFast.packedGroup 6 0x173c30280d512be23bc24481d6801300542408029000203b44a780091346375447286630196037c4a2402981da190c00480f901ed005600a802901da002406980ed1202040c87089450196196c4a7402981da24042ae8009198a375416c816502be23947b186d30dce00a416980d104ca0c944a7885d0326246a014c0ed1ec634043b786d30dee24042ae800921c2251401483211f62246c69b86b5129d00a60768f63001200046e190670a0e071439c84f50052118408a8bc5117500a60ff82cd0da61b1411083091c7d005601880150066429c16c80f50aba0e0420f80ed00760bac01484fd0ad2143423381c312bd00ee309827d00ee180401f88628067004407a403181ea004401880f50aba0e0447a81ff006600a4870803a806718644af84b30b0214b47b1403181ea00541c0841f00663bac24284670e32340430680010cb61c2401882df01e100ce16983ff0002099405c849f032609bc20a8033181e0b0c24388d8802b03d420f800100ca122487c87170eda00fc4618d61002a0b4c07288c480cb03d401f8065119e196c045871b10c5022e166865b002e157400080ed01ca375456b80bb114223140ff804280cb01941694033981a00cc5f9406581ea233c13283ff0b2a000407680ef00ca127c20a8bbb03e9003e0458077023e003a07ac0f51156341c42040f591a2041c08780f50cb61c6c420410f83fe0b4c07a80ef1216098c2a88193044a23ea085c4890c69041e4688677020e03d4077858f20ee22aa083c00101be241a081c2af05a503e630080ed1bea336c4a7800101da196c44580bf05a503de076848113462392072c6010ace0392076ccbb01d903d646885a1122103b607680ef0cb600040f2847f103e20d46ea867710c503b64368caf1096079400080ed09161c443b38cab01e3207c163883481df02e416940ed83ca024c16f847f1f4903ae62c8c5f094e2e9a074cbb11915039e17f8bc0817f07fc1328f630af602fc3694043896615fc02140e58a86136482840df8c1e150a06cceeb04de2e3c60c40d58c023754280866280130024069c8e505b222ec6a5885c8013002433b894081a30b4c1588900819b09bc28f800681970b8c1b340bf8aa20afc0724091817221ac065886d0b2a02fc066848501210336065886d017221ac2a68cfb0eaa326c65a409189fa44ec212839321760242065c5950172199406583fb0179032e05c886b1d3a1d74373854d20c502e601a884101720abc41a40b98172000440f82cd04ca00d442083ff0b2a0b641378bf3082a355c5858f4909360d4205cc001103e0b3401a88410b2a21b433182b10172005a064c663056900d60008481103e165401a826f04ca0b345fb801b1462069c16c8b75106900d640f8265006a031c16680c90c662fda064c0c70b2a207c13280351e3237d416c883505c22ffa063c59504dd00d640f8dd5000e218c6588034818b0b6481940c18002207a05fc5f710a502f669b884a817734dc45840b985b220d205acb2118d210bc63c407d80fa0672025c40b0095024e17280928167002c4ac40ad89ce1fea014c02912b102ae474848711b902a65d687f2814b198c00b4099859e005a02cc59500b1025e545828d152d024e170883881230b3c32e801681130b3c46640838ac60dc41bc83bc8103158c1e0407f860a005a039c35b15b101c613780e880db0b7443b8016808f11bc023406999b2083c0d9829a80cf146426b40658326209a028c0bd0105011630c85868083256c005895080730f24251402d85162c9a013c4891bd5009632f860b2169005e013801700822e7a00bc027015a011400b8b3b004a2c5c7448c43213a051c0ae8b5f154202ec0578c3715a20dbc0164027802e2cec0128b1701b2009c01c80fd0d4a1aa434d8ce9008a30f400b8b3b004a2c5c06c845d01e9011602280171676009458b805106d60de46178c4301fe311c61b8025162e009c35480d7017e02ec0548b9e80a30924028406386aa14a2028cb9f004a2c5c0228c37002e2cec06c802701fa1aa42548c45087a03846174045802e2cec0128375008a2d7c0288063034e05a45e583b70792024c7a78ad080c70dd41248b9e80a3011401281a502d901160328b9f008a01440348aa080a30e7400b8b3b004a2c5c06c80fd0d521bbc3528687016e3e6c0448ad100ce310c1d98c2b1f860f241f08791185d011600b8b3b004a2c5c06c80fd0d521bbc34a86a50d0e2e7c022837500a201a455080b700c62b446e085d50b563b4461783c90f22310c6158483062e04e4097861310420bc4613406982a2310a031c0691ede021c1e48261222a03545fd405186ea380c20a86bb15420f24036404599da005c59d8025162e03641ba8461023603f43518b9f1eda33141fb802700723d9c6b4863f02a22a8405b8c7d01be19bc1af8c46805b0ecc0408416804b01c45cf802d008a2d7c6218017167630f401c81631542009405b8db300c637147314045829a310a016cc43173e005c59d814d16be0374016843d185e116c2428e630d4a1aa40b186870d061bbc550806b0ff23cfc7408125073a157423181ff090633148358c2b0f220d044df84450e4100b65cf802d1889005e0228c45002e2e7c04b8115002e2e7c0228c4509523d2461b4041816e0244550403d861a409a016c4a9094e30dc4648c3c802f) (ReplayFast.packedGroup 6 0x4862ca8a28823f1e6c169411da1660b4a08dc34f05a5045e2ca8c8e8227162c16941118b120b4a085c56305a5041e20982d28207104416940e78b6e0b4a072c5bf05a502ae24480aa816702cc8a280e6819f098c1678e7881070dd404140938ae22ff455c83c4802f024c00b40bd9922209a049c0930282015a049c305174d015e1458b188083182c17680bc8033006439180b88033006416f8103119e161445a8053025a17dc02087670ce200043154041919e2ec43254019820635c40968283019e069c0af81ad057204ec15b80d30a6e14fc2a380e50bbe17bc1fb8a1b0032024c1898be1007624bc02b8041095e1c7c338805304ea33ea049c093063d033e08180cf02163db4083410b825a35c414181a90076033c085848500ae043e02988bb11620b44439410b8342067c55e8f6d1c1a045422190c5087609b467c8db10809033e0d4803b0816042c02988bb019e22c2085c10300f1041e0c682e5119d040e30582ed1b2503e61ff83fb007103de683800a81db0b84172804680830b3c05d804081270ecc01d40799a0e233a033c64300f203b40498755193603dc65a80670b3e429207bc0ed104a024c078c755193608a2076c07901261d54413827d1936109409c90cd103e156c65a8c9b0c2e121423d858503f642941be854881270b3c713885280f301e4076876680f303c403c80930c86208432488248127190c033809281e30b941678d3b213e03dc7138755198603e4078882c81f310942478ca91912047c15688ee81ef2144227884481db0b3c3388e27105e0b8c3a1407980f20b3c496821910b634fc7134079859e122407680790ece3422049c643012602ac078883081570b3c0768286802b222c00a80ab103610942488eed103a0b846b340ab827221cc1758fec802b222c00a8872804f009c05540f582d20edc0b640f1858a16140778d030eaa170c31540d98b2a0362077c20505ce161432340ed9a5e19c428d40e98e2e1d7c4b640e781220b4a072cb9d04e2087206cc0b3056903562fb88fe80870354446804319fe22f2021c8e9040a23a402182cf01b22c54680876101bf389c49640d985c223a206ac043059e085c06a803f01a5035645e8d0710c1034e05c801681a32d2c044c10d011206040ba817f0cae03a2044c893032e039c62e400180020222012c0010049010600080408197000411d40c98002142a04ac0010129031600084d48183000443b40bf800237a205ec001216902ee0008da68173000432f40b380021992056c00111b5022e000890e80ef00044354071800223ca036c00111cd0196000894680ab000449f405380022332024c00112d1011e00088f6808b000448e40438002254201fc00105b900ee00084828073000447e403580021f22019c001116d00c600089348053000447040238002245a010cf2902d100660008621048608ec09e829f0426055c1088047224a105a00ac00109324342008c27f207d003e67e875d0dce1bec2a6848707f63b9c12685d1138900360008ade80170004036400980021984038400180160024000800d0cb61c6c40f400d85a600240008885001a120401a8009000203b4445800b0326127c06c8487110100360068009018100362ca800b001200040c9800d002a22045c7854f00410036004800110f1002e004800b00022212005c015001600341718d130e2e122420f864908ce1d9c2958cab16290036004800110ea002c00a84890012000400682d9083e004400c86131a0e09f4172800f1a26180438b905d08ce0df443c8881019212043949081081611342d6401980160054006801105b2002400088710ada12046fa89a313c2177c1728d131b7e1c5c08f905d200e0154440401580120004076888a80170124004c009001624f400480150326214a00ac00d11be245400a865b05a615441fd8252802b00541698403093e214a00ac71b10a5002e004800b01da0fd2005c00d11bd002600480150902002c00c802900460b4c077855104ca064c01089231fb622c2011cbd500460b7c82e8d6d058d00662408019005300a482e87150d8a1b9c01883c705a500c6240865b1baa422476a88ea805300a432d858b211206f424d88d880530b34240800105a6099406288d9032620d200cc01900460b4c0778d210326247c3b980bf1ba9008e32d858b037e02f200cc27703fe12cc243905d008627c438c85510c0a34041699111058d002e00a82cd0902002400086250052137c00c800b0166008c4d1866311ea09dc43680331252417438c8d01006100ce24e8cc90b02414c0c440318f620b1a00cc4df0bfe0b3420f84890216032c6b0827b04f21dac3b487670e620ec469780ad003100a6004801509020b3401480b309120004076803b0c0a00fc149803121120b643318c3f008a2f4c0e488c31a0e00e401940458e723b2c6c8403181660004114876b0ece1cb4697905d006100fe24482cd12a6180c0e4803f052623ba01fc481000203b430e908905b2341c3318c3f17a6014c251403b89020b3401480b30912107c01d848d12a61b0476a403b8bfe120420f80010912011420c848d04ee1c9c01882d9187e00ce84486630b1203b41a380331162341c251403389021ca484080551e86200c19a403191b2416c68840298002268c6ea86630052037c2ff895f11de09dc02240298002))) (q (ReplayFast.packedGroup 6 0x65c59a8b2d004a05ac54680291692004c0178031892600ea017c39d0766074c2178b42805302c40cb8493087a2d140178029168d00be1e783550d2e12d40178b43073a00f2014c9cb007638347b683af01420272012c1671695007e00a806701720604012815f02b2034c00f828b15d5007e00a802502be034c0ae815900ce05ec0c380b900522c645778a8b0546037400f8d3480530054012815f0516034a012c01500ce06140c380b915ca317400a80b903022d2c00a80b902f62dbc03780dd004a034c0ad80fd0d4a1a1c341812505422ab4057800d010d009603780238bd6007e06186b0803b005438591150221006e00a80b915b1005600a80030226019c83b8052802b04ec0208015122a0eb446c401580060474089801500ce41dc45d8383090e22d42fb841f0a810056001811d11ca237c24380e91b3d004600881d0801f14cc29d80e6801b085c00540038006019a004c2c100e1000e0018009027a0122004c01500060b8c00e8009017644b43b38cab001a147458a400d801a0054171801d0006002405d912d0ece34bc3b5800f20ba1b9c0648324801f02ec1718045001e007a004c13d0006002400a813d0052006c0af8024803704f476280230062127400d8abc8063005409e8024804700a400a813d0046054c012c2c10149008e0148023076610242068015054204f4762803101ea31f408b8e7d03da07c41eb849d03c20ed408480e3178a0092018c12b002a0a8409e8ec5093a165c00d8e9b1db203aa014c0230712026c1a68def005204f4762849d1126006c4c0817280530fdc00e801505c615dc00181a7009e04fa011c01d027a3b1401a803b07fe31fc02d8f4900ed00760978ca901b2000c00a813d1d8a016401a80f91f0e153c53388c706fa171200ac13d0006002405e813d1d8a098c2bd806100060024006804701da005400f806d00b2231c01a839321fa0074056401f883e122400f401586fa231c0368383015a14ac1c08489006a38a404d876b0d920974053849d155d003e291852b04ee0b04171875105490036001800d0046003c0148d070065003e2bc82c104ee003c02a82630616174c3278032801f122c2f6400d893a028c006800300aa003c0148277058239d4303803300f600c2007c0a3017900360048003801a00e400a80370006003c0214039806e000c16791370eaa326c172909e806f000c167854d0b8e3b1c2fb80151259000e00a8037102200fc00682cf014a3b1400a80370086153489b875d0d920b9406684951a820b5424280391a7201ec0ed8003113d00fe00a8037115e341c04840398b9223ba01bc00d0266022c07888f4802b005402c803507fe0b3c01c80a51d8a005402c8217025e118c01f8267006e059c0b2809316d61e4c55440938242231a03acaed16d900de0978477006d00fe167857b00e900e6167854d00720e1a00ac463059e024c005803f1d8a028c8418039002a031c7c3826517e5024e05980be80b32e0404d838d08fa18840979125047217742f1809300b2043a04cc1a701ea3572045c0b31d8a02640d84077806a0ffc0688c7f01f63e1c7e5849d0252224a01ac08b006a051403388ad06fe341c46840379f0e31fa01ac035059e23fc2fb811d0c561d5468f811300ce064c83b88a520ba229a01ac0670166028c03b8579006a00e447f85f7019d00d605988d101aa33f43ae86c911fe00d401b414580ce0f4468388aa818303040338d4b00010106033849f0081009617988a3004903ae45182f301d505060b3833f0196034a088c0b901cd00e6846811d022204741ff83fb007202cc03b413f81920c2a09ec067001b127c00684028277064c033411d823a00041778066823b044c7704025823a04ec033802520fe057c0ac805701a504ee09d80b918b904ee033802520fd04e65f88c5f04ae2b9a01ac0350e021f0a09bc0bd20be019a05ec0bd026e014a04cc2d5001a026209bc20d1fe6019a08ec19f00cd04460518066817f3b140d8409191aa1f2c3e682a880ef23443df87c10551019e033813700ee0b3c4138091026e09f481d8066817b0b3c048c2d501a5019e04880bf022201dc40f8c990eaa347c3ae86c51daa218c4298067023a21b442580bd20ba04ea09bc83504ee01dc1678e130a261d52099c3a51d39043e159816a817f219c09b8113027220d409980bd00ee207c64c87551a3e1d7416780bf021e3ddc425410f890a1e243c28077021e04ee248885c821f156c763810f088904e609b8113017a01dc40f8c990eaa156c0ff849b0922212c817885c817b01dc40f8c990eaa330c09c8835058e0b7c05e41399dde209a09bc077103e32643aa8cc3193617e42ad886d100235046b0883505be121411684fc82671954413410f870608040fe84230842072a000c8b500a604cc4138001025e09440658e270eaa330c4508ccd1fd90006413813300a617e408780010c561d546618f631141043e17690611ae22eec0874133826622d4413812f1952014c46788b1172a0b3c4b687551936330c3888e6705be06a445041339176233c02980f18bf20b3c078862a8167165405940938b2a024a004c5950011006600c82d28097012c16940cd8b2a0332040c08105a5020e04182d2814b165405240c98b2a0322098c50505a504a62ca8a84824f3e8c169412396ae0b4a050c0a105a5) (q (ReplayFast.packedGroup 6 0x161432587671956002438e8070802b000c891806680270b94003401180ca0f6c036400f893a000a006c01500f1002e00a88f4800f00540244005802a24f2001c0150172003c0028c8b002a001c00780670172000c01d801300ce001c01d90cb0001001e002800b001e019c0068007002a02e41ce80850006004400b81ab020a04645e18b4d165203fc03f86a502a600945b840178e1633e40174011802a02e46408abd02be05640a380d316522dc44f280db0d0a1ab402e4007802a0034002800b001e019c05c8003020e040c1d783b3002e00440d5815900362d340bf817d000d004600a80b917860ecc0018011169a043400c80ea8023005405c801b02ca0534069801116e1006e5948c6d1d11005e00a80b914fa000c706824917862ea4050807e801b005400780b9000a322a003cc5f15ce095409c81ed000d001600a80a9002a0014005800f00ce02e400184631fca04bc86480350026432c00c8049125222e4167832f01a60c840af81651c7e01d405b84a7164a00343a24013825e346c29e85351fca18847b68131003a06ac00d4005802a003c03380b90006004c7b680170c423f9409790c91a3604c404a85350a7a048c00e80050037041403e4017802a02a2009c01500ce122c05490cb1161002e0058013002e00540144017802a004c05c8aad002a003c05c814302b6034c01b8039003e322a009c00b0026003c0ae815100ce2d4c0004013802a02e454a815f02b2034c1458a8a8017005400780b9034e002c00b801300362abc5468135095204547a48aa88037005400780b9004212a401183b700362d1a011c01502ce034c007806700760cfc0654021802a003c03380b9169a006c00a81410075006e00a816702a202e40018099013604542308fd1023d005e00a8067001e069c05c88931de20dd48778b4a8017005405c8017001605340a48aac8017005405c800f002e006c0698067025e04b40058151155e007e1608026801700540d3800f01723bc4449817306ea3a5c04d800a8037054c0a78aac802f005407d81a7001e019c05c8003033a005c069801b003e059c5578135132212a45548f6d222a0ebc0258e06803f003c8498066803705940b08aac802f00540d3800f01720afc00b802100263bc42d58892802f0afc0d3800f004200540d380b90006004c44980831e71004e0d38163155e04d425488c91551003e00a80670172000c00f80130036003c0a681630066005c54a899115562c345478031075e0ecc06e8aa500560d747c78e610096014200bc0150036003c0b280d30172019c009801f02c605341828b59006201ac731839d00461a945d3868703322d3c7bc401181ba017a007c015001e006c009801f00ce02e4008849300760e7400b80d302a6059c0168a8b0f3e2bba016ce8901fe1a9401e83b3005a10bc5b68025155500f65868025162500b65b380251549005e01684ab002e0edc1dd81bb016a3a2200bc2bf02d2064415f82fb002d00b61458b2480230054007801b0026007c03380b915fe124c74480ff007638fc352839d07660eec3438b0d176a3e6c4f28abf031e2d62007c0150036004c07d801f00ce02e4249843f001e2bfc07f86a500763834343839d0516010c146800101a62a545bf815300222d6410b808c801f0054033801b092610dc21f843d0026007c05c800300763834016804312f200fc02082ff007a0314072800f1742034c0b4819100ad010e04d80f7000101064bc803d007e3a542698f5a807f2a1c04b807f02a600fc58e8b2115de0d547b4403f81fe0a343548bdd01c22f6a01ec00302160e7407d83c1071e00046838b010202002c0cc81910d4a1aa410b868715c2023c21c8063150500b600a80b90036019c249843f086e383401d839d002610f400f83b7075e0ecc18f8b1b005a2b1c04e402d81f6000c09380011a0e040400586a50d5201a4343830912d6001c0cc819102362d3c21c80d71501006e00a803f087e00f400d801301f602e47068b27005a0a3400080d317be0044117809c807f005400d8013003e019c05c8e59164e3a2407f90ad0d4a363c000868702d6341c0c7800b169e2b9410b9165155900f600a801f005302e45e0401b802a007c05c8bc1002a006c0b08028807304dc0604037809a032a00dc0150172019c00d8ae503321d2200dc01b002603ec00f8067013e066c01b82e9000100de00a80b900262ab400a80b10172002c10b91650d121a9c080401b802a019c05c8191029621fc0694013802a004c05c801b15d6007c59a8b4b02ca01fa019c8c9130223e4249803b005f048c0404029817201fa00dc067021a0002009c0130052005405c8067032a007c55f819705fe006a014c0150172019c0098ab703322d0400f82ff1669009603580db0d0e1a0c79f8125042e0a840054013802a007c03380b9002606440c58b3516822d2c0a982fb01a5004e00a809f003e019c05c828b01a6004c0cd802502ce0224220819a804b027c00f80670a2a0054079801f02d602e404f80670336000c0128029174d009600a80f3003e05ac033809f033602e401282ff16c9009600a80b900ce000c0128aa30053043400c88a2804b019c2498015013e019c05c8003021a112c00c803b073a1fe425a8689114601cc3728c5918960ecc1f98c488027005414580d301e6007c03380b90006) (ReplayFast.packedGroup 2 0x6019c89180050012000416782e50156001c47280ef0ea900160048001059e0014713875519863d8c005400980ce0034683800105ca02ac45d4007859e037a000c067002a001c0098003001e0004683807b001212240084009800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22911 : (runProg 6 (evenMask 217) (s22911,get4 s22911 0) p22911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h26 h28 h32 h46 h48 h64 h78 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u26 Z1395 26) 28) 32)
  have u20 := (R u32 (R u28 (R u26 Z1405 26) 28) 32)
  have u12 := (R u32 (R u28 (R u26 Z1406 26) 28) 32)
  have u60 := (R u32 (R u28 (R u26 Z1407 26) 28) 32)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22911 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4709 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1033 53),Z6370,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u48 Z2045 48),Z7657,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z5145 u60 60) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1277 121),(R Z6712 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u78 Z2394 78),(R Z7841 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3357⟩,⟨⟨(R (R (R (R Z518 u12 12) u15 15) u27 27) u43 43),(R (R Z5684 u60 60) u124 124),(R (R (R (R Z518 u12 12) u15 15) u27 27) u43 43),(R (R (R (R Z518 u12 12) u15 15) u27 27) u43 43)⟩,⟨(R u32 Z1614 32),Z7087,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2693,Z3696⟩,⟨⟨Z738,Z5998,Z738,Z738⟩,⟨(R u53 Z1879 53),(R Z7422 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 (R u23 Z2819 23) 53),(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4952 u15 15) u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z6474,Z1098,Z1098⟩,⟨(R u57 Z2100 57),(R Z7687 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z303 u15 15),(R (R (R Z5428 u27 27) u60 60) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1447,(R Z6847 u64 64),Z1447,Z1447⟩,Z2447,Z3420⟩,⟨⟨Z618,Z5741,Z618,Z618⟩,⟨Z1712,(R Z7162 u64 64),Z1712,Z1712⟩,(R u53 Z2727 53),Z3761⟩,⟨⟨Z755,(R Z6086 u46 46),Z755,Z755⟩,⟨Z1928,Z7455,Z1928,Z1928⟩,Z2892,(R Z4356 u27 27)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4999 u15 15) u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,Z6578,Z1124,Z1124⟩,⟨(R u107 Z2222 107),(R Z7764 u46 46),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3209⟩,⟨⟨(R u4 Z353 4),(R Z5495 u27 27),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6958 u64 64),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,Z2560,Z3527⟩,⟨⟨(R u78 Z679 78),(R (R Z5825 u60 60) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1789 u43 43),(R Z7264 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u117 Z2747 117),Z3829⟩,⟨⟨(R u65 Z854 65),Z6182,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1973,(R (R Z7485 u46 46) u64 64),Z1973,Z1973⟩,Z2911,Z4471⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5035 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z6658 u46 46),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7797,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u65 Z418 65),(R Z5549 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z7026 u64 64),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,Z2618,Z3621⟩,⟨⟨(R u78 Z695 78),Z5868,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1836 4),Z7364,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2781 117),Z3879⟩,⟨⟨(R Z964 u87 87),(R Z6290 u64 64),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2010,(R Z7574 u46 46),Z2010,Z2010⟩,(R u121 Z2936 121),(R (R (R Z4580 u60 60) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),Z6390,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2057,(R Z7672 u64 64),Z2057,Z2057⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z250 u14 14),Z5168,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u28 (R u26 Z1299 26) 28),Z6745,(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨(R u48 Z2404 48),(R Z7847 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3375⟩,⟨⟨(R u107 Z532 107),Z5698,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7109,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2705,Z3713⟩,⟨⟨Z743,(R Z6014 u46 46),Z743,Z743⟩,⟨(R u117 Z1900 117),Z7429,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2833 117),(R (R (R Z4111 u15 15) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4965 u15 15) u27 27),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1107,(R Z6490 u64 64),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7744 u46 46),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z330 u87 87),(R Z5449 u27 27),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1471,(R Z6873 u64 64),Z1471,Z1471⟩,(R u48 Z2463 48),Z3427⟩,⟨⟨(R u78 Z626 78),(R (R Z5751 u60 60) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1734,(R Z7171 u64 64),Z1734,Z1734⟩,(R u53 Z2732 53),Z3776⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z6110,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1948 u46 46),(R Z7464 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2897,(R Z4368 u27 27)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u20 20),(R Z5006 u15 15),(R (R (R u4 Z158 4) u12 12) u20 20),(R (R (R u4 Z158 4) u12 12) u20 20)⟩,⟨Z1128,Z6610,Z1128,Z1128⟩,⟨(R u107 Z2230 107),(R Z7775 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z5504 u27 27),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u26 Z1507 26),Z6976,(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2581,Z3540⟩,⟨⟨(R u78 Z683 78),Z5831,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u107 Z1802 107),(R Z7286 u64 64),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u117 Z2752 117),Z3835⟩,⟨⟨(R u26 Z882 26),(R Z6230 u64 64),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1977,Z7503,Z1977,Z1977⟩,(R u57 Z2918 57),Z4505⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5051 u15 15) u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1221,(R Z6670 u64 64),Z1221,Z1221⟩,⟨(R Z2318 u46 46),(R Z7807 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3318⟩,⟨⟨(R u65 Z427 65),Z5565,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1591,(R Z7036 u64 64),Z1591,Z1591⟩,Z2648,Z3642⟩,⟨⟨(R u78 Z699 78),(R (R Z5872 u60 60) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1851 68),(R Z7382 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2785 117),Z3883⟩,⟨⟨(R Z969 u87 87),Z6310,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2014,(R Z7604 u64 64),Z2014,Z2014⟩,(R u121 Z2940 121),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4726 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z6418,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2068,(R Z7677 u64 64),Z2068,Z2068⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z262 78),Z5182,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u26 Z1313 26),Z6781,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u107 Z2439 107),Z3384⟩,⟨⟨(R u68 Z574 68),(R (R Z5706 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1680,(R Z7117 u64 64),Z1680,Z1680⟩,(R Z2716 u124 124),Z3735⟩,⟨⟨Z747,(R Z6028 u64 64),Z747,Z747⟩,⟨(R u117 Z1909 117),(R Z7433 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2844 117),(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4971 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,Z6542,Z1114,Z1114⟩,⟨Z2152,Z7754,Z2152,Z2152⟩,Z3196⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5461 u27 27) u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1476,(R Z6883 u64 64),Z1476,Z1476⟩,(R u57 (R u53 Z2512 53) 57),Z3445⟩,⟨⟨(R u78 Z631 78),(R Z5778 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1760 u106 106),Z7194,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2738 117),Z3789⟩,⟨⟨Z811,Z6138,Z811,Z811⟩,⟨Z1954,(R Z7475 u46 46),Z1954,Z1954⟩,Z2903,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5016 u15 15) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1135 23),(R Z6626 u64 64),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u107 Z2237 107),Z7784,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3247⟩,⟨⟨(R u68 Z377 68),(R (R Z5529 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1515 32),(R Z7000 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2601,Z3593⟩,⟨⟨(R u78 Z687 78),Z5837,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1818,Z7295,Z1818,Z1818⟩,(R u53 Z2757 53),Z3866⟩,⟨⟨(R Z911 u90 90),Z6254,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1986,Z7525,Z1986,Z1986⟩,(R u57 Z2926 57),Z4540⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z5090 u27 27),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z6686 u64 64),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2325,(R Z7826 u64 64),Z2325,Z2325⟩,Z3331⟩,⟨⟨Z436,(R (R Z5581 u60 60) u124 124),Z436,Z436⟩,⟨(R (R Z1600 u87 87) u96 96),Z7068,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,Z2661,Z3651⟩,⟨⟨(R u78 Z703 78),Z5962,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u68 Z1859 68),(R Z7396 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2789 117),(R Z3935 u106 106)⟩,⟨⟨(R u68 Z1008 68),Z6326,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2027,(R Z7631 u64 64),Z2027,Z2027⟩,(R u121 Z2945 121),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,(R Z6446 u64 64),Z1087,Z1087⟩,⟨(R Z2080 u112 112),(R Z7682 u46 46),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z269 78),(R (R Z5191 u60 60) u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1390 u92 92),Z6823,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2443,Z3412⟩,⟨⟨(R u68 Z587 68),(R Z5716 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),(R Z7144 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2722 53),Z3741⟩,⟨⟨Z751,Z6054,Z751,Z751⟩,⟨(R u117 Z1917 117),Z7448,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2880 u64 64),(R Z4316 u27 27)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4978 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,Z6558,Z1119,Z1119⟩,⟨(R u107 Z2217 107),(R Z7759 u46 46),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3204⟩,⟨⟨(R u4 Z346 4),(R (R Z5472 u27 27) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1497,Z6934,Z1497,Z1497⟩,(R u121 (R u117 Z2538 117) 121),Z3488⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5783 u60 60) u106 106) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1764 u106 106),(R Z7237 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2742 117),Z3806⟩,⟨⟨(R u65 Z843 65),Z6158,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,Z7480,Z1966,Z1966⟩,Z2907,Z4417⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5030 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1147 23),Z6642,(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R u107 Z2241 107),(R Z7790 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3263⟩,⟨⟨(R u1 Z389 1),(R (R Z5539 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u78 Z1536 78),(R Z7008 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2608,Z3613⟩,⟨⟨(R u78 Z691 78),(R (R Z5861 u60 60) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1828 4),(R Z7306 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2761 53),Z3875⟩,⟨⟨(R Z916 u90 90),Z6270,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z2004,(R Z7538 u64 64),Z2004,Z2004⟩,(R u121 Z2930 121),Z4552⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5135 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6702,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2346,(R Z7836 u64 64),Z2346,Z2346⟩,Z3351⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5658,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z7077,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,Z2667,Z3677⟩,⟨⟨Z734,Z5978,Z734,Z734⟩,⟨(R u68 Z1864 68),Z7405,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2809 53),(R Z4076 u15 15)⟩,⟨⟨Z1023,Z6342,Z1023,Z1023⟩,⟨(R u48 Z2032 48),Z7649,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 (R u26 Z2953 26) 57),(R (R Z4698 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4710 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z6378,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u48 Z2047 48),(R Z7659 u64 64),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨⟨Z225,Z5147,Z225,Z225⟩,⟨(R u121 Z1279 121),(R Z6730 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7842 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3359⟩,⟨⟨Z522,Z5686,Z522,Z522⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7089,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2696,Z3707⟩,⟨⟨Z739,Z6002,Z739,Z739⟩,⟨(R u53 Z1885 53),Z7424,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2820 53),(R Z4108 u15 15)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4955 u15 15) u27 27),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R Z6478 u46 46),Z1100,Z1100⟩,⟨(R u57 Z2102 57),Z7735,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z322,(R Z5430 u27 27),Z322,Z322⟩,⟨Z1450,(R Z6855 u64 64),Z1450,Z1450⟩,(R Z2451 u112 112),Z3422⟩,⟨⟨Z619,(R (R Z5744 u60 60) u124 124),Z619,Z619⟩,⟨Z1718,Z7164,Z1718,Z1718⟩,(R u53 Z2728 53),Z3762⟩,⟨⟨Z756,Z6094,Z756,Z756⟩,⟨Z1936,(R Z7457 u46 46),Z1936,Z1936⟩,Z2893,(R (R (R Z4358 u27 27) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5001 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z6586 u46 46),Z1125,Z1125⟩,⟨(R u107 Z2224 107),(R (R Z7765 u46 46) u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3211⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5496 u27 27) u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1502 32),(R Z6967 u46 46),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2572,Z3530⟩,⟨⟨(R u78 Z680 78),Z5827,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1790 u43 43),(R Z7271 u64 64),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u117 Z2748 117),Z3830⟩,⟨⟨Z859,Z6202,Z859,Z859⟩,⟨Z1974,(R Z7487 u64 64),Z1974,Z1974⟩,(R u57 Z2914 57),Z4481⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z6662,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2295,Z7801,Z2295,Z2295⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u65 Z421 65),(R Z5550 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1557 32),(R Z7030 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2621,Z3633⟩,⟨⟨(R u78 Z696 78),(R (R Z5869 u60 60) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1837 4),Z7365,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2782 117),Z3880⟩,⟨⟨(R Z966 u87 87),Z6294,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2011,(R Z7577 u64 64),Z2011,Z2011⟩,(R u121 Z2937 121),(R Z4585 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4720,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),Z6394,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2059,Z7673,Z2059,Z2059⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z251,(R (R Z5169 u60 60) u124 124),Z251,Z251⟩,⟨(R u28 (R u26 Z1300 26) 28),(R Z6747 u64 64),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u48 Z2409 48),(R (R Z7850 u46 46) u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3376⟩,⟨⟨(R u107 Z535 107),(R (R Z5699 u60 60) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7112,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2713 u124 124),Z3726⟩,⟨⟨Z744,Z6018,Z744,Z744⟩,⟨(R u117 Z1903 117),(R Z7430 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2834 117),(R (R (R Z4112 u15 15) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4967 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1108,(R Z6492 u64 64),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z7747 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z332 u87 87),(R (R (R Z5451 u27 27) u60 60) u124 124),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1472,(R Z6877 u64 64),Z1472,Z1472⟩,(R u48 Z2472 48),Z3428⟩,⟨⟨(R u78 Z627 78),Z5752,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1735,Z7173,Z1735,Z1735⟩,(R u53 Z2735 53),Z3778⟩,⟨⟨(R u78 Z785 78),Z6114,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1949 u46 46),Z7465,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2899,Z4392⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5009 u15 15) u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1130 23),(R Z6614 u46 46),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u107 Z2233 107),(R Z7781 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z5505 u27 27),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1509,(R Z6978 u46 46),Z1509,Z1509⟩,Z2582,Z3566⟩,⟨⟨(R u78 Z684 78),(R (R Z5832 u60 60) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u107 Z1805 107),(R (R Z7289 u46 46) u64 64),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u53 Z2754 53),Z3837⟩,⟨⟨(R Z887 u20 20),(R Z6232 u64 64),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1981,Z7506,Z1981,Z1981⟩,(R u57 Z2920 57),Z4521⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1224,(R Z6674 u46 46),Z1224,Z1224⟩,⟨(R Z2319 u46 46),(R (R Z7814 u46 46) u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3319⟩,⟨⟨(R u65 Z428 65),(R (R Z5574 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1592,(R Z7052 u64 64),Z1592,Z1592⟩,Z2649,Z3644⟩,⟨⟨(R u78 Z700 78),Z5923,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1853 68),(R Z7387 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2786 117),Z3884⟩,⟨⟨(R u68 Z999 68),Z6314,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2024,(R Z7617 u64 64),Z2024,Z2024⟩,(R u121 Z2942 121),(R (R Z4640 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4727 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z6422,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2072,(R Z7678 u46 46),Z2072,Z2072⟩,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u78 Z263 78),(R (R Z5187 u60 60) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1381,Z6787,Z1381,Z1381⟩,(R u107 Z2440 107),Z3385⟩,⟨⟨(R u68 Z577 68),Z5707,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),Z7131,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2717 u124 124),Z3737⟩,⟨⟨Z748,Z6042,Z748,Z748⟩,⟨(R u117 Z1911 117),Z7445,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2846 117),Z4147⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4973 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,Z6546,Z1116,Z1116⟩,⟨(R Z2157 u46 46),(R Z7755 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3197⟩,⟨⟨(R u4 Z340 4),(R (R Z5468 u27 27) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1487,Z6886,Z1487,Z1487⟩,(R u57 (R u53 Z2518 53) 57),Z3446⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1761,Z7199,Z1761,Z1761⟩,(R u117 Z2739 117),Z3799⟩,⟨⟨(R u1 Z814 1),Z6146,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,Z7476,Z1961,Z1961⟩,Z2904,(R (R Z4411 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1136 23),Z6630,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R u107 Z2238 107),(R Z7786 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3258⟩,⟨⟨(R u68 Z378 68),Z5531,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u26 Z1518 26),Z7003,(R u26 Z1518 26),(R u26 Z1518 26)⟩,Z2602,Z3594⟩,⟨⟨(R u78 Z688 78),(R (R Z5854 u60 60) u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1822 4),Z7297,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2758 53),Z3868⟩,⟨⟨Z913,Z6258,Z913,Z913⟩,⟨Z1995,(R Z7527 u46 46),Z1995,Z1995⟩,(R u57 Z2927 57),(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5099 u27 27) u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z6690 u46 46),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2342,(R (R Z7829 u46 46) u64 64),Z2342,Z2342⟩,Z3337⟩,⟨⟨Z440,(R (R Z5584 u60 60) u124 124),Z440,Z440⟩,⟨(R (R Z1601 u87 87) u96 96),Z7070,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2662,Z3671⟩,⟨⟨(R u78 Z704 78),Z5966,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u68 Z1860 68),(R Z7397 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2806,(R (R Z3963 u60 60) u124 124)⟩,⟨⟨(R u68 Z1012 68),Z6330,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2028,Z7646,Z2028,Z2028⟩,Z2946,(R (R Z4682 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4907 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z6454,Z1088,Z1088⟩,⟨(R Z2081 u112 112),(R Z7683 u46 46),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z274 78),Z5192,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1391 u92 92),(R Z6825 u46 46),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u107 Z2444 107),Z3413⟩,⟨⟨(R u68 Z590 68),(R (R Z5729 u60 60) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1700 65),(R Z7151 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2724 53),Z3756⟩,⟨⟨Z752,Z6070,Z752,Z752⟩,⟨Z1919,(R Z7449 u46 46),Z1919,Z1919⟩,(R Z2881 u64 64),(R Z4346 u27 27)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4991 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1121,Z6562,Z1121,Z1121⟩,⟨(R u107 Z2219 107),Z7760,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3205⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5485 u27 27) u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1498,Z6936,Z1498,Z1498⟩,(R u121 (R u117 Z2544 117) 121),Z3489⟩,⟨⟨Z637,(R Z5785 u106 106),Z637,Z637⟩,⟨Z1765,(R Z7256 u64 64),Z1765,Z1765⟩,(R u117 Z2743 117),Z3823⟩,⟨⟨(R u65 Z845 65),Z6162,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R Z7482 u64 64),Z1968,Z1968⟩,Z2908,Z4419⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5031 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1151 23),Z6646,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2242,(R Z7791 u46 46),Z2242,Z2242⟩,Z3292⟩,⟨⟨(R u1 Z392 1),Z5540,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u78 Z1546 78),(R Z7015 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2610,Z3614⟩,⟨⟨(R u78 Z692 78),Z5862,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1831 4),(R Z7342 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2762 53),Z3876⟩,⟨⟨Z917,Z6274,Z917,Z917⟩,⟨Z2005,(R Z7551 u64 64),Z2005,Z2005⟩,(R u121 Z2932 121),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5137,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6706 u64 64),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2347,(R Z7837 u46 46),Z2347,Z2347⟩,Z3352⟩,⟨⟨Z493,(R (R Z5660 u60 60) u124 124),Z493,Z493⟩,⟨(R u32 Z1609 32),Z7079,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R (R Z2690 u20 20) u60 60),Z3684⟩,⟨⟨Z735,Z5982,Z735,Z735⟩,⟨Z1865,Z7406,Z1865,Z1865⟩,(R u53 (R u23 Z2810 23) 53),(R Z4080 u15 15)⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R Z6346 u64 64),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u48 Z2038 48),(R Z7651 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z2954 57),(R (R Z4699 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4711 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z6382,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u48 Z2050 48),Z7664,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2999⟩,⟨⟨Z228,(R (R (R Z5154 u60 60) u106 106) u124 124),Z228,Z228⟩,⟨(R u121 Z1280 121),Z6733,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z7843 u46 46),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u107 Z526 107),Z5694,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z7091 u46 46),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2698,Z3710⟩,⟨⟨Z740,Z6006,Z740,Z740⟩,⟨(R u53 Z1888 53),Z7427,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 (R u23 Z2821 23) 53),(R (R (R Z4109 u15 15) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4958 u15 15) u27 27),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1104,Z6486,Z1104,Z1104⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7738,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3158⟩,⟨⟨(R Z328 u87 87),(R Z5443 u27 27),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1469,(R Z6862 u64 64),Z1469,Z1469⟩,(R u48 Z2459 48),Z3424⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5745,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1723,(R Z7166 u64 64),Z1723,Z1723⟩,(R u53 Z2729 53),Z3763⟩,⟨⟨Z757,(R Z6098 u64 64),Z757,Z757⟩,⟨Z1937,Z7458,Z1937,Z1937⟩,Z2894,(R (R (R Z4360 u27 27) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5002 u15 15) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1126,Z6602,Z1126,Z1126⟩,⟨(R u107 Z2225 107),(R Z7767 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5500 u27 27) u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1504 32),Z6968,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2573,Z3531⟩,⟨⟨(R u78 Z681 78),(R (R Z5829 u60 60) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u107 Z1796 107),(R Z7277 u64 64),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u117 Z2750 117),Z3832⟩,⟨⟨Z864,Z6210,Z864,Z864⟩,⟨Z1975,(R Z7488 u64 64),Z1975,Z1975⟩,(R u57 Z2916 57),Z4500⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5046 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),Z6666,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2308,(R Z7802 u64 64),Z2308,Z2308⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z5563 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R (R Z7033 u46 46) u64 64),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,Z2623,Z3635⟩,⟨⟨(R u78 Z697 78),(R (R Z5870 u60 60) u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1838 4),(R Z7369 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2783 117),Z3881⟩,⟨⟨Z967,Z6298,Z967,Z967⟩,⟨Z2012,(R Z7596 u64 64),Z2012,Z2012⟩,(R u121 Z2938 121),(R Z4587 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4722 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R Z6398 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2060,(R Z7674 u46 46),Z2060,Z2060⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z253 u14 14),Z5171,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z6763 u64 64),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2415,(R (R Z7851 u46 46) u64 64),Z2415,Z2415⟩,Z3380⟩,⟨⟨(R u107 Z538 107),(R (R Z5702 u60 60) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1659,(R Z7114 u46 46),Z1659,Z1659⟩,(R Z2714 u124 124),Z3729⟩,⟨⟨Z745,Z6022,Z745,Z745⟩,⟨(R u117 Z1905 117),Z7431,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2835 117),(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4968 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1110,Z6534,Z1110,Z1110⟩,⟨(R u121 Z2128 121),(R Z7750 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z334,(R Z5453 u27 27),Z334,Z334⟩,⟨Z1473,(R (R Z6880 u46 46) u64 64),Z1473,Z1473⟩,(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3441⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1738,(R Z7187 u64 64),Z1738,Z1738⟩,(R u53 Z2736 53),Z3780⟩,⟨⟨(R u78 Z786 78),Z6122,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1951,(R Z7467 u64 64),Z1951,Z1951⟩,Z2901,Z4408⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5011 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1132 23),Z6618,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u107 Z2235 107),Z7782,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3237⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5506 u27 27) u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6981 u64 64),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,Z2585,Z3589⟩,⟨⟨(R u78 Z685 78),Z5833,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u107 Z1808 107),(R Z7291 u64 64),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u53 Z2755 53),Z3854⟩,⟨⟨Z891,Z6234,Z891,Z891⟩,⟨Z1982,(R Z7508 u46 46),Z1982,Z1982⟩,(R u57 Z2921 57),Z4523⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1229 u87 87) u96 96),Z6678,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2320 u46 46),(R Z7816 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3321⟩,⟨⟨(R u65 Z430 65),Z5576,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1595,Z7053,Z1595,Z1595⟩,Z2659,Z3645⟩,⟨⟨(R u78 Z701 78),Z5954,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u68 Z1854 68),(R Z7391 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2787 117),Z3885⟩,⟨⟨(R u68 Z1002 68),Z6318,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2025,(R Z7619 u46 46),Z2025,Z2025⟩,(R u121 Z2943 121),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4728 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u87 87),Z6426,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2077 u112 112),Z7679,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z264,Z5188,Z264,Z264⟩,⟨(R Z1388 u92 92),(R Z6792 u64 64),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2441,Z3386⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),Z7134,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2718 u124 124),Z3738⟩,⟨⟨Z749,Z6046,Z749,Z749⟩,⟨(R u117 Z1913 117),Z7446,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2859,Z4175⟩⟩,⟨⟨⟨Z88,(R (R (R Z4976 u15 15) u60 60) u124 124),Z88,Z88⟩,⟨Z1117,Z6550,Z1117,Z1117⟩,⟨(R Z2161 u46 46),Z7756,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3199⟩,⟨⟨(R u4 Z341 4),(R (R (R (R Z5470 u27 27) u60 60) u106 106) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1495,(R Z6900 u64 64),Z1495,Z1495⟩,(R u57 (R u53 Z2524 53) 57),Z3477⟩,⟨⟨(R u78 Z633 78),(R Z5781 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1762 u106 106),(R Z7201 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2740 117),Z3801⟩,⟨⟨Z833,Z6150,Z833,Z833⟩,⟨Z1963,(R Z7478 u64 64),Z1963,Z1963⟩,Z2905,(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5019 u15 15) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1137 23),Z6634,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u107 Z2239 107),(R Z7787 u46 46),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3259⟩,⟨⟨(R u68 Z379 68),Z5534,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u78 Z1534 78),Z7004,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2606,Z3595⟩,⟨⟨(R u78 Z689 78),(R (R Z5857 u60 60) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1825 4),Z7301,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2759 53),Z3873⟩,⟨⟨(R Z914 u90 90),Z6262,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1996,Z7528,Z1996,Z1996⟩,(R u57 Z2928 57),(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5112 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1234 u96 96),(R Z6694 u46 46),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2344,(R Z7831 u64 64),Z2344,Z2344⟩,Z3339⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5585 u60 60) u124 124),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R Z1603 u87 87) u96 96),Z7072,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,Z2665,Z3672⟩,⟨⟨Z732,Z5970,Z732,Z732⟩,⟨(R u68 Z1862 68),Z7401,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2807 53),(R (R Z4064 u15 15) u27 27)⟩,⟨⟨(R u68 Z1015 68),(R Z6334 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2029,Z7647,Z2029,Z2029⟩,(R u57 Z2951 57),(R (R Z4684 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4909 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z6462,Z1090,Z1090⟩,⟨(R Z2082 u112 112),(R (R Z7684 u46 46) u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z277,(R (R Z5421 u27 27) u106 106),Z277,Z277⟩,⟨(R Z1392 u92 92),(R Z6828 u64 64),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u107 Z2445 107),Z3415⟩,⟨⟨(R Z595 u92 92),Z5730,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1703 65),(R Z7157 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2725 53),Z3758⟩,⟨⟨Z753,Z6074,Z753,Z753⟩,⟨Z1924,Z7450,Z1924,Z1924⟩,(R Z2883 u64 64),(R Z4350 u27 27)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4992 u15 15) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1122,(R Z6566 u64 64),Z1122,Z1122⟩,⟨(R u107 Z2220 107),(R Z7762 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3206⟩,⟨⟨(R u4 Z351 4),(R Z5487 u27 27),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1499,Z6940,Z1499,Z1499⟩,(R u121 (R u117 Z2550 117) 121),Z3495⟩,⟨⟨Z641,(R (R (R Z5787 u60 60) u106 106) u124 124),Z641,Z641⟩,⟨(R Z1787 u43 43),Z7259,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u117 Z2744 117),Z3826⟩,⟨⟨(R u65 Z849 65),(R Z6166 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,(R Z7483 u46 46),Z1971,Z1971⟩,Z2909,Z4420⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5033 u15 15) u60 60) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u23 Z1153 23),(R Z6650 u64 64),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u48 Z2253 48),(R (R Z7793 u46 46) u64 64),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u1 Z398 1),Z5541,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7021 u64 64),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2611,Z3619⟩,⟨⟨(R u78 Z693 78),(R (R Z5866 u60 60) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1833 4),Z7359,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2763 53),Z3877⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z6278 u46 46),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2007,(R Z7556 u64 64),Z2007,Z2007⟩,(R u121 Z2933 121),(R (R (R Z4578 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5142,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1274 121),(R Z6708 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u78 Z2383 78),(R Z7838 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3353⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z5661,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7080,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2691 u20 20) u60 60),Z3689⟩,⟨⟨Z736,Z5990,Z736,Z736⟩,⟨Z1871,(R Z7407 u46 46),Z1871,Z1871⟩,(R u53 Z2817 53),(R (R Z4084 u15 15) u106 106)⟩,⟨⟨(R u53 Z1030 53),Z6354,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u48 Z2041 48),Z7654,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u57 (R u26 Z2955 26) 57),(R (R Z4700 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4712 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z6386 u46 46),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z2053,(R Z7666 u64 64),Z2053,Z2053⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z249 u14 14),(R Z5156 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1282 u90 90),Z6734,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2403 48),(R (R Z7845 u46 46) u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3373⟩,⟨⟨(R u107 Z529 107),(R (R Z5695 u60 60) u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u32 Z1620 32),Z7092,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2704,Z3712⟩,⟨⟨Z741,Z6010,Z741,Z741⟩,⟨(R u53 Z1891 53),Z7428,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 (R u23 Z2822 23) 53),(R (R (R Z4110 u15 15) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z4963 u15 15) u27 27) u60 60) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R Z6489 u64 64),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7740 u64 64),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z329,(R Z5446 u27 27),Z329,Z329⟩,⟨Z1470,(R Z6868 u64 64),Z1470,Z1470⟩,(R u48 Z2461 48),Z3425⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5747 u60 60) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1729,(R (R Z7169 u46 46) u64 64),Z1729,Z1729⟩,(R u53 Z2731 53),Z3775⟩,⟨⟨Z758,(R Z6100 u64 64),Z758,Z758⟩,⟨(R Z1945 u46 46),(R Z7460 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2895,(R Z4364 u27 27)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5004 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,Z6606,Z1127,Z1127⟩,⟨(R u107 Z2228 107),(R Z7768 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5503 u27 27) u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u26 Z1505 26),(R Z6970 u64 64),(R u26 Z1505 26),(R u26 Z1505 26)⟩,Z2576,Z3536⟩,⟨⟨(R u78 Z682 78),Z5830,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u107 Z1799 107),(R Z7282 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2751 117),Z3833⟩,⟨⟨(R u26 Z873 26),(R Z6218 u46 46),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1976,Z7502,Z1976,Z1976⟩,(R u57 Z2917 57),(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5048 u15 15) u60 60) u124 124),Z175,Z175⟩,⟨(R u32 Z1202 32),(R Z6669 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2316 u46 46),(R Z7804 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3317⟩,⟨⟨(R u65 Z424 65),Z5564,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u23 Z1568 23),(R Z7035 u64 64),(R u23 Z1568 23),(R u23 Z1568 23)⟩,Z2639,Z3641⟩,⟨⟨(R u78 Z698 78),Z5871,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1848 68),(R Z7376 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2784 117),Z3882⟩,⟨⟨(R Z968 u87 87),Z6302,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2013,(R Z7601 u46 46),Z2013,Z2013⟩,(R u121 Z2939 121),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4724 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z6410,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2062,Z7675,Z2062,Z2062⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R Z254 u14 14),(R (R Z5180 u60 60) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u26 Z1305 26),(R Z6778 u64 64),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u107 Z2438 107),(R Z7852 u64 64),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3382⟩,⟨⟨Z540,(R (R Z5705 u60 60) u124 124),Z540,Z540⟩,⟨(R u1 Z1663 1),Z7115,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2715,Z3733⟩,⟨⟨Z746,(R Z6026 u64 64),Z746,Z746⟩,⟨(R u117 Z1907 117),Z7432,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2843 117),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4969 u15 15) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,Z6538,Z1113,Z1113⟩,⟨Z2151,(R Z7753 u64 64),Z2151,Z2151⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z335 4),(R Z5456 u27 27),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1475,(R Z6882 u64 64),Z1475,Z1475⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3443⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1744,Z7193,Z1744,Z1744⟩,(R u117 Z2737 117),Z3782⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6130,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1952,(R Z7473 u64 64),Z1952,Z1952⟩,Z2902,(R (R Z4409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5013 u15 15) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1134 23),Z6622,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u107 Z2236 107),(R Z7783 u46 46),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3246⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5507 u27 27) u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6995,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,Z2599,Z3591⟩,⟨⟨(R u78 Z686 78),(R (R Z5836 u60 60) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1814,(R Z7292 u64 64),Z1814,Z1814⟩,(R u53 Z2756 53),Z3861⟩,⟨⟨Z897,Z6246,Z897,Z897⟩,⟨Z1984,(R Z7511 u64 64),Z1984,Z1984⟩,(R u57 Z2922 57),Z4538⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5056 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6682,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2322,(R Z7822 u64 64),Z2322,Z2322⟩,Z3323⟩,⟨⟨(R u65 Z431 65),(R (R Z5578 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1598,(R Z7067 u64 64),Z1598,Z1598⟩,Z2660,Z3647⟩,⟨⟨(R u78 Z702 78),Z5958,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u68 Z1857 68),(R (R Z7394 u46 46) u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2788 117),Z3886⟩,⟨⟨(R u68 Z1006 68),Z6322,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2026,(R Z7622 u64 64),Z2026,Z2026⟩,(R u121 Z2944 121),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4731,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z6434 u46 46),Z1076,Z1076⟩,⟨(R Z2078 u112 112),(R Z7681 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z268 78),Z5189,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1389 u92 92),(R Z6805 u64 64),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2442,Z3390⟩,⟨⟨(R u68 Z583 68),(R Z5715 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1694 65),(R Z7136 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2721 53),Z3739⟩,⟨⟨Z750,Z6050,Z750,Z750⟩,⟨(R u117 Z1914 117),Z7447,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2878,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4977 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,(R Z6554 u46 46),Z1118,Z1118⟩,⟨(R u107 Z2216 107),(R Z7758 u64 64),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3200⟩,⟨⟨(R u4 Z345 4),(R (R Z5471 u27 27) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1496,(R Z6916 u64 64),Z1496,Z1496⟩,(R u57 (R u53 Z2525 53) 57),Z3483⟩,⟨⟨(R u78 Z634 78),(R Z5782 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1763 u106 106),(R Z7234 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2741 117),Z3803⟩,⟨⟨(R u65 Z840 65),(R Z6154 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R Z7479 u46 46),Z1965,Z1965⟩,Z2906,Z4416⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5020 u15 15) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u23 Z1146 23),(R Z6638 u46 46),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u107 Z2240 107),Z7788,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3260⟩,⟨⟨Z387,Z5536,Z387,Z387⟩,⟨Z1535,(R Z7005 u46 46),Z1535,Z1535⟩,Z2607,Z3596⟩,⟨⟨(R u78 Z690 78),(R (R Z5860 u60 60) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1827 4),Z7305,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2760 53),Z3874⟩,⟨⟨(R Z915 u90 90),Z6266,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2001,(R Z7530 u64 64),Z2001,Z2001⟩,(R u57 Z2929 57),Z4548⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5113,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2345,(R Z7833 u46 46),Z2345,Z2345⟩,Z3341⟩,⟨⟨(R u78 Z467 78),Z5586,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z7076,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,Z2666,Z3675⟩,⟨⟨Z733,Z5974,Z733,Z733⟩,⟨(R u68 Z1863 68),Z7403,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2808 53),(R Z4068 u15 15)⟩,⟨⟨(R Z1018 u92 92),Z6338,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2030,(R Z7648 u46 46),Z2030,Z2030⟩,(R u57 Z2952 57),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4918 u15 15) u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z6470,Z1093,Z1093⟩,⟨(R u57 Z2089 57),(R Z7686 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z281,(R Z5423 u27 27),Z281,Z281⟩,⟨Z1393,Z6845,Z1393,Z1393⟩,(R u107 Z2446 107),Z3417⟩,⟨⟨Z599,(R (R Z5740 u60 60) u124 124),Z599,Z599⟩,⟨Z1706,Z7160,Z1706,Z1706⟩,(R u53 Z2726 53),Z3759⟩,⟨⟨Z754,Z6078,Z754,Z754⟩,⟨Z1925,(R Z7452 u64 64),Z1925,Z1925⟩,Z2891,(R Z4352 u27 27)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4994 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1123,(R Z6568 u64 64),Z1123,Z1123⟩,⟨(R u107 Z2221 107),(R Z7763 u46 46),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3208⟩,⟨⟨(R u4 Z352 4),(R Z5494 u27 27),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1500,(R Z6945 u64 64),Z1500,Z1500⟩,(R u121 (R u117 Z2551 117) 121),Z3505⟩,⟨⟨Z651,(R Z5788 u106 106),Z651,Z651⟩,⟨Z1788,Z7260,Z1788,Z1788⟩,(R u117 Z2745 117),Z3827⟩,⟨⟨(R u65 Z851 65),Z6174,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,(R Z7484 u46 46),Z1972,Z1972⟩,Z2910,Z4469⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5034 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,Z6654,Z1182,Z1182⟩,⟨(R (R (R Z2266 u12 12) u43 43) u60 60),(R Z7795 u64 64),(R (R (R Z2266 u12 12) u43 43) u60 60),(R (R (R Z2266 u12 12) u43 43) u60 60)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z7023 u46 46),Z1553,Z1553⟩,Z2613,Z3620⟩,⟨⟨(R u78 Z694 78),(R (R Z5867 u60 60) u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1834 4),(R Z7361 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2780 117),Z3878⟩,⟨⟨Z958,Z6282,Z958,Z958⟩,⟨Z2008,(R (R Z7563 u46 46) u64 64),Z2008,Z2008⟩,(R u121 Z2934 121),(R (R (R Z4579 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5143,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1276 121),(R Z6710 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u78 Z2384 78),(R (R Z7839 u46 46) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3355⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z5669 u60 60) u106 106) u124 124),(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7081 u64 64),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2692 u20 20) u60 60),Z3691⟩,⟨⟨Z737,Z5994,Z737,Z737⟩,⟨(R u53 Z1874 53),(R Z7410 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2818 53),(R Z4092 u15 15)⟩,⟨⟨(R u53 Z1032 53),Z6362,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u48 Z2044 48),(R Z7656 u46 46),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 (R u26 Z2956 26) 57),Z4704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22911 ok22911)
