import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36956 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244349) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 918836583800078394) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028805) (lf 140751984681048) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 1153009475872096282) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403029131) (lf 3424615) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 1026938370838528086) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 7969660050658608447502) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449731119) (lf 7674728328156437577760) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 13690830853) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 124809469083662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061472918) (lf 1153029266276384782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 104465416552496) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894357) (lf 131948912164910) (lf 12684894357) (lf 12684894357)) (node (lf 1548475) (lf 1022435873809694758) (lf 1548475) (lf 1548475)) (node (lf 123710025113761) (lf 999907978860085268) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260681) (lf 140750105575484) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 126456320278586) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1152999579327774732) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 1153035864151556122) (lf 893027) (lf 893027))) (node (node (lf 1679501) (lf 3506545) (lf 1679501) (lf 1679501)) (node (lf 3691405347) (lf 8855464099248444571744) (lf 3691405347) (lf 3691405347)) (node (lf 712787) (lf 7231817309306648477710) (lf 712787) (lf 712787)) (node (lf 141303419347177) (lf 999917875270189088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 819738705199775878) (lf 1008926172358901850) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 1044959918052671508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905540248) (lf 5682272796012252938260) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528305946681) (lf 7969840217733447778360) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 157232310435854) (lf 126451891093550) (lf 157232310435854) (lf 157232310435854)) (node (lf 175925618933792) (lf 104465953480760) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892579) (lf 7305631311597431685142) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 140751985426520) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3473749) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 123158993305676) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 1153018271025725452) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 8560036935707285307424) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 3219847) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 9372026979807314968678) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241853509) (lf 6789149494732342476814) (lf 6241853509) (lf 6241853509)) (node (lf 958515) (lf 140750240383012) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 125353386246244) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 1022424877887946778) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331868874) (lf 7674566191972782178324) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 210015244730486) (lf 936849883737489464) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12013838499) (lf 1008905279020580916) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 1044959920737026108) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 999900282412793878) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 1153049061109858372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3342685) (lf 1253509) (lf 1253509)) (node (lf 15906349197) (lf 14630469710) (lf 15906349197) (lf 15906349197)) (node (lf 44535523139599) (lf 999913475881435148) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177957) (lf 999900283083882528) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 981883683739484212) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 1022398488803180558) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 999900281875922958) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 855785096081768496) (lf 2056419) (lf 2056419))) (node (node (lf 6107389979) (lf 1089656) (lf 6107389979) (lf 6107389979)) (node (lf 11585104749883086422042) (lf 137999447457824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139653010940118) (lf 828743701471100948) (lf 139653010940118) (lf 139653010940118)) (node (lf 17249059056) (lf 122058542907452) (lf 17249059056) (lf 17249059056))) (node (node (lf 125906229469349) (lf 112162400469046) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 140752723673156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 936831192039817238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391797) (lf 1153049061915164752) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 1008908577555464250) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 138004279394396) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 1153018271965249562) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624270987) (lf 3359083) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 131955757547606) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353741) (lf 5903633721598635327502) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 8560172043696106668064) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 123151745400837) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 1022399588717477908) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 936826793993306126) (lf 5973401673) (lf 5973401673)) (node (lf 8523800663) (lf 999906881227489328) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971266199692) (lf 117655797940270) (lf 87971266199692) (lf 87971266199692)) (node (lf 139650796044470) (lf 1022418282294476848) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345441441) (lf 140747421220884) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195149) (lf 972885284402954308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3440975) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 139650460008506) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1153002877862707212) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 122056126201882) (lf 909411) (lf 909411))) (node (node (lf 3154239499) (lf 3473779) (lf 3154239499) (lf 3154239499)) (node (lf 12282405043) (lf 131956428636256) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 999883789201260558) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 140748226527264) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 1026943869403299936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 1022418280549646358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866572952) (lf 675621314140225556) (lf 123159866572952) (lf 123159866572952)) (node (lf 13872496543863466033208) (lf 936853188446388280) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 270353) (lf 139646433427502) (lf 270353) (lf 270353)) (node (lf 13624713411) (lf 972878681226281016) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 1153009475603660822) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326231) (lf 127558248546408) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3424599) (lf 204817) (lf 204817)) (node (lf 12684976293) (lf 125358016593996) (lf 12684976293) (lf 12684976293)) (node (lf 114912724082885) (lf 999900281741705228) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 7231916398394055458848) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (node (lf 93089501971846011145191444) (lf 139654083887216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852498965) (lf 7674593210272011567118) (lf 7852498965) (lf 7852498965)) (node (lf 811091) (lf 1153018272770555942) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 15301927012) (lf 10805780629) (lf 10805780629)) (node (lf 833265998702641304) (lf 140752723329050) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956382669815962) (lf 1153009475469443092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953151) (lf 999917876880801848) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351717) (lf 963869284357554228) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 114361960783952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 999902481436082198) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 1153040265150922822) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384593) (lf 3440993) (lf 1384593) (lf 1384593)) (node (lf 1062952877965000844) (lf 15301640270) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12322920481182758551566) (lf 8560262104693537964044) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941733) (lf 7674692299359418548256) (lf 1941733) (lf 1941733))) (node (node (lf 1812111379) (lf 12214255621) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 1022408384407977998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 999902480899211278) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 999900284157624368) (lf 1728691) (lf 1728691))) (node (node (lf 14698111115) (lf 17046741118) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276699) (lf 140752723378208) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800609) (lf 7231970434992514236436) (lf 53332555800609) (lf 53332555800609)) (node (lf 17248944352) (lf 1153029269363392572) (lf 17248944352) (lf 17248944352))) (node (node (lf 30239724216359) (lf 963870383869182006) (lf 30239724216359) (lf 30239724216359)) (node (lf 963880284776317062) (lf 124809469542470) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870067985174806694) (lf 999917874599100438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 1153049062452035672) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 963872582892437562) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 140753059471464) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388457) (lf 1153024869035114522) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 8486529214475047567450) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 7231799294908138962958) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 999907979665391648) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 139647037456462) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1022413882368851988) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 999917874062229518) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 999917876343930928) (lf 7986667575) (lf 7986667575))) (node (node (lf 103364831641740) (lf 1026943867054456878) (lf 103364831641740) (lf 103364831641740)) (node (lf 139650796044470) (lf 1022431476434206768) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214564909216) (lf 7231817313704694988822) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326221) (lf 108864402587718) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 8486466156383682871372) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 693631314603229196) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 6125057710773940551712) (lf 811083) (lf 811083))) (node (node (lf 79174434898054) (lf 3375481) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550856883) (lf 126459138850916) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 7231844330904412749838) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 6936768495413189017636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410071) (lf 15033171973) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 1022435872735952918) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191374874) (lf 7231817312605183361044) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007707) (lf 1044939579503476792) (lf 1007707) (lf 1007707))) (node (node (lf 123156108083344) (lf 8264961099116549947444) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161633475) (lf 1044959920468590648) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 6936768487716607623190) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490079) (lf 8560181070686570725444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598041) (lf 3227993) (lf 598041) (lf 598041)) (node (lf 11879620749) (lf 1080976068808933452) (lf 11879620749) (lf 11879620749)) (node (lf 114912724033677) (lf 140750240186380) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 1153018272367902752) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 3539327) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 1022405085738827788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262308438036) (lf 6936768483318561112078) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023669) (lf 104464745463846) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 15436144742) (lf 14563942553) (lf 14563942553)) (node (lf 33539064487979) (lf 1022418281220735008) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 6936768486617095995412) (lf 6510321741) (lf 6510321741)) (node (lf 140204310257855) (lf 140749837140024) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11342749859) (lf 123157382692916) (lf 11342749859) (lf 11342749859)) (node (lf 1630279) (lf 17181425763) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 122058542596118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 972891874896052304) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3539297) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 139646433427534) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 140746884349964) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 1153024869437767712) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 104463134908430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 936853185627815950) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 7305757426680649449520) (lf 991349) (lf 991349))) (node (node (lf 981886983751221386) (lf 12214255662) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 1022435873675477028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944727638820388896) (lf 1153024868632461332) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293443) (lf 936852082760745020) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952419553286) (lf 8486529194683838267446) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 124809469624400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 1044957169407819798) (lf 66528037642343) (lf 66528037642343)) (lf 3277113)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 8486511182484352008250) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 7674485122781442850828) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 140750240301082) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1207006482650996740) (lf 3408241) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3959857203) (lf 131956025983066) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898653840) (lf 999881590177972238) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192074449) (lf 936836689597956128) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546404981246148614) (lf 1080981567373705302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 1022425976996937748) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297584074776) (lf 140747018567694) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 140752387964976) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127759) (lf 1080989262411497518) (lf 1812127759) (lf 1812127759)) (node (lf 3825606689) (lf 1044959919931719728) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 1153006177068728342) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 114361960726608) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3342673) (lf 122887) (lf 122887)) (node (lf 1400995) (lf 8486484170782192386124) (lf 1400995) (lf 1400995)) (node (lf 51132727140421) (lf 999887087601975308) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 855775199403229216) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 15301804132) (lf 12550824083) (lf 12550824083)) (node (lf 6241853523) (lf 999887087736193038) (lf 6241853523) (lf 6241853523)) (node (lf 9445818464107209818288) (lf 846766896073637924) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972893717) (lf 1144037459715145824) (lf 5972893717) (lf 5972893717)) (node (lf 8120639529) (lf 140752723296278) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066955) (lf 6789122476433113088020) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056379) (lf 1153029269094957112) (lf 2056379) (lf 2056379))) (node (node (lf 2886000675) (lf 8265060178308352278580) (lf 2886000675) (lf 2886000675)) (node (lf 6778560579) (lf 124807321976892) (lf 6778560579) (lf 6778560579)) (node (lf 134705812644005) (lf 1153018271696814102) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 1153040265016705092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3440987) (lf 1253511) (lf 1253511)) (node (lf 15906250893) (lf 1080981565829988430) (lf 15906250893) (lf 15906250893)) (node (lf 8707800064226900869260) (lf 7969885229540465754124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 7305739403486046912544) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 376839) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 1022431474018287628) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788950) (lf 1153018271159943182) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007219) (lf 122056931508262) (lf 2007219) (lf 2007219))) (node (node (lf 3959644179) (lf 16107217008) (lf 3959644179) (lf 3959644179)) (node (lf 11585104750433446281258) (lf 1022425977802244128) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140202833862871) (lf 6936804515414115024916) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099733975230) (lf 882809993186279484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369281699) (lf 12080578612) (lf 15369281699) (lf 15369281699)) (node (lf 56630151012419) (lf 1022435875822960708) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805324288167) (lf 999906879482658838) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309873) (lf 122059750080592) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1812045835) (lf 3457381) (lf 1812045835) (lf 1812045835)) (node (lf 91277957880799342247591950) (lf 8486511197877514797142) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843434513) (lf 5682263785514463297550) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 104464342810656) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 1008918475777507404) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 1022435872199081998) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 140750240202766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958517) (lf 999902483180912688) (lf 958517) (lf 958517))) (node (node (lf 10403094669) (lf 1008918473160097838) (lf 10403094669) (lf 10403094669)) (node (lf 4094124085) (lf 1022418281623388198) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 104463537504276) (lf 123710025179345) (lf 123710025179345)) (node (lf 3383707) (lf 999917877149237308) (lf 3383707) (lf 3383707))) (node (node (lf 819747502366670982) (lf 126456051843126) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5973286983) (lf 138003205554264) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 7231844337501482516506) (lf 62129454227497) (lf 62129454227497)) (lf 3440955))))) (node (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8265060181606887161914) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 140752723837016) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205487591464) (lf 1153012774407028762) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 125358687682646) (lf 3288719401) (lf 3288719401)) (node (lf 101553901350691461164236816) (lf 666610816350584846) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 7969876233336327274528) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 13691297868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1044959917650018318) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798001593970114710) (lf 891790797719519246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 122058542809136) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894349) (lf 8053702702) (lf 12684894349) (lf 12684894349)) (node (lf 1548469) (lf 124805710577702) (lf 1548469) (lf 1548469)) (node (lf 141302345490593) (lf 999913476418306068) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293449) (lf 1044957171957956668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3490125) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 131953878499386) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 6051198665889813790732) (lf 6107537483) (lf 6107537483)) (node (lf 1007725) (lf 972862188082102298) (lf 1007725) (lf 1007725))) (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 125359358771296) (lf 3959840803) (lf 3959840803)) (node (lf 745555) (lf 7674539167076483022862) (lf 745555) (lf 745555)) (node (lf 132507057856721) (lf 8560262115688654241824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963853893275631750) (lf 14630821978) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 140752723279892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 855766402504769556) (lf 123159866687640) (lf 123159866687640)) (node (lf 66527500640313) (lf 846777891189915704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 157231907782670) (lf 15435874350) (lf 157231907782670) (lf 157231907782670)) (node (lf 1597507) (lf 124807321944120) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 7674566193072293806102) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 14899724380) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 11879669925) (lf 8486529206778466173004) (lf 11879669925) (lf 11879669925)) (node (lf 100344827939109294114947140) (lf 855785093665849356) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941675) (lf 1153012774809681952) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 3416479) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 15436021862) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853461) (lf 855775198195269646) (lf 6241853461) (lf 6241853461)) (node (lf 974947) (lf 1153035864822644772) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 15301640197) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 1022431474957811738) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331868826) (lf 7969714097152671875092) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 210015244730478) (lf 999913478834225208) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 11476983971) (lf 1080962874132250676) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 140752723607612) (lf 125907571876035) (lf 125907571876035)) (node (lf 8707908163813707907236) (lf 1153022669743390742) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 7969930297422576746566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384581) (lf 3318163) (lf 1384581) (lf 1384581)) (node (lf 846773498378748044) (lf 1080987063388209230) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535523106831) (lf 8560226075896518934540) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177933) (lf 8560118000500578123808) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252850316) (lf 98964099989511) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 1022399588314824718) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 1153022669206519822) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 7674674293757002055728) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 983047) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 124809469231136) (lf 105016045559987) (lf 105016045559987)) (node (lf 139652943790294) (lf 999900282278576148) (lf 139652943790294) (lf 139652943790294)) (node (lf 17249059040) (lf 140750240579644) (lf 17249059040) (lf 17249059040))) (node (node (lf 15369412773) (lf 100063611830326) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768226848774) (lf 1022431477910601798) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 999913476552523798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 122060286951512) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1080966172667134010) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 17181728860) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 855785094605373466) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 3391851) (lf 11476885643) (lf 11476885643)) (node (lf 7583703057) (lf 14362280022) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 6124994650483552600078) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 7674737335355692335136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 123154362794062) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 1022405086275698708) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 999913476015652878) (lf 8120901719) (lf 8120901719)) (node (lf 8523800631) (lf 1153029268558086192) (lf 8523800631) (lf 8523800631))) (node (node (lf 103364831690900) (lf 14362001454) (lf 103364831690900) (lf 103364831690900)) (node (lf 139650796044470) (lf 1022420481317765168) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345375905) (lf 140752387735572) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244301) (lf 107764890959940) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3457359) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 1035940071326990412) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 675616916093714444) (lf 14698520779) (lf 14698520779)) (node (lf 1007727) (lf 140747823874074) (lf 1007727) (lf 1007727))) (node (node (lf 5301723147) (lf 3506547) (lf 5301723147) (lf 5301723147)) (node (lf 12550840499) (lf 15033368672) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1153006176531857422) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314385) (lf 1044957170078908448) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1022424877619511318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 999881590580625428) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 972881985465417784) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 794657) (lf 17046683694) (lf 794657) (lf 794657)) (node (lf 14161584323) (lf 1022435875017654328) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 6789149499130388987926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359007) (lf 17181687998) (lf 3359007) (lf 3359007)))) (node (node (node (lf 335889) (lf 3473751) (lf 335889) (lf 335889)) (node (lf 11476967565) (lf 8855473095452583051340) (lf 11476967565) (lf 11476967565)) (node (lf 114912724082829) (lf 1153022669072302092) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 7969786161343779700768) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 17046683768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262711205956) (lf 7969741115451901263886) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 811059) (lf 7969822193439333613606) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 1080990363466727526) (lf 12416393365) (lf 12416393365)) (node (lf 101717040758936) (lf 1022407286104293408) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321755) (lf 855774099086278676) (lf 6510321755) (lf 6510321755)) (node (lf 141304358887615) (lf 8560262128882793775160) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894308389) (lf 117659824472116) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 118760007295064) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616135) (lf 1153024868766679062) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359023) (lf 122059078991942) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646737) (lf 3473761) (lf 1646737) (lf 1646737)) (node (lf 1062952877562298508) (lf 15435874382) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12322920481182758518798) (lf 1153040261258608652) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941709) (lf 7969840204539308245024) (lf 1941709) (lf 1941709))) (node (node (lf 3422724115) (lf 12214255623) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 1130494775464869902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 1153024868229808142) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1153022671488221232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698373275) (lf 17046683655) (lf 14698373275) (lf 14698373275)) (node (lf 105015911211163) (lf 1022408385884373028) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 7969840197942238478356) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162371) (lf 999907981544439868) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 1044959921408114758) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1153040261929697302) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 17181687900) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 117660227125306) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 5903597691702104670220) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 972881983452151834) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1206973497100812292) (lf 3539307) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131953274978448) (lf 125358956118106) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080987069898653896) (lf 7305586271203111387150) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488242360368) (lf 8560181050895361425440) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5838675991) (lf 1026938369496236039) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669463) (lf 1022418280415428628) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967257) (lf 1153040261392826382) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 1153040263674527792) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813719) (lf 1080987063388209198) (lf 2214813719) (lf 2214813719)) (node (lf 4094107697) (lf 1022435874480783408) (lf 4094107697) (lf 4094107697)) (node (lf 1153045214564843680) (lf 7674539171474529533974) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162383) (lf 122059079794758) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (node (lf 3154468875) (lf 963882478497087564) (lf 3154468875) (lf 3154468875)) (node (lf 981896882577490058) (lf 6789122472035066576908) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811051) (lf 8560027928508030550048) (lf 811051) (lf 811051))) (node (node (lf 79174434898054) (lf 3408249) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388643) (lf 9371981942711529554020) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7674566188674247294990) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014928) (lf 1153018272636338212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893719) (lf 15033475168) (lf 5972893719) (lf 5972893719)) (node (lf 8120639543) (lf 124804636835862) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388745191309338) (lf 7969687075554907602964) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007675) (lf 140750240546872) (lf 1007675) (lf 1007675))) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 140749837197368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 855780696290361366) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 999913479639531588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598057) (lf 3277145) (lf 598057) (lf 598057)) (node (lf 15906250917) (lf 131955086458956) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323533) (lf 999906878811570188) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 6936804522011184791584) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 1105925) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 1022413881831981068) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 855780695753490446) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 140750240399398) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 1144040758115811430) (lf 14564139161) (lf 14564139161)) (node (lf 33539064487963) (lf 1022420480244023328) (lf 33539064487963) (lf 33539064487963)) (node (lf 1567305453124927564) (lf 855780696156143636) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 140203773386943) (lf 1044957171689521208) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (node (lf 47834058006599) (lf 17181925566) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563297027211302) (lf 140750240268310) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506479) (lf 999917878491414608) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7379454317793767374980) (lf 3375461) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 61026184060967) (lf 17046683726) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 140752387670028) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 891817190561988640) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1022424877082640398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 972881982646845454) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 7674692308155511570480) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797013) (lf 1008908577555300398) (lf 10805797013) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 124805576359972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323098144) (lf 882809990501924884) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3416479) (lf 8560226102284798001212) (lf 3416479) (lf 3416479))) (node (node (lf 100616656707747) (lf 1026920778652483638) (lf 100616656707747) (lf 100616656707747)) (node (lf 1646665) (lf 1044959922079203408) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 140752387751958) (lf 66527500755017) (lf 66527500755017)) (lf 3309881)))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 8855446063959214129210) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 7969633027961332547596) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110232232) (lf 7969876230037792391194) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1155211) (lf 3441009) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 14630715482) (lf 3557187619) (lf 3557187619)) (node (lf 1080987069898621072) (lf 1153003977508569102) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363537) (lf 999913477223612448) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615582834835) (lf 14362001413) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 1022435872601735188) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 1044957168870948878) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 1153049059767681072) (lf 16577781943) (lf 16577781943))) (node (node (lf 1288047087359016974) (lf 125352379449390) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 175925887434800) (lf 140752723509296) (lf 175925887434800) (lf 175925887434800)) (node (lf 811075) (lf 6493974572352735019030) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 140751448555600) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3375445) (lf 188423) (lf 188423)) (node (lf 1532075) (lf 8855419052257054507084) (lf 1532075) (lf 1532075)) (node (lf 44535388872717) (lf 1153009474932572172) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 7969741125347505913888) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3506553) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1144039658134372452) (lf 1482805) (lf 1482805)) (node (lf 5973368901) (lf 1153009475066789902) (lf 5973368901) (lf 5973368901)) (node (lf 9445818464106941382832) (lf 999902482375606308) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3825475609) (lf 1035953267681312868) (lf 3825475609) (lf 3825475609)) (node (lf 8120639513) (lf 1022405086678351898) (lf 8120639513) (lf 8120639513)) (node (lf 122610245066907) (lf 855771900062990356) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 999907981276004408) (lf 2089087) (lf 2089087))) (node (node (lf 3422871587) (lf 8486421107193269551156) (lf 3422871587) (lf 3422871587)) (node (lf 6778593349) (lf 1022424880169648188) (lf 6778593349) (lf 6778593349)) (node (lf 128108474179749) (lf 855785094336938006) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 122058944774212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3473755) (lf 1384583) (lf 1384583)) (node (lf 12684927117) (lf 117655797940302) (lf 12684927117) (lf 12684927117)) (node (lf 1062963875027697804) (lf 1153030365653811212) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194661) (lf 7674674284960909033504) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 1105966) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 1022435872064864268) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 855785093800067086) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 140748629180454) (lf 2023651) (lf 2023651))) (node (node (lf 6107127827) (lf 16107044871) (lf 6107127827) (lf 6107127827)) (node (lf 11585104750433446281242) (lf 1022431475360464928) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202699612375) (lf 855785094202720276) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099197104318) (lf 936853188714823740) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229436579) (lf 139650057355316) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 124807723843652) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 7674737329858134196246) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162419) (lf 1044949469739319376) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885787659) (lf 3506533) (lf 2885787659) (lf 2885787659)) (node (lf 11142328842871013457934) (lf 8855446079352376918102) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 62128917192781) (lf 5903624714399380570126) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 122058542678048) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 1026932874287022156) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695334) (lf 124804099964942) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8191327264458147414166) (lf 7969876223440722624526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 8560136023695180660784) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684845205) (lf 1080976068271767598) (lf 12684845205) (lf 12684845205)) (node (lf 173726931304500) (lf 124807321796646) (lf 173726931304500) (lf 173726931304500)) (node (lf 141302345490649) (lf 122058542579732) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178761) (lf 1153040264479834172) (lf 3178761) (lf 3178761))) (node (node (lf 1035920284480454790) (lf 131953610063926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 122060287008856) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 7674566195271317061658) (lf 66527500738633) (lf 66527500738633)) (lf 3473723))))) (node (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 8855355991966666555450) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 15235530844) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 6936768489915630878746) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403045515) (lf 3506535) (lf 10403045515) (lf 10403045515)) (node (lf 3288719377) (lf 8855473100950141190230) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556937) (lf 999880490666328078) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 882793494069411872) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 13691314252) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 140752723230734) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 999907978457432078) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 140750240481328) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684796045) (lf 639022) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866551) (lf 1044959919260631078) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441489) (lf 1153035863748902932) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 140752388063292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 12483231802) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 7231790286609372577804) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 999917874867535898) (lf 893003) (lf 893003))) (node (node (lf 3154255887) (lf 3391859) (lf 3154255887) (lf 3154255887)) (node (lf 3959840787) (lf 8855473106447699329120) (lf 3959840787) (lf 3959840787)) (node (lf 680003) (lf 7969687072256372719630) (lf 680003) (lf 680003)) (node (lf 141303419347153) (lf 1153040262600785952) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1022405086409916438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 7231799298206673846292) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466164312) (lf 999902483717783608) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 16107044910) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1022424879901212728) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 720658409925640214) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 127556100358236) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 12685025451) (lf 8855464088253328293964) (lf 12685025451) (lf 12685025451)) (node (lf 100344827885064449117683724) (lf 7969822179145682452492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958115) (lf 6936768493214165762080) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 139653412798566) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973254165) (lf 7231871352502177021966) (lf 5973254165) (lf 5973254165)) (node (lf 974931) (lf 1153049058962374692) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 15301910628) (lf 12416393367) (lf 12416393367)) (node (lf 101717040857256) (lf 1022435873004388378) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126021967331803290) (lf 720657310414012436) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1720444884832141422) (lf 1153035866164822072) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013854883) (lf 98964100202548) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 140754334220348) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 855787293360226326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 1153035867104346182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3375457) (lf 1646725) (lf 1646725)) (node (lf 1062952877965000868) (lf 15033172046) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12322920481182758551622) (lf 1153035863212032012) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1974509) (lf 1153022670414479392) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 12080685108) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1022405085873045518) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 855787292823355406) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 7969822198936891752496) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 1106040) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559963) (lf 138003608764448) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 1153022669609173012) (lf 1843297) (lf 1843297)) (node (lf 141304291786976) (lf 7969876248729490063420) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 8412526037914533249156) (lf 12214452278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1022435875957178438) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 1153035863883120662) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 140751984623704) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 12482887738) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 127558584352872) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 999900282681229338) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624369291) (lf 3441003) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 139652339056726) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 6789077437138304417806) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 7969885240535582031904) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 1089614) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 1022407285298987028) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401625) (lf 1153035863346249742) (lf 5973401625) (lf 5973401625)) (node (lf 7986798679) (lf 1153030368069730352) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364831690892) (lf 1080983764853276718) (lf 103364831690892) (lf 103364831690892)) (node (lf 17047216314) (lf 1130506872374657072) (lf 17047216314) (lf 17047216314)) (node (lf 1153045214564909264) (lf 1153049057888632852) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260685) (lf 122058945577028) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3490127) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 112158239735884) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 999881590043754508) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 140752387784730) (lf 909387) (lf 909387))) (node (node (lf 5301985295) (lf 3539315) (lf 5301985295) (lf 5301985295)) (node (lf 12148170915) (lf 139653010145376) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 6789122473134578204686) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 140752387833888) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1677910037) (lf 1080987064797626464) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1022425977131155478) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 1153003977911222292) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496542763149099064) (lf 104465953423416) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100813465) (lf 819754093462863924) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 124806918537272) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 7674593214670058078230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408159) (lf 140753059168360) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598033) (lf 3490135) (lf 598033) (lf 598033)) (node (lf 12684976269) (lf 1035940072535146572) (lf 12684976269) (lf 12684976269)) (node (lf 112713566560397) (lf 1153024868095590412) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859787) (lf 792721501521838112) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 1022395190134030348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262711205908) (lf 747675609643401230) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 679987) (lf 1153022670817132582) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 126452897874022) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 1022408385615937568) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555817037) (lf 738671708923527188) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304358756543) (lf 1153040264211398712) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10773132748219717271556) (lf 119858847760436) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026932878448541828) (lf 15235530942) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 972881983183716374) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 140752388145222) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 1062952877964951692) (lf 16107044942) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12322920480632667160590) (lf 122055186677772) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 846764697050382368) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1022413881966198798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 882809990099271694) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 855787295105056816) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 1022424878559035428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 846758099980615700) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 1153030368875036732) (lf 3195139) (lf 3195139))) (node (node (lf 88858040197222780681601030) (lf 119858981978166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 1022435876628267088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 122055857766422) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506487) (lf 140753058463836) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 8265123232001670463546) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 6493893502061884063756) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461608) (lf 104463940157466) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 8855473103149164445786) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 7674521152677973508110) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312604388730732592) (lf 1153030366995988512) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5838659603) (lf 1026938371845161046) (lf 5838659603) (lf 5838659603)) (node (lf 105015642841239) (lf 104463537561620) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 122055320895502) (lf 8120901705) (lf 8120901705)) (node (lf 17114783959) (lf 122057602596912) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813711) (lf 15033172014) (lf 2214813711) (lf 2214813711)) (node (lf 4094107681) (lf 124806381666352) (lf 4094107681) (lf 4094107681)) (node (lf 1153045214162190496) (lf 693636812161368086) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178773) (lf 140750777466950) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3244369) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 117661435084876) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 7674566187574735667212) (lf 1679437) (lf 1679437)) (node (lf 1007659) (lf 6494001599448057430048) (lf 1007659) (lf 1007659))) (node (node (lf 9664848006) (lf 3424633) (lf 9664848006) (lf 9664848006)) (node (lf 12282388627) (lf 131956697071716) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7969714093854136991758) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107210014896) (lf 7969822192339821985828) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797333) (lf 15033171975) (lf 2214797333) (lf 2214797333)) (node (lf 3825639449) (lf 124809469149206) (lf 3825639449) (lf 3825639449)) (node (lf 104576584816600607743361050) (lf 693635712649740308) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 7969876246530466807864) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 140752723574840) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 792716003963699222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 1153035866970128452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12685025421) (lf 13691191372) (lf 12685025421) (lf 12685025421)) (node (lf 1062963875027697860) (lf 1153029266142167052) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1663147) (lf 855785095008026656) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 376837) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 1022418279878557708) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 792711605917188110) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 999917875672842278) (lf 2007267) (lf 2007267))) (node (node (lf 7969822190145161576596) (lf 1144040758250029158) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064422427) (lf 124807321747488) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025195735) (lf 7674638249566820237332) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099734106334) (lf 140752388030520) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 1022425980218163268) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 7969876227838769135638) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522863) (lf 8560262142076933308496) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3391845) (lf 1138699) (lf 1138699)) (node (lf 11142049619144025096206) (lf 8855419057754612645974) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 44535523155985) (lf 1153049057351761932) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 936853186835775520) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 112159246368844) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1022425976594284558) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 104463134851086) (lf 135804653068439) (lf 135804653068439)) (node (lf 958565) (lf 7969840213335401267248) (lf 958565) (lf 958565))) (node (node (lf 10805797005) (lf 12482723886) (lf 10805797005) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 124809469263908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401323032608) (lf 936853186030469140) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3514795) (lf 1153035866433257532) (lf 3514795) (lf 3514795))) (node (node (lf 127005875314855) (lf 125356540198966) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528773) (lf 140752723771472) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 1153049058022850582) (lf 66527500754985) (lf 66527500754985)) (lf 3359035)))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 123157785346106) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 639588119074684940) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992018976014504) (lf 882790195534528538) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13758472331) (lf 3457393) (lf 13758472331) (lf 13758472331)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609772716176) (lf 5903651735997144842254) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363505) (lf 1153035864554209312) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118209782161559) (lf 14362386518) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322647) (lf 124804502618132) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509721) (lf 140752387686414) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 855787295641927736) (lf 16577650871) (lf 16577650871))) (node (node (lf 157232310468630) (lf 15301640238) (lf 157232310468630) (lf 157232310468630)) (node (lf 175925887434784) (lf 140754334122032) (lf 175925887434784) (lf 175925887434784)) (node (lf 811043) (lf 855771900197208086) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 118760007237720) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 1400971) (lf 981896877006602316) (lf 1400971) (lf 1400971)) (node (lf 59929625501773) (lf 7674593209172499939340) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941731) (lf 747685505248051232) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 3539321) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579221) (lf 139653278580836) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973368853) (lf 7674584203072756809742) (lf 5973368853) (lf 5973368853)) (node (lf 9445818463007429755056) (lf 1153024869706203172) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5972959257) (lf 1080989263955099748) (lf 5972959257) (lf 5972959257)) (node (lf 94300641405253634983526424) (lf 792718203456716826) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610245001371) (lf 7231844334202947633172) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884832141422) (lf 1153030368606601272) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11208532131) (lf 8855355988668131672116) (lf 11208532131) (lf 11208532131)) (node (lf 6778626117) (lf 1022435875286089788) (lf 6778626117) (lf 6778626117)) (node (lf 134705543946405) (lf 7305739397988488773654) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309861) (lf 140750642446404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3490139) (lf 1646727) (lf 1646727)) (node (lf 15906349221) (lf 14362001486) (lf 15906349221) (lf 15906349221)) (node (lf 1062962225558880396) (lf 7969930265536739541004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194637) (lf 7969822190140798730272) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 139647037456430) (lf 11879587985) (lf 11879587985)) (node (lf 134702859493557) (lf 124803965747212) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110882003) (lf 7305739393590442262542) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 140752387883046) (lf 2023635) (lf 2023635))) (node (node (lf 3959644171) (lf 16107233392) (lf 3959644171) (lf 3959644171)) (node (lf 11585104750433446215706) (lf 1022435873407041568) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123160269373654) (lf 7231952420594004721684) (lf 123160269373654) (lf 123160269373654)) (node (lf 9408965512754617893054) (lf 972881985733853244) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12148088997) (lf 8264979114614571089974) (lf 12148088997) (lf 12148088997)) (node (lf 98530627489893313900199942) (lf 124809469526084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 891795195766030358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277107) (lf 140751447752784) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812062219) (lf 3359079) (lf 1812062219) (lf 1812062219)) (node (lf 11142328842871013425166) (lf 123159664394326) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 101553310987325458780586000) (lf 855765302590472206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 140750240350240) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 1035940073541779532) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 137998239498254) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002144061571222) (lf 882783598464761870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443539636) (lf 1153024870511509552) (lf 16443539636) (lf 16443539636))) (node (node (lf 12684845197) (lf 13690830894) (lf 12684845197) (lf 12684845197)) (node (lf 12685107381) (lf 1022424878693253158) (lf 12685107381) (lf 12685107381)) (node (lf 123710025179297) (lf 140750240251924) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211529) (lf 122058407903292) (lf 3211529) (lf 3211529))) (node (node (lf 8486322021408760414342) (lf 12214796342) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 124809469689944) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 720660608948895770) (lf 66527500738601) (lf 66527500738601)) (lf 3506491))))) (node (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 127558583386204) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 855780696558796826) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 126458199326806) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579145) (lf 1153002877996924942) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 999906880153747488) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556974613) (lf 119855827861582) (lf 3556974613) (lf 3556974613)) (node (lf 101717107957911) (lf 140754333843470) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 1153030365788028942) (lf 6510288983) (lf 6510288983)) (node (lf 8523800679) (lf 882802290162434096) (lf 8523800679) (lf 8523800679))) (node (node (lf 846764701211852940) (lf 1008923970718318638) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819316918) (lf 140752723427366) (lf 12819316918) (lf 12819316918)) (node (lf 123709622460577) (lf 1153040261795479572) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 1153049060572987452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3408207) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 1144016568390189114) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 999880490532110348) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 1153040262198132762) (lf 892971) (lf 892971))) (node (node (lf 5301739535) (lf 3424627) (lf 5301739535) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 126458870415456) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679955) (lf 693632414114856974) (lf 679955) (lf 679955)) (node (lf 141303419347121) (lf 122056528855072) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 963870386017198214) (lf 1144034161180262490) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076626847213796245654) (lf 1022408384944848918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 7969669061156398088212) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164280) (lf 1153024871048380472) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 270361) (lf 983086) (lf 270361) (lf 270361)) (node (lf 13356277955) (lf 1022431476971077688) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 999887088273063958) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 17181425756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 11879669901) (lf 1026932873280389196) (lf 11879669901) (lf 11879669901)) (node (lf 100344827939107644646129676) (lf 828739303424589836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056431) (lf 855780696961450016) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 16107110512) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241689621) (lf 7305658328797149446158) (lf 6241689621) (lf 6241689621)) (node (lf 974899) (lf 6936768496512700645414) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 15301640199) (lf 14563877015) (lf 14563877015)) (node (lf 101717040857240) (lf 124804905271322) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126020317460381850) (lf 999887088138846228) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358953183) (lf 972878680756518968) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8338730055520019054755) (lf 12080234548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 124807724646468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 846759199492243478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 999917877820325958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3408225) (lf 1253521) (lf 1253521)) (node (lf 1062946280492531852) (lf 1080989262411497550) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100949364581849158054887438) (lf 999917873928011788) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676941) (lf 855787294031314976) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 1022407284896333838) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 846754801445732366) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 828759094633889840) (lf 1859763) (lf 1859763))) (node (node (lf 12550627467) (lf 17046683653) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1044959918857977888) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 855787293226008596) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304291786976) (lf 882808887232200764) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1368103) (lf 8265105215404137693238) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 124807858061382) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 972859989058846742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 140752388292696) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 8265105217603160948794) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 17181728990) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 1153022670011826202) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 123159932829786) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353737) (lf 855766402102116366) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992432) (lf 891800693324169248) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 1105998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 1022408384810631188) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 972855591012335630) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 1153035865627951152) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364428988556) (lf 14630469678) (lf 103364428988556) (lf 103364428988556)) (node (lf 17047216310) (lf 1022424879364341808) (lf 17047216310) (lf 17047216310)) (node (lf 1013431976446263456) (lf 855768601662275606) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293453) (lf 140750643249220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3539279) (lf 1155205) (lf 1155205)) (node (lf 3154468899) (lf 13690847308) (lf 3154468899) (lf 3154468899)) (node (lf 14698504387) (lf 1153003977374351372) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 1153049058291286042) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 1035953266674679908) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 855771899660337166) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 1153049058693939232) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 1080987064931844192) (lf 2214797335) (lf 2214797335)) (node (lf 3825655861) (lf 1022431474689376278) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191374922) (lf 5903651739295679725588) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1040507) (lf 122058542874680) (lf 1040507) (lf 1040507))) (node (node (lf 15100813457) (lf 7896026217641687826484) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 138001058070584) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1153012774138593302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473695) (lf 999907982081310788) (lf 3473695) (lf 3473695)))) (node (node (node (lf 335897) (lf 3539287) (lf 335897) (lf 335897)) (node (lf 12685025445) (lf 126457528238156) (lf 12685025445) (lf 12685025445)) (node (lf 130306155323589) (lf 104463000633356) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 999895885037305888) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 1022398488668962828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308436063285182484) (lf 1153012773601722382) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 111830139851395718072385586) (lf 1153024869840420902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 15435874309) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 1022413883174158368) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 6789194534027151147028) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388927) (lf 122058139467832) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414891845003001860) (lf 8855446060660679245876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649892996) (lf 127558584090728) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 104463671722006) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440943) (lf 1153049061244076102) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 983118) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 1044912086343974924) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 999902482107170848) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 1144014369970962486) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 1022418280012775438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 891817189354029070) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 7231970450385677025328) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073868939) (lf 12080021550) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 1022425978070679588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401323098192) (lf 999902481301864468) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260675) (lf 7969930291925018607676) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789254) (lf 124808529150032) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500755045) (lf 140747555438614) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522871) (lf 140753059430504) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 119859250413626) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 855762003921321996) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 122058542628890) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1207006482449645572) (lf 3375473) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3691421747) (lf 126458467762266) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 675618015605342222) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419363561) (lf 7969930276531855818784) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838921751) (lf 1035945571099918422) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 1022424877485293588) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 1044913185855602702) (lf 8120901657) (lf 8120901657)) (node (lf 17114783927) (lf 140749300269104) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214780943) (lf 1035953265466703918) (lf 2214780943) (lf 2214780943)) (node (lf 4094042145) (lf 138000521199664) (lf 4094042145) (lf 4094042145)) (node (lf 827491) (lf 999883789738131478) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 972891881472720976) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 3959775243) (lf 8412697194487219961932) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140427) (lf 7969714092754625363980) (lf 51132727140427) (lf 51132727140427)) (node (lf 614443) (lf 6789149504627947126816) (lf 614443) (lf 614443))) (node (node (lf 9597698182) (lf 3449251) (lf 9597698182) (lf 9597698182)) (node (lf 12550824099) (lf 9372026978707803340900) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 720654011879129102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8892402629997261095088) (lf 828752497564123172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 15033491552) (lf 3825410069) (lf 3825410069)) (node (lf 8120639541) (lf 1044959918186889238) (lf 8120639541) (lf 8120639541)) (node (lf 12765696388194831515674) (lf 6493974571253223391252) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056411) (lf 882806688208945208) (lf 2056411) (lf 2056411))) (node (node (lf 2885984291) (lf 918833285265195060) (lf 2885984291) (lf 2885984291)) (node (lf 5167947843) (lf 140749837393976) (lf 5167947843) (lf 5167947843)) (node (lf 134705812644037) (lf 999895884366217238) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195173) (lf 999917877686108228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3391835) (lf 1187975) (lf 1187975)) (node (lf 15906349233) (lf 139651667968076) (lf 15906349233) (lf 15906349233)) (node (lf 936861435992506508) (lf 7674737324360576057356) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023323630321834) (lf 7231952427191074488352) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 1089582) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1022424876948422668) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788998) (lf 999895883829346318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007251) (lf 1153040263003439142) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 16107044869) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1022424878290599968) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862875) (lf 1153018271562596372) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106302) (lf 1153049060304551992) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12148056227) (lf 131953475846196) (lf 12148056227) (lf 12148056227)) (node (lf 47834057990211) (lf 1022431477776384068) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 882787996511272982) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 1153040265822011472) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006739467) (lf 3424613) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842871013457958) (lf 119861129461846) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62128917192783) (lf 5534689832924518449166) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 972881983854805024) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 963882479503720524) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1022431474152505358) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 122058542530574) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 846773493143404592) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894363) (lf 112155421147182) (lf 12684894363) (lf 12684894363)) (node (lf 1548349) (lf 140752723410980) (lf 1548349) (lf 1548349)) (node (lf 1585320401054597152) (lf 972881983049498644) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 972880879779774524) (lf 3547567) (lf 3547567))) (node (node (lf 127005875298467) (lf 1035927977907241014) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416071) (lf 124809066020952) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 855771900465643546) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 125356808634426) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 999877191997177868) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 936833391063072794) (lf 909421) (lf 909421))) (node (node (lf 1187981) (lf 3482023) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 8486529217773582450784) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 855768601125404686) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 972865486616985632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 124809469132820) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 1153049057485979662) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440295481) (lf 7231970454783723536440) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 157232310468622) (lf 1080990361923141678) (lf 157232310468622) (lf 157232310468622)) (node (lf 175925887369248) (lf 1022420481854636088) (lf 175925887369248) (lf 175925887369248)) (node (lf 1876195) (lf 7231844335302459260950) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 122060287754328) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 6936768482219049484300) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 999890387479085088) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 3187075) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834773) (lf 131956831289446) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241804309) (lf 1153011674090078222) (lf 6241804309) (lf 6241804309)) (node (lf 958563) (lf 104464611246116) (lf 958563) (lf 958563))) (node (node (lf 5973155865) (lf 125352379449351) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974313) (lf 1022413882771505178) (lf 101717107974313) (lf 101717107974313)) (node (lf 120410684874907) (lf 7305631310497920057364) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884832141422) (lf 7969930289725995352120) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11476967587) (lf 112162266251316) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 124807186972732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 7674674279463350894614) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326245) (lf 140752388128836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1187973) (lf 3539291) (lf 1187973) (lf 1187973)) (node (lf 15906152589) (lf 1080983764853276750) (lf 15906152589) (lf 15906152589)) (node (lf 1062963875027648652) (lf 936825694481678348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693645) (lf 828750298540867616) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 98964972617780) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 124809469067276) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 828740402936217614) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 6936804530807277813808) (lf 2023603) (lf 2023603))) (node (node (lf 6107127819) (lf 983045) (lf 6107127819) (lf 6107127819)) (node (lf 94905178115550791936065562) (lf 124805307924512) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139653010940122) (lf 7969822183543728963604) (lf 139653010940122) (lf 139653010940122)) (node (lf 141304358904033) (lf 104466221858876) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15369314469) (lf 102266795671606) (lf 15369314469) (lf 15369314469)) (node (lf 98531217785703672605851654) (lf 1044959921273897028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 999907978994302998) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375413) (lf 140752388227152) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597722763) (lf 3408231) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 8486529212276024311894) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 101553901283135817486237712) (lf 7231790287708884205582) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735087) (lf 7305793446681575456800) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 112159246712908) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968597014) (lf 122055320952846) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9076770979996205891734) (lf 999906878945787918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 972881984928546864) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747853) (lf 123151745400878) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 1022425978204897318) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490641) (lf 1153029266679037972) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227913) (lf 1044938474623041596) (lf 3227913) (lf 3227913))) (node (node (lf 1035927981128999046) (lf 139650191573046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286981) (lf 1044959922616074328) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 999887088541499418) (lf 66528037642281) (lf 66528037642281)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p36956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454e14b832f05f5454632586b8a29f1f443fd514d880644d2817d02f0d9d1f2e46387caa26b44d402a514b80aa44d404c513d847644f28a4c1ab1265451e3428756a28b00bc01986b50c96099a8a1c0ad19d9450634185e2a27f1fd4403501f8aa2407a440c881116e20a289ec38104d544ee0d58eac90f3227c43c51398e6a1ce41c651378cee173a3bfc8af0efe015288dc4812236015288ec055223a07323cfc8bf0f3d448e0a79122914b230c45286ce8f2f23043cb51358f121df2899d1330a96153c5205133951e154451f5131892201ca897c2fd11961fa645b87e8a25b1bdc453c8b7114e1b3a3f0c8c30fc1214645788508f2722fc3c9508f8e1a135c84785cea257153c52b512990661e264608788a24f0e34191512582a2448e06e8072a243037c039511f813e09a288ec7b70ef9446e3bf88af1069446614880728f7322bc3dc4ffd9ffa0e6a88bc15300e544561ae91030a6d444e25683af07d1444610681cca1e71cdc2a285430c9243ca887d0ed0a8e195c25a84b3047a443611c8024a217037c0d8806f0935401e1c09006a21305dc73c510785720adc85451058e620a7c0b090190a62440e3ff881110bd440639a87130d0e1d5a42ac73310d91dce3b98854a1d71c4487550ff81ba06c2424c8b7109143f633984730c72222c23250fb90de20b287cc0e100e543de40887fea1eb1fac441c89f11051cfe397873f0d8e0d62879c6dd0eb942163999084a06b1ccc0b08fff06b618dc81a50f1895214ba299c73302c214ca3bcc85503561de44328574a1df428c32b4825918e2092848c599212143b632686e50a8d43ae08b8300a1d30f6c2e750e781a602ca872c2270699438e20a8072a1c311bc2f586b29ff31ce47fb83731ff20adc15c90ac8f031e0402a4ff78e72195411f82411fed437e112861aa1bb02b468e488b9116230c41347f390c61fca86dc4a909b143662ed8618a1af198c359488f911e18e286ac6850ea9434e1ed8d04a1a31c543aa50ab8e721ba415b82b921561522867c4c31f3d433639c816b0a8a150c32a86e906e9432e2398690a16f42dc42450c78cd6431a864c23b0702431e0508268a18b231c42a50278e7205bc218902721891d0e3978742a18b1ce4120816f06e5430e0d58574a18319f43a150bf8d0a1d6a85ec773104942ee0568cf690db1c2c3a047758eea21b285cc0f90251148e28384d88a3f147c03785228a0321543bc88970d2113ee28086dd09f542de45b88caa16b1cbc38386770e7d174e2cc85d2a167087c10c85c0a16316842d281fa91131de4444863890bb1dd442e50af9186215a856c431215710bc01250a9885a10a401244998932215a853c6eb214b02341d881010049425684a88caa147168c2d28024a1431c2439e4821913e208284fc8c5112d42763e588c7112d426e3358e32a133128c2a7852ea12f167c3348e328fab028413347778eee1f5284ac8b71101424e1188276868f0d1c31c509187b6174a847c883113e212a846c0d90525422e3a2907704ed422631c885b113e223a843c0a104d5421614f835884df189c31b869104de11a2841c63708d14206118829f06c141fe0a38120a0fb128426b46478c92191c2a0473d8e5e1cf283dc15306991f4644f87d0a0f31cbc118827f0e8a41de3e8889f119941d605b80b50032019c091507381e2043a0fcc04503f11e0644a8780a0e30ad437580fd064941be1d383ea8baf01142eb81fa85e700cc10c81bd03c90ba617486d905e541b6022821b03f141ae256854281eb03dc07a86eaa0d30aac1b6506782421c74091506585520c92831c40b092d41862c185810d71417e26e84e30dd54176080853b096d416e018814b00e541662ed840f09e117762d085dd0cad41560239054a0af15e424a4e93808a08e40fd4e8b9c66195c39b81709d03086c10c82649cff39fc1fb83f51d0139fe74583fd1cfd3a2682b8e9307ea3a2282bc3fb080239fa82ac3ad07d1414e7f983ef0812102c22a4e338e7208ec32b4e319c6239041028e329c63082c1088e3089e3011427850518a7a195a827c42b0cad13c60fe802307d913ae27884eb0dd54136023840f00e53abe757868b1d39412e755874d1d5d41266a4874d1a8d411e727874d1ca141160b9817705e1410e0bf818305e11ede46087b6a07f086481f5041829e06c281fc045037a07f281ec045043607fa40bc8bf102d40ee2c8858d035a06bc81cc48500e51fde3fb88c30f5940de056819ea06b1b3429a50338e5e1c2c3a25031883201ca310c6210c4e1b3c1ac902f914e22dc3fc502d80ce1482815c8230c721dd444847f5918e1fd2814c72f053e1c2c1b090110e7d1dce463886489331dcc4644493892601ac24c50278dd215227facff50a9140962388574a0471cbc33f82310e8640441ae502185560bc280fc5070add16fe2cf85bea03b1c74375501b8e6e10ac2a3480f8eee203a80cc16106c1405e4628864a02b045c0ce5013878a0092808c8c9201f230c3fb500d85320d62805c1ab066e0e72804c4150c35401e11d8370a00b0ac41c743479186222a1a2c34700da0d12801c50f0e06400637983370e513ffe398816106b93ff640388c5918e23127fdc775119d3fe62a386e906e53fde2a38ff5896612d40124ff3875a0fc27f8c7170eb9185621083db08c9184e30980710c29) (ReplayFast.packedGroup 6 0x230439291d7908a22c28eac32d05d5474e42e8890a2470ef489151d1828a04828e7c1530a51473637785ef0e4d472e15591c984760dca8e3c37f06e5221621284a910fe221485790fb109a14dc236819909b547160a98524a387135c8e0c84910b11ffe3ff918ea37f0a641ad4ea3810a02da71dce3b0b9a3a8a8b2d1651e3146f62f790798cbe41e2891c54f2246224a8ddc1e305d546e68578892a36f374c26a8fa0a36b147c7e451b382321e7c3b751b1884211b28d7c08521cd46b604280b2a357153421188a2a33b15348ce51a983563aa28d3c7730ae546962d684cb108621ea30ac4710c29468e06a80b4a34320ac42d519f8a26152c2b7519d884614ba8cdce2d032637ca8ccd14b232f43144329195835615ca8abc2290c2d452e2519137884a14ba891c4cb107e216288ac0210241444607c8120a21f1bc42898724a1fb13ec27c84b1024143c62aa90e9895a150284cc23106c1423e114861aa117034c05a5087874e0fb283cc3bd0b590456089811520eb1dac3b7505d8a161c92449c4231125415e013914aa0a71cdc88750198e664452806c42121f909be340826e9feb1cbc8454d3f84460d22058c0410161231e15a8d3e9187166484746238e6e3fd2310c6230c41230638690e8917f19fc83c48b7808e414a45ac7332031185633c8614905b166441648af8e6a455a456c733201922ae2cc91369153089c89148a38e6243c244fc02b222122760219074912b19ac843486d8e5e21b2449c731213121f620b905690eb137482e435d8e660d722d6c5970b59042601481088b9f16642e741cf8056073a0e6c02b03990efe01683be812f009c04b4093804e024a04ac027012902660138098823300ec08c40af807202ba0f7c03d03dd07b601e81ec83e300f40f843df807e0f7a1f0c03f07c10f7601f83dc87c700fc1f147418e5e1d022e8c5990ba120f6461883c90df230c43a47dd918e1f72422c8c710f920de46388448fcb231c3f247ab918e1eaa005c89500151eee44a87ba8f1b22543c64813912a20da408c8af10251f1645787c48f4722bc3d14799915e1e623f7c8110fdd1ece40887b2909b21bc426484390de210a411c86f10451ec643787b0911f227c4474887913e227243bc8b711691f8e45b87e2907f22dc41f4861916e21da402c80510c1205640288149073201441c481d900a2072431c863110d1f6643187d88f8f218c3e347bd90c61ef23b6c8c10ed91e0e45f87828ed722fc3b547c1917e1f02367c8ad0d9d224645586ce911b22a436747dd91461b3a31cc8930c711f6e44886388f0b223431c42a78fba0a9a3c1c7db054d01563c280548efb1e0c02a477b8efa01523b7c77b00a9002e3b7800a8ee31dc4005476d8eda002a8c9c3bd0cbe1bd4223809104d646460e485b28fff1ffc40888d10e79463e0b0835b0d9a1cbc1ae86370d8e18bc39e918d9192215e46188570a6d430639790c086b31ccc1ac43618e660d821adc73306b50d7e399835e8a6f1cc429b452f8e6214ba298c7310a6114d639885348b5f165c2d745b18b2e16c22d9c5970b6545c60239170a2df01048b74d418b46350283fc04320fd451e39a9146a1cf010487351418b424502864c66b2191444e0239112a00f1ce480350bf8e6a42fa86ac73521a9434639a90d0a0cf010c83345d78436175a8c5c21903f142ce2cf90b2a0e700c4839506f808e41ba85cc0432171428633e90a0a0d71cdc83550698e7241a282cc21f20b107ee02281fa83fb01140fe4201808a08021f6c04707d90fc602383f087d7011c1f543e9808e0fa21f7c04707dd3fce0238ff28eb31cd43ac47578e6a1d5a3adc7350eb51d5639a87548ebb1cd43ae4ff18e6a3fc20ffc04503fd151639b85448a871cdc2a143758e720dd22a4c7370a91150639b85408a8f1cdc2a341c78b4a071a1d9c5a3076502de02080b68bd316842f441238086048a092c043024904a60218128824f010c09340b5808202d2059c0410165043e018810e8243010c09045c18b3e17022e2c59f0b89179e2d085e68bcb16842f245e38b42178a2f0c5a10bc1079601981e4879300d41e443c7806a0f1a1e6c03507990f2e01a83ca879f00d41e7436d8e720db21b7c73906dd0dc639c837086e71ce41b945c38b3e170a2e3c59f0b8d45ce0209172a1db1cdc87650b1808a42c2445c88b0c7146260d58e7c8ed71dac00551878afa14828c2c19519b102c605880870112195a8c1c05502121e5c3be51819a3e0654717517f934e0a1c563517d87da168c1d786ea8483193c120823f0dd645ee25784b1004945e67638edf05f236c28bbce711e4e0e6477e5175804200642194ffb876210cc00c84b6905b19dc2e847458e5e19f423487451ff620b28b9c0d522dd45c61d683eaa2df0224059516d8e621ccc50b516b8e621cbc54e5169808e13ea8b3c42108e211a28b2cf5522c70e647564e7399f209c47694dfd84760e040ba82689a83103420983b29a7f367c00f80f903f60caa63dcd4118f6118c69f4df99ce632bc2318e749b3f010c022832a996332c46cf81991bf136966fe8da5033232da8b0c8c510e5457e2cc867b0e1e07ac2e8515d9d7a35c41628f26a2b715f40d8500d84624032122c2450cad45660f3828104ed455e1c291469057227c415515583560e72165c299059544f601780332279)) (q (ReplayFast.packedGroup 6 0x155427c538183c619a4132537f8d1e16bc437c86f11314bfe97f88caa6fb17dc2d793790e4d4dee2fb85aca6f321bc459537782a24dd606f81b0a6e70abc08582eca6e309b413481d7047a00929b7c8870d1d4db60889064a02f405c39e5191876a46429b5c15706c14da6256901aa4b319a492c509fa13e1a329b3c0fd01f61baa22fc63b0c92116222bc45f0c82115a9b2c2ad05660d0a9b1c2b7047e0dca9b0c145043a0c3c1a4535f804e031c3b7535d8c86195422d46998d461a6432b535b85be043a2dac4150cc616d29acc6610c31207637d85c68f5320743d453578d0e1d723ecc77d0fb20a329aac56d1fcd4d469a8861aa5b701c496d535383563a9224ec0e109394d460368520a56f01b495b534f842e415a9a6c151036148de0a8923726814d2e20783eea69318ec324845aa683054429353378d12442a89dd13b26820a1c0d2933713094d1e3fa880707394d163458feea68701c4034849aa6831a2478c81ab1d5a159499fc0dd052601b40d8533d87f61dfa99dc0e109364ce60388292a66f1a242b284771d5a442c7ef533585ea045c9648deaa6671014345827704fa08bc11980c120e9114e320865504c9112e22584530cad0ca6107802b007604c43c0432186521b7c19053318272039c26a8118a65f005c039532d910622322dac5b507914cae15a82af06911e8e3d18118a65303fc375532781aa02ca992c1c103c94c8e112801f01ea0b9c3cec5b903c91e3e2dd861c80a301440268053039a1ef43ce878f000704240018092a62f4c5c0e6532189a61482183c313060e1baa98fc3170dd54c763de878ea63716ec1e55319810e02ca98bc7bd0f394aee95d8094800b0b14084879b0f1a1eec04a8005039d02be03b80aea62b16dc1e5531380fe033c05953118dce1b6c193473f8e664c3c44787fb119a1cfa987c6c30d964c3639e901106b14c2e11081e4a61303748205307836a073c0f785a70b921862871c03521c54c16201856d0196446a981c20703dd4c0625684fca5ff21dc39352fd909a22ea97dc7030a1e135a97cd02f11594bde382870313d54bd63ee88b0a5e70c341849140a5e3052c16d834c83e3081c0f84b2f96b62cbc0cb8af6a5df052c17852ed97ca2e042e68bfea273034c89c80b0a5d70c2c09346058efa218c30252e980d2019c1a652e786164b960a2834aa5c745ec27e52e18dbe1ba427e52df846209ea96ec07f01654b6e037834aa10f102484352d990ee232a96bc1b503994b5601a802f08b11fde11890370fee0d72969c1ab25a31d0c2bad0170ae94b3e39c82b120394b3611d8370a59712843ee52c98286049a963c0d101694b1608487970f414b0e33f873ca583066465752a98a0e4aa429152bf8942498a94fc2b1070a4a7c95052bd8a0e15ca93fc65f24fd4aee3c6879aa5730a641bc835aa56f019c14952b58846111a959c6ff0e814a9e08b8711254d4ac61cb924ea55f031c24192ada2520252955c0f902454aa62b9883710c94a9e197829705f94a9611d838106d94a8e39d855e940b282c2388a04a5431c5c1c28756a53f192c1ba529d84623ffa94dc2b10dd54a3e42f885d21ee233c94752998d8e4a1a7fac67f1fe94a5e20d861ca52b0a5c45352938c6e0d82948c16125014a3e3a187410c5e1b1c1b0528d8cfe1d0a945c701114d4a2615981faa50f08c445a52858df61baa941c0c301314a062518530a4ff0ef42d9527d83c60bc293dc38f24ed49e61bf9068937b26f423889c2a4ef0dfc92b51e183424784939527584420a4a939c4250d0211b2938c3330e5149be056842104fe18e63bb8638a3771bec8dd526d84820dca935c6310a5d49a60568d1d1d4638b2933c07f0049499633e9032a4c7045c930c50b09b1497e28584caa4bb045c1ed84daa4b70504090525983c61702387c70f03d6457c87ad0f505f5495e155836ea4ab17ac2f15253853e05841b086370a65494643b8728a49f02b4340827aa49b01c40368528a49702b43409166a493079c2f445238942148a923c11721b5491608b87110a0e436a921c1170e22436a920c425015a1a04234523f853e0d6a91ec147024d48ee10e81fea1df1b4436c87570c960db20b7c16f02da0dac87750a78e961d248538e32a4730544294923780d606c291ac14f069548ce3ba88baa463019c24e522f85560bb28e4c381239148b66f481971a21097612e8656a457050c09051dd89424772914c1e30cd2171a913c16b1ff148962159202a44705ac80d52218e82405c2b9521f84760db290ec2ab0dd5486e33580a108bd0af641f8877114e133415e8728a43302442235217810e02da90ac23b20d1484e0eb8264a4230e2c7d5520f8dfe48069008892a41b10ac2a0520b87560f1a904c7130d0e1d52903c38b1f4148162f585e0a40719ac050845aa40321744678740a3ff1be445350b7a16e13628fec3d109ad21061de865f0dea12842658841107621e441b85ad09ae47ee2f583d10bc147e642e8530a3ef05ac1b951f59e7a13546e151f38bc2179c31d90b303f206f42e051f1874e0fa28f7c775232947b60cb8d18a3d71bbc254850b224547a63438713081a106c2f051e78d0e1c4c2f485e1043e18728f2c1af0b29478e0c98dd2a3c30f4408884fea3bf087c0fc481581f2419a02ac81500a9477628584d6a3b711c41de8fb4a3b3) (q (ReplayFast.packedGroup 6 0x81476f82df1d614cf601f933ca8a3003c0098072a89f00340088072a89b0b8416a86ea80071e24001544b80ce01ac2945321807604b43b7879f26420462a24c3a90791511e20b944589c20fa2a21c2d503c951061158618a87f043c16b82e30dd550f62729436a877105c0a384e50a414c6e20a931aa87310ec04a53e78cca4f9aa1bc147255550d601780d700e54ab61fe80c1087601dc956847ea8670de4456543187560f32895d12b15394c7604b931d25ad50be07482c502111e3e20a878ea85b16e4179542b828e13940915429807a0fec2e6877d03df1f1c0f754278046007c1e5806f021d509603580690796508e01181e4a84313b407e8122a83f03e483f502d80d640b20e7c205036a073aa0ec22b044617028f8c49b092a40c6331845c977310248f84ba381c240c258ccba317712c3e58785cd16313a0626a8b36973f3a040fd4b8997122e2c1cc8b9e97130e541cb8b8897470e545d1541b810a428aa0ac64f28295066021804526212bde05e8af6a82f23143a0541584d64ffc13443df8f2a205c1ef541382a6504620b8528a81f221c42d4a518b42503c1de8a51149b17b4526540f8bee17bc1de8a4aa81b040c85153fda7fa2f7c1fe8bf2a8170b1c96b54098d5a184aa03c30f03f95016019802f04d5500e061940180f2024a9ffc59f0b4a4c2a977c34525de0d2a9fec40508022f5a9fdc1b522394fe606180cb15b1000e3cb8002a7ef034c14953f585be2a829f0c68b27c14fce58c84d51611436603780710699427e32d909e93630ccc4d84aa58b3e1684115861900de0d32550c59f0b4a436254fcaa1153e17dc5524aa18bde17c455053f18b562d5a9f7c6db0dca16842d183eb09fd4fb66088c030e462ed29ecd3ed16be4f645ae53eda7da15b42b58bf6a7db2fbc2b48beca7d7167c2d2822503c9469632f83bd23494fa65f084c518054f9e14886b8a7cb167c2d183caa7c7218c3be53e184e21f629efcc0317ea15b45b453dd851e08ac35a53db85f22c929ecc56716b541c60189070a6c310441e5531f9192403c1ad4b9997620e645cc525982a601cc113822304cd436611181e497372da45da839917352cd65f48bfd09aa2cd2843c21b03f541c607980812145416620c86af207f038424d493f82d2059401249138ce2177e37f873c89ef1bec92c44f1881e24fa092c03b024a326a18bc6690b7d049601e8ccf007e341c18b8125061e338c27b86fb09e2344c489840f0812347c2ef8d0092271bec01e8ccf007e341c4718d01127e347c2efc913197e13141738c8689ef00fc68384f709e2344a27bd073190e00fc68384c51a0210248398c87062e00fc68383a70bbe238a092c317007e341c09284e71a2613dc81f8c8720b234041d388e30df6177e2db85df1a3d416681f8c87007e341c09284e7098a344a81fc4f7007e341c09284e71a260c5c01e8ccf20e60b9c17186fb197e338c4718d011226347c49fc21f21b1244e39185ab127d238e1d383ca89ef00fc683812509ce344c2048d0109823462092c03f1a0e13dc68988e300de10240928d0101e2131464348e389ee344c01f8d07007a333c82c8d1f02520c5c01080f1190e177c37d83cb098a34022efc317007a333c9b08ce30e46238c26282c51a0232fc2de83ca89ef00fc683814709dd0c5e01f8d07062e13c60a384e709df1034292431789e232ec0a1803d199e00fc6838b07160a0c5c27785df26ce0482277c03d199e00fc6838b07160a48ac010801f01f607f4277807107d90c5e2788cbb028600f4667803f1a0e2c1c5828319063e0c5c187907109de048a278c03d199e00fc6838b07160a244c27784f109ee0c6467c44f7807e341c5828913160e00f466785df26ce04a4277c4ef09ee1baa489c03d199e244c18b81c5207e4b94671503f873241b466c49138436087466c839919c517163cb810889e3344c01e8ccf007e341c5838b05210e3404278903f20b232fc2e28d1f0b56244c285893e89e313c418c831f061e41c409144f180de01b41f684f1075e0c7c98f53d7843a07f2839c14120e54bee25492fa856f0adc11f836ca3bf17a48ef85e0a7ab171c11285be92ef11ec23b8976a7a7199c1e285c6a6f719ac13550178dde4dea22cc0d901c211621e0c663090e0f0422c45738a261bfc80b8572a7a303448d646a98d521a7c32b53cf88561512855c6e921554f362548536a4a321b4199925111951af629b885d119e428235dc6bd0c761aea924d24905fd4f2e33184890d6523062cc88c0a793050c09153c78b9e1c941e8850509f14f162ad875ca787102c1f751d98ce616642f891d8a783051409350ab8a9210c485553bf895a13e27fcc53b1ff14ef63348268a77717dc392529b8e724a6a9dcc55520d54ede2aa920ca76b4de439253b38e4a475c2e753b1855e03d417853af8e7a18bc1ac53ad8fc621dc45382cd275712f439453a98e4e4e9e43b889a85970cdc16553a585620db29d1c63306ae22929d0c6070d061aca9cfc68521a12236447888ca73b4b6439e539b90f2216a9ccc82310f54e5e2ab8754a72b10541e75393852e1f729c8c3db214223344158464a71f058495c538d87b6230a9c5d13f07354e2639a8717270f0aa437553858e361baa84fc6710dfe17dc84f873ca3ab2334465887910ee16bc39381c923a94dbe9b788cca707) (ReplayFast.packedGroup 6 0x205c3b6876f074a030405d8eef1de61ea461f5179863e36c40788d51000a01b403881391dea14942728ef8863f0c7c002807109a601b48bc93298a4a3bd2990c101265145e618f84d3000a01c401084d52919334621f860980ee334218fc609265651f4722831f0b0e0014778c06d00d206c2668c0bb01290c7ea3e8e451de60c7c0998ef5000a01c403694590a510c7e18f86099aa203cc702800500d251d2125c24b0cad0c7e99080290076001402780e5063e182410e8219043e3b7c7588efb058a10148c1431f863e1e92304c02900760444002804f01ca046466891790f1608ac3bf84051df50c7e014804f063e1e043048eee99a351f4722800500d200640598cd1033251b47028175187e51ac77b4609800a01c4010840507ee3bec77883eb0c120c42a3ec00500d20064a3e5481836a07b218fc02d07fa1e02002c00501e603c47028db129020c7aa41c40d00e552060028149290651440798e0501e236c40689480a90700140788db100d603cc702947580320664a3d507b817a030c83d54358b0206c2990c0c7018241ee61f931319a10016002948f1de91f0620887a988a20f1a002c0050bb33bc420685d886931a2424940058f5239140028ef3003251cc9938cd0800b0d240028efb1aa200a402787a91c8a032c1fd803f01ca1e043cd810905761f046d881931c0a3be47768163071a1d3483d91768f831ea407c818a8f53001477d8d51009e004c00781510f523bcc20294351b623be42be87c100e6034466881991c0a3bb405c8151005203940b19321288b0bd41c35187881a05442709186a86b0544009800f286a3bc420684e700e606bc290543581f238140028efb02a20d246a88029009e004c007802129063bbc209943500e630fc05c8079267a1e2c04a9323886a0f1a983c079018e44d4a1c43499aa204ac0968139026e36c477a8edf06924c8a3d4c4170f510d260108b8b171a104ca4493670796149437d811f06911f062099322800b354400980050f8204d409c8e4504da3bd23e0c005288a3ac46a88013001e523c77a841b04da39143e08073019e51d23e0c01304da106c02780e5003e051c0a98db11dbe0b1408487950f361f043dd930729220bd40fc549181ca04243ca879f0232134c8bb8ef90af6147a983cec722f24c1aa47d2bb1aa100160028c3ea91b0fa477840059aa20014995cef52577130c77b40059aa2008420d8ef7098e3bbc98a83cb078e169c21a841b288a3ac46a8804f01ca2e2c5c6948d1b6204b495d815102a6391476f80c300094aee6a88b8d1716106ca468db1025a10d4a228eb10032004c007801f28a2149405c917b291e1bac07f932b1c0a3b7c03c92bb285d523e2718ef8a91b051ca45d367291313a4292548782a214a2136c41b290d098e131864304d95216231947aa88b3544010931b2647520c77747a982a2037ca2845d98042511477c431b82321ea41f0404f809e3b7c10b8efb041e3ac41048ec70406007c5c58b8d290a4c8c2ec81fd06363bb2a43c15128695216010804f1dbe083c75882171df64c6c7778d512907131c77b5385803e07e40fd82b52709514e2dd8618809f013c1018021290a0abca4194531aa25224178931b290d5226a298d5129065214027820300421bec18894879dde1314a3f8ef4a8a7520ca4282af009e080c00f8b8b171a03dc17194530dd63b1c2ec81fca907007c0279482a90b013c1a2548384063bec10581f91d8d52060cc8cd0a8ff054c1a5547982a6515a027c04f1d620814a3c4311882a0f2a027c021009e0c4438e8ec704163beca038ef528fe0b7c6a884c526363bbaa3fc203003e07942dd8eef098a35440a59456809f013c77d820b28f33b1c1848eeca8ef034405952e5862e0792027d2e5009d501e0a985c4a5cb2e2c5c693231aa20084a26834109624c6c77784c51dea171620d852480a7103c1f4404f97162e3415a804f1b62080c00f81e50b721bac0808e0500a6053c18fc1931c89014e101834c809f080c5c58b8d009e014c76f830f06263b1c10582051df651dc7584053809e501c5c58b8d0412083c10b8ec71d623bec18f85c4809f080c0278edf028a014a027c0f11aa2008410782171d623bec98d8eef009e051c972404f842e3bec010820f1d624c6c77780f11aa2013c972c4c51de9013e010820f1d62085c77d931b1dde106c02785248b8b50b49b3404f8406134c0278edf00a74b941a4404f81e23544029804f0406039400f8b8b171a082410782171d8e3ac477d81fd0bb617642e48ef126ce0e94a1683e10576171440c5407a5ca3b7c1048ec706323bb2972d2e51df6501c1018b8b171a51e4187871b1d8e51dc1028eb0a8f30514101834aa5cb080c10582171d8e3b7c18792e4a80f080c00f94791df6082c10b8ec7280e3b7aa3cc0f11aa2080c5c58b8d28f24d9c37d86190836105477a84c51ddd51f6a39947b81663342a3cc0f101f6080c36882ed028a0c4c1a5547781fa007c9b3944d0f3951d66689473832e06546d880f91c094a161549284a8e30e9c20483c6a8df104c290546d80ee01f461f81751c0950e60639438a8d710fc04a546980f20252a33c22b00e551969b38122a8c70c5418e86eaa8c310341f4545f81e2048aa2ec30d06061baaa2dc7170eb151662c48efca8af08ac1a65455882e161c29354538412)))) (q (q (ReplayFast.packedGroup 6 0x130c2c48efeaa3b3c046a984c31dfd546e381850b0e5154660a6810eaa2f011c1f38024aa2b422429a55138bda2b12422c845112d3d2e7728f4b0d163cfaa88c14702452ace2f88ab2aa1f0234040845a9e8f3d1c6b084c51e6d4f56a3885bf081e4f521d8c3b1096d0d9e37483670a8d543683f8502a7ab4f5430d85beaa171c0433785f10ba2475c393550988ae116c01a90a8aa0f007425b55058e62128c45250b3866e26ca804d0b30b8240242e34c3f8de230fa809c1db2025540e44185d2aa03222444b54ff8cca1ae2a7ec2fb04ee53ee3e887eaa2b31a0c35b9159228153e633286b70afe53a4909c239242553de0a28122a9eb17ac1968726a6df0a1c9b754f399c64bac64d54f19d4602dc0438372a9df1c2c46287f50e7a18bc84254eda22641542a350ad8bee527a157c6e9055e42b42a454eb8cca1224050889508b6075c85454e9a9c624fc2a18545096a539e2188024a9cb07dc0e354e3896610bc2a054e188560284335845ca93f1c14a4f509b8856426aa6ec23b055622540eb94dca9bf00cc031803100c20d2c17454dd8476432444a866b04420a4c019805729464aeaa6dd2ef05d55366012804723bd535e0eb81c6a9ab0aac8e45191891202849ae845723222252a69c66b014209a4131819126ba07740869039891640e2a68c42f086224fc012810b03155336a6686e90a81533e174845304c605e42a354cd8a8a150436b84b305d6075c49f54cba6de1bfc1c994c28c73109431c924ea993199411d8264a98f0ba4a62c2510321530e2fb92ffa5fe244aa60c22b0c394dbe338865b122617dc9b754bfa542192ca5254bd865e3c7287ac1eb21ea457e2f7915ea97708ec9d254b982c21d0c3a0862f0c5a1b1480c4e058cfe02b4702873ca76f12b49db54b7871a0e3c11d816b296b0ac41b9530b8cd64dec9858268a9674adc149810f035e06429d4d3a90d1d44c6247913086630cc43828726a4df1a04937411580760452a55c2b1239149b639c926c82df1ce40b7549b8ca252aa997c035265d4c76102931ca853082ca14543f829650fa928c6ff24a14c1609e9304a4c71c4493142418e7209028bec04722f9403632e900ca7a70de4a4d53a387064f4a9c2d0b127094e4633e93908c6b18d49d1535188364d42987c629261d4afe38892bea2471bd489151df8d0e477aa58c671206544860219120a85f04dca1752858b3e4a12a05c20528154f7633293dca39b1c048e654af88261492a29c22528a551ee112947a8f3b08943ce545582a25152a21c2232885517e0a0945ea87715e4a1d478f844a1e3a96bc20525ad0f0621483c0a02f196c80b54158c7a50529adc14b26b5230633c88c0a74319849d05315882a4c52057c0bb015d4bae0a292ea905b1c1c41648ab8e0e22aa840c733210121d61d58874915f1c5c457412580720492471c40911c54d5e3899356a4531bec91454ad881645c28c5c1bd231541be204906ea7634e2438b83ab276200928efc71323bd52ae990808d02e152a61bc82872935529e0cb8ce0a94b0e149d2532b855e4caaa51d0a9220e058c1b954a18ffa217429a549f86661c9a165c6f3059552760ab91c8a21b02842cf842b20a6117432b816502d20f14886549ba71650ca9e9c6fb03c622549e9823d04720094157810b05e15266a3885e086bf440c1af54978e3617a2a4ac0ad0d021cf446687d1105609fc31b846ca927106c2945117844e445aa48c8a50fce0beaa47c30920d9523620b8524a8a71054a29548b807604cc3bf5489808a00940fb8120a90b03548d6547d844e4adc1a5547b8b760792997c48909224cbc1e354758cca1adaa39c689092d51b68f38612a8d718ec3258264974708a45d15459811a022c32b532b855a0092994c0d509294c5e331865682db05b401251218286448290ec73924394aee8e48e3323b3059c0b190a2a2f307dc2f140d381a602c2867c421088541ee20583ea84f719d413d4fc79192403c91f4efb8a8a151c25685609a0b344426a8d049dbf050c76f8123096a1502779c1d9038d3bbe43c85b29c0b38140cf4edf82863b1ea1092ab0a8d3ac6256855b0a8138163d888ce9b6311dc0568d0c987f1c3428591d8971b198c11486af21c611525c5d0cf1af5230e118902890a734447e984631f8d206631d875c8f531a0c2f0476d918a42822ecc3db0bde230a1f4c4f302450c7e0a2830b024100263c088530a310016002807100da0024269831f265100260048ef5063f0c7c6d880f1291d0f8e33085c0809f00841f440098bb20c7c6d8800500da01c40108b8b171a00241fc83f507f63bd47778efb262a522a004cef9063e36c40788d510052013c01f9179000a0f8c76382191d62087476f80f91c0a50bc3cd878100d2006483d8e45001252143b68ef280130c7c6d880f11aa21e5440b800507c63b1c10e8edf04323ac416283dd00121ea21f1c00500d20064a3d800500d200641f194851de63be43b694731c891db6002806d00d250d21f1c31f1b6200fc8bc80f11aa200a4002806d00d2013c1f1800907ba205c3b780bd0182391477992bb1dea161c0d843e3863e36c40788d51000a1db41f185cd1df608941158eb11dbe0b143d4d179063e36c40788d51009e039498b81088edb0c7c6d880f91c0a01f401f917901e23544014800500e2013c07280211032) (ReplayFast.packedGroup 6 0xe049138a9d0cca08ec40c89ab15961bc40ab816302ce428c65b82810d3a1ac474580a9112a0284a518a730392115c0ec954d1ca60ed455e885b0c4e3bba054c78f0ebe25b44b4866510320e049138a9d196e46bc148828f0d5a0a040ab84a322d62b2c4ed83371356295c2a78f1f10b2217c42e880f07360e840d481a701520a744d542bd815a338214eccdf053702b453940a990ee20fc4ed8acb0de225b44b3896b068a436417a94bb0616416c9798ac50b321c044488727057a0a6c14e82bf0bea17cc28584d10f021dbc1db87a50ed604640548c76996f059c1c0823b1596276c19b89ab04d243246fe809f14ae02cc2a78cb71e46397c1cb8ee6996f0d14a5d830b0612339c65b8cd59c9a33540cb8db4996f0e5c65b82711c79206615591c90f1e1d7c40c8f210d4e53aa844d0891e3d53ae0b1815706fe25b44b49227153a0aac11d91bb29d62af452b865f2a7e3d2ca9ec17904d53c863c7875f1e413d2e2a782e905da072437d953c9e43058c0ab837f12da25a49138a9d055608ec8dd94eb29922af452b865f2a7d3b9639387011589206640c955e9d6b142c5464e57957a1a0c2f78ac49ca7493caa690af0f9934e616f943f038e429240cc78f0ebe206269bc1d704d52066a6a815706fa199411d896d12d21ce40b1816b071e53ac54e830d14ae108c2a78f1f10b621e44109193157a48a427b92850c1e482a3c7c761047634dc14088190e9a1d243a58385294e3ad41be94d5270245fc19990c902c61e3c77a831f235a204cab382811ac634e46a34d6382f20b7c1314d399866054c1a58071079e3a9c2638e8698673a9c2618ea090270e5c674478fa9aa0a04864823b06fa4e0415d834f2a8230cc2c4858b02ea05cc1318d630aca3c8479a837b0f1e0f3c40183f310263d3c14084c31e7e31147a580cd087e120a619c281219208ec1be938129aa0aac15d8739069e394c5a8837b10061e347728d3902f2397c1318c3305ce031404c86eb088250c472b4ee59ca60a040828ee4aa9f03e418f4eb58502392c1a28db307023ad40b183692a8255440b99073021e553c6cd5551a1920e041a287392aa216240ba8dfd282a19a437e86eb28623cd46b15551868a394c772cee50322507c04f91ad1b353ad614090c90702472415c95411d6a043c0a48e609d6b472437383811cc21624aa5818f0136358c79082c71e6a0ea4719825f1d6a3ada1d4c3a908653cd67a384c3098e3cd2aa0c3971e49529e4fd8d5f850e25c240ccd5f2abe34dc14083451b660e0495290072aba54e436f88191bf9392e4eb828712dd357e15892a49a6f555c3a687490e960e141c0956502c605ac69b947d256e46bc0908d5f29ba38d46cd95531c92392c2a78ea69c97295419989e09c930e54674cdc9032e33a26cdcd9b1cc138d60d78173052607741744d5faaae0e143a687490e9655940b18d37256e04848d7947d06d2059c1c0823b1b66043c71a8e610b1205d4846807100b6018c10d82210452071c44a826b0bc64b8c33483cf2ac63d1c75a8d5d9aba13046af4e358e9a366ea538dc09aa302840c84d3786d205ac0b18381070a1d243a6823b069e4324ab082bb270255446a8837b10021e64ab48ee92aa634dc2c481ad02e6048417686d709fa55042a78f149a6f392469b8179021a393413181210a9e462c6cd89e105f238d2724c2bb020a04dc17681090dae039c6cd90b920fe13e472588e3098a3922ab4d0472acf05d491a81dd04c555863a69560aacb0e048e494d526c61b6437482b9068a36ccab092b720da043c09095651cc2162427e908d031e01c41108229014209642f185c1079e3d1cab18d631d6b3c8426182c71d693c8672985891e42130c7915565a3920ae4a6a92b7021e0e040d2818aaac7275c4ec89cb138e30fc4ea55619b660d1477455578476557c1c092a5294a0ae477083451b664adc08795571e5d557e1be9214aaaf555c6ad555d8b06555ca9c817b1ab5556e0c98dbaaab3156495555578af63cb42618f2a9dc30d146d98ee0aaa355447748e452aab3bd48d6555395360ccc4f64f099e2a3c442608f08aaa30e5477c554f80ce46b2aa6c4a3084a14da865c673219542ce1998ef783d6542a77ac06900ce0d2a6d9cdb313b20cbc4fe4db3866642ca669c5830ab2391c0ca819319a622746d94e459dd2335c18f81971b6d354677b8e450b1205cc6a88ef4aa97150c2a286e90caa0dca809c6fb202555264e683371535551e5639545956a17bc55f55438bee2b0a6bbc4c71aed55064f08a35022e36daa9fc54f0392078ca9ecabd2a671bd41de95331e3f128c78f553b90f220848c9537d8cb64df278fc4230a693b966a783971a72397c2618e5c9a9f3b9c77284c31a9d35666ac8f21098a3c7aa9ccf1d1dc20e5c72a55378e0a4bd485654b38fca22c2846d08d296554d632d85f72a6a405aa90c54f2a414dfe2fb867526fd54d6437868eaa674e6c2d95531863e048408682ecaa472af452b94312a4554be1d48656aa5b18eca95c64908a954a61d483ccaa4f089c1a5552588260f2aa90c6f50cb617dc25183bd084654842d65523877a153c7835521a73614d26e3c6750d1d339e6738e6d032e371a809c6670b7e404c2e0551583b600926a8c4c31aa12cf63988b3d2a29547e1d483c686df0e3c1b74d539c8e05cc7808d531c8e)) (q (ReplayFast.packedGroup 6 0x3b962ab90f29b7746bc1c192b72a4e38d44ad833312e227940568caf072a33924adce5519b6065c79795591b75025e3af8a2312ea19d447988f1144a0a0439a838312b6025c38b8ee501424e8c0c68a1f0b1654d41da8456812f0e0c95b8a2505760e1c4ef952706663c74705837b10061e3490c84350142310c03c8096a4334adca93921923bf48a427b91bb2aa651c41e1908f055a477a4adca2312ea19d447988f1144a0a0439a815712b61c5c77293a3141a287c32d85f72a6a1a3c1da888729c2216caa68a1692b746bc4ba92b7144a0e1c4ef95270666256c66d53b18b3e19a4914952f2aa54e060b08a9aa3a7058481a4eef944a1d342bd85591dfe142c509489f9dde27ec4f68161113d3bbe378829f0e0a3bbc54c8a53156a128c0b0854f1e3e165c8e94eef913e058451f8eef15254986989818ca433289451189df140e3bbc50f504f8ffa217481ad54d14dd3c86a838170913f227c51f8a931dde27b244fc6f10e66128c44f854f2a423c7c4fa885f10ba0a7c38290f7112218cc45a4f03806600bc1314eef8de20ef48569379202d38f60b880f30321227e52489e10b2e1ccc14f9536800b02a4002889e9c0f394c5364b3d816e2cf26a7c4a319a705842a7842329423ffa59ec0ad19ad256e0568a0c92af2074aa085c0913f1d7c1c18cd3113e29544b28961144a2b1c8bf865d24322cf454d8e071571227e1c18cd31a9e227c71e895b11b6235c4be9219131e05844ab4e3d8706334c3af895d12b2294c90c8b3d15322ad432f8e07877a3c82669c0a1218e3bbc0c6495b8cea353c44f8383167a256c2ab85450c821954a029219120a4a544a44b3d8b3e1bec91484f7082a482c9c483871c0e334c781495b8cea08c43af955125e6128c8028161167a394c2118a2e913f0e0c3af889f134a236c46b9219131e05844ab903512f9255e32e95210a9e108c4ce8f1f2452078c42d83b5209d227e1c1875f050e25744ac92191532227c81a8a52913f0584143895712b60a0c14282310de20aec2a78f1f10b2217c43b90f71ffe4a1c1c986c705461c9c39485eb0a2a145c27b877b1c7a1edc32f889f2a6548661c185570a8a53a40eb84529e431ccc2a7842302c23c8478f81c910b6413e13188212431353e1c1875f11e223cc511897504ee19d46a790358142534c8638eef8b164d726a7c8f311e21bc439a8a071a9e19742cf86fb245213dc0f193810bd608f411c868f2762226c4ef8877293d001605480049dcb353c29ad22909ee4a141d59540800b1d7c0028a25158e269c11886750a6939163fd87d1249e29ba29ac96112ca0e0c722855729d20ab429a4e4587062894399875f158e055c54d904f206a2954aa88ab90a9e108c2cb90889aa71c0c9304d4f9dde281a002c0050aae538c0ab875f07063b946a78675050e555ca9f8e4504620cb41998d5306ba53ac3fd81e3110e55448bc868eaaaf0e0c050842b29c2098c90181e3090b12141e54e45850e19d4a7186f12a7e3914aa9d22909ee550620a83c69c8b55447224d538706155ca71832d072a53ac6a9803303ae0e1c3a4893f0552010c02283269c8b08c414381651c8a5502aa8c65d0cb62922722c2870ff61fd43e8880704f60e840518e451e055506118867502ae0d8484086c7275245e62f585f70be225244a289f5156224fc38b868722f154fe1c188f111e6281ca74823927023bbe94a8a1e9a9f0e0ca71816911b6235c6a74ee58706538c0b4895d12b2353e49f932b0a6b075c22982630a8205e436b82f084ef288c1438974800b09dc8b681570ebe0e0c82790350a6a4bcc19694eb006607246a78005200a05c4777801d0022026c32c93709a9f353c2a78ee4a09f0e0c8638655047a54fc08581708a6b055c81a853525e540d691484f72702105411e83c70e5b00840b845358e5a14d4404839b1a9f38f47728f1f2a42217c51189a521ee4a7229ad0af201e3c7c81a8a0684ef0ddc8b681570ebe353c1168655047a05c407c80ff01e649f4a9f92f3209e128c1968393072a4014a7593731aa6072436883871dde0c9c30f862503ce14d442d87d104ee269432e897caa7f480c2c58d50a4fb1bec93e504f8ebe1cb48278f150e9a3c02827c75f0e5a38f4a9f904f0cb6197c529553f8e9a160c9bf4d4f86ee1d7c9c08d4f065a0e4c1ca94eb0392431c979916d02ae4014777865904d205d472650058a9e54fc80254eb84c64a660bc82e8a00b1bc42a78a07149225f452986750bee54d434784c11136226443b900f25321c926a7c37727021d7c39a94eb04d20994050809b02f205d4979817102021cb4802874d0af61d1c9bf8d4f172a5132396c54f0e5a54fe524865b14a553ae3af86590cd64bcc396904f0e9a160c780937f872e39e2979ca931532263c51f8675050e4a561de9534a09f0ddc8b681570e5a3bbc0e4826302ea401675383971e293bbe3788eef1e4229244be937f14a53c862118f1f2a66216c42f8a1f156a267487b867504624a1c365888e9ddf38f4a998ee592fa0a1c5294e3d956a0a1c4ce4dfd9e3e36d6aa68a2e8e5b1bc42a78a4912fa294c33a82870bee54d434784c1113621dc3964cdf8cc6413a65bd54d14e531de2a7953290331c1494a478f8bd6181c77243b7951a0afe38c914081531e3c3af80a9053b401c80291c881531e3c3af896d12d2) (q (ReplayFast.packedGroup 6 0x28a439986f114ae27fc4d583330e0a0a7c118838323be2a742a782731ebd477e14f870506661d8472b949f116622c480787e506c20bf40ab93b9022e2a3272bc38312da25a42f584f71cae53e2139c9ff0946153c2118f2d26fe09cc91a8abd045613da8bcc2b500493d1e3788f46a28706541cf50f38e36179a846c6f12a354226250925e911b1bc44464f1f8ce63c7a842c3bd202d41763818726a00b0f2c22b4437886e22227d4c3b5020a13427a3c70320b93cd6036861c9e3f11cc346486f8ce617dc32d83bd08e6405c437868c86bf0d7c7224eef8c62229a725c0051c6b1a243b04e078c4239126add4330b321c0413b87f899b7079c92a4ba1814234e471a488d8b321c04a8241e98e0a0ccc37885970cbe0ef445287dd2922223440488b3103e07a434083a10e524c1422142738b2e197ca48827311191ef63de8770967b0ab48ef495b8d0e1c4c2f147e18a1613320cdc22d111d00160548005033518d6079810e83371d7c0cd8a2513b229bc4d3917f046250cc8a7924e820f041c16646218e66216442f88a721ee18cc1b042bd86f20a6419b86f10e0a0af41ce819305fa1f9c3f7900f0fc222f484282cd0e5212f431a42bd8e0a0de414c83370e66202c4048277201e18cc84242778de24eb20cdc2770de21d7c4ad862105024adc872819b02ae058415e833727a62e844d2855720d6381a15ec71711ce23944e6855720d6150c6cf95630dd212d40fb8123064d066e140819b066e0de49c592b883370a0438b88e711ca25bc1188cdb139a155c6cf801f0566271c15e80ad249e1f343e9900f0f620d741bb8395211a066c10d8111064d0af64b789c721160af257fc413078d188639986f10ebe356c0ab8161167a0cdc14c83791742155c83585450a86107c218849f016e381c4d28a8914da08c4a198703015a1a043fd862115fe223a703c33729523bbc46d88d7131607246cf870326fa07644ce4b3d92de273472585570a8a10c459e89c69ab71ccc378875f1ab6381c19b829906f24ae43fc87e310ee0b2c16681c91dde25744ac8d9f04720acca728abf0b321c049d588a69ddf0cdca5488db11ae367c11c82b3038e53940f3950b1345381e4eb88e711ca25bc72586751b3e08c4703837706ba1fec3e8924f138d381e11c90c7137e4a544e9866903b209926adc75f1c0e0cdcaa48d5b12dd381e3af8e0706f24ae43fe87f510ba201c1cd8ba12a9a3b964c2828714d9381e4b789cd1ab7392c66dc2311ca6271a4adc75f070e0d146d98cdb1c0e4adc4ad8e0b1dca05844c793d31399336ea538e4b097e055c0b08ee517432a64a54898e897f0de4a5e8ba10e661bc470592b902f61fe47968d5b097e206213bc277136a0cdc3af92b712ea439450680ad2116336c770c74d0579256e8d7895b0b1205cc7958f2d0986356a722c54f1e3d09de4da83370ebe25d413b8eef1dd2283497480ad016a335a703c3871dc1025e0b09018800b00140548096910b0f6c44288c09b3f155ca744d5d870619ac0508895280a06340c781e303ae162c085920308ae10a4854805d079534e61c181ad021a354244fcf351aba3d1a04bc09705021d7c39a8383113e25944b08ac7134e19d41188d3921e6295432e8d9f0e2e0aa429a8ab90b2e381c54d85571dca4864a74854303ae1b5c1754e078e6605846dd4d9f870e367c77293809a73269c11887330502055c8d78d9f1a721c5c0ab875f158e269c33a896112ca1cd452a865d0a6a2ae42cb83bd1b762a6c703855729c60f348a18a6e9c0f0e0c3a6921929d253340eb92991bf936ee2a784232111367e4d3823113fa3914840489f8e6a227c38b875f1f5243cc29a80970e660a046dd89a514a62ad411885970cbe367c54c8ee512b225743a694e9003e381a6cfc9a5046205846cf4dbb8e6a227c38b875f1f5243cc29a8097050240147728dbaa00b3ea444f82a90e2e0e0c3af92b70e9a40142a292190a86190432a86d7096a501417594a103ae0c9c02294e8a00b1cd444f87170ebe3ea48798535012e0a046ddd2f302c236ea7d4c735113e1c5c69c8535235e055c04b873305021d7c7d48ab5134a294c2cb865f04620ef46cf8a9902ca381c2ab94e3079a450c5364e07934a0aa438b92b70e9a4864a50832703ce49bc5364d9f9c0e269269cc2a90e2e0e0c3af92b7014234e46cf8e351fe2160c2bf855925563544901906505c619342ab949a9c6b19ac325934926f650148024d3981420aa438b83830ebe4adc39a874d1a7246ec71a94c70062042c8bc81710856538ca709361240545e633580110116543c9bd900583ba40e269cc0a105520e0c11383090526017c02b81af01c23544901935d0216193469c4fa982ae227c38b82f50ebe025c14087350a6a40146dd92f30aae538c9ab917928123ea2802c735113e1c5c29a91af05520bd41c1875f256e025c3a6900502ca538c8bc92191c6a52841938d9b1c92086c149806b0c3a3aaaa50c2a90706010c18c81231d62190432a940529ae53a290cc2a9044e0c24149805f00ae53a48efc23929ad40160ab828125e636ee8028dbb23bd37f6320865504d536eeaa88dfd281e36ea8efc97d2a4226726ddc6750462394c34785f714d1227e04b83870ebe0e0c6dd8ee5113e43ce1c180a1031a162c0d7935d052607749bd489fa56e549c39991df113d) (ReplayFast.packedGroup 6 0x1a1c2f04bcb8e660a7c382927117964bd2abec54b232a219c85792909b8f0a1c6e350cf88260f3a815d02b219d55ee1bc8337268e50caabcc80b22a955ce1439572aaef0cdca544e0782c2128c703557582c239128f7c705066647baa07c65d281e224a8cbc54b232e4a02ab9c6750d2155c601a80330b8d54560d583a0a3df1ca48f788ba92af54544ab556f8e2a13e29d8c8bd101e455290ac23b0e6a48543a593b093630cdc4d852718e0a49c2891c4a3224555b686c91cea2eb45d40b84501850e19d4280540fa81e432aab5c4b5203555a624492248fc312843f0556787b6135a6a9c4a11aa5559624495638cc65586215845aaabb05ac1bf818caab31c9426085aca99f047c25881029abb02849ae8d5ca51716649454fa98a163d1ca6784ca903b078c40e8fa924f9555e83788e32a7f181c27b5537832a33d2a99c38f254954be0a290e4aa4713dc3569298aa4351c42df448588b6121422e42af855e1934375551b880e0022157c2ad055d543e1c191baaa174cac37555078c661b2c1ac54f983ae0092a6ec5ab077d535e15591c6a9a710143bf54cf8bd60ed42df54cd871e557aa63c38f242952f66e681931c2552860cc8d14a91f1a04447541d865e0b3225dc7250976405a9d6c045008e17a29d5c65504cd450e14386751a9e450c96f5399869e0e1a9c5c33321193c1e2ab83811e0d4e060b594d4a6fb44a423e530582ae5352979c381244d4a560ab8530a4df06f4193525f837a07ea2e8c66f0be21c042e851df86fe489a87ac715277d3dfe1c2955e9ee71a1ca6e4f598cd2170a7a5c2b1070a4a9279bc16b27713c1e0b5954a9dcf055c0d14e5781d20422725c83510220efa6adc1a9074102a68628892800b00140548aca91234e3c3fe885d0f1f0584aa647718f8e1dc21dbc1611c8a440c95c41e988e6433a054c005015228a444889db03d20cdc1db41e9800a22444ed81e90ec202a451484890cc61e3c14086b70142480c9ae845704ce10a498d4d4f84620d7265bc1610ffa217465b4891912207a40028761015228a44d58231091202849018a7326ba10ac6ae8a9d02ae394a448c1e9000a22443b04b97898a3a7a448c281108712243eec38301424d74863478f86f20a6419b87330d0626ac6ad8ac48e3f08c46a744bfa7324ad221bc341021a04740aa42738aaa53a20f4c005015228a40f489db066e09cc1dbd3d3135507a61c180050ec209cc52b81e9015228a439986f1135608c41db84bf0d3a1ab435884f7157a165c1de865f0e3e2b1433d85ef0b5a3dfc7b9843710e51c7e38d85e128e20e347ac44bf87060e3477643b78152001451489ab04620e0c3b0866504e6295c0f4896d12d21ccc37883b70d3a1ab435884f7157a0ef432f84bf072a1e3c54e87dd0b5a21e438f88b90d8e3d1c3928a8d0a0a12b49dc855529d215042c781d702ea37f238fc6f10b5a21cc3fa871f1e8e4bcc54647dd8ec225b44b485ef0e462b1438d914103ee53a41c685830af639da38fc5970e661bc445c88b3116221e480785ad06c21c7c0ab87dd27721284546478f865a197c1de82a90de2128c2a7878f06a639147a58859020a20fc268478f8a9e128c1de85970e661bc494a87230e3e132c4218890897f295c32f83bd0de212fc54e878f117221e43e885ad0bde2b1438d91590d0229ca3c7c96d12d242348e68a8d158a1c742aa914103ee53a225fca570cbe0ef42cb854f084612fc562867b239a21dc3c244bf8e3645042f081f728e23e2ca478f36876f02a40028a2904620e0c3b0866504e6295c0f482a912da25a43789299157a0ef432f83b7065a0e5492f8a9d1cae16b443c88b91e8e2a342568555299e075ca7443b794ae1994154896d25322af432f83bd07061bc49828a57157a0ef4332896d12d2153ca918f01172a3b9c5cb8f07061a0cfc1a09395289a44c4a3586b683d300140548e4b145227fc14f870506661d8439986f1071226ac11881e9153a477c35684f7157a165c32f90f5158a0edc2508a8d0e3249ba1dbc7050de21f74a4888b103ce42341db41e98ec2259c4b584a30a9e108c78081e90d5a13dc55e42cb83920b2a139c00504e626aa15ecac5111a22ca139c0050ec2199415e8a5712da25a40548a2904e6276c1bc833705021ccc378823128661fec3fc88790fc621dc165908d03922a3438e937d157a1e3c2e086d71a9e2a742aa854129c6192425f537d8de2165c1de865f0b5a47342f58ac524df45040f3926f14e50af600280a9145209cc4ed8345057912fe33294750afe123ca7483c703b2170a15ec9ff066e0e2415e84bea6d712b43754273800a09cc4d552b58a9e4ad29abc11d0a3a0552139c00514ae1d844b6827305520a040548a290de208c43329299157a0ef432f935726d62a7472b85ad10e621e43fa88b906ba3d1c0ab93b915194dae6a78a56a6af001452b828104e60aa44b687610cca4a6455e865f077a02a451482310de20e5c1c9925f260b2a7472b85ad10e621e43fa88b91e8e1c9c54686c725e74dac9dc525f94ae197c1de86f10a9e497c94a85ad06a621cc8628e44a5330e0c37d922909ee078c93e91bb283a1054131809f20b54a5611886f1077a197c2d688730fea22d292fca570bd613dc55e83bd0bde2b14341871b28ea17842c594711d0948660c9839c84e702a400283890502))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1439a871701a614d443f91470cca44cc60595c31ea20c2c6f795c71d520e5c78b913923d9571e82080df27cd571671581931d51570e1ca83931d523c5c87f806f021a0544ae0c3cf275f36247f284c51f7925ce06991331f0221fc3b443c18cfe25ca173c4992a99034e17380d32b860ddc11d866b280a24dc91340d387824ebc4f789b101a61d8c1a295c10dfe2ecc5db86f1151e2744251881911961d02ae1c3c1275e26c41a280d30ec63c9c1c082e6a75f0b9c1e080d3299949ae33e873ca40f42bc93546338e5e18ca173c3c101a61d8c17384d30a16147c90342e781a60b9c9d78a7c925f128449755c181a62ab2a0bd417116124be4978ee18e66403c7704991932617dc4c855bf8e364502adec16b239156ee7528deb0326389a1e0c0d30ec60f0428f8a7d0a1615847f355b98332344aadbc42b1df556ce2fb901709821c921e0c0d307824ebe256901b02d610ac29584350ec602849019485071a3e9c6288cf9017602643c888050aa54c3e37f872f261d1b3e3fc93ae8c6718cc36788a721ee4ebe46593aeab6342d444688c8a61f0cdc14c837921ba09dc319c633261d437646592b28783034c1e095b32b62287415895b1143a1d8c4e88aad132a0cdc489828711a2203c1cd83770abe2994a7890dcab67034cad88a1d0abe0aa43b195b306ee53c468e95b594ca02b44ca55b38ec60dfc7c255b1951e2ab453295af82c256b6947878e87830f04554555786f227421e0c71d05ea0b9c1e0842d016e034c2af89370852192432a89330cc61d8c21a8d1d01420e04864828f052231cc44a94a3004e02ec03b81b3037a3b74aab848720b201cc8a08fef025645c4a148fccaaaf1acc7ef931b255e0ff47df43c185ce0f0439c823b01420e0486494150d52480a1e0c3c1155124b67bd8f69098a35c21e0c0d31266198c496871d143a0dfc11d80a129aa432444a816702c60a3c14881d70782157c49b8dbb22f61a7c22f95570a050f06021811d00e60f0401255a38a52441a92ac6d70a05441e27e84fb095e0faa4eecea91ea20e6478b492d869e0b9e069838d0ec6157c7d540d381a60b9c4ee892d1ee7147c4d883450ed23d34507c50b14f927761738f7301a61da4ad18a1d02d64a7a497c8b3211924b650c8f7285cf034c3b48f7324aa0b9c4968a19125e4e0428f8a0f13ba142c1998117220e3d32497d101125e56ae0b59276943310ac758492da4aa3dcc069892c925f283c5048c3f143124b6496892f23be286a9b8c7150ab61d6299cc06b267149567b99255069e10ac0698eb105ce53849018411070e126c77a9370ab2f3a9468981971bd54dc628f8f331f420ccc28589e685cf3dcc21580d30cd60e0c05094e1240600d4208910b2676126c0c890c704c6015c085864f05ce4dc42599388a4ab034c3b44f738e76034cac78f732b2e2a3c251873113620d1437895ab176627444ca89ef1dee1c1414b939329222a9c45881e70d0e527c3899254ab2f565c7a58a1cab57034c5544f73ab2e034c37895ab143a2aa44f7837f0666265477b8f73154d56aeacb873b01a6563c50e95a986fe52faacbd59701a6568e4e88aa92aee2652acbca8f14ca034c554893712661e3c42d888727462a8c32d85f71b8e265290ac4870795034e90a868501a60dd428f8a7d0a161a143318937126610ac4ca8a65015a414c7518d12a42b48540699597143a22bc4d8834514ca265405690c92116338aacbc6630d0a565a90ad2152b522a3a883d2eb1bd50dd62ad90d086cf1c5c3ab40d38de2568c499893713a20cdc069842b1d6229f42508703211a22cc8838a1d02d6489c1b393cf1fee1d341ba5107a01e1ccc1bc82991dc3541c45240d3ab46274419b89371266198c34287352b5628744ca80a107024324ac5941501a60d14719910714ca3b8495255ab951e568cad4c9d1132a50cc3fe885d0f1e2992ad3c6070d6d559e250850b0e06559aad2c2810735568e43f842b1d62147c53e850b240629948d18995015a568c3a68cf2ab4702b468855a182d60e1493b536d90ee2124285936ca5ab019401a802f00be47c496a559f8942142c381936da11a0cb49b684d8ab3b17bc553559b99ea373c0cb8e7890ff21fc90ad215151d565e49989371b76287290ac4a30cca1a144998937132a29946dd8a1d242a564e0b08097aa9a025c729885f072e1ecc81b4097884a025a90ac2311329381e08895929b770e0c155823b257622540eb94a290ff2a3cacb850b22660e0c33286850e6a21fc38b958b0a6a28745208aa308460584722885b10f220848c9822d132a197c2cb87311b761a04532487f90fe27bc50e87050de20a7c7038a4090ff0e0c37882ab2392557c90a94df02ae059c3a4959510fe22cc4f7949f0bd62a8c49b899514fa457c95d8aa72afe0f9c2195597a2662a3c1c187350de2565c38b958b0a6a28742518aa314820ef4265883b2b334314aba55978946565c4f786f124e222cc41e84cb076a48a450e92f50b2e2a8aacbc6f1055647240ab9595116649c44f75595a15e39145205593865a41928d3c54b234e560aac8c54b234e4a02ac7c0050ed15636990945902e1561eac39270ab1708eca525589a74e371a79ad49308363cd2ac3c8b127271c149c952f58e660a7c38292f524e156161409514ab07152c8a55581855204341a082ecaaff) (ReplayFast.packedGroup 6 0x1a0c94255d9aae21e3aae9c6f1077a405a507d2bf1092283a4e0c9c1221955ae09490b92ad5573e11c947aab971a0c1e047e18de21f82a90c059021d00d601a802f08b947ce33086072a4116fe2df947123e5570636b8540897712ec4895521aa421792adec40b0929568e9b38128aa07540c42555a1a626521422d52858cc24a1296ac157203547ee11891fa897b1c4c34393ad0e6e10ac33594e1244a4b5488684bca1eb156c87a559d8c521cf280bc5f7276a405a8dec6f1237940be10f81fe916b0a7c39984a302c255c429b86318c6e18c481788b4aae30a7c0b08620aadb17c42e755578b42184c6084fa989423ea2a7cc6830e360f02986c67f04624c32a73c4ad259d14c624c8530a9b305d422d452f914e216429744bb8bee165c37f872f0de22334465887910ee12ec453548f82c21ccc94386211ddf1fe47778536a72b216c140882b0d7211bc920536da49e41dc3a052858c0e1ad28fdc681084222228bcc425291d42ae3258268a04f19842df4f738cca099a6acc6e9059610bc2a44bcba9c6539c2a04aa382d210c42a4482d8bde20b24e7c66504d1270632590c68ba719dc2e947858782216225ec4111772479a1e0c7030a161284424887709ae47ec7a343a383160644040817081a712f41d180d3078205ac1c08784937329045328473155124264e089b88f0b08ec1c78370897b034c1e082b12b790e8e1d184bd0f0a3dcc332868501a60f040b5838126c6472437382b91c6624dc4e747859e96034a25ec0d3078257040b584bd0c82571a25ec7150ab608ec0b5838126c6571c8e49027280a10bc15c84bd2155034e50e80d30f0a2424551943313292a8e3fc8877211a29f2484c3a313a11e161d1878481a728741d180d313620d1448483890ec63cca484c3c101a6573a165c2b322f1034e06983a313a24c3c55640d38746555c1e0855b095a0e8c06985410c82195483589d1132a05f419b943327a61fe414087e30596099a069c3c10746156c069956d13a20cdc79240d381a60f041d1855b0e3a3b6c256956f09fa51c418590731ab21e1619b89d087470f049c083a2897b536402e804300b2568a1d1ca1d0f0a242455683a313de0a7c399876306661c14378838b17a23ccc77a90411cfa0e5c782952702a604347d08d7d097a229c507c8cb10d91e163c2851f143a29f4250850b074627bc1e080d30de24bd45e5859718021d34a719553154524261d1838312121d8c1c58f6292130e8c1c18785070e572a3c2c3c12b9e0e8e3c2876307821cdc06986f1141e29041d1851f12122a8c1de8a7d155a142ca658fb915524e5433289911fd21a0cace490987060aa429a91bb245213dc33495530df655c438d833f06820f0c30d801700e60a4494c43a381a629041e087370e3a12b49428aa3077a134c1c187850ec652dc7c79471079a4e541e78f95003a0e8c7d6806b07e6104c208803f0bfa17bc0598fa11f360f8467c85170182205c23189090edd283e1c187850ec6283c1c1878507821cdc256871d250a034c520871d078212b43b18f6315460ef47b49471272a0f3c20984ff061653e250ac3bd1d091e1650a83c10e6e034c38b85350f0a034c520851f154629f453283bd0a1621bc7d08fb91fce2aa43a986651321283e28f8a0f1ef51e161e08a150a3e1cdc06987170a6a1e145208aa314fa0ef428594e3079a3eda3c2c3c12b42034c3a689951482287450a83c10e6e034c38b85350e6608c45518a6514fa165c32f84210d021284381936d0f09572e28f8a0f1eb928561e08a152b930dd43248eb0a9f33dec7c387231e4d28561e08383142a1da433295d302d205942ad84ad0e2e0aa475894e3126624dc32a89cf29f2075cae554f98ab612b438b82a921ea13f4ae48047023e53e24e7c655085e10c4a0280249383273c23989c0abaf1c5437555d5870e4dc2ae9d5cd078157460568cf2ab9f1c542ad83871db5255eab889569db71d6476d875cab9b156c83555cb8caa53940e383190a0610348b855c98ab612b438b90f509fa011c08f8319038e0092ae3c4ad0ab61522ae2c6550a8d57061c28a14a78b00cc01882f08e7f19f4210873ea3db1c549e24edb8d0a1da250ad3710ab61da43428ff092e71ceca66471f8e7649ea1e0ca8f1db60f0437f89950cfe56521e0c71f07020f0243fc6df0eb90a9634182a48e3f1c7c55680d322660f04ac5834513623d44796874d1e9d1c7e55680d3226625cc50a871f10fe563c7a88ef528fa410478b83971d5121fe50a83c10556034c899887f1ea23bd48208ea9072e3c5ca93806f021a054c93e95c08e3f034c899871f1f01285619989ee8e3f21fcac7419b904221e42cb865f0336464a1e0d1ed142a1c7c1e080d31406570e37f95958e7a46e68dc88c8903b19a440e549989465302152c607293216fa151c2a505461dac3da81cca98305849478530a3db1c7c54780d30dfe1d040b0959511913b6e0698a4093234e541e784110d651c7e4c88a1d06ee1c7a4c8caad13223b6c89cd55714393b6e50e871f81a62904547871f13292646069913312e63b6cac789909db7034c899887f13230e1c7d34973a272563c89c87350e2e034c4b9853522663e9cae18f5106820c2c1848def1db647b482090ff00d6034478b94c11a323fb41388990a3db3aa4ae283971e2e46bc8f6513992e6)) (q (ReplayFast.packedGroup 6 0x11cc339846908ca029c0559074a6a7105c24a52fd8e2655fa97ac48908b6115c9a4842906224f2a965c4890d712e3633186b3171a1ae2929c4892bd616340d6952aa3fb155c90651d7870e1d628e6ca770a9e28d2445c06f111540ae38991fd2afd3ea641f88771f513bde8b88eb09dc317dc52449c19e061cdc4e04d7f91c61782600c4c11afd2fee033849497a317bc8de9379221d2ea6210902a92af154452b48b58cb617dc9dd93a710a9222e033849690ab19cc23b868c8fcb108444547d3a1f61f4a367ce77032e33ca25dc7cb10c912968eb910e85f71d7c4ab42bd866612940698513116a0af434282f517a2147c17d8f4d27ba48d49a942fb97a22ea4399829f0e0a1bc445a84a501a61b3cb0788b310aa0de425d851f066622c43f282fb03ce144c15e82f517f61d347958ef5208206ac73b4ba9894a147c069885506f2144c19986f105ea0d144e58ba909424bd25fdc733167a30042508bfb1149300648f891d29d112ee53b89cd094212ec4524bd1857a22d417a8bd10d0a4e648f64bd186661294069960f117a203c45d8775117220ac42a83790d9e144c4e68a61131e06aca8a924b0aee0a0451f892f88de1f7225dc5970b322a4ca9f8a96894b1294497829f0e0a0ccc25d88b5057a0c0400289570de23b8453b44a58602001445a82bd094a30042ab8bd098030de445a82bd060200144ab83330de2273453b84a10a164bd42cb8bb318022a4ca0384f697a342fc1a7944492af15649cf42bd86660d3c17a82bd01a61d8c1c5960a857b3bdc15e8301000a1bc45e889569def0af4497830115390af61808005116a0ccc382829f06ee0de44ed896912da199415e8a9d17a253a459e921314e6079c14089ab04621a04a7e42bd916a0ccc37883010e0a0a7c39984a3057a2af42cb950529224bd445981e70a16527c8e68a8d0bd60afc56242bd8de213dc2f58607057a527a45ac3330de21c1414f82f524a622d406987690a26583c3678855117222c445d88870eea3bdc965855b0a3e3d3477a904126a54b2e399834f2276482455f95d50b324b2c5444ef786ee1da4b088a6115322494491867308ee15dc2b7839722661a449d1865b152522d692986f10602001445a8ef71dc3155c4abc705053e255c8078ee1247e127cafb50ad84620d6245ac2f5069e0a7c9298301000a0de477b855724120ccc38295d5116a22c43f282fd05f6079c08b891f1396247459e94e89def0c040029253066642b42528ef70ab229dc250908d25fa498a77bc6f124122a5c77b898ea15b1bc43828a99215a29b2929c30124a6034c289960f11761dd45648a7308ee4a4a865c65d21954a4e0d58576a4a7494c3b083330de20c04382829f159229cc5e892930976255caf08a8ca5270ddc1bc929313b52f463788301069e0bd42aa838b151a2f44250850b25e94a4e4b6896929c653a411c81d7112a295caa9886f1579494e1808a9d0de20c043828a73215b128caec4eef89f6102c883495786662024459839d24e20694afe492f89460ccc3788705053e1ccc77087e710120bf41ce81930c423bbc1ad48b586661bc4846949f151217c4543485586664ec4b0746cfac1e22cc80790af0a96494a25dc6f1125d0c061808854894f403c857929286030c04252c7050de222d2180c8cb10ee0c04252938b14ed1296180960d119621dc3f48705053e034c19982fb12ae079c3678705053e2cf484684a7123e24744c584a529d208c446181eb0cca12ec0ab8a8705021a0c83094d120a5255e19988770d9e1cec1a782f5068a0e2478e8379211a272a180c8cb10ee1fa4382829f06020ccc17d81e70de24c3ca4f89cd0bd613dc54990ad239a581c54c4301ac1a0a7c38288cb0fd20c04464900f0e6612b406993b70aaa4ee48788aa329c6055c0b286411186235446d897d257206dc4b78957133958461a289cd06f23c9ab06c73b0aca1d8c1a782f507165832b07c5130de249c2b06c56505ea0cccb05c1ab1e6639f4b04cef52081581e15f8a96a33b1b248ce560588ee1a42b01c47714a5569e34195a6a13f244c4658877213e159c9dd4301807a00ec1805293a52614dab00c5970cbe57fe399867f0462223aafec5050b210cc63798330a7771bbc9dd49b788f626daa95c5250cc6122420d84132a564f2a8f9c68323e552e608b8a76a31f0e0c4b75011a31e4044a5c507587a641d2afdc33305f957e62f888c08d9f0ddca77829f0e0a0ccc36787e905fa201c1ce8193247e43dc46892b2abc3403caf093b8abef055c2a155f58a26034aaf9c0cd0ef557c60a68188ab3b19fcaf84b8b97163e8a9b6c25302a616423dec6410c921ad225dc98b26da2972253c6f10976244c97f88cb0bd621dc84684f71505129614f872f0e0a1bc454484a1257e211c424959c84a71644a468592846f090c1298656836f165c37888cd1196232443c88a7201e41e493f84a7094a0d842fe81b7039a08dc3de55f18cfa2612af7c0f32a31179634185e4abdb182c38c868307ca1782af5c4890b25230e33f88c2abd30274216845aabcb199c85495e500494ef611d93bcabcf1c6427e48ab8be222aaaf2c3c508a93ea63788fa8abc702b493949578df6255aaf0c157247d05be29e816eabbf3a8c68c55dd8e0a142c92355b38de256caa90c0132a41576e33286b4ab3b232cace88a4a50b) (q (ReplayFast.packedGroup 6 0x4ccc137827e854720ac410887912c6257c4b089650cb6165c15d83bd08e6108483c927f088a119444785f900f60f5c8ef82a3144956a6171917f0e761bec9db855521e22954a9483bd2b5156ae2f690b5119a21e44419079118229549db8a8a904745fc5638a6f05c6208c52a86d7203645fc39d89a7015a1d84aef551d8e12179c0f389a7292a02b426a81a2904719c432d872f0b2e0ef423981e91752207c4118825114254724c1d28d130556a63b08fbeaa3b09bc4d348858e1a22128bfd17f153618e631c842514dd45feac78ac72a3a2b2c36b91fd155629bc89d81ab08ee156c545851f0a0e3f5c8858ea48c730b8c563865b12c22594a8e85970e62269c8bf86752b5229bc23b8639155608c488d8a24ab5319d42518a6f0e6218e49208231104e2894857959fa9aa055c29b551d934e29bc56382870cea29542398421015a11a42398515153602b433a896112ca20bc3bb92df25e6289228ac5151125527699c949981c2125a88dc37f1c6b19ac71a50ef881e089430e50658ab635d271acba11b75381ead5874d1aeb1b6436b837f02d60dcc32a85489acf0f6caf14d4b8142251633592f492871a149cb46479d46347a298c6d70da2155c323939685bb43bc16e8f328a2f139428f4515a3424902171c6fb0a2a2af455c82e301a6144c3688517133a250c2988a93035629a4056894506ea2c5628f8d13128f4b1c75249458d0a1d4c89d8ab492872ae4880914715622ad43098a69050e17c423b8fe91fc23c6c20b903e8a6306ac289854b2b2246540b08869143e21dc1c2960f13e9145e37d899d0a2a2af417187690d0a2ae406985130dae1b4428b875d2abe287c0d5853102ae5644549855b14d23a8c28f95d08a632ae40698513035614c4ac88e131526156c28f453182c22a4c80d855b149229a4541924b217a407a28bc6fb05c62ae40698515157a144c36b874d0356145c298894329aa287a4a1c1610a862a4a2b9d38b10d514c66ff92391c49145e37d8ab905c6034c0d5899d0a2629a475180ad197248e468845158df62ae437682e301a6144c37f899d2586232c43b8729065a583c4fa88cf0f6219fc39d86d70da206ac28a92210222145c1c690648a2f25244a2854b23be2a4a28ac573033a152c2a881571526406c52443538dda1b44424887709b2381c39442e38df62ae436882e3157a0014534835313ea267405695a9143e145490490d51562184c55a85f1050e347c8458f1a8a2b08c42ac855715062a4c250959286a71bec55c82e3157a00143688a691292251437686d9057a1c1450f837f23be53c44ce8a93015a1a0421283331a3a1564541850b257e045c425884f106e20ac3f788b108da0bfc39581e707a217ac2e685e715610b8e37d82e315262ae437f86d90e8223248578353143e29a4a4e954c86a71e3c53442e38df60b8c39d89451292477c1c642e385c61bec55c86ff06a6287cad592771526055c4ce84a30a624b0a1a9c35305c61bec55c949915263e8c2bd85551f3a142c54143539f4e0b8e37d8ab905c62a4c25186ff14d219f4212873d119242bc29b815724ee058450f42e385c61bec55c86d12b56287c15e89f514d21bfc9358fab1196155442488772b3e2a0a171c6fb15720b8c33e8a6885c71becaaf8a1f057a27d437d8e35156a25244a18945128e1bfc39785650dda1cf446688cb1192233c3e888770f62352ca8e95b3065a0d0416e82e3067e1c9c3949131042a145428b84c309722c546ba8d67114a033488d839706a640dc3ec55b38df61b64368832303ce2674118827f015a29a2a8ec6fb0db21b44ad986ed065a0b8c39485052a39352e37f873d11a2203c4658877119a1f4437d8943128e0aec37686d70daa1b4c36882810d6257f419682e3289a1c9c39483a1080e145c2618d751a96267484980cb059d57f614086ff0e7a23343e886fb0db21b44ad9c32303ce424c4ce5535919a232c43c88772b65226e32d85f711351db63b688b0a5ff1bfc97f4e35abd638d244dc68f2a6a226c2608877277557de25481610a6d57ae39d8004a7c717c42f68ab89f6f0ef47db4603a7c6180aad9c6ff2b6548860d59220a737224c9cd927eabc3560c86288652bb3152c8ca502583564092ad3c2872195561e2379224a23f199488f557f810a05c2abcc48908ad519e20c9466aaaf34740cb8df2aa7f0cdc3798726a03f11c480f552b850e0e7aa82c6710e854fee1de8fc0a7271d8c35d4bb7843620660e181f88fbf20ac23642cf840a4fea166c1b5285109dea7e82cf06ee0bd41a282bd1452276c13b8819052e0ddc3788333176e2ecc9c995870fbe0b342618f509033128c2508a9d1e6e2a3213bc29706661c140698bb7176609dcabc42cfa9fa1bc417a834506660af45db8bb313b60a5c514896912da08ec9798a9d09462064ac3939310b21f7c4498a57112a3d440e484c3059d53f60028762a9cb11bc2bb54dd82ae535a89bc4a9226d4386287856f21c21c92a01d13528054b2e33192caa9a3108c44754918b3e555aa22c40129b9337e39b8cdea8871984ad3527f8dea49fa2e9c7070ba541e637a9078a7630acca7253a78382510a999c6752665429e39c90a6a3ab1bbc8ea539f8bd617bc2f08ac4a733262c4d183db13094e2e415924aa6f3155c31d8641272e434636e8540a0eb156486840ab8842) (ReplayFast.packedGroup 6 0x29ac487890d0d0645041e081f704e629720dbc8cd10f249fc015865f0dfe1cbc2cb867d08425804447835106aa23640db45af8cca535436986d50d0651641be82e30dda1b44a6492130392545c90285ae8a47025c37f85130a4648823d3c6ff12264b649dd4523812e148c2b282e30aa20dfc3d391330a96144c2b286ff0e7606ac3b18741213e232c46788770eea443c2bb85eb0bde11bc54b8a990d06435a3d3c6d90dae488c0b5890512063fdc1b9476b87a25252291c0970a4621b446588772c1d179ea8b85608a47188446490af119621dc04b86ff05c61b44289910f277617ac2f786c70bce1dac291854b25211dae4d186831349148e04b82e310ee1bfc88785ef0bd6144c36b86d113464eb41e085e30bc248842a8897103ee235c4c5897d131e0f9c29145e78da2025c31088cb05c6232437f88770a264eec88785eb0bde1b1c3768729065a233c3d890af119a20ac3e885650e761b6433f82310ed6560c056924b04fe079c2f385e313f22a5c527832708561e9a2f3c32d0aca1cec36c86d10c92179c4fc8a97064e1e9e0888ee71df5179e19680970dfe1b6436886830bce27ec1e88327244211ac088856b03411dae17180970c42232c43b86ff221e17bc28993bb0ed629ac3418a6c8ed7025c1718621119621dc37f910f0bde29ac36880970c42232c17186ff10ee144c9dd910f0bd617bc36382310782178c2f081e71fea1cec52e856507ce29b4140876327260e347d594471f411b1e37f8a2114461a0c2f185e103ce0f444ba94951419188695980968a4724fc80d44f1a182260a223d305033d0d86118917881d742e48e440a58c4214da04bc0eb0da20d845658097014a0a863af8942814b029451289a706c22b2c55581ab05422a2caaf838513fa1c4408b8523109e1ecc0d080ad14dd0a860528a25012e0d848328aca814b0d8456580eb014a0d3c04b89a70d0a0b8c37d86d705422a2c2ad91ed070e111c87a88e31546483453780b714aa02b41de8cfe888f0bd4075836115961a1404b8a8b23da156c3af8aab03561bec15d86d90dae1b4491c84470256054c0a3814d064e39842818da7209213c407381191d561e9c10b87f30679111e91c80eb06c22b2c342809723da156c55581ab0dae1b44294949323d210347558ac31d22140c2e683191c7d0a861b08acb01d602943af8aab0356025c17186ed0dae134c283851f0542483452a83bd0aa21b1c95e883d10cd0a864d3874d14de06a6ae892c71ced02964d382310e66025c075836115961a1417185970dae1b449cb837514de2aac54586810a0e029496a8a55077a197c2a88ba8814b06ac11890370f5e1ecc3e88871249e199414094e50d71025e54d80a5144a05844d382310946025c53740a5953603ac1b08acb014a0bec55581a92bc229ba0d4ca9b01d60d8456582fb1556269c2828a6f2b0606a442d856d105649020d4c6d70da202b4ac1885b10be20ac3d991e0814b269c075836115961a144b1895f12c2259434482e30dda2a2caaf838513fa045c0528aab0ebe29bc05682a10a0a143428481a903421eb4857889314aa198c6dd41a98d0202b44b1895f057606940d4837f084e295444985152736216c23781c9059e1f44962827c884f12242ca42a1815a045c38884a30e62165c89192431096211c427882b215e22943d9924124e6553407782a10342032c1fb83d702be1dac4188482814b045c38884a30e62165c2a58507035649148918847109e2124857883d114a1ecc434914b2502228c8bf80ef054206842b8815f084e0eec3b580a5106211fa1b0c9a714de02b407586ed05c61a244af89631046381454d844714aa198c1b08a250cfe1b64368823b29aa0df40ab954d1ca6216c42f885d05021f443d988cf04ca09fc0d1926505c2079c088832713f938161b08a2512c225948ef46c78aa245fa1b0c9a710461b5c999836115161c243a088cd11921f4480786c715364b541ae8a6f25623812363c36115161c243a088c9215e474a1b0c9a706c22a6c0b090350e821b1c8279286a06b2324857903486c3208c99989a70dae4b549db8a6f15560d840d58e0486c31b1c1b090f711a24a32999ca5505c6269c9998a6ea2ff12848bf533388425804466928c89a3128c1de854f09a14b16140866528d61ae28fbc0e7025a4b128bfc50709952ea62388ba8888f108c2a784a30cbe0ef439785972736224c891885b10b221e4410888f107e41e422384430cee13441088405018e04e430148239046269a25fc3bd097e49fa411c231144a53540ab88231536128c31b853710ba233c94648238c7228941bf8639144a1b6411691f68c7308c44d345f98f761fc22d9c6d70da2543427c45adaa06136a075c0eb15562b1c8bf82e314de11dc32d90c1119a221cab989a688f3184c7f742a38a0e2a2a075c639153645fc5638a6f0ce20b8c32d872f0b2e0aec37686d712be258c41195ab158656a454587092142128446688cb114e21e4415884905462954215920d203603ac26d84d70226142426085b3134e525405682cf08f211aa075c15701d60ed426089a71d4602b433584550afe15e468940eb87ae0f4485088cf0f62232c424883f119a221c41587d110f21bb417185970e121cbc25088a712c6257c338865b0da216b42f585f90bce54740f384cf09b2269c075812d015a)))) (q (q (ReplayFast.packedGroup 6 0x119e285870310811116077809705c617dc564848914ae29cc21083bd0cbe11bc36885eb0bde2b148a0868312d225b433286b5043644c4233844501220e0c0d6810d0321119e07789ab0d021084368809705c61e141e8881f104a02b423347f38cca53f435947858bde17dc5648ac50d064e7a363c0ef14ae03ae07580ef012e1b4450386c701a657d43c2897d035655f451f87f30e9a156c28f8a2f1d4a1ffe05692c71a251fce4be8a2f015a1f763da87bfa89648e405a8cb88f6b3a849638d108f0b025c36880ef01d6281c36380d32bea1e14abe8a3e8f0b025c36880ef01d6281c36395f501a61a1c8f68a2f0a3e06ac0d4897c8d8f1a1c3c18005146a4e5c51f8a2f0f0a1e3a075c0ef012e1b4452b868701d61ed451f86c70f06001451a92a113c228bcaee91c122951b1e04b80ef14ae03ac3da95f501a628fc37687bf03561b1cac847bf870a47bc4f047b581de295c34380970dda1b443da95f50f7e0dd49508a3513c24afc41b88b124e11efe0778e0714ad1ed652b8005272d03ae36b827301de295c34386d90da244cc1bf87b512fa0e143c1800513c228d40758117145e53c40568c9a8f6b57ac88047838ab21c7e00287548d8f055c93b419b833642d2310c5ef2765154e2a985850b0e3ab22a9cfdf0b123a6a291ca0d0602279225cc9f92b9627aa0dbc9fb0602288a0cdd161237903be077819b0c4223248579281260a066c07781b70c422324857914b1419066e0cd84b90c41066e29186210aa6066c4c745538fba148e34481b7012e1bfc17186d1142e210c4188a0683370df40cd441f8a1612842ec419b8cca08ec33f88cd10f203bc04b852301a61cbc17186d30da21f742a98a3f237a41e40cd8a970bd6107c34191410bba17822a9c9250cca08eca028e3489730b8c04b852301a612e40db936f104512e64658877119a21e44d2898f0bee42147a3897d276e262a077c1b7012e0b8c3f980ef10460b8c04b87f301de25744ac81b71446148c069854f0ffd03be04b86ff0e821b1c38f82f5036e148c04b86ff05c60aec37686d70da2233446588c910f2220c857827301de12e421a854f20f2263c54b85eb2b9647343d38a608973025c29186c706fe1b5c13980d30972249451f89231c6912e625180970a46233443c88c9215e1b1c06984b92b3e0dfc17186ed084a464451744b98c4a567a077c8770dfe1cbc2cb85ef105a46f439295590972130431288a70b6206ec96b87b50f7e1e0c40280ef0a6e154a363c1b7012e148c069883d140e122431081b7107a281c17180970fe61bfc37686d110c217ac2f786c690c3232c43b88cd10f21c9426085b103920e0c0508dfd2405210e0db80970a46034c37f82e30da24edc5068a130cfa49ac28584a10bb2232cae58a20907b06dc17180970fe61bfc3688831941a49ac4668879237a41e42f586c68e3f0b8c04b87f3036e1bfc368871f0a9e208c41889df10da283c50688cd142621e48de9079144217ac3d389749063025c0db82e30fe61c7c2a78823012e1bfc17186d70da209cc4f6886d141e233453b8879237a41e454b85eb14c21e9c4c74823944625644ae91df15311c7e17180970fe606dc29180d30e3e288c4ac895d0fff446c529471f8ffe06dc4118a0713c221b446490af0e3e055c6da48238ffe128c04b86ff0e76208c41e89e524d6109446490af106120f617180970dda148c069848910da23344658877293e17bc2f587d10cc61b4441e86370c5a10944c2915914d520f6411886d119242bc251873b106314dc0ab927a9047025c0db86ed13be21b44658877293e06dc43688c9215e232c3f488cd1056025c37f82e30da217ac2f78a210d0645042f081e7141a0f4419982ff0cfa5534212819908d91ffe04b81b70a46034c4b98a1713be281c9db8a0f14251fcea9a89128fbb1b5c13947a78d060afc2f0876b83ce1daa139c16b2b8a535a0dbc1b7012e0c041a7852301a61cec17186fb0da24374430887704e60e2c80889ed0fba27ac2858f470f4e17bc4fd95cb13f11f769db855513c23eac1de9079237a1d847c685eb13f21a0c6bf42738e760d3c1c6827286bb1b5c368938284e7025c37f959d0e7a232480788cd0dae148c06981b721ba0b8c37d82730fe6189c32f865b06ba1f740ab87ff153228fc2448d5d1a951f760ab87dc8fe7025c36b82e30dfe148c06981b70ffe1fcc811898b131e15541c18f608fe71bfc3ff873d119a1f440ab87f30fba263c9b78231249e2a6439f8281108628fa3eed01b2772151c51a87dd13151fce53093b914b91f7620f9600836f025c1a7852301a61bfc39d82e30dda06dc3b094cb2566232c43b87dd0e520e541c68fab1cfa15f47d047dd8a162a241a7873b14da0e34ad78fab0aaa2a62139c273012d0d46118924e836f025c95988cd10f219941bb8301069e148c069873b05c61bec37686d1036e12240508d4b244a57a43ee838d26ba4d2422b826b1aba0a3c35683b511c607240b885e10b62231c2f789f8836f025c95988cb119a1f443328301069e148c06981b713c228bcad78a3f06a21924218834f0e760e344be80b70462493c05690bb05020e5c8308cae86a3025c29180d30dfe1cec878838d146a09ce28584a106a506de04b92b3119a21e446583010a46034c37f82e305761b4490091bd20f217ac0db8a6113ca) (q (ReplayFast.packedGroup 6 0xb3a1aec5fd04f217ec1c28097090e034c07782e30da2001443d87e506ba29dc5438687272d0d76077800504f2025c171855905f6482455f85f706b91f962cb87e50ab20bec9048abf1346288432d836090f7297453586870f0517f613c85fb070a025c24380d301de0b8c37d85c90e0217bc00285fd10f629744c282fb0cf6184c536828711363fb243dc7e50ab20bec23c47e58946284c3eec98b0c8f08c4ac945fd812e121c06980ef000a0b8c2f785c904f217ec1c286d70da217f41ae8a7723fa0a8451a886f15110d7613c86d101de001417186fb0dae0bec3c186130c920d7432391fd1532263c50b865b050e371c118909d249d191e51f897d015a191cae3435d84f20bec04b82e3086a0ef44378fc106ba2a622fec27905c61bec36b8a5d14c20bec8fe835d0c264fec51743618e660d822fdc097090e034c077800504f2025c24380d30da21d642ab85590b620b8c2cb898b14ee2a2452e87310cb60d847bf8a128b631d7c8a34487812e1594289887b090e16c428f898b0356297473b80ad258e17ea2d8c5fd04f2025c289856505c61f742d8876926e116c65308a970b622a623eec5fd04f2025c289856505c61b54369868523da263c5308a97035602b438085fb17a2485c05b8a3f01124c5a2fec279012e144c2b2868723da263c53080ad035617ec05a80d1289639da2fdccf3247232ba2d8c7011169121e13c838510f6121c2d885650ed209e43a680970a260b8c37d86d703561f74056898b131e17ec91c920d21ea25f44718fb68bf702b446a80a7007206ac34482790e9a025c289856505c63a843f286ab0d62105c82590470a5217ec2fe812b0fb11f960d580ad0dae3a6c238920d12f916c604b85130aca09e437d85b11146147c4c581ab015a251c46c45b1812e144c2b2827905c61b448b6898f142e08c434080ad03561f9451f88c70ea616c454c866311b2468c84586b891b3344c91c8cba8b63144c2d848c7a1aa44ec54c48a386ea156c3428687114516c62fb85b0914744ec444d54508f1121e13c887b0da2121c52e8a610ab6435489d8a6c890f21ec13c874d090e1b5c530920d145d121e2b282790e9a1d2c0d5809705c61bec37686d70da20ef424385eb0bde29ac52e92fd0bc6238c18c84fd24723a1a43dc279012e21ec1c28513111255f450648898a26578243dc0970a26578404b8513232e055c0b092771419219e3a68dea90c317bc46047d58cd61f5223cd20908f10d860b0842506c21fec42d86c490ab0a1c33a93a8908706ac3f9483d89a6143c28f8d110f6a22747518de9032638923f2c5970cbe1f948b347f382c2109481b87ad215e403c362c5370d9a4262310c70307b619e4310468d815a045ca79441f9d521d3475342f7881e0faa153c73323f509e607782a7153a45ac171841f1592196c13c80970b2e29cc339886f084a295c17b885b107a08b444489ab112e371a17bc65b05ed0a9e171841f01de2b2413c8097054e034cafa8a730b63196c42a847710da2282153c5b105c6107c0778ac90cb609e404b86ed276e2a34539850b0e063d1c339901711720ed444382a68b630b8c20f80ef1592025c52b886f14e50bde443868f0d1a0a0449742a78d1a11bc33587f28017002c17b82a6883f107c13c80ef05c61b6452b907910e643142d886c5153a3914aba8157238e28a2362c6d704e6107c077809704f20b8c52b907910f222e47a38a8d0dda121c06986c506bb1bec47190cf06b91b1604b86ed05c609e4077841f14ae121c0698005077a0e347c745b181de025c37682e304f2107c52b848701a641e443c88b91e8e2a3432a85b121e22a722d8c41f01de0b8c13c848d94ae02a683c80a910e5121e83c88791172144c2a8910f0d8a469220fc41f0caa210c2d883b5105a219c243848d014247c22d8c0ef012e21844338a73108609e417186ed0dae406ca42887b0b6207241c180a11356098c05687630d5e347a43dc46f2bea034c43d886d8eea4a4a433d2251085218620f86550c96198c077848908b6001412392ca908703bc54e8843012e218406995f52bc1218607786fb000a352a421c0ef14e520c638093c6883f025c077841f10621beca7e8d4a907b2a743c7954d29ba28a2418c0d32bea29ccaf08a9c883f1b5413c80ef012e1bb436b8cdf0cda1a0c20f80d32bea29cc56289ab0e0202b439288b10f5606ac96a819e883f03bc04b82e3276e29cc562841f151920b633184890fe5208e0698805abea57623f9c42b08a91e1632a84548bcf025c0d580d288cf3c2c2d58eb2888b1c0c8ee427985c6025c2f785f70bd603bc37d86d70daa1b445648969158a1e14341914111c6111406982790aa2152c3638a9d0cc6337c215901b08ba483404e81650386179a13cc4450ec609e21f2ca29057a27fa13cc09701de1114afa80d305c617dc56485ef158a1a0c2f58279153a29ccac19123218a1b1c43286630d6611bc8cf427981de29cc04b80ef088a57d406986fb0da20b8c3c288e307a217dc56485eb0bde2b148a0868308ce0f9413c86b30cc6476c52b427981de1b54aed846f03ce0a04070849519be08b44d58681015a11ac3e9827888cf0f44368868301de025c17186ed151a1c0c25084d708ce212441b86c710d222c433190e0888b0b8c04b80ef0bde2b142fb8ac90d0600142f584450fe5) (ReplayFast.packedGroup 6 0x16e42f146c7832a33da319c40b07d90ee638683b88c43025c39b864d0862542a157c0970e6e12b42ad8715055e571a2f3c4a10e1218ca2d7c4a323fd135e118924f229e3ffa266c09d08b912f62d0859f0c3112e62cb865f08421f6a24cc5e90bc60eb4029448799ca399c0cb8dc488cf0bac10e92ee888f025c17882ed044648d21efce490e9a0eee6e5819719d50ee633c909086a70a1ca0742e381020092170c73726d50b76344876684f31264860416f8bd243bc2f140ef8cd24a62075c75f21a9025e075809702de142c250870304f203bc17186fb0dda1b4416e82e10bd617dcaa286870bc6563c0f3902b078220dc3e787f910b222c4394927113f64a844d28a23046205847ff8537072618b484942e185ba03bcac7809702de1c0c376850b0e4a22c441b88b3215e22e444380eb094209e492390db09ae0f441708157033205841a980ef2b1e03ac04b816f0a16128413c82e30df61b441ae83b913f2277c34391e70bd20dfc9b1807103f10ee694f8a2112ea288c343828708cd0d4e4f2929f14190b86aa685370c4a29b46e3898485bb0aec37682e3012e05bc075827905ba1d7c06982e10a96142c2508703232a06ac4349591255220fc424887702b6044c26584cd25f61c941dc83bb021217bc1ef42e18a96142c8cc42dd81d6025c0b7850b09420b8c8f582dd145e0d7422342dd84f21b440b780eb0d0a435416e86fb2796122417084290622486a170c6852596198c36a86d30cae091c97a42dd8a56134c2ae40eb85ba0b841a9809702de142c38182e30dda03ac5358a2f0bde4ed48de40eb812e05bc285870304f20b8c368868701d6574c53682a101a615444204353812e05bc28582790dae1b448fe80d3090e1a1c0d583c110d20d4a243c16f012e09e436b91fd01a60b8c285870314d617bc0d5910f11761dd41a9d5870aed0b8653082dd812e05bc16e82e101a60d4c24344a59ad6131c7b2435382de025c06986ed05c6142c31086d70da20d4c25c8869203e111c21585e7094a150225cc4a109a6212493184b8894b09e404b80d302de134c28f8353094a1d3428584bd1ced12960b786ed05c6025c285862109a61b440d58ea5266a12e443484bc86a7025c06981ab094a05bc04b80d309a6147c37682e30a161884250870304f21bec36b85af1d4a1d341a98869203e15dc223846f0cc610ac2a384552b42238c2ecccb508c63a322d7c4a504f205bc04b80d309a6147c34286ed05c6142c31084a10e061b4425e886907820d4c3a687ff134512f60b786ed05c6025c28586210dae407c2bb844708de198c21594d9203512960b7809701a61bb4171850b0c421b5c368883d015a268cae58869203e4834223448789a615744c780ad10790b8613c82dd0d0a1bb4171809702de142c31086d105422a5cae587cf10520b843af82a10d0a22bc50b898f04621a04056924f04fe0a040f392cb0bd228fc1e891b085bb1bb4171809702de142c310870304f203bc36b86d1090e034c16e85f710de196c9dd8447117247f44438dc7131d0b762858a9905ba155c343871e890f1bb4171809702de142c31084d30e0609e43688565116a2a6416e8687078221a480f84bd088d119e34087d1105609f493981e707a2525a223c6c7149d0d7633c85d885c305bc25080970e06142c26982e30dda1b44530898f13da52e495f86810666213c41b85d90fde22c454b82ff19b61caa16ecabf0c4229b20b7c09705c20af41a782dd2bea034c0b7835d04f21b441c381ab08cd0b861ae82e104f205bc16e89df012e57d406981ab088e121c6ba89ec890f0d7404b82dd01a657d417081ab234e2792233cedb088f27942ad91a713d90b861718097090e0b7406984672bea05bc1ae827905c2111c2fe8a0d094a578450b44a58d0a0e1c8f644678e0a17bc252915e888f09e4171844708ce24344878a6b0cb2197c3438dbb145d111e04b82dd01a6121c056960f035622c43d5844688cf025c16e80d302de24345358a6d2c1e0ccc45c88bd10f2203ca8a828129aa058c2d742e1812e1c1416e95f5090e0b8c32d85f72b124eea16ec16f04f20bec077809705c61becac7855905f60b742fb847885bb4824444416f81de05bcac7816f012e0d742fd89eb04f21d7c06995f50a3e583c19988bd101e0b740d5915506ee532411d866529aa09a417081751cb90b761ae89eb012e05bc13c875f01a6583c45e880f066656120b7c09706ba17ec97b89eb123a247c243827905c61bec37686d106661f9416e8a890d0a21542f585ef150e4bf48a088e3231621ec2338bb720da008c00d816e8897338c6e181971cc905be368914104f24bf486a86850daa1b4c33294d506fa09ac35985dd02de112c219487b8502576a42ac279012e0d742fd89eb0666121c36886ed05c64bdc3f28a8921aa1a1436a949f117222f443c880f20f228d442a82812596426c2ae48558666247448f95150736034c1bb8e348fcb196c2fb8854890f1f94243898b04f21a1404b82fb06ea034cafa89852bc2263a243c48713491f96243835d04f2025c37689711316269415e82fb12ea034cafa927111761dd43f295d9131d1f9670382788bf717ec4f545fd93f60af45114487812e0b8c2fb868906ba09e407786fb2b1e262c243855908f117ee15e8a12890f034cafa89710e0a22d44c242cf807a))) (q (ReplayFast.packedGroup 6 0x167c2d08dfc87ab2df40f88b2b025a1e8401e802907aa2e3c2fc8bdc87ab07c419e8b2a83e307c43f88b8e83e307c405c80c5017e3b9a0f8cb7d040e2f1c0f88b7d007a00a42cf85a11ece1dec1f983d49ecf193c09c8bd9283e0e1ca6b83449bfb51049fe4dc78b3e1684344868b0c262f7a3f8c1452a4e07c63f881f096f7031c3bd47f186162f1a3e1c4f307e11e86103820b171e3edc5ef43d59b8e51045ef41f185ea2df401e87c30f4200a436d86e70dc2168436a8b2b025a039c08c84d3067a2e3c1038bdd1bfa17e403580b916f645f43bd8af317aa09c41ea81f08bf31fc42fc8f6595e6065c5ab4dfd825a039c08c84d30db61b9c37085a10daa01bc0a9917d17b24cc45ea4b7b8db61b9c37085a10daa01ac05c80d522fa40743bd47f18bf22d5c0c991ad168117e60d8857d0b022f645eb84032be50cf619e908b15e50cf60cb8b5717ba053c06e81b10b062f820e6c03d04161dea007c1cd05ea3d9c5e3800f002637f41c341cd839a3edc7fa8bdf0e462dec5ec41cd8fe22db40da82091eca0cf42fc81cc8fe3082401e822104a24ffc56b82bb067a1fc45f0802701ba0a4c35686b117ae4ff40638780a03b2f5c1fb8bd49b8f0fcc6e383fb1c0b38145ea50178dce1b5412782ed27fd3ffe07391829ecb0aec9ff8b6d058a3d927facfb717be1c8c7e5cbd90b122f827dbc59f0b4250245f04f6785ea0be49158b2a9ecb0b0458b818117753b9e57992dd15ad3ae61cc8b8e965b45f45ea4aed817a032457645ed8bde17b45634b11965a064c0ca8ae28c332c4c1cc8b10871318641c489fe9d1f16842d2821b03f92dee0a890fe91bb23745a84b2d964a06645724085806216942d1808501e60092593c5a10b4a087c0fe4953964e2cdc2e68b2c87130e244d548dda7b62d321c4c6190b42169410088dd07122dec0f58ac491bb1b9c8e485a10b4a18641008e8f0c32168446e81eb12a64762587cb0f16413aa65ac8e99969a17345b34e8f871e2dea72ece5d1636131c5fb4e5d898a130458e4e4997b2130c5ed4dc78802101c5ec4db596da073c5be4d7f8b4216949eb4b6f8b42168c1f54b0d97aa16ac5b74acf96e21314586495595ae2b6c2628ace91df161429448dd91de25540f588dc996b30445f085ab16ed32be5a58b66979f193c3738db49737106ca49806d09792e2620d8aba9647191431e86b50d722e6c4a3c22b128d2aee11484bc95672b5c21f8bd6954b0cdc9e94619a9fa18646bf8c108c332aec5c48ab30b3e16841158aa50c32251c20d8b2304a2502437386d5208632d2591c22b128e191431e8b22976b0de45144b23a9fa1ae255dcbb5195e35fc2d08b2328a62aea591c38d179d2aee5da859f17122aec6578ab305b218f43278269068225b470382df0b42502420d8b22996b4f7c2ca88e2995f2ed455d864f0c7a0e0c1354b23a7d22c8a55dcb8915661b6c32786e70c7a2a841338abb21ca05141c6832a976b0e04373864f06e618f4a02896d23b12e265c48bb529fa2e6a5e0c64f0c7a099a5dacb891afe2acc6578bb516ce1ab45b44bb597820e545d886ad176932be1c08dc69787106c25e4b99843642c25c4c5a10b4a2e248438b9897832f043568bc29733506436d86450c9a193c373863d06462e641c6940525752e660bb94ab07192e2655986450c7a2e2465786b9173232d466dc581181d32d6a0c86db0c9e1b9c1918327028606c402f8db5071932be5c48ab30db61b9c3b18e49196a0c8c1938cdb05ee32ba66dc64f0dce4f2407c8373071932d63b18ab319b639225c4cb890c9e18f40c18266973319142cf863d0b421ae435a8419043e18625c4cd7f15662e249ff93eb0c8a18f45cc4b898066506436d86450c9a1b9c31e8b89044242c465a832297131b9c36a838305da193c31e8b8897331ad43b18b9916ce3926322863d0d6a162c35b4e3f8b0e4dda703c03304424462702c5a10b46139c1f64b6b96d616ac5be4dfd8c8a1934373863d2575371e55986db0dce0a3c85891269b8b10449f24db5a3b20dca6bfc59f0b422af456285ef159535d62d085a5210e4c425a5d3f1169535ae2a68a9c9577193c31e8267051e42c2266c64d0c7a133255bc5a50b462aea559cab70ec22aca672cb77176a0b145914cdb843e42c217bc5a10b460bda559d4910b422aca55dc93f21d92acea89859f0b422acc55d4cb5a5760e325c4c26902fe2d4e5c48b5316a20e4c5a74caf8db61b942c1858909f12f461bf82ea976f2dcc2d58bda95832d5c56b8b41018604d4a014ab78b3e2adc2d08ac1158e17bc3b09490975303e4a0d498385860b1475c4973a896105c24d49718e3a0e144974947883212f24a1c6430c961ad2497c5590eb1248e20b91310a51238e0698aaa91b33aa47f2856d1fb9235601181f707d5231e2b585691fad22f6165901c91733f6468a84631f9522d668c8def032e3aa2451cfdf1f9a118c68e489b8e2a12b441e452180ba016429045df8cfa177a444c6870e264eb243dc05900ba1492437c1971d1e118c74c48558e16454a41ec043008e140a41bc0052b9120a626a8df28fff0e5c7b147e581e2496a3edc047290500d632a864300691eae0b590068e5743aca7d827e8c5f0514955427d9ece35b42628f7684eb09f431782748e3f128c32346fb85fa43dc1ca835a8ddb0d1479946d3a762) (q (ReplayFast.packedGroup 6 0x2aee5c88399174d2ace2c58aa78d621da2550c22b20b52a7e322859f0c7a16843098abb0d71251e5f9846317d50fb62be934c800300046e283ed00011f660a181b08f87167c2d086af22ad1e5e1878d7e8c2f2fdc26a8b3287db1934901859f0b460f321c4c74d0abd0cf62c18bf4836b050c95540d58b16302a000c001067a2f742bd8be08003000419e8bdd0afe2f82000cbd907da2d5c5ed833d0aca000458b85a10b462f5c2c78403019603545a0800f02f22bcc56b8ab30c121e4441c847d08c606d45ea87c3165503561f68b5701aa055c19e83ed0b2a163c5ab8bd701962f64201813d17b615940008b1715ae06345598079012a06d43c5879116562f1c3dc885110720504078907328be048418c874d09060aec17284d31b6a0e24a8295350a310fb619e8be10b062f721eaca3f02c2281a19ec001162e0cf407883ed07aa1e540188bdb156e185a3cac6db0dca18ce021804709fd0f561f68bdd09ca0cf659583d517b6000458b864d0dca05cc2a3864d0c7a0cf230bc0312146133489945f9954e152c54b40e981d22aaa1f6c001162e517c59583ed21da05cc1ea43ed80022c5c5ed864d0c7a0fb45ab833d82fe0cf21f6c001162e517c0da8b2a87ab06d45ab433d88ba44ca171c04124cd06d60008b170326065c5a0800f15e503a62cf85a1153d039607890a2810b03c4a1540518d56184a007c0410109000e2d085a30c6500060008003174a0414109820f171e405c5b64001801e2f5c0018ba5026e000459580e701ca2b5c07481090f3601443dd80cd0bf22e3c5be8d751d1d03a60018ba5058a0b0c5b6825b177503960008b2b01ce003c5eb8003174a04dc08286450b3e18f4063805102120aec1628b6d202e0bcc9f58b8f16fa4c445ef86b705f21a2c4fd405181ce00ec5eb8003174a04dc01485a10b461e543cd879f0f020fcc9fe83f717aa0fb4269811905ea0be45938b7c8003003c5eb8003174a04dc014804300a206d43cd833d00022bcc01c877b0f1203a45b682c5285e04245a080e50c2e16942d1802f05c503a60078bd7067a00a40288003174a04dc0008af300721dec3c481b50f36010c2d285a300660f5415d810901ca03a40128b410102185e56b89470c110f560018105202e2e3c01c8ba5026e00a42cf82f327d62df49f08bde8003003c5eb833d036a1e6c028804300062e9409b80290b3e0f545c7800116da00cc5d48b4101d2042415d82c305e64fac5dd8b7d17be096c0e68ad70f1207c2000c1b50f36003c5eb833d00a2000c5d2813700520b140848001000e44721eac003174a041480b8b6d285e46bc5a0433d817203040638ee6836b003c5eb87bb036a03342fc8b8f17322df20dac00f17ae01440018ba5026e00a43c0803d16fa06d403890b0836b00a40078bd700a2000c5d281370f0200fc5b78bd480a30fcc20183f71c0a2f62007c003020a1b9c36a800f07060bb2007c003174a003c5ab8eb900a22d040748003174a04dc0da81090f361eec082901716da16842d2908725ae2df2007c003174a04dc06f833d001e2df47478d7502861f640d8433d80a22d040748003174a04dc0da81090f361e345c7833d03e22b5a19ecb8f00062e940c18393177506d60288b4100062e9430b8137020a00a42cf85a10b4a168c16282c316da2eec80b81e527d6096c5c7807117be2b5c06294010f164cf41ea40518006041437386d5036a0144177833d282901460288b57036a000c082864f0c7a405c0bb8268867b01443cb41b580a205d45ab405180a202f419e405180062e9409b80290b4216941ca839917762e3c127817d210e2db456b8b7d058a06d402882ce8c2f167c2d08203042e084c5ef8b8f0d5e106430b48b391661c92001caa100062f6c261941317b12a865f080030b0a39223ecc58b17c11e5e0bb8b56867b521457941f1818a500206ad3131541000e06a87b7005207c45be803d0bf2000c5c782070f2e2d5c09a87d904e22bcc9898b2d0f2e07c45be8003171e081c01e833d00522b02596c003171e07c45be8029007a03543db85f9040e1e5c5ab81350fb209c47518af28fb32f5c6e3833d0fb12a860ca8af28fe310fc04c479781aa1edc0f88b7d0bf21e24326863d0f2e2b5c0ba8bdb08aa43b42618fcb22651e5e04889470131000e06a87b703e22df42fc878900062bcc3cb8ad70f4301dc049479780062bcc3cb817d1682060c0ca8b568f2f09445b681f116fa03543db87a0800703543db81f116fa17e43cb804100062db43f88b57026a2a84017807f2146039412a8bbb058e0422550c1f116fa03543db85f900061fc45ab878915ae4a0c4a3cab317b5000e02080d50f1200cc550825105762b5c0019401025a2d045d48b2a8fe303543db81f116fa2db43f887a115ae03543db81f116fa17e43c4817716822f6c55994688fe3060c3d0d40b177517e65eb80cd018e032c5c78ad716ae060c1288bbb28162db219ec3f30bf1035606a81f1843a42c206ac0d515ae00bc5be81f1165604b43d08029007a1fc43bd81050dca1b9c19e8b8f019202fc5ab8af3008201fc0ba940c8fe316842d183f30bf2251c5ef83fb07ab0fac5ea40d596fa07c4595812d0f4200f401486db0dce1b842d086d501aa0f540378153029e2f645ab80c30ef60fe49f78b2c81ab01ac05c877b0bf2035406f8f648bf3) (ReplayFast.packedGroup 6 0x534a5748438afa14a22e7c06b00d2186a232c7030ce60f6c2f885cf11021192192c32125120c922bac1ab0aea54123fccf9119ea118c7cc47f587fa10147d84779884219cc232442d84e23b420f2c09717a106fe73e83991e650196afa88e30a0e2842031c47b08e62822030c26304d206fc0f2405f801a40e490140499cb632b42318e58806b421c1934033803a10b4af4936108b900c630586b2805f18ec325826a801b27c4006890300be018c0248293005e00cc335803504cd003648688d7001a01244ac400d80be01940248435092e0034059803308e600c40568cbc80630124030805f0062018c14982871aa90186472804900be018c162806105260a1c771406180c2018c1a6404991ca01244b48961066e235c332895511e20de4a1987f5100e210c3bc914505024f4a3bcc961066e018c030834d11ae2554478837928661fe43fa8807108617ac46f87791239237e43b86f3066e41723bcc8d70d0a018402f82fb06ea24cc0d8877890871d7c8a4839c8a67108c2a685328ef31de494e88430fea237c403900a8ef3238419b8778809301244ac88d7050e28c453f896100c2018c78189f311e20df4472834d066e3baa53fc04900be018c1494a3180921cec3b049f9812e40824fbc2992619012646b89f712c23c0c3328281280a012411d88e5154a23c24fbc9610cca0ddc46b802f00661bfc4f988f104760df413388e525860a0419b8ffc93e71bfc1bb88d7261a0a641c188e493e30e0c02449558cca44f24a9c1eb10a9206e14b881a8d1f19c4347493b885640c246ec03b2365206e2cb912c8f8706646d340498092537a3bcc1ab1cc9193e6fb92c11b390cf60d58df886371de4ac142e39d0a2e5c6a241ef8e2a4c02081c54b220901361ed907c80971c7404b82a905c1012604b82a92789001e304846326f9000e03f80010006001c592817f1666131c5844007800601fc05c804902fe001c5ad80c125ba2b92003c07f00060124003859f04a200041da817f0f8632bc2d08b9915da3aa455840078006012403f817f0dce061436d859f0b422d3c05f80cd15ca2d6c0038aed02162d6402593f505e64fac19388dd1d3227e2025c63d0c9e0992024c00300fe000402481751616131c5af4049800601fc37286e70206001c02486e50dce040c0268003005e02e4326854703de030405f804b0b0e105c17187c316920c6c0cc8b46863700041da85a10bf244cc26690a3008e2c3c263800085c7066459f41ef8002001c57084c715f5013672e8000809706645a1404996222cea003c02f0b4a168c171400392aa03145188003172600042608b9480072b345188a8100060cf44aa80bb00fe02e400083b50b3e16843e1893b000e0bd47479041164a2b945ae8b671d522d6426a8a7f169646b412793f5030d001e5cc893b159a1f0c5188a8100060cf403f8049009a012c05c800112a641045ae8b4d1d522d641d284d507c20c6c40d800703dd254e49d833d00fe02e48208b2492772b343e18a311502000c19e8955017601fc05c85a11aea3a3c4f889f312762cc459b8b2912a62aba4f9cacf16a124ee6ba8e8f0f862a04001893b13e62acc9f649f38b3e16844f989f713d22c345604acf8b422d745b38ea9155f1c8c4fb493ba02e35d474787c31502000c2d08ab327da27dc4f492ed09aa2cd449d8af493e335d474788dd13e243fa540c6db0dca2abc27f49f19aea3a3c3e1806f02924fbc80b800313e22a040008b31098a2c22540cad10002167c56784c52bea2c849f985ab15012b465d582f9170127c6000859f0b422b3c56892ed13e22ffa568c001098a57d49f989e8959b2b4c518ca3112aa031c03f8b5b02a20cf456649f18b5627c2518c0b9067a4d3420b833d12aa031403f80b9169e126c3588b68867b255403f833d1462161c2bc8b629463031c03f8b5b0b122fd219ec955018e01fc36d86e5146213fc27e8aed067a2d6a518c955018a01fc0008ad115a62b8c5188ad709822cca518c0010b422d745c985810f862e6459a8bf725da11045184ae380020ed456fc64d0c7a117256bc0c500fe00042cf85a115ae2d3c5ac87c3173213547548a31077a29fa56bc0010b1613046054ad392aa031c5f6800109822fba568c5a10b460fc2557c40b27dd2556557800100fe2b441da8adf15ae2b4c2be895495af00041da815112a92b4e03f8ad1159b02e40d84aaf95be01fc56881490172000456e84c122b62b6a49dc041006200041da86db0c9a1b942c091f1156e105c596407f80fe030c05e8acd23464fe203fc07f15ae02e496e407f8b4a2b4c2d09087017a01fc49d8aed15ea000456987c31606094457385ab01722ba42e68aaf044e2c143588292955f2be4581859f0b422bbc3918aae927702f403f8aed15ea000456987c31606167c1288ae70b5600bc05c85a1082e2c045718b4915d2173449d91171aea2bbc17c89f0960302f403f943b16012d260228e8f222e35d2586c001076a2c342e68b6a80ff01fc8738ad295db16842d1907a8f8710643e143dd874a0f72569caed26262b4a59ccc0f167250f45a440518b3e16840284b4187f61e02596c4ff0ab92cae11590e2964f167c2d085f70be224ea072c04301c92b4e06480c315a52c5e93d838a95ef00fc01e8b7e8c2f185c5f34af3abd61d8256bc0cb15ed2b065ff8e8117d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194422d4c79850231e2690ce211d3a064c6f24c79a2ee0e5c1c98e6492ff3d141cc8e9c92f331e469781971a4125de344897712fe25e27dec0bf19653ede30d888900e51026023840900e5364e0cb8d929f6b083482b4fb1827a101c89a4f918072324a7b3c0e702313d966fa81971a3d37c60cb8df09a57065c6954f03832e30b2691c1971a452d0601f8b409de70544a374ee787fa4c1a771c74d0ec53aee18c81209d73398472783931cdd23c6839809711e13a4676682071dd5398e10582171c6d390672082091cc537fe0de906c9bef085ca694be18e122f8265cc4a31ab1327e563847b08ee28b2647cd8f1bee065c64f464f8c9e06540c98c8e91e3137c47847c398e21f0c0c98c9898e337fc3e18cb898ab3a4475c8c710872315275cc43b087e3ef274cccd91c1206646dc4e919f6a31942208fdc98b730842318c5a9d0b083c1098eb291af1ccc11886752a0255ca31bc1eb07b618da33cc6792719226625491c3226d20c62f888308fd7025c2d0871b270d1f7e0a780df11ad1cae2cf86690cad1a46398847b08461a4444c90af233a0d1a31bc0ad0d0243ac39587eb0c6e1f7a59dc13309aa1462004c407042e1c8c00445d7842e00a409b933c883303843578419092d08de0de85d7008a10542dd823716765122740d367279122b61bc88ac8f8706543e14e5d9d7e3cb41628d789cb71284388925c9c5f0f6c452884720f907160e281fc943704446d28193032e329a502c043008a0c82501c045043e01ca4c9d3551fbd25fe4c9847312fd28060318a051435018e0318a0308ee28026cbce091c421a2c7174ca99b2e065c6544e598b5610043024e498dfe54fa71ac5eb2a7d388e9a392b89c0737949648e9c8b9317240f5923b199e3a8c05b80b51c06006403380d10242390c0c98dae9c0b12a43234dfd870a516a1acc29906f20d62310c42f0c41379e7e394b09b8f57d4ac84a71815a29c26b7cd6f058a3aea2f3c6f90532179a6e2c06f246125369d6894c9b77181c8134db584723bca6d0c3ab0795367e2a380f7021d3676113822304c518b601380c50f0118a62cc83db201914be31686290a5d35fe02281bd175135668fc8d589aeb0aa41754d6384420baa6acc8cf09e34acc2784d5594262a2c4c5957713953516082832d05d9343e10c925e997b043417741f583ea1834adf48ad873e44fc4564caf86fa535411d82ab24fa19a40f1953c995b1cc4a684c9788a202745ed4c898822125a63bc49123c92c861bf8b20981f124414886ba97c3045c85b903283e30314103913503e12f7ea0582c70f7603963cd8108801b00340724bcf801a2f3a55bc00d156d248e0068922855f00341574621801a18823edc00d0fb522f600688bc97bb003471a4bdb801a5792165c00d05952f2e0068bca97b300346ac4bd7801a4bca5eac00d1b752f460068d9e978f00348094bbb801a40e25d4c00d29d12e9e0069130974b00348904ba3801a528a5d0c00d27452e5e0069488972300349954b8f801a445a5c0c00d22192dfe0069226927f003449f4b7d801a2e8a5b6c00d24b12dae0068ff896b300349364b57801a4b8a5a8c00d22f52d3600690a6848300341204b4b801a42925a4c00d224922a600688a8968700347fb4b3f801a414a59dc00d2151188e0068622966b00348264b2d801a40ea012c00d004901ce006807296531a141c74b25811a10ca590c00d179e2b5a588c7352bad0ee61dc909521412c3e8d190ba8dc71b9436e86e30dae568a586c4b3095a0fc2585c68703f52c26006841721f116be39885ae91cb053c4724b01829243fa167c02b059d1e0e39d878295eb1c14afd416d811605b23bcc4730ef11266324849895df1bc484444d18dea1342442c679110912fe32f84be95d3197c63b4a098dde2822573c09720890426096810887bb0fd41ee41e585560792102c205290107be2ad81ee925f1c544974ae5856a533a571c0972b012b8604b922e95af025c90e4ad3812e4dca568c09727110bae04b82ea85e3025c17842ed812e0bb237ec0970df9226e2ad889a8f3b025c3ce4acf812e4752566c0972a61270633389c0955f1984a914aa589a64cd2540c09720850a9633082a494ff0e0c6b14a51870653aa518c3831741284637794ca94131bfca6149f38c9a526a4f8c48f265d25a6528800083d319740f44961801a106c11491248213039c0844959812e50b2425c30f23a10cae25484db24e620ac42540fd86560c8c07e94f692ab388c68781991bcd249e6f781991a3124860ca8c969207152c49244759206489423a490b808e01040218c8908c6368223ac90511c6243c238855108e9241e36886d709fd11d602080431bc2342402c8057008e06c4437423f80b2015c11f892703622472053c42108ea029c23449038082010c2af8903120e24844858933123a430446490af12aa32640c9954c92ab011c02181971273377c2318de29267016402b81b0924f01040218926920f016402b81b1127224cc48349398356152c75349338082010c11f891d124f15ac68581971bc52476023804112233a6c65c84631d2124362b38e9a9207157c49c89271222152c11fc047008222e20b6c00d047e05b2478c3150dd50bbe04b82ee91cb4ba40d848e181a2410246fc14528420c1c090812709ea4d9a450d0fb1141235e00694669103) (ReplayFast.packedGroup 6 0x5262515c6891456105c8258496945728b444e9045010248243449049208a28ac516904b235a348260ac5930a3d28b6515904501024824344825d145a051ca1b923d295e516c1858c250632331c8248eaf1b0a04d46fd8fc6945b411404092090d124124822908914571a2482192c728aa41143448081241241240a88525082613bc6508d8518aa228c2638a2d145617c47e04b39818a031c78747f58e2e0e1a2e2c5c51c9d1e162c393488b8b335c6db447d9bca319460a843f012a1e4441c87f5114611f224cd14f25bd02062e2808102f21264040814d0e571494a4687848b7b105c22b44998b8a50f4040814d209646b43448d8d02e6149420d9045208e42241ddc689052509261dd8e7081030924989824901421a242de90490e261a1c8229101208e4a5c28f85570b8a092404087351672091c3958433093245d4011838520d92ce62de94070b8a0924822817d08363fb463c4b0597220bc22dec5c5208a50f428f857d0af2328c84442498b8a424412485c5208a1a242de841b20923fb4880819106ca2ce482487130d0e168439a84570b6e2ee458245b788ae199c2db95612b1916f62de8b398af2147a2dec5c504922ce42de819108ae147c2ab8c2306ca1cb4a924c23a08a1714a1e82491cc62ce67f687858826115a2dec249086a1714a1e90450cce147c82385650aae15f42bc87850322115c22d88b7082614940a98e630ea20d944f98ff70b7a07ec611812b1f22304c700844b1a46316c7b282171bee415c41a8b3898b730ec71890569673316c23e4b05883651b2124c51f0afa171484985570e5a51843448d8d287a411439a8b390ea21d4c43d904720962bfc8d68b0508362a7c94b8fb7280e04ac14981910e5a09247c88c1318aa39fc22583991f9539fe7328c3b1cfe3a1482b4b058a3e171484985570e5a50f482286891b1a2ce482591ad0afa1d4c0c88b2502ae1cd48448b0504892ce628f8b390b89424e28f857d0b8a06441b28b399672424682591ac967315f48228b390b89404e3a89012a1133abc7b28fcb0d16348a59cd43d1cc50f7e1ef844a960b2c1459c819716d1421e1b28e62a10b02f40618c209f8b15344c74f218a763c8260ac0c7019a030460a4d239a463a722e2c5c50a3e15f42bc8fc528be053482285250826414c22b43ab875612da832d4af08ad4156a2f864e9f8b1714050851f0afa0622715c42b0ab937ee6fd82890732312c79c8ee71c1d37ee6fd8ec89c4319ac1344d938d163eb2659c2511eb1328e3449042992b32cc64a81951b2532566518193192937d63a986569bcb343471081991bc93666254948e924f249c71543df872a0f7a63ccc791f8934867578d970326348450d868b1be9171634485c520aa053499c852498eb417473e45c5a0aa05342e2851f0afa1a246c68c75209602d263ad0451b3131966208c750d16319282ed1e31c3136166c28d56a0ab415428f857d203941563448d8d0a3e15f48259047208a1a240c493131b32106c7db81471a5536667578fc71b321a2c8c04fed8afa4d026c6c4170af237142934d859b1a1a2c6c24cb1832a33e2650cfdd1e2e1a2c7f64c91996232840ca81931921414e9898d2aa09f3c5c6d2cd57098e3c2a6ccd1851b2d34ae6958da51956065c6cc4fc79d5e3f1c6cb5035850e09ea7e3c1951a1937ee01e8c2518823c2c7758e0904123b9a6d2c1950326326a659cda3196606646fd497f92fe3c3a6cacd490732359250dcfc71c1124866ca8a1b12423692216c42d1e013abe7578e509cbf0d941c34df19be2346a326d16f0a91115631e864d08a91e1697e903517721e12726cb9105d924fe7268e6d0726397a124c5b90492076449f89f29f2300ec7c8504d8826547a823c071208d412e03580670a49412620d861b208f01b42925045abd6147a6caca1b1b29410e99c92b70a4940eea71872c961706f45854257818e415a122c257048910b62168cf484b3091c12c8656a0734ba45688ef4916718ec85548a58de622944594a438bee17c45215035a3d2177212ec40d07dd0926124825c93c70cbc4f145dd8e6a256c97e90550bb940c6335845a8113022405b502ba8a2513c0b8424b84be092a811c641275540861438976993f327c555501d831209540c54ab1a7c6550c5584cc7807e00f401c8cc69fef006c7fb4ffd8836437a612c029005a009c6124305a5ca4c947fe41c5843a0c140e24f91807e3e424dbc689121211dc4db4c23805200ac0138c228e5b0074396501386d21baa4d8c9b115551fd61fb87f49fef007c0b847858c861e12192c7170649364601d8ff6994332840cb8d90a01b064c70b430386060d127dec0cd1f79402ea2c80249ffb16943754ff982ce00927fbc03d0072322a7fac045043601ca7e7c0d10fb13f2e7288cd9032e36e27e3ce51032636e2731ccf91cfa065c6e94e419cc63902647cc650f423432327c64f191d306e62e80c118353f167288efd072a3baa700ce011fc20fec7e24e01880a0fdc7e74c358442089c1744c1995a2475a609cc19186a031c0608c12986b30d405d8cb29833030c06580bd183134be0e982ee9a57380465d81991b5125e63e1897899af065c66b4d239a1a065c6f24c7d9a8e34ac64240cf8082033c03948c39a4631f234ac1ad035e01ca349c8db11da230c4b646518d2a187c349463f8c7e)) (q (ReplayFast.packedGroup 6 0x229614c88a4a0870eb459245af9196232490385aea01b12849964ee9a63e1d0a6b7cd6f1e493ae67748eb89df3190432486b2992332447824d8f9b1e39ea774cee91e4a0e6477c4a5b8a26296a805c20904263b22802d085017632ea7fec0971ece568a151c51305453c866e29374820304047904fe384460c827e3c5511467141c5194fc580de019c24d4a338a2628ca6e7ccf51b9e066470a4fc1a97a39da709cae10e5a3932679ce131b9a06646794fbd9b3a098c16f834c9327264c75646118c22183c0394c39987239da7ddc4112a3d3ede03c807d18413ece32086490d6d385e06f904099ef33dc70b81991ba13e262a889049c9f393c78a4f8385520bb27bbcf2b1cee0e6477f4ee9872e0e547744f038d624ada6c7cf03201a363a7b8c8b328e93dbe321864b0d6d399e28389ca9c03380473347ff8ffe3c12788cf85072e3c62781c1931ba135a60e881c69873384c0ca8cf28b8f30e47818c1e879f33dc6e881971cf509f61e7827c894b19a42e343cf894a13042618d68879b0f3c1e68071284535de6bb8f889b0f131c6c34e8d842e4cf235ec4a9084a1af2727cf110ad2393a71dce3b1d193d5e21584929d0b3d5c74285670ad239d27b3c097270d2626289850713113d960e982ea9eaf3a147cb856b1ced3cd62a88a5481c7027c07146ef8dde39fa757c6f31cfd3aae5038ea794aa0c044f04e859f3a3e642b68e789cff1bfc9ce87269cd336948994e319816300c2b48b68921b24347184de59bca39a26dbcdb71ef939be73d8f9f0ad23e8a736c39511b3505c39448c7918e23626f6cded1fd537ee6fd88e29cd71d8c6954e699eee39b42b68f709bf737ec3b191a89c6338c47534bfb80de2fea6f2cde50ad215ac7b74e5984223962723c239004938c67ec856d1fc537ee2b08dfa9c533e842b48e7c9c0354e41c98e46918f231c75285671d3937ee3b18dec921b37ec4868ea09bf715a42b58fd29be310948c6926a9bdb3ab42b48fe69bcb39ac2b38e689b6f39bc2b48f789b5f28342388a069adb1a6c6b64ce58c82192435c4cb58aa2294a5bbc001076a2ddc5c38ce5196a073a697c2ad1a5d2b66000844108722b6251ec54b0aa228f254fc6450c7a2a7c3594da580020ed40508ade9b2f1a14a7f4d9382a643926c6cded294238a26b6c6a50cad35867e68fef0b9a3b726a6cff70e5a03e48054d219f8a25f268ac41b082e1ada654c4172651327e20d84170d7516f620985bc97d7000420083f517d526b6199833713590f961f28aca91f324a41de88f8851f0a3c148807295230a5c2d74a3994720ef45484c7185321c1c986445b8a962a62214c42908b51b1e3638e1697b3422c69545b78b6e1a2495b93390a5110a6214900493bb3fac7ef856b1d5925fe7538ded032e34524b9ccf91ba6066470c43e1902e0f8238cc7c3195231c231fcaa317b1027604e8c0a8b6f16dc6a6859f0b421a2455894908c37555c75645b78b6e13940a3861b1a9a524c60a461b8b6e051ca0845b7a4721c6420d85b712e63534344944b292601b40a681530c3618fc4bf818913ba1a248998737095a57240b591ad193e398c225833707161fac4db471992e63534690944b1ad916de91c86891a9a358420d89732896524c79a806d029a186c38c85b70c7f05f482945b7a69218fc0c485b7235a421a6b0c9731a9a3584a258d4d08ae104c294814d031235b68d690889ac305f46904d4d8d121da24b9c68912e5027655b91328067027401940fd8dd203f2003c3f7000d2f761c18bdc99d333a473747f1818e1fc2515d23b1455086e10d82929a47031404c4cb98a9632e23e1c1570f852cee1fc8b3a8f071c543c14d03825a3d9a66bc0c91f79226e0a190fe855f226c1574b0b84322c2a5a6c36916991e9e38c87a6970319a45c04007818e001a5eac66b17a92e8e32a8ba29947390c6d78197199d32466c98f9a98cb0e347314039807e00e46814903920624da630c0df0935316e3689254837f06fc782440d881a0faa60acfdf268a3c62521cc151fb231b421d8fba81b7290c06d4c53827604bc6e04c15982a314c21c8c60982b10fc2208fb2949b52d41c74a47818202ec6304a2ba316080415682ea902735b46b082c11a9911f68cd8eac81b7293452340819946147c06d814d0102411423e817f04a511f628f8081208a036c0a6825301b605342928413208a1a2404092092092523428f825d02e6517c2b292c7194231946cb807908f91cae5068379138d036e65180db028e523439590450102036c0a3923d0e2e1d54a57952c8e57036c0a3948d208a020460a80db247a1c5c822808128b654443aa872b241200841858689030651ac7fe8aff19423f7c40989799e363d5c1c98f8290271a2c6d240db8e560284822808101b628ac3448a2d1829036e4bc8417208a02043958a2b01b61a2498984970b8a11444094979a08a02043958a2b24121a242c9935126264222409c97902fa204c7564979924225e42638c9094571a248218a2a984b0e4c7ab4a2b8e56035c0a8934d0b0e411404092090d12412482280811b0a32847ef84c70a4a104c7e0868b1e15171e0ec85c681b740b406d85928e5730940a3872b145530966518c25208a0204515851f0312164c24591ad26da17148b18d9a984b28ac0a8945520c9308e6f88eaa9457328c5154a2d882e) (q (ReplayFast.packedGroup 6 0x1460008bc3180e100401685a10b4a04ac0a68153028e2c745d68b3301ce085c46e82f505f207f45c1400d801e00041da805111c6027456f800d0a962c6c83890ed0b3e168454d85f90bde2a4a006c001076a027456f8bf7098a2c7483884cd001a427a04ec00f00a2238c04e80db8aa200042cf85a10a96036c55b86b881b72adc51e409d80a20274007859f17ee0004afa83bd1571027600785a10b3e238c9ec8b5f17ee2bb45f3803f027a01fc000802d0db61b9406d8a33098a57d427f8b1d1cb241cc5b993f505ca2d3a028c051001e301c55b8e6880a3003c00083b5013a11540288e3111c50276007813500a2027209ac00f27b2238a007c6db0dca003c09a81cd0af2168a10fd09b18190736000859f039a122410f83bd1291073630b909b008e011400086db0c8a07344a58b2709824bb44a646178f2a426c0238045008616846038b8317ce185c48b4135801e426c36d86450dca18f409a86b305ee15ec2d1c83d10f510362cf85a111fe23f42f788fa85ef00041da8455008e010c3ca88f70c2e087c21c84c117d9087e023909b0f2a23dc02285a111fe23f428592ec826b003c00083b508aa1edc0218041059a04d430c8439165d04d6020804700020ed422a909b17e62c0c21c894711e9003e206821f001e0bdc57685850c7a191435a8c0309221b6c2bc87550dca105c2d1948d1c0e3fd4281813520e62c845e645a38db61b9c2d085a5029a051c80b80351d1e04d217bc58505ed12f630c9490881b087c2d0859f0c26003c2c28b891645087e00785a10b46103410f891900020ed422a800f0c8a18f425e8b6716b610e430c86b30af62d8a30cc5a10b3e036c52285ed149512f625e89190002186421c8bf08c3312f430c8bf08d7328e42f78a368c3300041da8919043e12f4606863d0c8a2b0435b85930ebe1a2403f93fd0aca2da441a88110c321ae412793f5179e0e3458946b997d200041d2944516e9186600084c7163d12f610f86450c7a003c2bd86b305ef2b04a48421f801e19142cf863d0b422e2430986b90af62d8c17b800f083612f410f820300da19142d0859f0c2618f45c486b90af6510434489190aca2bdc36a86e5122a000436d85250a062d4c2638619030a003456c8075157600040168483106a20cc3bf8789027650e456a4919801e0b36602857b1815003e48c800f059a15fc00084c117f90b3600789410002191431e858f059a2dbc20786b716362cc45ae800109822be2598cb6f00de2bea57ccb31032e064c57c91af16891e5e59b819716050b36000800f16ba2504166863d0c8a159448c8689001e1e5c35b8001076a10745bb807f09822fb45ff8be516e210e41d285ab1c952dde9ff810d1c0d2da621c84828f2f00042cf85a128121e5c5aec4c116b91e5e00084c117260e5c1cc8bbd17ea2eaa166cb1b001f2464007857f1809003e5af89410c8a18f42c782cd16de01ac037840f0d6e1e5c0078b3315f703c41f4479796be40748d68afb032e2ccc07c83e8859b163c5af8bf7027a00041ff807f123225043af802d076a191431e8be7127a2da40a087e520e60bd415d8797180e1adc20e8e0717322dcc1668b828f2f01fc2cf85a128122e541cc8bad27ea1e5c5b982cf17052da655b86db0dca13fc2b14ac18b3e1684558494b800213045ff494195e62462007c193032e2d1c0078afa927b00045c28bf6923300045bc8c0a8f6f010c023909b0f2a23dc560859f039a2c9c4b48940839b1e5484d80470086167c2d08919127a252c2f68ac0826b00040168b6918222e1c5bb807f026a10043db81cc9807038420b8b8e97eb08ac9784bcd871a2f3247cc795008e010c000859f11ee23e47c4861697c710e45fa4bbf977e2eb41c98b9493a70ef44e94bb182fe2e162628b1c96f313046014b1b963600025aac37911cd2c6658c821704162de258ccbb104122e12589cb1916a91b8621c8a528dab00041fa83fd17c50c1600083b50db61b94370859f0daa0e0c1824135826a04ec5894b4f975a0e545df4b1b8982131c58d491580fe2d6c0668b4e91ef00042cf88f7077a2452851c22505d5427e5af8b4703262cca84ec2d904cd24ae28f8dfa922f173448b4929955624a42f7892aa137017402d84bca12b1a1484a50518d0a198c90b8088a0173e6c2b68fa08643343c1904a5b8a0e296a748c73720a137d68058e9086d71ce41b58df49a5b34b40cb8c868113022432b50958d764d6435c50939d56295a848d215127542262db8080a10f1c741934fe984c6573c13447298dfe4e743944e4b87fa392c241468b8d163f5a762c20b168139ce10782171d892d5e842900518751a2e3458fe88f8b1f143eb49e39ce63c12226c64322a1098622683a8849b09341308656938b13ec0238b56935b27144d689e29ef3039c46e4dc98d16120a100c20103fe006c03480b293930854a8d445f878a117a4dbc70b225e40ca4cbc5f10bee265a484c9b7121126f67bc84d51b9126be4d78333139126de2b289b7137927164d689c498c3104463040618cd601824f4c32f066e27a2829d05322950136386804ca0db11c4b01470f8be20ccc85986c10e1d419613c8536a0a7217446785de9b173fac6c584c71f7d412610d822912b517ee2fd8a8a85df0aa41774ab19562551a81ac2312069411639982990df24be2291c52314dd) (ReplayFast.packedGroup 6 0x331c0918a4d156e04b422c8abb148e117c60f4ac1835e0e0411d889524ea432255dd05718ce415c2618c6c956f3b642618ed488bf031c68544598412082c7a940e18c92038490143c59326238a070d0c9070208ec44a822101c21a7c1494187830e058e15c81632391061e050838104764c2c5d19097112a4324110866b078a401c8e482b11652061a1e2c0a1070208ec9858ba3212e225486482210cd6058c0b38187004a1a7c22f418797464adc149810f01ba11640c383c51ff12a7e24893e694cf2a744ed83b71451293664c8c2d1bbe001c6f14a459b02309c6c18007190928f62ac859090af333c17c8c9a8e43141c55442fd85fa1c8426c463d8c7a41fa3e6d24f084a215c3e646c582c210943624a399c6e33040cb8daa946f423496c92b291df105c47749b7808645a224cc4992159167e3428bd480ff01fc2cf49478cba3c7a403c29906f219c419794ef1bce26dc40392188ff7058425184a686e329341b844d782ae32e207dc12901f6251a044d217011112ae2128681015a4a74118816109ae1fcc3fd87fd203203243e8882b0f6212ac13f95e32482068c10383f7025e23724d0c5990e1a4034460499f8be222121eec70107b924a6156892893371a742d749998cae0d124cbc6f3066e1ca22f6c9970bda267c2fb89a0932f266c4cb8998889f08f47234449889e11242d74a0389aa3cea4f4c147024650dc25a85488b4b169423e49c580ee01524dec6d9064526be1ed889892d327b44a6ca9b057a285a4a5c09729b5251e3f293c105d917e633285f89283198430886b2927b3e7c7c684c51af524a60eb82ea903b0e0c40e4919940e28bc323897c922f0dfc570440ba1fa102c83d9115220d245601289c501e22b9242ec89310ba233ca8245e786f2179a47fc4a300fe565247ec1c915d123ee11892870d9632b247cc9bd1ed523de4c78287153116968d6861a87d712b4247871d277e13f41f5811d0b4923d611d863e91e3521430d48df864e0554501400180023a421b5c00106d51a660008698917b0004828408980020222126c001049920f60009462902f00047fe425980020962408c0011ad91ede0008f668f2f00046a6479580025192122c00104891dbe00090388497000412546eb800223c2373c00118311b960008e80846f000411b46db8002237a183c001060d1b560008b108097000402546cd800222f2170c00105c11b1e000958c8d730004a7346b780025162354c00119bd1a460008ad68d1b0004990466f8002513232bc00128b91916000943e8c7f0004354463d80024d9a315c0012535188e0008ad08c330004967461780022d32058c001016103d600080f489d7000427545fd8002417a2fcc0011c6517260008e8a8b5f000432b45ad80021baa2d2c1f5174d168e13c914a8b4330e444e8fc087ff269c4d289a327320ffa2cfc5af206514be321864b0d65148609481270032019c059451795860f6c545401d803a008c2178622899b17f456344bd81f220549df8122805b1b34016445580021cd4809443b82960b7c872440fa172398a206c28707410ffe38083e18cde55b21efd22d1d410f762cc85f111490f561998ac6877f19242188b970bc50e960ea81c6864b1bfc39343058d8e39ea17bceb515950b96207911280ab0ff402a42cd93d226ba130c4051b91087e034904884231ba431f41fd8e6e2e020f8c091200903f636e80fc8107020c13041cd8af232a209ec4491f7504d60d283de81d30bd42e440e789a61a3206dc65d0d21035601381f0813b00a4773407f8c5614ba028c5651b8d00b638685ac801b34844ca4003a2020c92000c00d00ba01640168529001a185c016800300020ed447c890315be05d4876402d801a426c00186450b3e18f42d0802d0afa16242c3821f0d662ac2016c00d039a0bda006c02d156e0034734402d801a00b4028800302a2191431e852921fe3452028cb9b180e03a4001815100020ed42cf8529082e11545f7861912d211ec2388a66805b0034001893d030205fc5808bc127ea2efa007c14326e9003600180010c8a18f4028800d005a00340288ab70006000400784c116362b6c0c0817308822f3c1ea8b44801f000c0bf8b1a801b0b342b2800300022fdc1ff800d001d015621d80c7287244a4241400f95e6302a006c00d0d122fbc02a8add0876031c24188330f12003a02ac00117ee2ec40014051800600041da84550b16336a016c5890b0e00b43598be3097900b62d0859f0c26000c2c4858708362a7a007c4c528722c7403c8173168d003606a80038b42003402280472136000c754895080073694001800d0b42003c2cf802d125215442064003801a003c30b800309a61482016c00d2136010c02087968007426c0238beb0086000c0228037000200b45998b8317ce301c097820b074a17341f0876e801b3694028800f001a036c471400d80a20034007944b249a2f0c5b3805526a62fca02ac56b11c501465af807f001a003c00083b50a3e512c92684d31786238c02880730fb6105c5f38bef180a00fc1d28517166604bc04e845500a9027601f8001180e1004016847108760f7456e88170ede08541088b9504a22dca02ac001180e10045af807f0c8a18f430c86b700aa094404e8add27ea2e6458c905680ab0004200802d076a2edc5b983bf0422015204ec3052989)))) (q (q (ReplayFast.packedGroup 6 0x338c02c805b160e0c343db834c802b032465d801502fe321c0218c9b00ea0114667801700ba2f7c65f81e3014225241e48905077a340200ac0152a4230840648cbb002a34640768d01088205cc6558fb70176338c0228ccf05760b7c98e8cbe81db032465d801502e632ac7db8c210176338c0228ccf002e017403a82bb05be32fc1e38435263901d6a9080158176338c0238d07008a333c0218c9b00b200546438bdf197e01d4076947b1a3e173469f90f312a103b600b805d0796321c0218c9b008a333c5ef8cbf0176338c16a837724f903261bb81a5019203b4a90819081db03b465f8251072e001a076c0ed190e0324a9040ed808a333c0218bdf193503260228ccf0086326c0768c8702324214064800704a22f7c65f41198576010c64d80ed190e04243cd8029025e011c6838045199e005c7628d1f023232fc98d807580ea340208cc2bb0086326c0768c8702121e6c3dd804525ae333a076c2bb0086326c09780bb19c6011c6838045199e005c02e82df197e04640768c2125ae0b3c3dc83f50f163404991809881db010c0d280ec82330694021908501db05e469540bb808a010c64d885703c20b0405d8143190d02ee0c28c21004e07840238d0700b2005c02d805d023232ec0f880bb07f60fd41fb83f91a3e34046868d13078e4c6c1888435197e169c0e789f1292502ee0f080450086333c64d8131017603b41ca8cab02f633aa08ccc2103c201140218857199e082464d813100b204940c0817319d632ac0768d1d02321e7c1c9800721fe16042be8d0d1a26100c9af418582fe06141628cba85830b0465f82f904b6094467584298726001a17cc2bb002a0b0465f81e1008a010c42b8ccf0412326c09880471a0e0494610802705f2321c68182c30f4a33ac1278007018a18b45a083f51a3e51ec68042f985765482162c39519d50b0602182c50582321c675818102f634aa0f0c0431936011c68384d51a26134c43d41cf808a333c0218c9b00ae016c42b81e1190e548415d81cf0f721e2c6918293000d07861628143a3ee340a05dc20905f2237203ac4c71a31001e0a180070852394405d80751d3203440a481b08177355c2148e5100ea050c74c80d1000e4d3405d8f1682873c5c2148e5102e6355c00384c324723c4a05dc4c31e2502e606b934c812b0534a0f9437102a1baa03ac0751aae050c0038fcf024a336478287d91de24dd406b92e71e1e31047758137017238248888f17063237d404a944b1e2502e60a180071f9e1f649ba8f0f19b2035c62080b90f16112205cc0751aae3c140038ef125ce3bac09b87d902864dd478780b91f9e049401487991bee50bc72b8f1b1d660aec82785bb2849013e1f484f3009d01d603a8eeb173a03c40a18f0527921f94833817f0dd60c646208f131e2e3b246fa813f007a078204ac0bb004e02520f0c0270286001c3ec9375017203447878cd9012b4534668407581e20c7c78240078ada17240038db908b2355ca2f84591aae141403a40078ada07842eb8d57000e2ce43d140078aca07843048f170b7a3c4c2eb8d5709823c2c78784030292382444a8f0d127205fc620802700f2001c04a8cd90f161e4402080d110a2522c41c8b3b0406120c2ff90e31e3524e621f87a2912b3c5c2de8f130bae355c2608f0b00ea2ee23d1c17f188118260b98d570baf3c5c26185c99e2616f62be8f1883c3160478c40759e2e3c4c2608f0b1e262e742148e51029201d46dc80f10fca419c83987b7030213b4257858d1e0a10445d2831f079607846ba4075885239440b98e0902923c5c2698111026603b474c8f191e0a15642de921728ee4c4c787801900ea31040878b39087e535c04a838b0f160bd43d145bd8b0215b62148e508a330c248c54429885206947e58ea31435117e2708bb888533c642148f130a3213b427a845f173a1f943db90728a3310a4789945f08bf355c22cc4c31e2d11266688f1688533c64a1e942b1c1200640ca80b719b110262a78a92856f3d146258f39255a338a12bcce11e86118c79d41c194063d220d9c9391931061e7a18c4919c2001c79d41358abe37b2095c1ab11c503862b68f4881830e045bf8187047622540ec93630cd6006c86480e102c6172403b80c1026a02840954135a192028411d83810e7211240c893091c7e442c35888e3275e227c2a5954882570644214806f21fd03061c093630036432439c90e7056e08ec44a81bd03b20704050843502c641cc0b9810f0296509ca8c806f0256115c81f90590d621bf44718ded0abe38ac27580c1026a30ea060c8e31bda157c6c881351c823a240f8905680ef061c11d838102c6432444a81d9014201dc6a8810f284e115c24492b680ef0e0411d8895030e07049b1801b2192439c0de81d90366008c11080a1035e06b40b986951776115c98d807705261d7c6a54077835e06b41c0823b112a432411080a108ae10242de83f30aca10d40b18ac10d12352c86c95330b060bd403b8a44801304fc0044077998e1164269825700ee02ec0608c1b0986317a03bc07708be120c41a8519188a31a42eb8c588a3300a409c84c30efe31bc10b8c4688bf00a46318c5d18ae30f409c942880ef01dc30492af0f16214422f8f3f1f86175c7ea445f8272130c28c8f410e463f6a12bccc71a22338460f8d1b1a1604e410b825688b3) (q (ReplayFast.packedGroup 6 0x11c0228041008628e40cb85cd19b9002e0d98475000a15ec4b2800b0be242d44658877119a220c0228043121e239cafc86f30662247c97f88ed065a421c38e86e90c65002e2f890b5119a220c2e888ab119242bc01b82bb11a6243c3788c3f07b24bfc48f8555124a1e3caa6888d02be056c0dd800a88eb243c4a8888912ca11d42f585370ada181c4b688ed129219f419986ee8a6f22243b044759112011c02285e50ec108fe02c80470082010c02d82bb066e0d346df8dbd08c632320d9c1b32bd608fc48741b388ea243c0238041008625b40d984a3047e15cc29b891e8ae701040238043036610944db858912ca24742ef8193231908fe11f89368a6f109402380410086428425488c9215e14dc3e181990b12341223ac925121e11d42d3891f00b2011c020805d12ca14942b945a7808e010c2568f3712ca140c47982bd0e3a23b22bac6ff1cd915ce28588528ae31d34695456d808e011434194968ad30104021864f1a563b8c38c44e98ce65812252c18d2bde064223cc60712b5087e10f829288cb025c5c885ac87ff011c00e83f087eb155c2a285430c921b749cb42f98aae57ac90495c905f21a141fa8a23141a28845098c3f14490fd62ab82f90c921514af585410dba055c37486d7241257249bc826f04f60ffc1fa832d08ca0c9c5859009156211e2232c5572b9227a476f859087eb155c2a28ea32b920e741fa81a513d216421ffc80d1012220c8078d4f07fd0fd6aab839c84f70d1413d42f98aae57ac39b93970eb61b4436e8717133209ee6d98f5484df11941bc83f5139609bc17c84e9010209ec4df80612272155ca718b5517a21cac2b485310b22163490481af191227541f884a507b6274c7d7456980c244e4af5826e87eb018489c826f06231cec41b42f980c244e41fa826f80c209bc89c427b88ca2d54030913906ee55a413d826e80c311941bc88e705f215941bb8569062201842494569835611941bc88e705f213a42b283770ad2159417c846509d21da489d45698ab6018448480810926399c16283ed8e9a3f5a17cc72b08ca0de417c84ad07da156c90689bf0aa211244b743ed88ca1cac1bc83ec85f31cac0d5846506f2239c2b283771cce15a44df922505f211bc0ab896f0ada40da2b4c55108e215c4435882b249625ba279c6850d5113a61bc89d6862313cc27492250e560c4428290c110da233a279d2250e560c442798568862311c4188906c8ad30e347cb44f389d21cac33e922509e615a483692d28ad313cc274872b0cfa0c4423892d2862311941bc831089e71cac23285690ace0e3473a92c719e202b41bc896e89d32ed44ed4465936a28342329139035613cc2748bb50cfa4b443a188cf0f6215cc2a88a068ae72834adb8157206e25d2274c465227213cc0d589b506ee13a42b984ad0ab64834551857517f6124c9ba90d5154e3ae43b790d9092915d62ad8a0d1d3651dc68580ad12e915ce5098573140e119489c8a0d203e21ac415924b12e915ce232913909e628340d588f306ee0be40ab8975015a067c283856d8f6621c42bb44f388de48946d744e98e2a1c5c50989df144a400ca5992a688cb09bc39d88f307ea0ddc13d8005141a281c2108a2308e6155cae49209142628842328a2485f310ac33580a1244a018417c8b3e84df0e341374459815a569c45083c8889315cc81243f58aae1d7c15087f5217d09ee030827b04722f421e4c673084211cc234427b8142489424590c724ea4dea137c3f5138e0fd44b788e713b609bc056827b0aaa0f244e589d7214241dc81a43f586f209ba13dcba900360fe2137c9b511e609bc5d4801b12ea0fe4395426f86f228342ab8bb50aaa284c85088cd110e20ac3e883c9144625d405695a7050e09ec503958704dd0f261bb83c926263a8c963818c87930f245da95690aaa19f41bc8975140e0fd450980ad084242843848cf50e8a23344658439105621dc676846d17720f6c510871b144a38d43d443c98792276a1fcc0b721750fd639d838b13be0cbc93288cb0fd24a9c509855501910f2639d83c9013e026c05983f50e760f2404f809b01660c442aa873b071a0fe2220d05503150fe621089b5139625bc8508709015a233467a874515e210f4aff43f5938e25bc1c690ba87930c444e389db12de19f41fa83c922710fd61fa896f138e0c441fc8ea3071a02b46788cf5087e305a1fcc377277206340c792c728be0e3485d858312e50fd62378311138e276c4b7842107ea27441c680ad161e1d142aa870913950fd64e383ed93b619f4188896f07931d0c9c588cc862319944738377138e26fc4ed842b01424894ab4867d12de0be489c8b3f02ae1d0c46781ab0f6240da17cc69f11650b561f68fa0859f1f940c74061a44a538420880a1268640fc4e08060858b39dc8858f9685833a1c67f81971bb107c618e86eb28bd078e0d5957a83c339d43a68e9c839f402c73e418588f615d20a1ce7d1962386203fc6f909461c2c14b807e823318f4274923c81db156c04040c9868a3cba05dc0f9245501d62ca85930bfa501a00ac0bb00ea005467580431a56398c1b288f2817702ec6718057208200546758181190e34640648d1c80eb005467580750302321c68c8d1d126603262be84c31a2501d6021834f0176338c02c805700b60174695861b1cc640ac29d834b0176) (ReplayFast.packedGroup 6 0x1ee049807b018228a20e5c0050ecd024e4ed8161196e4ae203dca570846153c03d823b070229cc8a583bd10b62084a9d81e90cca2b2203dca2914ae202441d881f091a20542d589db039616a401582990dee108c251854f256a13443eb84cb0886031c163840712d61dec3c49401012601ec1af4815901221cc93f8a569013566452b47df870253223ebc4a30a9e0ef42688139099507ce0f981c68c33186438e849f252a09023e3c38f20d1002e2568aa300151f0e93089208c2b0e8c346818a8adf11c430a90bd0add1eee269850f03563a9491e8da88f7307cc6b447b79866351a3d9c4a10b321c34717464f871a39f2183c64f060a508418347a5847234da3d1c3091ae91e7e2e28d9b072633a23b9ce3d031914ce23d90c30ee614ca3cbd5f52af91d1611f86ec8e172fec9ba470784323f8a315c2b10c560c9c0de81b286270aa404b945f0f2a0c4c1764047808e3982377c33f03ba35d2376c71d0f6d01962b280648dd711c42bb46cd81ea043a355c4af164900c6341848f00611a566e688671bd1039e19980e68c7b10bc2a3444d889a18f44a145a7aabe1bb203bc5a700ed119614380068017002c2324077801601da060c00b0181113e005844e8d27002c48a4677801625021f5c00b07d50076005801c8c7b002c3ef461180161842319c00b1c2518b60058796851f002c147421180160842310c00b2a11185e0058e4c8c13002c58245ff80161a522fac00b192d17ce0058b2a82db002c0b6405f8016017a2f2c00b1611175e00589608ba7002c55045d18016248a2e4c00b17a116f600586208b77002c36645a780162f722cfc00b171915ce0058bda8597002c165457180162f2a2b6c00b155d15a60058bd68a6f002c5e3449b80162eea077c00b01dd11d60058a3088d7002c5d4446180162e9a21ec00b174110ce0058b8e83fb002c0fe426d801609b21ecc00b16fd0f2e0058b7c8743002c5b642e780162daa138c00b21c509060058b58847f002c5a841ed8016185a0dcc00b048106ce0058b4a82bf002c5a4415b801622a2070c00b168501ce0058b3e80bb002c82d405b80162cb2012c00b00490166005807280af002c5ea404781c23d0a021ce6f11c50106005859e802715c432740118d0a16ba005c057123e004c008800b0082010c02c81b30082002c0098011008e010c27d85870e3101662c2857f136d015e00980110016010402180570022010402187190026002c2c3858b008e010c7f388291f99015e2bf81b280270044009873b0082010c4998e6a802f0d2c63c40159e223ab2008c15b002200540b58902802b23cc00881570026002c02b805d002a239c95c90f711a242d44a8849b0e7615b43494015869e00440ad893700261cec00580170082010c02e89331f12240ca70838d0796398c27b86ab0ec90046008800b0082010c00a891f136e161c022c5850c35005600a816b02ae004c49286bd121d0056008800b0082010c02283cf1c7e0052022c0130e760e3200ac04700863e4c6e884d51f3d0046008816b001616042bf80130e7601040218c648023016402b805b00ba40ac0af800b0afe160439c8057008a004400b80410086017424b8433002a328c47a800704e2236a0afc157002624940dc890f05ce54120adc15b0016016402b943500261cec020804302be05ac1c6959a82bf056c0af800b0082010c0ddc57f116906e6005848912b9057e951801282b70104021897f0016016402b81b10093162c7f540138092001400987630091004e02481b9000a057c3af805900ae06c4009801103761d7c02d805903da0d340058057008a010c02e84950856056c38b8327140a1ba43a6854082b71d7c0ad41ed80161ac43af869b0e6a016402b8045008606c40f687170c460aa419385690706016402b805b00ba40ac53f853f05e2092c0c841ed80b2015c3af81b100161ac435584f707061a6c39a801700b601741a581ed0caa15a48158a510496424424a41ed80ae1d7c00586b100ba431c24a41bb82e215a20dcc049037206ea0adc05900ae06c4444804500b624dc476815b12ca0d2c19981ab1c6d06ee0af800b0d62015c02e90c9092906e6002804883671604695404980820054024890e82bf002c02b805d0935056e46d895103d623b2099cf9b08c63e52005c90f0016010400a8049815a236a01bcf4508c63cf2005c00b03661d8c49b805900ae1d340d881ab008e01046fc890e80172594487815f08ea001485a88cb1092002c1968333008a010c47682a9210e559c48f400b88ea001485a88cb10ee1c1c00586f10e4d002e23a81b30b06016402d8049069617ac23a81b3000a42d4468880f0b0615ec02080370016335c6ad4037808e011402181a71c7604cc4858da28017001417a8565036615ec2c184750016234c2fa85f3009242d4468880f119a20ac33b80370efe1df43eb88350f8e056c0dc80ad032e0a341d041b9837211ac2368421090506e604b8045008201742e68cc319922bac6668ccb0982120c32b8cc5086a482a0adc0450082010c0ad85cd1b5a118c645415b910619dc3978599008e010402185d31bb6324c6ee848308c202b421e81ed0372223a024c047008a010402180491472056c2e68dbc82bf06cc23a8005216a232c43b87070b060164023804100b6243c473834d066e54fc11f804902b7))) (q (ReplayFast.packedGroup 6 0x138404e434b84c64ef4459823b139e005457082f302de2ac200ac23b277a098c9d3836d1b3a0ff44e78e2111661d841e2834b061a48d400a434b84764e9c1b68d9d02de0c241a543c587fa08ec4e78761277a098c9d3837306da36747108739078a12ac91a814f06120d3433784b928623fac7f384c11f7d12e613181d707fa08ec4e787611c424ef471f861302ce08fca1884ef18aa358460a8a4a895703dc0c843c5861a0d2ea3f9235069616446e283c487fb08ec4e788b3277a562c1fe84ab0e921c4c25c85151b3a48d228ac61309c72ac44bc44e1984a001a25cc23b095622cc1fe958b0dbe0dcc38a90b90e9212e477a85a4897312ac45983fd0e9231e2255c23b1166273c3aa95eb0ed1117e05d87e503210ff643f921e8297052c31a43f7955a35ac52b43cbaa5a167a008c73500210ca619493ae876f195c1c7436b82d6158c8a3836b1ff61152135c66504d50ed61c6816b1a550ca62618c0085af1b3c6e64133826633e2130caff078e10442c64249851e576a114c71d0481085eafa91a684270d34872822304c902a611484270bfe028420a9578814b15642ab82d7084609840548685014a262c4ba95f702c2217c87b92b912de463c10b40a5849202a42ac826105ae108c2ab80a5144a284c28a854f23d611bc1098a1e814b1a1417a80a5123612ac3238379093e188c4e540a5814a19641188161095257dc9ca87cc849302a4342855904c20b5c2ab8a5d130a2834254823119a60ddc395821795c6199454f86ef00b211840188677049102a62ac826105ae108c19480a914da2614506865d0cea57dc42d885f21ee23ea054c55905ae098419484a908461c5c39a83b5134a25d40b095f710b6217c41590f70ef24ae41e8939912de4bf429a85eb0152085a1dac55905ae098419484a908b2191c5114329951229744c58a130cba029216bca3509522464130c381297d09268b68249147e29dc530898f142e2a5c5498421015a0f6c340823108da43ec25c42498d0a128c10b82490bd619943594249815228d41248a4e842f085c50f4249910a28ba10bc99d0c8e29a2109c685254219849d086b30bd6084c10b89d9153629541db8a24842f45b4378821714ee298450b8a97139a0a644d042178946085c2cc87010492261450689c70e564112124c4a30de2452c42d885911064a2c46089cb0532284a10bca4f13aa0edc51042138e2e1cd429a40538bd2014c2f1420f9b2e158a104c0970cae3e0a005c7370015073611c87b880af015c060412f8e66229207bc14b1f79035634886e6807b00f406a40f182ce009203dcabd00f62a7206ccd8905863d42067c5d707961632061cf331f421c8c7d640b98da226f204ec0211ef6021419440218172030c73881cd0aca00846e580851ae204b4014803b0492064c7088f631f0a02748d78f75000e3e0407880f707321dfc3c08f27106a1e6c263815302123da415d841301b251e475e8f8704460984067843f189903de0618e710042372c0c98e11013a3dd47c283f707fa3db422f8f6881e3081c109820d1d9e3c9c28c8ebc818702e42be8f84817302e40958e70817302146b88f81098e3da42099486813b0084a428248810b02740b98e110042372c0cc8084813b00846e58e71013a02e47bd80211b9639c4097803b01e63e040bc8c4d01860924a4291af1eea001c201843f07323c9c9ad8fb51d7902e673880211b96027405c8f6908263e14078814d02f221d425285251f0a03cc01084e30aaa1a44abf8248817339c40108dcb01723e1407885791eea3e0421c83fd1ce207340108dcb025e00ec5e28c4d031a129404b8249235e001c1cc8f2705ae01d47c3821520ad03c6471814d1ce23e042b594111ee902e60bc809d83263842042d2c719d500867c285a901e23c9c1da8e1109c215f42728085285635c409b91871eda00fca1d8f750042027405c8c4c80433c9c1048213042e083c0108ecf1dfa3e1c75e80f71ed1027604e8ef31ed10396a2f80e50fc90ed62d4943d02e60ed2194c3291ae107e6187821d1096007c0fc45a99ce21384a1e8e1101e23c9c0ca942b19d6006487384518732001a078c0f108a11386078945f076911469758f6280433c9c10780211d7903c607884e5076b35c47bd832989863e020e6c0c3017a31349898cea81e3050407884ed178a0484072c6ed20e500867938bc50412084c10b8ecf1dfa00847c340d98826039419480d881cb473c2bc8f75080a0fdc7c38f6d09c2501a06ccdcb01ca134c0a98d710056104c1da84511ce207342d48203041a016477e80d9032116a66e5812d1ef20bd4aaa824888a3054c42143b582a6104c421818a8653104ca1e84e51fda062c272888081cb104c072814d0a4903962098fed1ce207348e28d7103923c9c8ae832901c9073606580c3017a3dd46268ceb08a2073207bc3b512b208845e280f727090ed62eb83b5125904e609c802908062dea299c689268513a62a78a9689a31a246e242378e462eca010d31b004208da265c8c31a75123641e8386880f0a1c53143e18ce219cc53942b58e360ad42d643618e020d82016c637022e0f6c01643618cba17c41f088451e3d0bfe10b820b05fd0d7e6178c21032e30ea0f4c54d0a650296212816106c21b2435f86c30d960292049c0ad050e19cc23b84e9112e1f2c4129083249d) (q (ReplayFast.packedGroup 6 0x2ee0db8ac8811b02342aa8f372baa4842046c08d0b161614878855529c613ecaf58f37071604f43f2893c811b155404680bb0b1e507c83540bb8aaa02ec835408d811a145457995c906d9145604682fb06db3cdc1c541d181a24f44326408d83a2155487893b929c602340b985150a4e05dc2aa86550c2e3d8429492e106da09ba294c51b0bfd149e9dc855502e63cdc23581771a5e14661378f608a2b48d41a2822302ee18220e8c5550e6e43c4320864901120f3a071c26501c6074402c44fb8aaa12b4af384fb20f6163a271c0bb283e1642170c71d05c1138614c86f3114d12e62f585f709ee27d225bcf250e9a3c72005c71529c6002a175c2ad167a075c175821d129512ae14f84a90c6257dc254957089370e0c3778d390cd6028424d87a50c41119e1c1841688ab0404311444d88e628fa20bd26108810ff64e6898f153655dc50b43e7938e29bc4c2957714190f361968377072a38021e5c33713990f161bf8173049907060e08dc08767019c08743af9c16556c72a43a78fca06249898e0d06d733840ca8e60849b0aac2234083810609321a5c40329150c5e56985368627192c31d909d04d10b9e26f86ec85bf1a2499c42d3812e0b4c2d642b981e61912139c04b062508661568f64805300a47bc41b98ece02720b6d2030142408a03ac07502d906ce02c85d32145025609682b880eb025464f82ab00821aec04b873903660bb40a98075292506ce0a69493029a14942fe8592812b05b402082ab012e1ce404a81b30bfa277447141b3812a147c0b64095a396059c155816d0e72025c02085930bfa02548e580f30366008c0dc82e7096d06e60b682ab0e72025c02085930bfa472c11d906908aa0f642b141b3855608ec8348739012e17f40798025037210bc0d984550ac506e6155804106961ce404b85fd1102053482580590796350436e866506d505b602081358b2a231c471409585565314178404182da06e40208135012a37ec2c8856305ce09ca0e9c0bf0f4106e60b682ab0372123c2ff834b075e0dcc4a1844d214506e606f9375208208620b6c04102da15fc3b1416d82da1ac409a81b915c2517c8d1879e83731ac4a64816d0372122424780950d621a6c16f81d32a3e17e20e9cf0904fa0e5c3db41b9808204d40b680951bf505b6020858b0ec501069c0816d0e2e0aac0dc874924ae01040b98446808305b40dc87490e8e1ac43af8041012a238c8998e4f26fe36da0dcd4d5290a04d40b6871701f606e402080952abe1d442c883a6837305b438b82ab088e05cca6a416d8e72025c15585ad03720b9c25990d52a9605b4352853f002106e609a809700821ce415585ad0d0a3fec2fc41358556025c09a86d50e2a090434281b9294a0aac04b85f90366075c2338b3c826b0ecca6382ab04760dcc18b8095012e1ce437686b9038e04d40e983c4826b11849ba813511c5071e39c86ed05560dcc83487a3038e0f160b3823e87671ce411d881105560dcc83480970ec612241c786ed0d721aaa1d7c17315ce088c17643178476019c03782ab012e1ce48348373075e0ecc1c783170e3a1e8c570862b02f218fc4e743b3855601bc03383af07661f1a1d7c2ab06e641a4aa7814115c108660868ae0812b0aac04a82ed02a60bc411185d0812b05342e882ab029a0ebc04a88ef128608ac8514095829a105c04a83c50a49025615583730e7241a404a8173043201a40a683af082e0e3c18b83b30a4e161463c43c585f614a21d9c317210d086610e821905d50ebe1a585e4874f44cc4bf434b844e358a18bc33f06820162181c5eb25fd0b1e27b85f324510ae601d80291ffd0a6e6be82c71d8109c614794fe84c74e042b140e182d6038212fc6891f89092e53889a8844b0a6c4d5416f93063adc1638f22813708ec131837329aa05bc181809a81e3154c7f586e11f7d026e078809b0fbe077e5798768837b16249a6409b84c608ec1b9809b29aa0ac41a580f08137092c13194d504760dcc158834b002a097c86480d7013601bc0d6954b22660dcc15887690ec600448b78495117226b47a7409b8476098c1b982b10572092ca6a9363002a026c01290c9245605fc37480d7036216242c581bd044a0f340ef83c30bfd08961d98fb315e506f61a586e9044a09c41d9916f037a36cc6e081991c19092e13194d504760dcc158834b002a4d8c15c809b004a05bc39c83ad04962ca418b874b0ec10d2e0a78d3e862f432400a80d70476098c1b982b102de1ce49b182b9013600941d6824b1652418c36c94d5074e097c1a592e5062e3bc42c6904707ce138a1a5d0ef0baa4f52131c175002906f66428d11098a33fa0b7c16f0029036606c809c82df05d496640f1813a0bcc0034015802a06f4570823b01e21b7c1b983fd139e1d840b741bd837a0ff411d89cf002a38849de82630ec2001c04e83931aca3d4426383cd1e710bce1c98f54837b0ff411d89cf0ec2005407886df06e605be0b98c7881e300541fe82630476273c45993bd069603c40de82f302de184c3b084e1010906f6348826303ae53541a583fd0476273c25540f18476273c45993bd04c61ce42f583c502de178417981bd012e5354348868d075e03c2255c10d02e6059c11f892b0ec2094a1e2c23b139e4ef4558434b8476273c9de82631166005457082f302de184c1fe834b0ec2) (ReplayFast.packedGroup 6 0x2b1c4fd8a6d1512269454c92f7022e02b4205833324860cac343884f07a21fbc92440e98e2a1c5c07495eb04021d4413d8591247a164c478847c84f7080420787170ea203a4af583c504f5103e36f91c8881727ec4d28a6d005a2afa1eac9fd1586269c0168a6e874b4f448d781be859b103c0a142018dbe4a920ffc143259225ca074c8e303fe080428380e8840308047f387511f4108063a387491f3d07fe38a851e80eb0dfc03a41eb9b663cca074c6df01d21d2495240e983fe03a455587170e2a279c199871314f2169c3a7898706c207ac53d85f904023b341a28ef506fa410403a40e98e2a262c38b95eb059a1d443a7871301d217e410095eb0e2e1c4c38a8edd13d607ac5434201a05e40f43de40e98e2a1c4c38b95eb04022a2c4f5833306c2296454280ad03d603a21b0c70f150d080638a898a81d303a4766820119c50b36af587170e2a557c1a282cd1e6507fe38b87130e2a0d8438b83450e2a27ac54583330e262a1c2b286df03560e94778898b03fe4a940f587491d990e9673287491ca90d864f5837f145606ac2b28a8b150e262c19981eb06c23bc491b923505463b2a1b0ce390e92390a016c1eb0cf600b2193c689064e077c3448f570856280432483750102238c7eb8fc71fb90c9e32495eb0aae1d6c3fa93968637167c0464149abd215ca089c2972839031e18d8a8c810b02140d7902c810b05fc0c0934d018e16242be88810b0e115c0a4852509de021462a80f102260c9a078c0810b1215f40d2871701d603c2193d2db1ea9044e2c485870afa0e4c003908b114628ba063c881269a16242c3857d029205cc29284ef0836517c22b8c55146a295c4808fdf18e638b46f98fef1f9a031ca348a55146e044c746878a84e31a1413843178ec6027218ac95715590b6e20d815300b10b4e511829f13f50ace235936503ae114c1788a7f0a89093639b955d05720b6c169853b0311086e29c85bc839b073410d8f8b098635ca10dc4c5098235e20e6cd771f3906ce9898ce8831f3d7c7ad85671eb90396989908b1165037e975945f1f050356159926e811f0acc0e64021811e0084af5855924121c546fe81ad0815023eaf5838700424b1c2ac920920ea0bec38a858d1dde0c6418a821b011e4ce406a817f1165023eaf583870e2a156490480210b1a3bbc185831501be4b1c83a86490c9618ec17d8735092e06cc0c7808f095e03920d9c17505e622ca047c1ad031e05fc839808f090a06cc18b418f8142063a10dc7150ab257ac904858d1dde037c83a86490c9618ec17d818102ee060c04780d5174a125c22e906f09f208fc1d28da081ab57ac2c6841103e5008617d80212bd657242b580d5004257ac2ac82fb297e27ec10d817f049a0d141ea8f54843757ac06a907505f6086c179c0dd005d086e06a85590135008606a95eb2b92146c2c390750c920bec2ac81af0bfe00840ad802f240605fc61a8fdf1fd6086c2268a6084373d542a784a31b660e1448c40218a3657ac83a85ff00421564003946b04460bca06ac38105f6035451189a505f657acae480d515320bec06a8a6d034a1fca06ad5eb2b92086c06a8386843706944d38a9b144a1fcc53740d585f60e14af5907503061e1428d8587258e19b42ac92090e2a0ddc0d28361050e54ac003880d101603740ad821b1106221c43b838301aa0c9c37883e70dd23d548658831066e26ea1b0c9a3130a25f445183d106c10356af592c70b1a0bec38a81a509be139c06a8621070a18ac56388a31302270cabd8a0a8c5757ac45183e68c430e041c3440b8816163230cc75b0eb2192486845c9936a276415e89b2867f1c54af5855923ad05be0b788128433012c19f8f831aea517c38382190b9252da150c71705410ae60c6819102020ae2309d1a3258e1652304d48527a2165208fc7350e320c143718749102d038e046855520d614dc79b826f29c612b438e93b70e6e182407184f909fa0faca3880e50b1e05dc13e40e3811a167c37e90f10caa19042aa846b003e41ac29b851d0a36546408f85890b0a184c0c89313051e038a309c17d03b20a3c811411f8a36147487886490aaa047c1244609811a4edc29b8f370aaa41ac13790f10b3e11ac0ef86fd013a05dc0be81d90b22164c5169022823f023487894e30b3e033c37e85b9023e0faa2fec1730a8d0cd60b391c88637045c4ff41078a9611dc18d403f866a041a01dc03f0076136a1e6ce012a720f341cc8eec84d3266c13445f79fb21d347cc45e58ec61c5476d400b8ab6002a2eac68300b2183412441ed812e557c0f694d48ba7398c7518c748ba31a240ef45ab85621862272c4e5205916a6019802485c30464170951089570de40b08e2286531cc425541f5829a52320c9cdc31cca064c70741f386524ebc6c38fb8823f10c432a86d9011a147423081f5295a316c08f81f30049033e2c9858d19ca3be40a880ce8b4b01c40348496834f069c19a839c8b3f4ee42aa82e188be0b82171c3371d5d04f609e82e31d06130c69e4571845651fa03cc07900a915ae54c8a23134a1c7c53645538e1a26ba29fd08122064f3229bc04b011914a69e185948a2b1c0c28a452787b602b467745158de60a646cc44fb8dba47f222fc6e9056603fc2b8436d853e12a40b084a70f5a4052017d275005d0b3e22f82ce827b0b8c26084c71a85))))) (q (q (q (ReplayFast.packedGroup 6 0x8365448a6d1446381454c80ef159207e475180ad2bd6155c904903b157e0fc486941f983e227ec54481f91592083455483851446269453680e71c0a2a6210aca8903e227ec3118507157e15945368b0d07b6077c8da420d8aca2a240d581df0e42269453680ad162907e653681f9134a03be511867d15121c2439e88c9201e42bc46688830fa21cec0f889fb286602b4362838d13ae22fc96f8a990552079c14080ef0e6e03f455a87eb158e218455f41f98e760a7208ac0ad0cfa1c2439e88cd0fa2525413f827507a60f5c1178285050604520f8c2f503f207c456441f9958e283c54441f183f2077c0f841f995121c845638aa913f6045c3b487bb246e2a920f8ca8913f607c454c855724120caa0f8c0170952045c51182d302c2129c3f38af5158d074e37f8709151507167148fa68297278452b8be1146904e60f887e4826734b46a440d1a36e3e52057c0af2116009a057c0d11cfa0e5479980af012e2f4c73186db1f55034601381731afa3e9c06e84c305aa3eaa062c4c31f4102be0628173015d031673e83951e66052c057cd7d004e02bc1618f33018a43640ad40c586ee009c05794c5053502be057826f139a3e9c062854b13a103164da826f139a055c01689db2b5a1caa057c3772abe02bc79994bb1b6502be19683772976169a013c26718a2089c1bb87ff1cfa009c0d78fab0aca001c06280691f42053c2c08fa71f3610fc3f884030f2220e42418c91098217cc7c74027800e099c62880c5004e089c1bb87ff1cfa01a47d0814f2082385c0688f9b024a33e40e9878b0f0e1e443c4879310723eac0578133038a04e41a58d7d15f6374a0e2cbd3041a08541038ec11f5a3b4c4ac85db2696071427540af8806001c0628027015e0a1c14189e308fe0d2c0fc843f1bdd099e11383770ffe39f40348fa102fe35f42618fa6844f10a4799421d86f225d209fc13b027e3a82078c47b08ee28ba058ce63287a050a010c021005901a603492390afa16247d5406980d203c41c6406980d248e42be85890b0e054404d80dd0bae10cc11387db21b24b6caaf94d506120c348d793392282228c6b08a6a80d30544034838321c901a60a8826d043a088c03480f104ce48e42c485870d760b641c0818302da0bc4321865301620e346488f9b1f4e31444f1843f12f50bc691c858901e2099c10e83810306161c034807105e21aec1d08669258e0e347d689e30bd90b66034807105b10bc613384e700e201a410e8383068a1c6c2f182d98c76192c0c183a084db0e0c1a64267a47216242c3841b0bae08aca3c857104da0b6c16c902306264f9c81885cf0c3a1c6c33482670ca614d2078c4ef247200b401080850e6a15f42c480f1044e088ca3587550da21b7c36e82f1133103c691c802d004215f42c485ff0826436496d87170eaa11d407844ef89ce48e4038802d0042054429244e7a47217fc1c190d889c743fc35d44df83be001a146c7c5051912f638d85e0892f0a8c47143cd832203dc1e6448582ee027214dc29b0139114e3a68fd2889b57ac27d9396881f11c47eb40a981524f2a205c7651fbd0fd60f38052870b0e1401643bfa0de413425e40238caa007c01193b10b720efa1f7c6490caa1c7428184fd0a3645c446a86d2875f0d141d743d580ea0f1493d41c784761ce437681c703ae08fa148c291223d0d8699f809a864717dc7ee4293887a19ac05080330ee509ee2c18fa284e71cdc571827284cb0f347718c7884bb142c84684a11a8a133a100c7e11a8a4232081c4a3020507ae271861a81cf57ac1fa402f82d60a72016d5eb125e00b434285b106ce039c44e8ea3258e31d2016c265005e57ac880892f04f607ac0168a75131a2a544fd83db015a0d9ca2d825d258e1604100425d8526097429442939a0e3a5444e8ea320b909ee132802f03d6297a132c0172bd624bc880802f14da2a244d28abf144610946b391a12bed080631d898d14be08040568bb9116e33d46788ced087228ea100ca75131a297c2938a9483ff05d40bb88b2805f57ac49780810c2600bc0a18e632bd624bc31792ab256e06fa017d5eb03fe0d9c0d7820102ee00ba100c1ad035e57ac497808103fe516c2c083670c9618ec38b86130e6a25cc37293c9003e09ec149820104c90a4e04b86d9052509eeaf5892f0102184c4b993c9003e1cd40ff87170dca025c36c81ad035e516c2c08367030609ec149d3391fea4394191427babd6192c31d826704031e7464841ffabd624bc040861301ce1d5c16681ff02ee06bc017c175005e22ca073d5eb125e07fc16686df02ee05cc22380e683d757ac2ab861881cb57ac4b89075125e156401080e504f500b653a898d14be00b454a40179e9603a4af580170eae192c93c80e7868a07aa00bd5eb0402039c2c885950ea6015c1c0888b0b4a527400b40e7840209ecaf592c705262b1c4fd8a6d1512039c4d24293abd603a4100840b0eaa160496381af04f64b240d28f0700ae0a4c10f80071dca0a1c4c594a7050e045c4be84731c050a4e149800711ee3b941b083d5133e0a1c4d1436193162a2c1b089ea852751f499c829307de08840f28db31e9a338c8fa803714b9102eaf5875300ee0e0404d949d0b190cae2058a8884f757ac0108a3c840303a4af58f07040241d42ac802101cb058c1c0907f01ca186a100c5050102) (ReplayFast.packedGroup 6 0x55caa6461182d60e32098c13118a63982173c09705ce0462306c18b01f20e8a005c00b04dd04fe137809c82771bcc4da4131827604c409f813716ca369c09c8d468bab03a400683a080630a1401885d488670fbc37e4413898e0b0202ec60d290a0d1430d805d086605ac2b1405d8c1a5214731861b0af2064c0f081df0c1e158c39682d3082601741e381f28c1f155c1c6460d8b2a51e40a990e500ad13761be84f689af137428f43738476135c1b9460b89360e0c569400d8d120032271c689267d07c634481f081771a2405d406189c6018226fc68909bd005e00b806084e309c4030407580ea0182148c29100c10f561ea806085430a8403042f38d120bca303c68927ed17562ea806084d309a403040cf819e0182020c04100c113ce27980608023004403041b98d1206e2135c26b00c1092612480608a5f14bc030420f841e01822fcd56500c117deabc8060806300c403045f39ee601820e5c68903950b1634482c4843f1a2410f45edaad2018223cc47900c1178ea7c80608bc32a7c03045db8cee01821f5c3eb00c1175e34488f68b9f1a2477245b9a12a01822dac69900c116c6ab1806083b7076c03045a7939e01822d2c7a900c1167e77c80608b1b24ec03045878c2201822b9c6891e4115c67b880608adb3ecc030456b9ede01822b3cce500c1152e40880608a931a244dc4539abb60182147c28f00c114d664f80608a6353fc03045298d1240fa293cc7700c113f6607806089f736ec03044f9ab7e0182277cb2900c10f8e1f1806089d757b403044e7a04e0182266c7a700c103ae0758060896320b4030449d9a960182249d2cb00c1109e21380608923510c030448fa3e6018217dc2fb00c11226929806088ff251403042bf857e018223ec99100c10a96152806088eb15b40304461a50a018222fc6a900c111769e5806088b711840304433915e0182214d47500c1107e31f806088274f74030440b8b6a0182203d3a100c10fd6344933a87bb1a2495b43db8d12423a1e9d14700c10e8686a8060870b4184030437d8c0e01821b0c60f00c10d2e30680608657182c03043238d5e0182189c6ad00c10c463538060861b1a8c03042f18d42018216dc69f00c10b6634e806085ab1a5c03042d38d0a018214dc68300c10a1633280608507198c03042758cc20182120c6b100c10786244806083bf12440304193891e0182072c6b500c102a6359806080af1aec030401781524b2a006c00d2672015c0728061002e4cfc24e8995035625f423d81e11d3500362b483810326039400b8057001a077c04e874d1ef9077e072801700ae00340ef819301ca005c02b8061083e3c844bb832283bf039400b8057001a0e5c0c980070e9a3c5202bc1df1e96005c1c080c100ae058c864819321160aac5668753267e186a0c9c0e50f56064c01689948327263c0308107130903960ef80e4824311dc23440e58242039400b827481370e0404d4121802e238a072c2ab002e03947bf837d29aa42e49c0855d29e20d8430d40e581ca3d2c0748121012e1a44155837f0482059c175823e82433d2c1a2827513620a0c53280ad19c602d405b8ea300ce0064090819285074b1c99f8ce3000e02b420342759e960d140308275258e442c99f80071b6226b47a280c1204109d67a58345035636cc732412da99a030201fc6f9007d00a60968028838f0df40e340df81be03ea136c53d1649099e22f8210846f57ac298422fabd64de2115d5eb272d089e11582da842b153c47f420d8e3a1a4a0fcc73307b9076e39a88bc8293199c0ed814883e3077c04e41d18c363a8c23e40ef83a23a8c077861a83a311f4077c30b1ea902ee335903118c21172030c0ef15320184511816101762aa422d9281218a21944028ac6836f02bc04e406180c2055c05d8aa901de2a640db8cb9159106de030815701762aa40778a991e9627ec22d928110b221dcb078ac680c3018414e8715036e275c04b837f055609020dbc2bb018229b44d280bb155203bc54c8a530a9a112205dc1df01de2a6403080bb0e3a2b1c0db81d1070a1a4456484b10dfe480424d8a5283a303bc2b541b7817603bc03081d10ab206da0e8cac713ae2b240778a9925662324807938f144642bc060889314a506de6fe856a817729b40db8ac913f6499446490af119603bc54c954d02ae2b1c378887701762b244fd870501de2a6493d9251293e275c1a28237152106de03080e5099903be03080ef159229b40f88157036e012c4eb90c11192403c95c81d0836f06dc0f8815701de2b240308a6d0cfa15544fd90331192403c0fc8a23247e0e2c3b280ae83f305ac0f8c061036e155407795b701de2b2403081b714da19f42aa8aa920da32d496941b781de01842568a6d03e2023455481b70a9210ac7ab906d081506de0778ac903e205ac0db41f180c241ac0b5815700c2012c4eb80ef159229b433e8a23053209bc77441b7836e2b1a0e8c16b144503be03080ef06222aa2077ca6d00c2156c25680ef241a294a077c1ab0aca01842ad84ad086a11c42498e9b03a2342c05689a480c307e40ab8a8914da03bc56480610d7a2a62030c06102d607e2077c1f113f63d2c030c9a5144629b454481f902ae07c44fd80ef015a1a041188ac90e2e381454c820d155206ac81b87f70f5e01843e88623042a09fc259868707e9)) (q (ReplayFast.packedGroup 6 0x3ac6d98345008d04c6169838701ed0446389805281ef47b47f88d8f0a420c12075d173264e021c2a540e98086002c2a18545279e41ac25a84312792238ca3b8d8d1f8e38946f481991a210356223813e8087002c16980d50eba3fc436f80e901ee03ac0218173088e1462075c8e302ee2434a4283ce81ab0594098811102ee3bc406a88e5029e4c2415940d5822203dc0b5816902ee11ac0b994e301d6002c16987350c2e09bc14285af02a202743a480d51b6612da0a8cd6f0b924ec44e58ff311f104c6a71844e8233117c5fd411181ee03ac471800b121a468c15183de81ef03ac471800b01f206d4955806f00ce538c4868495089e13ca075c00b05a61cd48f684ad03de55bc07c80eb00d6019c8888ebb107a1bf423c8ef681d70b4c8f6800b03de12b4ab788e30e6a1f64075816b2b821232075c42b2b7a2432005c1110a3e512c00582270836524c0a381510ab603acae3916f0e3103ae2ad84ad0e2a140c17882d323da1cd435b80f70a8210bc8b8837d01d6058a07bc3130ab646b43cf400b8a3e12b42ad82d323da1c54a2587350232117c91c813102ce061c2de904d26a615b40b584a502ca002c0bc8cb301ee1bf417041879d62147a0b3c51f21d2512c28f84ad086210bc82693530ada093c0758f5902c71bf42d64131ab9a147a08cc51f0ab612b432a854082230b4c1ba851e8213091412c819081ef06cc0c840eb86c60b2c1c34041a1160102060c717074102660a3809705ce046418e8794808345cc2b340378ec602c2012c281127e0e5c673401586320b846da86fc80230044a6a83810476005400694a5050a0f1417581ed00e900560089381195e08ec1c0906929aa058c00a8025006e0cb418f8041014205e40ba93130ba222d40998a552256132477092fe808308ec1c0801120d2058c01b831f05760d3c01285d1013a0dec401878d10021e6400a94d51b3a02648d7804101ba0eea04cc0f7000e348c6148109185d01065ab809906bd00de00894d527020e040b38633021a05cc01285d1047641a41c781c7006d009600a801129aa059c9c0823b070241a40b18739050a0a4402080c10c6607944948173021a05e40ee802500ea01642d3838f016a1d8c13483f30626071c6098565075a4aac2b18f910b8e061c098934f184503061c0801104760a4414294d502ce4e04834809702c61ce418f838f016a0edc0e383ab0762158c06085a704d209ac21d8d8a818305e40ba809b92fe104c63e4015802208ec1c09069071e0044a6a8167270208ec1c090690576058c39c81c70dde2b8c9558015013e05e40ba931300b2245c10489f907e6094418483ab013617440f881331946001c103828b072e02546d4409b8082158c674897f0b8a0b041cb84391d35005639c8011270253540b381c707022b8c21a823b002a026c142804100ea158c13483a91485026e2e880379256158c12940158702004437794d502ce071c21a9381047641a40b1873902e608241d583b1006e174462a8573070206bc1dd8581002900de11d8739050a01041348c54802308ec1c0827905220a14060816300fe004416994a501d215a46d983450222026caf582fb01d6338c0948dc3089606640d685811c1e09c4054904302ea105401b82b6822345bc008409b847609e4142807f002215a408880c1070252941a28db30522026c54d411180fe08ec1c094a5068a36cc13c828500220a4406081110137026c8b78ce32b6a06c4056897d035611c4732870b1e8906c6517854d1ea1026e11d8381294a0d146d985690182026c77191331e59026e04d823b070252941a28db304f20a140088569052203040b185e5016a084c706836920862c942d984af0da9026e11d8381294a0d146d98279050a00442b4829102c604a42ae80b51b3606f40d8809b00de090418985dd1fe6070412b8a5c842733841b5819924563702088c8e30a2608ec03f8569139a0e04a5289ed03561bcc0608a3f24e222ec3ba86eb14c101fe0178213022203044ec86191536128c10a807f13f9085615891c902ae3562088c279005e084c06086ff022228fc25182150562187210ac0c1147e128c4df86ff0e5e278414b95b1149e25f4a9992c30db21b7c46582a510362922088c2130dfe1bc413c802f022236cca9982952b3a1cf43948215119627344f6898f0fd221dc285885512a60cc453b81e7152e17ac15f42158dfe1bc410a411184261bfc13c802f24020ac48e48157066a1bfc37883cb131e28dc961867f14ee233446588cf0e521c7441588770f62141439385eb14c202b4210846d099a068c1e88a970222241c2f784ff152608fc0ec83e284272b2c4ed80c107020cdc1fb8aad053a1d8c8d48279050a0e0411d8f51029e084a1fbc0c114ae15a454e854f04760e0413c8291016a00141128d18853b0f641fb4279818215a430d86210b7e00342b4861b018218ac2eb829d04f2173a315c5690c42244c46688872196217453046219536217452a461b801a186c565829d0ba226ac19b8287000e0f748d790e5044a338a30dc0c1137e27642b4800d13b61bfc3389595139916fe06085bf0de626fa2dfc5bf01820cdc4df45bf818228fc30d86ff01824bfc2f585f11dc2293c25186690b7e18768e481571be228ba2dfc6d90dbe0ac42df461b801a030452b46199536153c52a427984f2) (q (ReplayFast.packedGroup 6 0x263c2eb8577046212ec92740358e6a57ac01680210ab216440e880ef01320f2a00bca9b14de269c0068a25046205841438e5280271d8c2e88002801f004400981af05f6003c042817302fe517c0d695eb00060b4c00b8035239a186428595eb01ed00d60f085db08fd005e00981af001e05cc0bf81ad005a0e1c17d808528be57ac2b2800305a61cd438b80c10b02184c2ed86fd01ea1b3431183ab002e00d467e8d0900f2307201ac07d0332378461580551bad005e70e8c31194e271470f400f802606bc0d682fb2bd600b400182d30e6a0104007857d0ea2160484585db002e1bf43ca8043050a11f43638034808700b40078751002606b439a82fb035e15f416995eb0b02176c00180410dfa1e5400b908b050a11f43638042808f153c4b4404380da131c2608c811a4e0664699404180260b4c0078285070900d6023806c803b0d2c19580588027003c00e801303160624989802d05f657ac00182d30e6a407424985e10a62020c43e803525d6010a009c01d05f6517c0098035abd634aa009c2fb2bd6422c8d18595029a004a00ec00f000600d40bc95eb003a165439a84270e5a09b4016817b0ee6022c20f82fb0ea21cd415c8c78806b003c001872d2bd6007401a842704da0b4c39a8040808704f4228889e8083042429c4035805a003c3a8873500060b4caf5801d0b2a0c343638427012e1b6431682fb0a4e1654396826d0b6a022c0b880f303260e1c02e88de803b000c016800f0ea20b4c39a8041003a1cb498a840b0d8d007600e800f006a064417d80030e5a15e4af582d30e6a17dc5928245041d010600e800f0af257ac16987350b3e042402b4035803a003c016875100061cd40be83a30c2a03fc04b8003005a15e417d94371fee1d44af580411b261bf42038035070d010600182fb2bd6083a00ec00302f205ec3b9873505a60a1435b40138a6a1492007d5eb0182002e1c3802c80070b4c00195eb089a0bec2ab82a10016164482580e7247a538c1308593235a07d404d400b85a6000c11586dd0dbe1b4415080e702e605dc2238f070aae00b439a8db304de26647924003803a003c00582d3002601040b9817700c24c24001874d15660c444718001031e09bc12182e88007010400e80612612003c0bb855b036a3bc40b9801305a6010c00187570dbe0352021c041003a003c0bb80130a76010c09f40618082003c00e817702e614ec03980b905da1b7c06b806107a5035e005801d001e14ec020807311c605dc2ad874d01ae125c77f83931e5502e600e800f008205dc2ad8013001609bc05c874d11c6035e1518f5c8173004c137800f090a0102039c76f20810186020800f003a05dc0ba828502e6004c29d82d30e6a1d341c385310a7208243858fe90b190106007800b003a156c009804106ee14f40ab82d30e6a238c030874d00e618bc1228f7714b601944c481ab0fed01ce00e80610e9a238c007800b00823a140bd948509960b5c261959a80c30074007855b00160b4c09a948500c20d9c16640618016007400781350ab614ec169873500c24aac85c883d17f607f437e4061801e002c09a9485008205ec45a81330986565a021c623070d0106005801d0ab6003c29d801311c6010431180fb00c204d4a4283870085018600e800f0a760104311855b01f6238c005874d008646bc98983cc80870a8c16b404191c6002c00e855b001e004c137809d1bca1d34a428241090e18bc132401382d6003e00e855b001601043a688e3001e03ac009400fa58e0074778804111c61d343a3855b0086002c39a82a319e61b94964889b001e4f2437e80b9003e12440fd4041803a156c169804106ce018496492c712e5018647182d306ce00742ad80130a4231d2020c06100e600743a8800b003a156c24b80431e9a238c2a38fe50436010479a8013066e1c2c4e3840f137d01ce00e87510016238c00e86d70ab61cd408888e301d21b9407b406185a60a0c21580728087010c16980d706ce0c2438b800b11c60184088c013234604d2030c2d3029e385c98490411de20184035876f0b720b942f440f7ab7637ac71392c72b71035e00e855b00161d3447180f70026053c70b904101ae1dbca1085b11b9e3f1c67940f791c600743a6855b00162384075c1db0b4203a67e38130808703a427996091dea4c6402140e9803a002c47183451dea4b6c820849500264c4c2ad88c70e8e0932036c06d01d2130c6eb8e1d033233f2074cdd519f6066470d406d98fe34940cc8d30808f25542628d291906066469a404391c6004e00e8013008600742ad800b01d200742ad82d30632049c023806d10320462021c043096618f2021c01d002600742ad82d302220fc4021945f001606243e081ab027903a61518c38808700742ad800b008630e419e8a5a808f007400580438e9a231a00ec00b05a6010c00e80e901ee011c10880eb0e320c6408f84ad0daa2a8c37e8db50419047e169804301d203dc02380eb0e320c6438b93cf003a238c005873500a60ffc08f8bfb0f2a1b5c2a1413194b628cc2248988823f06ac4888a5b1d4103ae0058047018203a4471873501d62432023c04301d2238c005811f055e36cc1a28e0d008e468c1b5411f85a6010c07480f7279e238c00581310e324bac0938bfb1326011c08f8db28263010c07488e300161cd409885d52702) (ReplayFast.packedGroup 6 0x4e041c1860f1ebd019e4e5930f0022284a032c0230cfa00542aa81d30e82232c43b8849107e15ec2c1857f00a1018e1bb83d904dd01462858aef0fc2354c7a3908d1d3e3f444cb84010672032c04a4023802a003c011856900a213f41c680b519f2092c031857d0161018e0078015004601442b4838d09fa02d42aa80c30036174c317814280a3003ca7e4045871a050a011c023000a007c00a85550836003c292904b028e02d41da8e628047001400f80150aaa003c2ca8323000e0bdc75283991e9a3e8497591a32b2d007e00f816b002a160c2be801f02e614ec2ab873702ee0274137802304120e2a011cfa7004303146be401f802a160c2be8021003e07cc01085ff002a1554a76801f0afa16042c1855728be06041ec809d008a09bc10c838a804300542be85830042008c028818103e5008e035806f00e2008c59a8021002a15f42c085830aaa155c9c08063071a01164b9931318aa034451a4023804201bc00a857d0b02160c2aa8557083a011404b938100ca4b1c01140658e6e4f24a108ec7024e0ad47f94045804200542be85830aaa0114031d45f03e501462b4813e808b00542c1857d00420114037806b22de367c0f94045802a160c2ab8973006b00441c64021802a00841e18415003615f42c08583006a0f6404e955304dd00d6038806b03020eec6c28ca1000e130c345401b8022006a00fd20b2a3e151a00dc01b003e00542c085830aaa155c0d781ad0b0e015c2cf908b071a3b7c4b94023871a25ca00fc01f02fe00542aa801b004215f42c085830aca315451a80230a162952011cfb91c4e31ac03c8fd6803f006c00f8021aa5250c42a3401f802a15f42c181f2803705ac0bb80150b06183c0db40158e6e005423581af035a538c00d801f006a15a40288021011a14dc256871d0b7643c4835826f021e011437e864102ee008c2c383bf0b8607542ff851b04f9014601a80150bf205d49e74021802a11ac01a8021055a0e0c14281d715021e92010c01508d6007c9e485690042006ca3b826f00a205dc1c68cf680a30e347b040358ad217447d5838d00430054235800f1e0e0084af580e7010201f41178175013a1e941374015806a174400a4045863643c423584ad0866023201ac015006a43c432a831b29c611ac04684ad0dfa0fbc08e80450b1e146c047805903b20a3c04f85f2808b02342c283ea802b00d42c890f108d6023418d86fd095a0fbc9dc801f04ce1cdc00a8faa806b00d4235801b00a24c9c1e7871902d601142c895eb07190116235801b00a24c9c01a804480a3164caf5846b003600d405b87190c220f3a01ac03508d6007ca8885912bd615a41c64035a8be11ac00f8123025254440a2858f0b22006c03380b300de538c781803501fa48341e381cc806b0c148668d7f03860bbc1378f6102fa17cc3ea9472805b004c028800f001a00b4af583870e2e00d40d7806300ca1bbc02183bb08ca25d2031c00f01ce08ac0ba82f303fd00d6016800f001a0e1caf580350aae0be413981d0806b00b4007800d070e57ac01a808100c6184c2c8862301be020a01ac00f002e57ac016800d070e1cd42ac8035008216440e88a0d12ea128c1a981391aa22462028c013001e003401695eb00a2005c1c3838300ca018c2ac804101de0cdc4da406380ca003c00683fd07ce005caf580811aaa010c2c88595133e25d451080a5050e122c0314065801e00341fe83e7002e57ac01081af1aaa010c4cf897514420a1c031c21f000d0146007823700fa0c6c040401380c6004c032809711c606ac0288a6113da2a6c31195f5010a055c4c780ad0116135c3df408b815a1ed42ae84ed01ee0e240d440858e2e010c1698735153657d4530834f131e02b414280890d8e327491c8ca480a3238c03181610356014453787f3134d01964718063002601944e6898f03c62a6a032c1ab00ca25bc3f989c680cb05840d5938f0ffa1ec40cf806500e729bc05689a680cb0cdc25540138006004c09588e3227603b42ad82a31d4a4cdc7eb807308f648945174063810a000c095800d0026238c89d80ed0ab6019475293371fae4894031402b8006003419380130e6a09bc04e897521120a1c26f83f521160b7c27183dd048a093c12a922518260494872868700c60f6c7a28ec31d3a3f5c6478e731fc200ac7d8408591c600440d58a25142e085c5064083820234aa03ed5eb01ce155c0bb859080e711dc16284531fad01b604986250c3e189c14380ad249e1f4c0904061943a285c506897508ee0a1c04992410c4e20bc3bb924e80bb175c4c788ad139901560b084a90e060a7c1948117094e1f9c42382fc8087005c00680410102015402195eb02c20184904806d14ba01742858e270202188c1f3406d8d0e1c4c251878f10b20f043ee40618082010c02a95eb02c2005c030806d0946142c3ee406d801a0204af58e270e5a18241f88d131f9202b49cc406182c202040068a6b14ba017425185990be21c34285812f1fce389c22a89c68087010c02a405d857a279202aca61002e010453b8c3f152e1a1c00689690e2e0f043e785d706a2263a020c0170e6a010402a95eb005a1e0c01085590b221a1c0e8850501320584030926914d601744e34061934625bc02ec4a303f101560208043802e1e5c4714041802e00344b48a61006a57d454784770356)))) (q (q (ReplayFast.packedGroup 6 0x1041bf82ab27022a74895889310b220fc43b82011595005e019802d002e0bd4008804100561724016832f06f252a44ca81ab22aa12ac02e880b14321fa419794a9254e262a015c2f90085005e019802d05ea00444da802b05f20cfc50b8a13254e1fb442695dd002d00ae50e8a0d020e00ac50b4033802228a44ed8acb2aee26aa010c0a11f4e4894a7084110cd610ac1c1843d059e368401993271cc617f471f802080bf0e0c57186ef00bd01560e4816c80a32a34539802f0aca010418a8507203e15bc4348ac51596178c1f24041805e014423d856500820b741a483151fb9014602083e100822ab4514802f0cba01440718a9d2aea216c42f90f711f626aa028c02f0082015402840618afe15e4068405194520e44028405580822a34514873312ce25ac017865d05ea26ac118805514e6089421083c9104e20bc80783470eee166c2ce86cb249e09fc84c930302ba05643b8405584621ccc3148a7280a31ccc4d582310cba29cc112842108e60f2441383471792468c578404180ce01541a4805500c201040288081092e17447eb406180aa01040308a8f13da29dca5c807309a2049c28380810d2901ce547802f08f602040398fd307da3e5a039c50714ed018602080611426015401781e914f9018602a801300c225d414f8711095200bc211811702c257dc1b684a710be1f9c37d4061805e0154030842300e628740b0853e80e7197423d85012355018633a89df13de08c46af80da80ab019c0054041805e01540428073008225d41a98a1680ab019c1a48065005e197402a806d070e01845e488d7132a07a44c7406d8842108c53040558ba25752017c08712fa00bc52b8055148206ac517806d0fe6000c51f4055805e295c007800d010a281c51f802d05ea0cfc51a805514a9021e0088a06810b155c00a402f805e1cec008909281070d240328f9a805f00bc0428a54805f0ac40418a410e7600bc1c08373147d021604289bf261e281a042c089010a4e04503408594aa020c520804b146a143c39d87632566232c43b83830dde0214142851f211a178c0468ed7065a3a4c4948b9e81070044043801b0105021e52a808b146a021c4f08913119621dc4be808f137e0aa48468f47065a543c770408f811628d40088a070e120aec28a89f700c628fa042c3830ba2021404e408d90ee21242228f470bc617345274083810628fa045c0e3011328fc0088082810f004417a8eaa810b0ddc52a8ea70dfe1bc44898a110552232c524887709ee53d48dd4083940e0584947878f145d01f69e89477010e0dc203cca1f141228a2039c043141901c62c9943d0b2901ae329823d04721d12028c46f244a0142033c2f500590196078854880a3000c2a480f1000500ee2bd80148037006c01180110076003c0228067002a1554317853d28be008c032859500221cdc007860f00a2193a033c02300760054008860f1cc5019601d80110046005430780b080a33ccc1cc800705b6042201dc01b004600542aa80650af2412c028803b235a2f62032c0230c25014600d80152626008c2aa9047209614d48d695f100b100ee0a385251d8e106c2cf4023804600542aa81d30af6160c2bf80510e82233446587d1109200ec52a8a8b14de257c250867d00ce41f403284d917c20f4428b819713fa0a6ca4b89a703ce0454119827e80cf29bc33e80150aaa2a2c250842103a61d044658849119a20ac261806b00ce11b40cb84da80cf00542aa8a8b14de074c3a088cf0f62232c3f488cd10f2160c00783d10a2e135414d80730346055c03889fd097a17ac1be806680e300542aa8a8b05ea4a9c4ec8b1708cd01ae00a8555151629bc0e98741119e1ec42c1857f00d60f4426a819d0342055c051846318f6517c64a406b802a15540e98741119a20ac537867d084201cc2364067a0f22ae2032ce97087e10e461b8e8326262ee42ec403b802a008c2aa81d30e82232c43b87e300a21bc401d8a3500ca27ac03892711396018c261811280cb00542aa8a5d0842074c3a088cd00ca0aa49c08a1308ea2a0cb00898a80cb00542aa806680770054011855503a61d044658877109223344158879001e283c250850b146e00ec80083390676019451789e5138e178c1548a6b237a11d4534406590ee3d1c424844507f6354c28584a1141e1bc441f867d009a01ac2f1814b11d20192035c94f149e019605380950efa133c43183bd0c01014600a80230aaa074c3a088cb10921fa4466882b10f215ec2c1857f00ca01ac00a8741119621dc424883f0aaa014400885fa80a3283c028867d13c901c600a8555270217ea035c1d314aa2a2c537896313fa257c250867d022e2f8472d92a7014e14342848ac313b2025c03582ff0c0501ae52a9079157209d4248837d091e37fc2e04065802a008c2aa81d30e82233444188790b0615fc39b806514aa2a2c537806b20f2230455c8ac304ea0a6c1be808900e6345a035ca6f03a617ac035829b09f212f43b589a680d7074c3a088cd105629bc33e80a715161284210895f12c6232c4248ac30a2e4e441dc804d09b611b4201820b0a1a21bc0cb860517722852032c015004615540e98741119621dc424883f0af6160c2bf806514ba178c2228f4700a2172c53540658046019400a858300d60ddc031827307b21f0c3078ea32b3501ae00a855500ce) (q (ReplayFast.packedGroup 6 0xaa40cd8409058e543a045c38300a20264017809d000e00442a78047011e2a6c57186ef0de2116c2ca85050aea022a04cc01107060a4a028c00b00a2001c00d4051800e17b2001c00300a101f6001807c812b000c125409380060f52047c00322550236001822480f7000c03d408b8006193a044c00314cd021e00182f6810b000c1f24083800609da040c00329f901fe001836e80f3000c2b0407780062af2039c003071d01a6001838a80cf000c1c64065800626a2030c003144d017e001856280ab000c4ff404b80062b2a022c0031355010e0018a8c8083000c514403f80062b1201bc00314e500d60018a9c8053000c4ed400b80061d8c01680290ac2002c9c0804b071600d4963803702ee06da01bc0030ac23bec4b984f5043500d600180290ac200b4005938100960e2c3b1918911c5002e0088003006a002c014876311c600dc1c680b52346174c27281ce806f000c02240358006002c014802d0ec6238c0b58169071a02dc01b81c48017000c016800b02d605dc13783168017000c0168763000e56dc385803503063bec005842f2a82167a01ac00300c60c5a016c0030abe00a6014802b800600d2014c0030ec63eaa009c97f02ee3632007c37d09f62ee42d240038056001c00180110052003c00982f512d2289431c8102805700440148007001e000c009894d2c1e48cc4114029800e003c47140218fca1832005c4570015003637881d311b2001c6d98333012e27b44f5854f23d6224c4fa885904ea3ea2005cc55005d001e0058007001a0084008873b071609bc014802f244a5384208802d0856028401582dd0a66097c29480bb068606fa015d50511961fa407180152ad600ac5dc85790afe03444e5402d88565414464900f0e7626cc4ef91bf02ae4da42a294ed2b6e55ac03089ea80530084003801104de0034005950511a2203c464900f11961fa44668887105610d432e8029005a26cc47488eb13d627944ef81a721961de439f91bf05120f5c11a8159015500b601589c708b225ba015d2a7100e284a014c02100220034005873b0716038c015400d801a00860108011142e002c00389cd261e2a6a006c00b001a5414468880f119e1ec4464900f11961f8c46688871056004426982f5000e1cec13780e303720b742db802d03560e741cf832d05160a2401f936902ae05ec0bb819d1b2a3a942888028807f00bc2a88184805b038c269867101a6010c50e89d1126224d453291bf06ae00fc0ab9369005e01941a48947014e432c4e48fd68043002c3388743119242bc0088007004240443c7872a8043001c008800b0ce21d0c464805f005e234440790af11961f8c466852b141a008421285d102ae28344da80a11056019c02081a5032a06240c68469020a41cc1bb846f005a2f6402a4067866e007a020c39d081a010202fc85d001501764da90111399010e4e883591439010610e896e805b0b2436082d0801b001c005873b00fe00341bb802d1226233446488d10fa2403c4078041136a450c8c7404192262344407833707360a1c9878974805b276451285e71515009e5128e491369003600580070e7601fc2e8809d04de0e34006401793b20de4512400d8ac63eaa003c007002e1744006401f944a29bc3c78a9a802f002c39d8034801b0e0c377809d004e06dc1dd860701ba050a003c01f000e002c39d80110716005c017800d0cb6165ca8288cd070619c4397806d111e174404e81b706aa386200fc00b0e7600441c58017070600ac00f80e3082e17440db402b80161cec16e8082800f001c0088a24802f002c003873b025a005c5124021aa9a283200bc0170016541446490af00421e3c4f24021802e002ca8288c9053e1fea00bc017000e2a6a00bc00b0e7604b41c583830cd602843d28021244a11ac2bf82dc801b00342f584f7000e2ae2006c00b2a0a23344438007001a0a1c4d3400d801619c439d868f0ca2189c32e865b08de00bc21e9225025a287c4fa8a9302c240a2003c3830016244c2e888cd013a221c508800d002e0e4c00384b913ea1a3c21e865d005d001e00583830ba2027400b832d0726001c1ca8913119621dc466888700221cec377802b0bd60e3432782df02be030a015c383055246ec37886ff0e4a1a3cafa860b2aa1005e0058913119621dc00b86f10649005e005800d0706174404e8a11122623343e88011012e1cec2f584b909ee2b8c03c838d133a40d40138f33015e2f4c05182df02b60c1a006c0110e760c0419980790de20c0c27b400b805600b417a800d0016005c2e88383013a04ac2e8802b005a0bd400683871cfa138c013402b8082017c015846f002e0e0c02e8077244a0a4a020c05f002e010c0178041003e0aac54e94d5195e055c57388fd1579010e02f802b08de005c21a807707ca00cc912804280bf2ab4015847714e5016e1c18ae28057072c0158011155a06ac4d5864f050e138c003402b80b60f9403b805b0056038c54e8017005e0104895865d084649ec0ab8e4510b6208422183bd195e2af202dc05b00bb0044020405b802e00ac019c71d01c6025c03b805f093627cc0858ae48057005c015802f0066010c215805e808700bc00b81cb00ee0e0c30586ef052601a42b1805a806700ac01780170396031c019956b259248f42b185908067374c6f98263071500ae5468017086a) (ReplayFast.packedGroup 6 0x4e9400e40098032002200ec0671ebd0066008802b009609ec0054009a11600240158e152a6e39e2004c0070016009401b8013008601c4004922500450026005800700260064012908b006e0044021807106220b6400481410042007402f4009813e002c00980f9002e048c1f484d301c600e43168baf15fa2fe45b08c09017a1c8c4af80088087002c00380170326090416d8249000e0b6c00c80210282007402f87370a7a042201bc00b000e163c1208590804b001c0058013004a051c28d828e804b004c0a392ab28be407200cc2bb2a5d004e0058019006e004c15d90e5035a009201bc00b003200dc02185810375010e0058037003201244bf4037800e002c00c801700ae00dc003800b002e015c00c804304f6566a021c00b000e005c02b806702d6011200cc2bb00264ba405a40138086004c15d9313258e02dc05a818900320eca021cea30027004c012c02b2b35004e00580130086160c0158fa28027002c00381ad004a160422d80131b1a088403e4043800e010c00b852f00e605dc4934073800e05bc0bf826a8087002c00381af035a0084008803100ce0c82012c00b000e005c01280430b02160c02b40438016001c00b8025002636340ba817301b2162c2b840259242566c66a802506ca019a010c0110016027c00382bb1b660d1403980211e52005c79884051e5a01ec79985831caa032c02184350142120c62188330f121fc2021c00700160aec1a28db300e63ccc011804280fb05cc0b7407b80e60aec6d980c88043002c15d8db3068a0044010857f00d23cca010c07b05760d146d9807f00fa00440be8007001600540ef91ad0042366a03fc00b0b02162c7aa407d800e002c03d81df057636cc1a2807d0afe46b42258f331cbe0b3a03ec07b00fa001c00581df235a07aa03ec00b002a011203dc07300160aec6d9834500f6162c799407b857636cc1a2807b074e363a03dc00b0afe01ec3f282bb068a40740df407b857636cc1d74077800e006c005401da6ae002a00bc003001601dc00e80e305762a6c0088a25002e404203bc5eb0006392445888c52566000a013c5ed0035007600e85eb0006297433e82e315150076003800b0576134c01380770036017c00e859308321644a3c9164803b002c00384d300ee006c02f8027057606b40d79457003a3d549a583371f9a145c5374079800e027400540778016001c0f0802709a6480c912805f019d009e013805d800e002c00d8044804f002c00382d50bd60aec00180450e12117c11680e10e82232c4648877201e0d6401340598de21be44ec4055858635e2016c02d0dde0162029c26f06f22732025c0671f4d011600880438052010c50b89b5144a04ec19b804500a2012c0174051a41e000a025c00703c2000c9018a0d0c9219f42ef8e7f11a217ac40795a5085101160218975000e0a141bb804300ce01140f095e9014228343b9858307f10116001867f008601440174043800600a402189d9139a1bfc02281610e824a3c464900f12de1b143954045800600a402e804380064c3c1bc800320222a6a014c007000600a454d86ff0706011c008896905521bbc57184751526010c39e88cd119621e441f8877040229dc016805909d62a5c8de809a8087000c33e8a60808310948324029808e00a201fc0030b46148a016c007070601ac1484029812e00a4155837f001e23248579281005a055c93b80df006e01f493040379242160c6c6402da50216ac0ab807e8053000c25194c1144a414c506400f89e2000e0018085009601540408083000b001c0494003801e00b4029800511c615a4001400580a6010c2508037000a01dc014803f0096021c1ae4029800e1c6c14d800500ee165c01685690082014c02184a1001e00bc02580870e0621040238063005241140224005800e00b42b4804100a6001402180370096021c3788079007e13742308029008a0234140806305321a0424c40798e66128433c87b30bd60a6427b802880a7014c016400f805a003c029c0e30015003e003802d001e48342f68078801f001c01684ad010e010c25984b50dba127c36b804b050600dc007803f0cf20d742f580770b82139c0ec800708d617d42fc8078801f001c141829b00a607dc00785a8805b012c01a802d0022010403d808f005e1bc4251957501122164154883f103901ee01b8891087a00a2016c09f11c602040168043006a01dc03d80a3005e0244052801100810296003816115d20e0c03581c904d502460038077006a020404f88e300f6028c01783bd0cbe0aa42cb8091097e4ad40e4881f150201d40208037054e0112051c0070939027e2b2800a8117001c0f08283015202849a4402d800e00b447184d3000a022c04ec05f0911022e269808700961c0c01a802f011e448c03b8037000e154c44c803f07a20a6c1be84bc805b15940164051944a570c50b40478016014400883830116026c0238ae300a2001c045809b0022011c15484750812197c37a809d09d20e0c377800508b6153c1de8a9b0dfe027c961898e813f0a6c1c188cb159e20fc43b85eb04ba10a453b84eb051d02760458051000e026c00284750812153c0cd8a9a81370044003802f03c202646ae80670b12160c0b98b8a8117001c045802f087a1272045c08b035a001c0d7803100a213a402884350022153c023808f1536))) (q (ReplayFast.packedGroup 5 0x527c79985eb09de117200ac00b002201140028969008e00fa008c00100160024017800d001e2324857801100662732008c001002a1e3c00889b4802b00cc00540138002002c0038003008a00344ec8a9b003e128c04b804101260aac1bf8157045100260058001008a0034036800f119a21e44108013139a002400289688013000400389cd00120a141c1804700d6464c0168a9306c213da009d1b9001d00360058007002600d40e98741119621240228a77153601e4285802f001a178c54b804d14c1004e005800303a6011403c9201005d00260058001003200bc00a80130a3a000c0e9800900b6005a00cc00b002a06b404c800b00020054022808b0bd6000c009851d13b2272c4e3876d1e8d00560058013002a15e491280768027002c0038013008a005400d857f2449004e0058001000e004c4ec80030dfe06b4213802f0036005e4e389cd0cfa5652009c00b001206b4086834102aa046c1548cbd086e2b8c03780130052017c2c84013800e002c00d85f9096207840a4817d1b42406a004c0070016009c003800b000606b40048013005201d42138969005e148c8dc90c080270004009400980020024009c0110b9100260058009007600a2004c00b035a051c0a68153122e01a463a83a51cc5000600580010576018c02280010576018c00480110032004c2a7802e8003002c0008015002e011400c40178042000a000c00b000215fc02e922500890006005800700220a1400b82bb09fa00040d685810afa00c402b80a905024394336801d004a0184032809505321262000c0010005006605080188003000400c80218042002403b86188003001c0058285002e002405093130046009414d80e5048e095430c80e3000200ac2204025802228944d38c711585008e0508021800e002c37f802f00221d0446588c9201e008400d8051142d0086003800b00121bfc397829913ee541c270835b0a5a006c4c7401d80ce030a00cc00b000e005c0f0934908b9004e0298a168013002c0038021002600641858009061e00748d1842d028a116c111820305ea3c047688ebf19ea081405f828c803b001c00c80090576004c0a2834d0446005c2b585f3000e027c00c80090576004c0a2834d04464364010830b061e005c17a9313085a3c047d28f991da23afc20280cd040a1f2441c84810ff2013c7d1401980260aec83980190022019c011801c8033002400c83810016019c7808f2d073239e42c08fa280330064015802380aa3cb200cc007002e0024015856b00420064003802b002e00242148f011e5a3e947cc8e5d1af20e6414d84051a1e096c09b91091da2313c01e8e148033) (q (ReplayFast.packedGroup 1 0x2c0068045001200bc00789c7006600044e38003000a148a007c0010016001c0228009005e003c46490af119621dc0098011002a26cc02c8db3068a) (ReplayFast.packedGroup 0 0x1c00580270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36956 : (runProg 6 (evenMask 217) (s36956,get4 s36956 0) p36956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  intro h15 h31 h32 h42 h47 h62 h64 h78 h86 h87 h96 h103 h106 h110 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36956 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u87 87),(R Z5521 u103 103),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1834 4),(R Z6685 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2689,(R Z7306 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R Z5804 u124 124),Z1182,Z1182⟩,⟨Z2055,Z6896,Z2055,Z2055⟩,⟨(R u53 Z2822 53),Z7462,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4505 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1367 u31 31),(R Z6090 u47 47),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2240,(R Z7015 u64 64),Z2240,Z2240⟩,⟨(R u57 Z3001 57),(R (R Z7656 u31 31) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5264 u87 87) u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6430,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2489,(R Z7155 u47 47),Z2489,Z2489⟩,⟨Z3355,(R (R Z7765 u64 64) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z5579 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z6730 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),(R Z7387 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3831,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u57 Z1250 57),Z5839,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6924,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2896,(R Z7480 u47 47),Z2896,Z2896⟩⟩,⟨⟨(R Z540 u79 79),Z4624,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1388,Z6162,Z1388,Z1388⟩,⟨(R Z2290 u106 106),Z7037,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3068,Z7692,Z3068,Z3068⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5304 u87 87) u124 124),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6497 u31 31),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7195,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R (R Z7790 u31 31) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5691 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1942,(R Z6828 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z7421,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,Z5865,Z1299,Z1299⟩,⟨(R u42 Z2147 42),Z6960,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2918 57),(R (R Z7538 u31 31) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4684 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1423,Z6262,Z1423,Z1423⟩,⟨(R Z2342 u110 110),Z7076,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7719 u110 110),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5366 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,Z6562,Z1739,Z1739⟩,⟨Z2608,(R Z7245 u47 47),Z2608,Z2608⟩,⟨Z3498,(R Z7817 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3749,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1122 86),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1981,(R Z6871 u47 47),Z1981,Z1981⟩,⟨(R u117 Z2780 117),(R Z7441 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4282,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,Z6030,Z1329,Z1329⟩,⟨Z2220,(R Z6989 u47 47),Z2220,Z2220⟩,⟨(R u121 Z2939 121),(R Z7634 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1473 u31 31),(R Z6336 u110 110),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7124 u110 110),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R Z7738 u31 31) u47 47),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨Z905,(R (R Z5452 u62 62) u126 126),Z905,Z905⟩,⟨Z1789,(R Z6626 u64 64),Z1789,Z1789⟩,⟨Z2660,(R Z7279 u110 110),Z2660,Z2660⟩,⟨Z3564,(R Z7842 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R Z5535 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z6696 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2696,(R Z7342 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1200 32),(R (R Z5812 u62 62) u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2070,Z6902,Z2070,Z2070⟩,⟨Z2859,Z7466,Z2859,Z2859⟩⟩,⟨⟨(R Z461 u14 14),(R Z4525 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1372,Z6102,Z1372,Z1372⟩,⟨(R u42 Z2244 42),(R Z7023 u110 110),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u57 Z3011 57),(R Z7664 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5282 u87 87) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6450,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2499,(R (R Z7169 u64 64) u110 110),Z2499,Z2499⟩,⟨Z3373,(R Z7771 u31 31),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5586 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z6747 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R (R Z7392 u47 47) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3839,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1265 121),(R (R Z5848 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R Z6929 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,(R (R Z7485 u64 64) u110 110),Z2901,Z2901⟩⟩,⟨⟨(R Z545 u79 79),Z4652,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1392,Z6190,Z1392,Z1392⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7049 u110 110),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3075 u64 64),(R Z7699 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5311 u87 87) u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1692 65),Z6513,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,(R Z7201 u64 64),Z2573,Z2573⟩,⟨Z3430,(R (R Z7794 u31 31) u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1107 86),(R (R Z5696 u62 62) u126 126),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1951,(R Z6836 u47 47),Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z7426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1309,(R (R Z5871 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u42 Z2155 42),Z6965,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u57 Z2926 57),(R Z7577 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4688 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1444 u124 124),(R Z6290 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2347,(R Z7081 u64 64),Z2347,Z2347⟩,⟨Z3244,(R Z7724 u47 47),Z3244,Z3244⟩⟩,⟨⟨Z864,(R Z5387 u124 124),Z864,Z864⟩,⟨Z1761,(R Z6577 u31 31),Z1761,Z1761⟩,⟨Z2613,(R Z7254 u47 47),Z2613,Z2613⟩,⟨Z3506,(R Z7826 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3760,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1126 86),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2001 u47 47),Z6876,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7447,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4361 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,Z6050,Z1335,Z1335⟩,⟨Z2225,(R Z6998 u47 47),Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z7640 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4730 u62 62) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1485,(R Z6346 u64 64),Z1485,Z1485⟩,⟨Z2467,Z7129,Z2467,Z2467⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z7747 u64 64),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩,⟨⟨Z922,(R Z5478 u124 124),Z922,Z922⟩,⟨(R Z1813 u103 103),(R Z6642 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2665,(R Z7284 u47 47),Z2665,Z2665⟩,⟨Z3575,(R Z7848 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z5556 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z6710 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2705,(R Z7361 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z228,Z3808,Z228,Z228⟩,⟨(R u86 Z1224 86),Z5823,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2076,Z6909,Z2076,Z2076⟩,⟨(R Z2883 u64 64),(R Z7471 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,(R Z4552 u103 103),Z493,Z493⟩,⟨Z1376,Z6122,Z1376,Z1376⟩,⟨(R u42 Z2253 42),(R Z7028 u47 47),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3015 57),(R Z7679 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5292 u87 87),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6470,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R Z2503 u110 110),Z7180,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3380,(R (R Z7778 u31 31) u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),Z5675,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),(R Z6775 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z7398,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3858,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1274 121),(R (R Z5855 u62 62) u126 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6938,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2905,Z7502,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4665 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,Z6214,Z1398,Z1398⟩,⟨(R Z2318 u47 47),Z7060,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7703 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5320,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1703 65),Z6526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z7228,Z2584,Z2584⟩,⟨Z3465,Z7801,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1114 86),(R Z5702 u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1963,(R (R Z6855 u31 31) u64 64),Z1963,Z1963⟩,⟨(R u117 Z2749 117),(R Z7433 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1314,Z5970,Z1314,Z1314⟩,⟨(R u42 Z2161 42),Z6972,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2930 121),(R (R Z7601 u31 31) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4704 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1452,Z6306,Z1452,Z1452⟩,⟨(R u42 Z2359 42),Z7108,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3256,(R (R Z7729 u64 64) u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u86 Z891 86),(R (R Z5401 u62 62) u126 126),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1765,(R (R Z6597 u31 31) u64 64),Z1765,Z1765⟩,⟨Z2635,(R (R Z7262 u31 31) u47 47),Z2635,Z2635⟩,⟨Z3540,(R Z7833 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3764,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R (R Z5751 u103 103) u124 124),Z1135,Z1135⟩,⟨Z2032,(R (R Z6880 u64 64) u110 110),Z2032,Z2032⟩,⟨(R u53 Z2808 53),(R Z7452 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4414 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z6065 u31 31),Z1339,Z1339⟩,⟨Z2232,(R Z7003 u31 31),Z2232,Z2232⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7645,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5220 u62 62) u87 87) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1497,Z6382,Z1497,Z1497⟩,⟨(R Z2476 u47 47),(R Z7136 u64 64),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3325,(R Z7755 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z942,Z5494,Z942,Z942⟩,⟨(R Z1817 u103 103),(R Z6662 u47 47),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,(R Z7290 u47 47),Z2671,Z2671⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5567,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z6725,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u124 124),(R (R Z7369 u31 31) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3827,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1242 57),(R (R Z5833 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u103 103),(R Z6914 u47 47),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2891,(R Z7475 u110 110),Z2891,Z2891⟩⟩,⟨⟨Z517,Z4608,Z517,Z517⟩,⟨Z1384,Z6142,Z1384,Z1384⟩,⟨Z2267,(R (R Z7033 u64 64) u110 110),Z2267,Z2267⟩,⟨(R u121 Z3039 121),(R (R Z7686 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5299 u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1623 32),Z6486,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7187 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R Z7783 u31 31) u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5682,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1935,(R Z6790 u47 47),Z1935,Z1935⟩,⟨(R u53 Z2736 53),(R Z7414 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2137 42),(R Z6943 u47 47),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2909,(R Z7527 u110 110),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z561 4),Z4672,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1412 32),(R Z6230 u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2332,Z7071,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7711 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z5356,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u42 Z1720 42),(R Z6534 u31 31),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2601,(R Z7237 u64 64),Z2601,Z2601⟩,⟨Z3491,(R Z7811 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1118 86),(R Z5721 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1973,Z6864,Z1973,Z1973⟩,⟨Z2753,Z7437,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4247 u62 62) u87 87) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,Z6006,Z1325,Z1325⟩,⟨(R Z2212 u47 47),(R Z6981 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2934 121),(R (R Z7627 u47 47) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4714 u62 62) u126 126),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1469 u31 31),Z6322,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2433,Z7118,Z2433,Z2433⟩,⟨Z3260,(R Z7733 u31 31),Z3260,Z3260⟩⟩,⟨⟨(R u86 Z897 86),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1777,Z6610,Z1777,Z1777⟩,⟨Z2648,(R Z7269 u47 47),Z2648,Z2648⟩,⟨Z3550,(R (R Z7837 u47 47) u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3780,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1152,Z5797,Z1152,Z1152⟩,⟨Z2040,Z6885,Z2040,Z2040⟩,⟨(R u53 Z2818 53),(R (R Z7457 u31 31) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,Z6082,Z1349,Z1349⟩,⟨Z2236,(R (R Z7008 u31 31) u64 64),Z2236,Z2236⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7649 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5251 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1501 32),Z6406,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2485,(R (R Z7141 u31 31) u110 110),Z2485,Z2485⟩,⟨Z3341,(R Z7760 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5501 u62 62) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1827 4),(R Z6676 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z7299,Z2679,Z2679⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5525,Z970,Z970⟩,⟨(R u4 Z1836 4),(R Z6686 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2691,(R Z7331 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1187 32),(R (R Z5805 u62 62) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2056,(R Z6897 u110 110),Z2056,Z2056⟩,⟨(R u117 Z2833 117),Z7463,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,(R (R Z4506 u62 62) u126 126),Z436,Z436⟩,⟨Z1368,Z6094,Z1368,Z1368⟩,⟨Z2241,(R Z7018 u110 110),Z2241,Z2241⟩,⟨(R u57 Z3002 57),(R (R Z7657 u31 31) u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6434 u110 110),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2490,(R Z7160 u47 47),Z2490,Z2490⟩,⟨Z3357,(R Z7766 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z5582 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6734,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2723 53),(R Z7388 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z281,Z3833,Z281,Z281⟩,⟨(R u57 Z1253 57),(R (R Z5841 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6926,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2897,Z7481,Z2897,Z2897⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4642 u62 62) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1389,(R Z6166 u64 64),Z1389,Z1389⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7044 u31 31),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3072,(R Z7693 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R Z5305 u62 62) u87 87) u126 126),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1659,(R Z6498 u31 31),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7196,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,(R (R (R Z7791 u31 31) u47 47) u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1103 86),Z5693,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1945,(R Z6830 u31 31),Z1945,Z1945⟩,⟨(R u117 Z2741 117),(R Z7422 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3875,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1300,Z1300⟩,⟨(R u42 Z2149 42),(R Z6962 u31 31),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2920 57),(R Z7556 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4685 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1441 u96 96),Z6270,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2344 u110 110),Z7077,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7720 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5369 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,(R Z6566 u64 64),Z1741,Z1741⟩,⟨Z2609,(R Z7247 u64 64),Z2609,Z2609⟩,⟨Z3500,Z7818,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1123 86),(R Z5734 u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1984,Z6872,Z1984,Z1984⟩,⟨(R u117 Z2782 117),Z7442,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z384,(R Z4303 u124 124),Z384,Z384⟩,⟨Z1330,Z6034,Z1330,Z1330⟩,⟨Z2221,(R Z6991 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2940 121),Z7637,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4723 u62 62) u124 124) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1474,(R Z6338 u47 47),Z1474,Z1474⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7125 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R Z7740 u31 31) u64 64),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z5461 u103 103) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1790,Z6630,Z1790,Z1790⟩,⟨Z2661,(R Z7280 u47 47),Z2661,Z2661⟩,⟨Z3566,(R (R Z7843 u47 47) u110 110),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5538 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,(R Z7344 u31 31),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1202 32),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2071,Z6904,Z2071,Z2071⟩,⟨Z2878,Z7468,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z472 78),(R Z4528 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,Z6110,Z1373,Z1373⟩,⟨(R u42 Z2245 42),(R Z7024 u47 47),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3012 57),(R Z7666 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z5283 u62 62) u87 87) u126 126),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6454,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2500,(R (R Z7171 u47 47) u64 64),Z2500,Z2500⟩,⟨Z3375,(R (R Z7772 u31 31) u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5658 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R Z6760 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2727 53),(R (R Z7394 u64 64) u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z296 15),Z3840,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u121 Z1268 121),(R (R (R Z5850 u62 62) u124 124) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),(R Z6931 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2902,(R Z7486 u47 47),Z2902,Z2902⟩⟩,⟨⟨Z546,Z4656,Z546,Z546⟩,⟨Z1393,Z6202,Z1393,Z1393⟩,⟨Z2295,(R Z7050 u47 47),Z2295,Z2295⟩,⟨Z3076,(R Z7700 u31 31),Z3076,Z3076⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1694 65),Z6514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z7216,Z2576,Z2576⟩,⟨Z3460,(R (R (R Z7795 u31 31) u47 47) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3721,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1108 86),Z5698,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1954,(R Z6838 u64 64),Z1954,Z1954⟩,⟨(R u117 Z2745 117),Z7429,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1310,Z1310⟩,⟨(R u42 Z2157 42),Z6966,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2927 57),Z7583,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4696,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6294,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u42 Z2349 42),(R Z7086 u31 31),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3246,Z7725,Z3246,Z3246⟩⟩,⟨⟨Z879,(R (R Z5388 u62 62) u126 126),Z879,Z879⟩,⟨(R Z1762 u106 106),(R Z6581 u31 31),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2619,(R Z7256 u64 64),Z2619,Z2619⟩,⟨Z3536,(R (R Z7827 u47 47) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3761,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1127 86),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2002 u47 47),(R Z6877 u64 64),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7448,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4363 u62 62) u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1336,Z6052,Z1336,Z1336⟩,⟨Z2226,(R Z7000 u64 64),Z2226,Z2226⟩,⟨(R u121 Z2945 121),(R Z7642 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4731 u62 62) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1487,Z6350,Z1487,Z1487⟩,⟨Z2469,Z7132,Z2469,Z2469⟩,⟨Z3317,(R Z7751 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z935,(R (R Z5479 u62 62) u126 126),Z935,Z935⟩,⟨(R Z1814 u103 103),Z6646,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,(R Z7286 u64 64),Z2666,Z2666⟩,⟨Z3577,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z5557 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6716,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2713 u124 124),(R Z7365 u31 31),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3809,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5826 u62 62) u126 126),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2077 u103 103),Z6910,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2884 u64 64),Z7472,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4599,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1377,Z6126,Z1377,Z1377⟩,⟨(R u42 Z2254 42),(R Z7030 u64 64),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3036 121),(R Z7681 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z5294 u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1617 32),Z6474,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2504 u110 110),Z7182,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3382,(R (R Z7779 u31 31) u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5677 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1919 u103 103),Z6782,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2732 53),Z7409,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3859,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1276 121),Z5856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2906,(R Z7511 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4666 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1401 32),(R Z6218 u110 110),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2319 u47 47),Z7063,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7704 u31 31) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z811,(R (R Z5325 u62 62) u126 126),Z811,Z811⟩,⟨Z1706,(R Z6529 u64 64),Z1706,Z1706⟩,⟨Z2585,(R Z7229 u31 31),Z2585,Z2585⟩,⟨Z3467,(R Z7805 u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1115 86),(R (R Z5703 u62 62) u126 126),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1966,(R Z6860 u47 47),Z1966,Z1966⟩,⟨(R u117 Z2750 117),Z7434,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3966 u62 62) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,Z5982,Z1315,Z1315⟩,⟨Z2189,(R Z6973 u31 31),Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R (R Z7604 u31 31) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4706,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1453,Z6310,Z1453,Z1453⟩,⟨(R (R Z2372 u14 14) u62 62),(R Z7109 u31 31),(R (R Z2372 u14 14) u62 62),(R (R Z2372 u14 14) u62 62)⟩,⟨Z3257,(R Z7730 u47 47),Z3257,Z3257⟩⟩,⟨⟨Z892,(R (R Z5406 u62 62) u126 126),Z892,Z892⟩,⟨Z1770,(R (R Z6600 u31 31) u64 64),Z1770,Z1770⟩,⟨Z2639,(R (R Z7264 u31 31) u64 64),Z2639,Z2639⟩,⟨Z3542,(R Z7834 u47 47),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3775,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1136,(R (R (R Z5752 u62 62) u103 103) u126 126),Z1136,Z1136⟩,⟨Z2033,(R (R Z6882 u47 47) u64 64),Z2033,Z2033⟩,⟨(R u53 Z2809 53),(R Z7454 u31 31),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4416 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z6070,Z1340,Z1340⟩,⟨Z2233,(R Z7004 u31 31),Z2233,Z2233⟩,⟨(R u57 Z2950 57),Z7646,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z5228 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1498,(R Z6386 u110 110),Z1498,Z1498⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7137 u31 31),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3331,Z7757,Z3331,Z3331⟩⟩,⟨⟨Z945,(R Z5496 u124 124),Z945,Z945⟩,⟨Z1818,Z6666,Z1818,Z1818⟩,⟨Z2674,(R (R Z7291 u47 47) u64 64),Z2674,Z2674⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5568,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6726,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2717 u124 124),Z7372,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3828,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u57 Z1244 57),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2081 u103 103),(R Z6916 u64 64),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2893,(R Z7476 u47 47),Z2893,Z2893⟩⟩,⟨⟨Z522,(R (R Z4613 u62 62) u126 126),Z522,Z522⟩,⟨Z1385,Z6150,Z1385,Z1385⟩,⟨Z2273,(R Z7034 u47 47),Z2273,Z2273⟩,⟨(R u121 Z3040 121),(R Z7687 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u15 Z726 15) u31 31),(R (R Z5300 u87 87) u124 124),(R (R u15 Z726 15) u31 31),(R (R u15 Z726 15) u31 31)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6490 u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7190,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R (R Z7786 u31 31) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5683,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1937,(R Z6792 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z7418,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3863,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5861 u124 124),Z1288,Z1288⟩,⟨(R u42 Z2138 42),(R Z6945 u64 64),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2910,(R Z7528 u47 47),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z563 4),Z4676,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1413 32),Z6234,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2334,(R Z7073 u31 31),Z2334,Z2334⟩,⟨Z3211,(R Z7715 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z825 1),Z5358,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u42 Z1726 42),Z6538,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2602,(R Z7239 u31 31),Z2602,Z2602⟩,⟨Z3493,(R (R Z7812 u47 47) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1119 86),(R (R Z5722 u103 103) u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1974 u110 110),(R Z6868 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2754 53),Z7438,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4248 u62 62) u87 87) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,Z6010,Z1326,Z1326⟩,⟨(R Z2215 u47 47),(R Z6983 u31 31),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2936 121),(R (R Z7629 u64 64) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4715 u62 62) u126 126),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1470 u31 31),Z6326,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2439,(R Z7119 u31 31),Z2439,Z2439⟩,⟨Z3261,(R Z7735 u31 31),Z3261,Z3261⟩⟩,⟨⟨Z899,(R (R Z5417 u62 62) u126 126),Z899,Z899⟩,⟨Z1782,(R Z6614 u110 110),Z1782,Z1782⟩,⟨Z2649,Z7272,Z2649,Z2649⟩,⟨Z3553,(R Z7838 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3782,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1153 u31 31),Z5798,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2044,Z6886,Z2044,Z2044⟩,⟨(R u53 Z2819 53),(R (R Z7458 u31 31) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4492,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u31 31),(R Z6086 u110 110),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2237,Z7011,Z2237,Z2237⟩,⟨(R u121 Z2981 121),Z7650,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z5254 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u62 62),(R Z6414 u31 31),(R (R (R Z1525 u14 14) u22 22) u62 62),(R (R (R Z1525 u14 14) u22 22) u62 62)⟩,⟨Z2486,(R (R Z7142 u31 31) u47 47),Z2486,Z2486⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5504 u62 62) u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1828 4),(R Z6677 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,Z7301,Z2680,Z2680⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z5528,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z6690 u47 47) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2692,Z7333,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z212 65),Z3791,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1190 32),Z5807,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2067,(R Z6898 u47 47),Z2067,Z2067⟩,⟨(R u117 Z2834 117),(R Z7464 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,(R (R Z4508 u62 62) u126 126),Z440,Z440⟩,⟨Z1369,(R Z6098 u64 64),Z1369,Z1369⟩,⟨Z2242,(R Z7019 u47 47),Z2242,Z2242⟩,⟨(R u57 Z3003 57),(R (R Z7659 u31 31) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R (R Z5266 u62 62) u87 87) u103 103) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1592,Z6442,Z1592,Z1592⟩,⟨Z2497,(R Z7162 u64 64),Z2497,Z2497⟩,⟨Z3359,(R (R Z7767 u47 47) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z6740,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),(R Z7389 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3835,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1254 57),Z5843,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6927,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2899,(R Z7482 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z543,(R (R Z4644 u62 62) u126 126),Z543,Z543⟩,⟨Z1390,Z6174,Z1390,Z1390⟩,⟨(R (R Z2292 u106 106) u124 124),Z7045,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3073 u64 64),(R Z7694 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z758,(R (R (R Z5308 u62 62) u87 87) u126 126),Z758,Z758⟩,⟨(R u1 Z1663 1),Z6502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7198 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R (R Z7792 u31 31) u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3716,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1104 86),Z5694,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1947,Z6834,Z1947,Z1947⟩,⟨(R u117 Z2742 117),Z7424,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R (R Z5868 u62 62) u126 126),Z1302,Z1302⟩,⟨(R u42 Z2151 42),Z6963,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2921 57),(R Z7566 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4686 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6274,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2345 u110 110),(R Z7078 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7722 u64 64),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5370 u103 103) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z6568 u64 64),Z1744,Z1744⟩,⟨Z2610,(R Z7248 u31 31),Z2610,Z2610⟩,⟨Z3501,(R Z7822 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3758,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1124 86),(R (R (R Z5736 u62 62) u103 103) u126 126),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1998 u47 47),(R Z6873 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7443 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z387,(R (R Z4306 u62 62) u126 126),Z387,Z387⟩,⟨Z1331,Z6042,Z1331,Z1331⟩,⟨Z2222,(R Z6992 u31 31),Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z7638,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1476,(R Z6340 u47 47),Z1476,Z1476⟩,⟨Z2454,(R Z7127 u64 64),Z2454,Z2454⟩,⟨(R (R Z3314 u96 96) u126 126),Z7743,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨Z914,(R (R (R Z5462 u62 62) u103 103) u126 126),Z914,Z914⟩,⟨Z1799,Z6634,Z1799,Z1799⟩,⟨Z2662,(R Z7282 u64 64),Z2662,Z2662⟩,⟨Z3572,(R (R Z7845 u64 64) u110 110),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z6702 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,(R Z7350 u47 47),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z219 65),Z3805,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1205 u22 22),(R (R Z5816 u62 62) u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2072,Z6906,Z2072,Z2072⟩,⟨(R Z2880 u64 64),Z7469,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1374,Z6114,Z1374,Z1374⟩,⟨(R u42 Z2246 42),(R Z7026 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3013 57),(R Z7672 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5288 u87 87),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6456,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2501 u110 110),(R Z7172 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3376,(R (R Z7773 u31 31) u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z5660 u103 103) u124 124),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z6761 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3841,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),(R (R Z5852 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6935,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2903,(R (R Z7487 u47 47) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z548 4),Z4658,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z6206,Z1394,Z1394⟩,⟨Z2302,(R Z7052 u64 64),Z2302,Z2302⟩,⟨(R Z3078 u64 64),(R (R Z7701 u31 31) u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z5316 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1698 65),(R Z6518 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z7221,Z2581,Z2581⟩,⟨Z3462,(R (R Z7796 u31 31) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1110 86),(R Z5699 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1957,(R Z6847 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2747 117),(R Z7430 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3884,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,Z5954,Z1311,Z1311⟩,⟨(R u42 Z2159 42),(R Z6967 u110 110),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z2928 57),(R Z7587 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4700 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6298,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2350,(R Z7091 u110 110),Z2350,Z2350⟩,⟨Z3247,(R Z7726 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5395 u62 62) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1763 u106 106),(R (R Z6590 u31 31) u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,(R Z7260 u31 31),Z2623,Z2623⟩,⟨Z3538,(R (R Z7831 u47 47) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1128 86),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2003 u47 47),(R (R Z6878 u47 47) u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2806,(R Z7449 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4364 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z6054,Z1337,Z1337⟩,⟨Z2228,(R Z7001 u31 31),Z2228,Z2228⟩,⟨Z2946,(R Z7643 u31 31),Z2946,Z2946⟩⟩,⟨⟨Z644,(R (R Z4732 u62 62) u126 126),Z644,Z644⟩,⟨Z1495,Z6370,Z1495,Z1495⟩,⟨Z2472,(R Z7133 u110 110),Z2472,Z2472⟩,⟨Z3319,(R Z7753 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z938,(R (R Z5486 u62 62) u126 126),Z938,Z938⟩,⟨Z1815,Z6654,Z1815,Z1815⟩,⟨Z2667,(R (R Z7287 u47 47) u110 110),Z2667,Z2667⟩,⟨Z3578,(R (R Z7851 u64 64) u110 110),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z5559,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6719,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2714 u124 124),(R (R Z7366 u31 31) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3823,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,Z5828,Z1235,Z1235⟩,⟨(R Z2078 u103 103),Z6911,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2885 u64 64),(R Z7473 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z4600,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1379,(R Z6133 u31 31),Z1379,Z1379⟩,⟨(R u42 Z2256 42),(R (R Z7031 u47 47) u110 110),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z3037 121),(R (R Z7682 u47 47) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1618 32),(R Z6478 u110 110),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2506 u110 110),(R Z7184 u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3412,(R (R Z7781 u31 31) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5678 u62 62) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,⟨(R u53 Z2734 53),Z7411,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3860,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1277 121),(R (R Z5858 u62 62) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6941,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2907,Z7517,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4667 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1406 32),(R Z6222 u47 47),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2320,(R Z7064 u110 110),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7707,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5338 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z6530 u64 64),Z1712,Z1712⟩,⟨Z2598,(R Z7234 u110 110),Z2598,Z2598⟩,⟨Z3488,(R Z7807 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1116 86),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1971 u110 110),(R Z6862 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2751 117),(R Z7435 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4245 u62 62) u87 87) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,Z5986,Z1316,Z1316⟩,⟨Z2198,(R Z6978 u110 110),Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R Z7624 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z595,Z4708,Z595,Z595⟩,⟨Z1455,(R Z6314 u31 31),Z1455,Z1455⟩,⟨Z2428,Z7112,Z2428,Z2428⟩,⟨Z3258,(R (R Z7731 u47 47) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z894,(R (R Z5410 u62 62) u126 126),Z894,Z894⟩,⟨Z1773,Z6602,Z1773,Z1773⟩,⟨Z2645,Z7267,Z2645,Z2645⟩,⟨Z3543,Z7835,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z175,Z3776,Z175,Z175⟩,⟨(R Z1150 u31 31),Z5792,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2034,(R Z6883 u64 64),Z2034,Z2034⟩,⟨(R u53 Z2810 53),(R Z7455 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4472 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6074,Z1341,Z1341⟩,⟨Z2234,(R (R Z7005 u31 31) u110 110),Z2234,Z2234⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7647,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1499,(R Z6390 u47 47),Z1499,Z1499⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7139 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3337,(R Z7758 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z952,(R (R Z5497 u62 62) u126 126),Z952,Z952⟩,⟨(R u4 Z1822 4),(R Z6670 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R Z7292 u64 64),Z2675,Z2675⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z5570 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,(R Z6727 u110 110),Z1865,Z1865⟩,⟨(R Z2718 u124 124),(R Z7373 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3829,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1245 57),(R (R Z5837 u62 62) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2082,Z6917,Z2082,Z2082⟩,⟨Z2894,(R Z7478 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z529,(R (R Z4614 u62 62) u126 126),Z529,Z529⟩,⟨Z1386,(R Z6154 u110 110),Z1386,Z1386⟩,⟨Z2275,(R (R Z7035 u47 47) u64 64),Z2275,Z2275⟩,⟨(R u121 Z3041 121),(R Z7688 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R Z5301 u62 62) u87 87) u126 126),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z6492 u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7193 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,(R (R Z7787 u31 31) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5684 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1938,Z6812,Z1938,Z1938⟩,⟨(R u117 Z2738 117),(R Z7419 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3864,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1291,(R (R Z5862 u62 62) u126 126),Z1291,Z1291⟩,⟨(R u42 Z2140 42),Z6953,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2911,(R Z7530 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z564 4),Z4680,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1418,Z6245,Z1418,Z1418⟩,⟨Z2336,Z7074,Z2336,Z2336⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7717 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z5359,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1729 42),Z6550,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2606,Z7241,Z2606,Z2606⟩,⟨Z3495,(R (R Z7814 u64 64) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1120 86),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z1975 u110 110),Z6869,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2756 53),Z7439,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4252 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1327,(R Z6014 u110 110),Z1327,Z1327⟩,⟨Z2216,Z6985,Z2216,Z2216⟩,⟨(R u121 Z2937 121),(R (R Z7631 u47 47) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4716 u62 62) u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1471 u31 31),Z6330,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7120,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3263,(R Z7736 u31 31),Z3263,Z3263⟩⟩,⟨⟨(R u86 Z901 86),Z5424,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1787,(R Z6618 u47 47),Z1787,Z1787⟩,⟨Z2658,(R Z7274 u110 110),Z2658,Z2658⟩,⟨Z3559,(R (R Z7839 u64 64) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3784,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1154 u31 31),(R (R Z5800 u62 62) u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2052,(R Z6892 u31 31),Z2052,Z2052⟩,⟨(R u53 Z2820 53),(R (R Z7460 u31 31) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4496,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u31 31),(R Z6088 u110 110),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2238,(R Z7012 u110 110),Z2238,Z2238⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7651 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5256 u62 62) u87 87) u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 Z1531 86),Z6418,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2487,(R (R Z7144 u31 31) u64 64),Z2487,Z2487⟩,⟨Z3352,(R (R Z7763 u47 47) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z967,(R (R (R Z5506 u62 62) u124 124) u126 126),Z967,Z967⟩,⟨(R u4 Z1831 4),(R Z6678 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R Z7303 u110 110),Z2681,Z2681⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z5530 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z6694 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R Z7334 u31 31),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1191 32),(R (R Z5809 u62 62) u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2068,(R Z6900 u64 64),Z2068,Z2068⟩,⟨(R u117 Z2843 117),(R Z7465 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4524 u103 103),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1370,(R Z6100 u64 64),Z1370,Z1370⟩,⟨(R u42 Z2243 42),(R Z7021 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3010 57),(R Z7663 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z5278 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6446 u64 64),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2498,(R Z7166 u64 64),Z2498,Z2498⟩,⟨Z3372,(R Z7768 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5585 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),(R Z6745 u47 47),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),(R Z7391 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3837,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1256,(R (R Z5845 u62 62) u126 126),Z1256,Z1256⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6928 u110 110),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2900,(R (R Z7483 u47 47) u110 110),Z2900,Z2900⟩⟩,⟨⟨(R Z544 u79 79),Z4648,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1391,Z6182,Z1391,Z1391⟩,⟨(R Z2293 u124 124),Z7048,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3074 u64 64),(R Z7696 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R (R Z5310 u62 62) u87 87) u124 124) u126 126),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u65 Z1689 65),Z6510,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7199 u47 47),Z2560,Z2560⟩,⟨Z3428,(R (R (R Z7793 u31 31) u64 64) u110 110),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5695 u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1949,(R Z6835 u110 110),Z1949,Z1949⟩,⟨(R u117 Z2743 117),(R Z7425 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1305,Z1305⟩,⟨(R u42 Z2154 42),Z6964,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2922 57),Z7568,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4687 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6278 u110 110),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),(R Z7079 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3243,(R Z7723 u110 110),Z3243,Z3243⟩⟩,⟨⟨Z859,(R (R (R Z5371 u62 62) u103 103) u126 126),Z859,Z859⟩,⟨(R Z1760 u106 106),(R Z6570 u31 31),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,(R Z7253 u110 110),Z2611,Z2611⟩,⟨Z3505,(R Z7824 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3759,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1125 86),(R Z5739 u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2000,(R Z6875 u47 47),Z2000,Z2000⟩,⟨(R u117 Z2785 117),(R Z7444 u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4308 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1334,Z6046,Z1334,Z1334⟩,⟨Z2224,(R Z6997 u110 110),Z2224,Z2224⟩,⟨(R u121 Z2943 121),(R Z7639 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4729 u62 62) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1479,Z6342,Z1479,Z1479⟩,⟨Z2465,(R Z7128 u31 31),Z2465,Z2465⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7744 u110 110),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z917,Z5474,Z917,Z917⟩,⟨Z1805,(R Z6638 u110 110),Z1805,Z1805⟩,⟨Z2663,(R Z7283 u110 110),Z2663,Z2663⟩,⟨Z3574,(R (R Z7847 u47 47) u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5552,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R (R Z6706 u47 47) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2704,(R Z7352 u64 64),Z2704,Z2704⟩⟩,⟨⟨Z225,Z3806,Z225,Z225⟩,⟨(R u86 Z1221 86),(R (R Z5821 u62 62) u126 126),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2073,(R Z6908 u31 31),Z2073,Z2073⟩,⟨(R Z2881 u64 64),(R Z7470 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4548 u62 62) u103 103) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1375,Z6118,Z1375,Z1375⟩,⟨Z2248,(R Z7027 u110 110),Z2248,Z2248⟩,⟨(R u57 Z3014 57),(R Z7677 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5290 u62 62) u87 87) u126 126),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6462,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R Z2502 u110 110),(R Z7179 u31 31),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3378,(R (R Z7775 u31 31) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3688,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1914 117),(R Z6763 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),(R Z7397 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3854,Z304,Z304⟩,⟨(R u121 Z1271 121),(R Z5854 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z6937 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,(R Z7488 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),Z4660,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1395 32),Z6210,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2316 u47 47),Z7053,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7702 u31 31) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z799 78),Z5318,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1700 65),(R Z6520 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z7226 u64 64),Z2582,Z2582⟩,⟨Z3464,(R Z7800 u47 47),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3724,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1113 86),(R (R Z5700 u62 62) u126 126),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1962,(R (R Z6852 u31 31) u110 110),Z1962,Z1962⟩,⟨(R u117 Z2748 117),(R Z7431 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1312,Z5958,Z1312,Z1312⟩,⟨(R u42 Z2160 42),(R Z6970 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2929 57),(R Z7596 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4701 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z6302,Z1447,Z1447⟩,⟨(R u42 Z2353 42),Z7107,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3255,(R (R Z7727 u47 47) u110 110),Z3255,Z3255⟩⟩,⟨⟨Z888,Z5399,Z888,Z888⟩,⟨(R Z1764 u106 106),(R Z6594 u31 31),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,(R (R Z7261 u31 31) u110 110),Z2634,Z2634⟩,⟨Z3539,(R Z7832 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),Z1132,Z1132⟩,⟨Z2030,(R Z6879 u110 110),Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R Z7450 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4368,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,Z6058,Z1338,Z1338⟩,⟨Z2230,(R Z7002 u31 31),Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z7644,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z645,(R (R (R Z5206 u62 62) u87 87) u126 126),Z645,Z645⟩,⟨Z1496,Z6374,Z1496,Z1496⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7134 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3323,Z7754,Z3323,Z3323⟩⟩,⟨⟨Z941,(R (R Z5492 u62 62) u126 126),Z941,Z941⟩,⟨(R Z1816 u103 103),(R Z6658 u110 110),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2668,(R (R Z7289 u64 64) u110 110),Z2668,Z2668⟩,⟨Z3579,(R (R Z7852 u47 47) u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z5564 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z6722 u31 31),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,(R (R Z7367 u31 31) u47 47),Z2715,Z2715⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3826,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u57 Z1239 57),(R (R Z5830 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u103 103),(R Z6913 u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2890,Z7474,Z2890,Z2890⟩⟩,⟨⟨(R u15 Z512 15),Z4604,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1381,Z6138,Z1381,Z1381⟩,⟨(R u42 Z2258 42),(R Z7032 u110 110),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3038 121),(R (R Z7684 u64 64) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z5298 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1620 32),(R Z6480 u110 110),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7185 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7782 u31 31),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨(R u53 Z1043 53),Z5681,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1926,Z6788,Z1926,Z1926⟩,⟨(R u53 Z2735 53),Z7412,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3861,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1279 121),Z5859,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),(R Z6942 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2908,(R Z7518 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4668 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1407 32),Z6226,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2321 u47 47),Z7070,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7708 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5352 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u42 Z1717 42),(R Z6531 u64 64),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2600,(R Z7235 u47 47),Z2600,Z2600⟩,⟨Z3489,(R Z7809 u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1117 86),(R (R Z5707 u62 62) u126 126),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1972 u110 110),Z6863,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2752 117),Z7436,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4246 u62 62) u87 87) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z5998,Z1317,Z1317⟩,⟨(R Z2210 u47 47),(R Z6979 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2933 121),(R Z7626 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,(R (R Z4713 u62 62) u126 126),Z599,Z599⟩,⟨Z1464,Z6318,Z1464,Z1464⟩,⟨Z2430,(R Z7117 u64 64),Z2430,Z2430⟩,⟨Z3259,(R Z7732 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z5413 u62 62) u126 126),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1776,Z6606,Z1776,Z1776⟩,⟨Z2646,(R Z7268 u110 110),Z2646,Z2646⟩,⟨Z3547,(R Z7836 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3778,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1151 u31 31),(R (R Z5794 u62 62) u126 126),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2038,Z6884,Z2038,Z2038⟩,⟨(R u53 Z2817 53),(R Z7456 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4480,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1343,Z6078,Z1343,Z1343⟩,⟨Z2235,(R (R Z7006 u31 31) u47 47),Z2235,Z2235⟩,⟨(R u57 Z2955 57),(R Z7648 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5247 u87 87) u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1500,(R Z6398 u64 64),Z1500,Z1500⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7140 u31 31),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3339,(R Z7759 u110 110),Z3339,Z3339⟩⟩,⟨⟨Z958,(R Z5500 u124 124),Z958,Z958⟩,⟨(R u4 Z1825 4),(R Z6674 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R Z7298 u31 31),Z2677,Z2677⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z5575 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z6728 u47 47),Z1871,Z1871⟩,⟨(R u53 Z2721 53),(R Z7384 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3830,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u57 Z1248 57),Z5838,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6923 u31 31),Z2083,Z2083⟩,⟨Z2895,(R Z7479 u110 110),Z2895,Z2895⟩⟩,⟨⟨Z535,(R (R Z4616 u62 62) u126 126),Z535,Z535⟩,⟨Z1387,(R Z6158 u47 47),Z1387,Z1387⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7036 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3061,Z7689,Z3061,Z3061⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5303 u87 87),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6494,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7194,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R (R Z7788 u31 31) u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5685 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,Z6819,Z1939,Z1939⟩,⟨(R u117 Z2739 117),(R Z7420 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1294,(R (R Z5864 u62 62) u126 126),Z1294,Z1294⟩,⟨(R u42 Z2143 42),(R Z6958 u64 64),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2916 57),(R (R Z7535 u31 31) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4683 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1422,Z6246,Z1422,Z1422⟩,⟨Z2339,Z7075,Z2339,Z2339⟩,⟨(R (R Z3233 u31 31) u64 64),Z7718,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5361 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R Z6554 u110 110),Z1735,Z1735⟩,⟨Z2607,Z7242,Z2607,Z2607⟩,⟨Z3496,(R (R Z7816 u47 47) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1121 86),(R Z5728 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1976 u110 110),(R Z6870 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2759 53),(R Z7440 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4270 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z6018 u47 47),Z1328,Z1328⟩,⟨Z2219,(R Z6988 u110 110),Z2219,Z2219⟩,⟨(R u121 Z2938 121),Z7633,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1472,(R Z6334 u110 110),Z1472,Z1472⟩,⟨(R (R Z2451 u79 79) u103 103),Z7123,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3298,(R (R Z7737 u31 31) u110 110),Z3298,Z3298⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z5429 u62 62) u126 126),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1788,Z6622,Z1788,Z1788⟩,⟨Z2659,(R Z7275 u47 47),Z2659,Z2659⟩,⟨Z3563,(R (R Z7841 u47 47) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3786,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1155 u31 31),Z5802,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2053,Z6893,Z2053,Z2053⟩,⟨(R u53 Z2821 53),Z7461,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4504 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u31 31),(R Z6089 u47 47),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2239,(R Z7013 u47 47),Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z7655 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5261 u87 87) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1532 78),Z6422,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2488,(R Z7151 u64 64),Z2488,Z2488⟩,⟨Z3353,(R Z7764 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5508 u62 62) u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1833 4),Z6682,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,(R Z7304 u47 47),Z2684,Z2684⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36956 ok36956)
