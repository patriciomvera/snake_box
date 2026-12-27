import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326231) (lf 1153018272636338212) (lf 155653)) (node (lf 56628003266595) (lf 1080966172666970119) (lf 56628003266595) (lf 56628003266595)) (node (lf 118211393151171) (lf 1135020364117164086) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 720660612170072076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253521) (lf 3490127) (lf 8117504242315940200504) (lf 1253521)) (node (lf 34637904994347) (lf 1135033558861054054) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300559) (lf 9298140911126400680014) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 7674692289463813898254) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 981902372551442462) (lf 33538661720085) (lf 33538661720085)) (node (lf 990910679371776148) (lf 124805308317708) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007251) (lf 1044923084547358742) (lf 2007251) (lf 2007251))) (node (node (lf 12550627475) (lf 1080959577006932014) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 8855473078959908634670) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 1022424878693253158) (lf 8389369947) (lf 8389369947)) (node (lf 141304224522429) (lf 140748495519780) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335431) (lf 3326247) (lf 1153022670817132582) (lf 1335431)) (node (lf 3288670247) (lf 1035941170838618117) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 125352379449398) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 1153022669072302092) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624254603) (lf 3539291) (lf 1153035866433257532) (lf 13624254603)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297806) (lf 9371927891819419615318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 1153042460416114702) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836929063844724740) (lf 139647037456389) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 1135033558256893982) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 1022408384810631188) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131061) (lf 8560117995003019984918) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805747853) (lf 1035926877187244037) (lf 10805747853) (lf 10805747853)) (node (lf 34638576082975) (lf 7600896326860307644468) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241853521) (lf 1130531062167699512) (lf 6241853521) (lf 6241853521)) (node (lf 141304358756543) (lf 855785095008075832) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1153022671488221232) (lf 1351813)) (node (lf 12416589993) (lf 1135024762902249558) (lf 12416589993) (lf 12416589993)) (node (lf 745547) (lf 9298086856935755857978) (lf 745547) (lf 745547)) (node (lf 892971) (lf 1153002877996924942) (lf 892971) (lf 892971))) (node (node (lf 43433863667727) (lf 3539303) (lf 1153049060707205182) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 1035926877187244062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823360086160) (lf 9298185953719744233562) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419363537) (lf 7674674278363839266836) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84022336846697872777953286) (lf 119855827861534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716906541208) (lf 837765192095285294) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061472918) (lf 124809469149206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 1153040261929697302) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870935) (lf 113258757996598) (lf 34636696870935) (lf 34636696870935)) (node (lf 1441185969646010416) (lf 8855401024664405458996) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 1044959921273897028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195139) (lf 140750106132540) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598021) (lf 3195205) (lf 8560136028093227171896) (lf 598021)) (node (lf 11476967565) (lf 1144034161046044762) (lf 11476967565) (lf 11476967565)) (node (lf 12249124504285802479684) (lf 1026922977675739194) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958059) (lf 122056529264654) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3424627) (lf 8560262142076933308496) (lf 5435957261)) (node (lf 1466419) (lf 963872580610506782) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1135032458745413732) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464106941382832) (lf 140752387735572) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393367) (lf 139647037456414) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 9297996778346138517550) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388745191309338) (lf 124807724400708) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 13872496542763149099064) (lf 7674674281662374150170) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351717) (lf 138547391594550) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1135006070466347060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1044959922616074328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 140750777221190) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 1153030367264423972) (lf 155659)) (node (lf 88859811084653856798556166) (lf 102262634921991) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 1080981565829988406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 855771899526365196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646745) (lf 3424599) (lf 999917876880801848) (lf 1646745)) (node (lf 61026184060967) (lf 131950321795184) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609573945487) (lf 9298185947122674466894) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211047) (lf 1153025967741452302) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 117655797940254) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269854576788) (lf 1022424876948422668) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023635) (lf 7674593214670058078230) (lf 2023635) (lf 2023635))) (node (node (lf 14698373275) (lf 1135002772535476270) (lf 14698373275) (lf 14698373275)) (node (lf 4228341807) (lf 9298239972726016966702) (lf 4228341807) (lf 4228341807)) (node (lf 1810651) (lf 1044959919260631078) (lf 1810651) (lf 1810651)) (node (lf 9445872513899808129212) (lf 122056932065318) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3522863) (lf 7674701309857208188966) (lf 1597579)) (node (lf 3825541157) (lf 113258624122958) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 126451891093558) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 8117423153333391573004) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3440993) (lf 1153049060572987452) (lf 11476885643)) (node (lf 131404458762415) (lf 837765192095219742) (lf 131404458762415) (lf 131404458762415)) (node (lf 663631) (lf 9371972927815693402198) (lf 663631) (lf 663631)) (node (lf 16040911023) (lf 8559964871516177481748) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220755) (lf 98965106622494) (lf 1220755) (lf 1220755)) (node (lf 93696104730988573316399126) (lf 138546787581982) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1022431474555158548) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 7674701301061115166742) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832377997) (lf 1080962875541815348) (lf 14832377997) (lf 14832377997)) (node (lf 69823216672799) (lf 8855274923874838855732) (lf 69823216672799) (lf 69823216672799)) (node (lf 23623073872) (lf 1022424880169648188) (lf 23623073872) (lf 23623073872)) (node (lf 9445881521099734106302) (lf 972878685319921720) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 188423) (lf 3440955) (lf 1153025970023153712) (lf 188423)) (node (lf 1400875) (lf 1026940570734198874) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 8855401027962940342330) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 999881590177972238) (lf 811083) (lf 811083))) (node (node (lf 113811198713999) (lf 3391851) (lf 8560262135479863541828) (lf 113811198713999)) (node (lf 7583703087) (lf 1144013269854748702) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 9298194960918998990938) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 7674692292762348781588) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963853893275631750) (lf 125353386082334) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416516248) (lf 1026916379263418414) (lf 12416516248) (lf 12416516248)) (node (lf 8120901719) (lf 124805308432410) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 1153049058022850582) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288063580369010702) (lf 119855827861558) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 175925887434800) (lf 8855419039062914973748) (lf 175925887434800) (lf 175925887434800)) (node (lf 130307766132933) (lf 1022438074980466758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3416479) (lf 972881983854805054) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3211591) (lf 7969849224932702535736) (lf 598041)) (node (lf 15906250917) (lf 1080989263820882020) (lf 15906250917) (lf 15906250917)) (node (lf 12249124504285802430476) (lf 9298194943326812946490) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1663147) (lf 7305658328797149446158) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3252619) (lf 140752388227152) (lf 11879456911)) (node (lf 3691405347) (lf 1080966172666970142) (lf 3691405347) (lf 3691405347)) (node (lf 14832787653) (lf 9298240003512342544486) (lf 14832787653) (lf 14832787653)) (node (lf 958547) (lf 1153006177068728342) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 95666571755566) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 8486430111093989425198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350219) (lf 124809335013468) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007675) (lf 1153022670011826202) (lf 1007675) (lf 1007675))) (node (node (lf 10773348921001831055364) (lf 927843783054671879) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026930679425286276) (lf 963872580610506806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 17181728990) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162383) (lf 1044949473497514064) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 8560081975002093977638) (lf 548883)) (node (lf 127005338443943) (lf 1144016568860000314) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 1026940568519524406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 1044923083876270092) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3178841) (lf 1153042463234687032) (lf 1006739467)) (node (lf 34637770711055) (lf 1135039055815114759) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439694991) (lf 1080977168320561230) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735143) (lf 999907978457432078) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1135026961187029022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 124805308334094) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056371) (lf 7969786155846221561878) (lf 2056371) (lf 2056371))) (node (node (lf 12684894363) (lf 98964972421172) (lf 12684894363) (lf 12684894363)) (node (lf 4228309023) (lf 927840484519755828) (lf 4228309023) (lf 4228309023)) (node (lf 140202699612375) (lf 140752723509296) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 855780696961564720) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8117504232420335550502) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 981902375571374166) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 138546787582006) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 1153030365653811212) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1206973497100812292) (lf 3539297) (lf 7969930293024530235454) (lf 1206973497100812292)) (node (lf 105015105904783) (lf 1080959575597105182) (lf 105015105904783) (lf 105015105904783)) (node (lf 663625) (lf 1080981566367072342) (lf 663625) (lf 663625)) (node (lf 9372026984762097385646) (lf 846764700808478740) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147957909) (lf 9060139038) (lf 12147957909) (lf 12147957909)) (node (lf 3825655849) (lf 6862999539014284247086) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 140752723279892) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547829) (lf 1153025968278323222) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607381) (lf 98964099989511) (lf 14832607381) (lf 14832607381)) (node (lf 139650796044462) (lf 7896134304032744914996) (lf 139650796044462) (lf 139650796044462)) (node (lf 843875) (lf 1044959920871243838) (lf 843875) (lf 843875)) (node (lf 141304359002353) (lf 140749837697080) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1237127) (lf 3350935) (lf 1153040263674527792) (lf 1237127)) (node (lf 1532075) (lf 1080983766262743130) (lf 1532075) (lf 1532075)) (node (lf 5436432397) (lf 8412697184591615311930) (lf 5436432397) (lf 5436432397)) (node (lf 1958125) (lf 792721504877281294) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 1153035867104346182) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 119852807667742) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 1135026961187274842) (lf 1761491) (lf 1761491)) (node (lf 141303419314385) (lf 1153025968144105492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 131950455947294) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 1135002771930923054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901657) (lf 1022431474957811738) (lf 8120901657) (lf 8120901657)) (node (lf 66528440164409) (lf 936836693758705690) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2617548835) (lf 126452897726518) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8486529193584326639668) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 140752723689542) (lf 130307497435301) (lf 130307497435301)) (node (lf 3383707) (lf 140750240350270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3375437) (lf 1153025970560024632) (lf 1187975)) (node (lf 846773498378748044) (lf 125353386246244) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12322920481182758551622) (lf 9372026955618059157562) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389533805) (lf 1153018271159943182) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3449251) (lf 1153049062452035672) (lf 14026940557)) (node (lf 12550824099) (lf 963883575726948382) (lf 12550824099) (lf 12550824099)) (node (lf 16443482329) (lf 1135039055815180400) (lf 16443482329) (lf 16443482329)) (node (lf 974899) (lf 828750302433181718) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 927837189810274350) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107771) (lf 963865985822670894) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 17181925536) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056379) (lf 1153025968546758682) (lf 2056379) (lf 2056379))) (node (node (lf 125906229436579) (lf 963872583899070522) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151012419) (lf 1080966172666970166) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805189808295) (lf 720654015100207116) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195157) (lf 122060555944028) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 7674674288259443916838) (lf 1204357)) (node (lf 1035923583082487942) (lf 981897977390645326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 1135026961187029046) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 6936804511016068513804) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812062219) (lf 3391835) (lf 999903583497863228) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 138547391594616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606491791) (lf 9372081009808703979598) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735087) (lf 1153035863346249742) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 9060139013) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1135032458745249822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110882003) (lf 1022431474152505358) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 7010591492808599076886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328853) (lf 927840488345157684) (lf 14832328853) (lf 14832328853)) (node (lf 8523341855) (lf 1080962874132054068) (lf 8523341855) (lf 8523341855)) (node (lf 122610177982670) (lf 990893079735795768) (lf 122610177982670) (lf 122610177982670)) (node (lf 141304358953183) (lf 122057603153968) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 303109) (lf 3473719) (lf 140752387883046) (lf 303109)) (node (lf 15637749927) (lf 1080981567239487574) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 8043708259921224646714) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 140752387670028) (lf 909421) (lf 909421))) (node (node (lf 25840603766799) (lf 3408231) (lf 1153040264614051902) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 98959670804510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595529) (lf 1144031961552978006) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 122056529313812) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47830836387863) (lf 113258757996574) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 8412526041208705155118) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 1022424877619511318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 8117504223624242528278) (lf 8121147495) (lf 8121147495))) (node (node (lf 990895282853200020) (lf 1144013270325116980) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228358201) (lf 927840487338524724) (lf 4228358201) (lf 4228358201)) (node (lf 1892579) (lf 1022431477776384068) (lf 1892579) (lf 1892579)) (node (lf 141304291885296) (lf 972880884343177276) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 204807) (lf 3473729) (lf 7010609525898806263864) (lf 204807)) (node (lf 12550758563) (lf 1135026961187028997) (lf 12550758563) (lf 12550758563)) (node (lf 6241787917) (lf 9298140900131284402234) (lf 6241787917) (lf 6241787917)) (node (lf 1941675) (lf 882793497424855054) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3482023) (lf 1153042464174211142) (lf 1140973581)) (node (lf 132503030849681) (lf 8053506078) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698602707) (lf 1035953266674679908) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014928) (lf 1153035863748902932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893717) (lf 138547391594526) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 8412553062806469427246) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311374549144) (lf 124806919094328) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466164280) (lf 8560036932408750424090) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476983971) (lf 131950455947318) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1035926878395613236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 140752723771472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 140750643003460) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3359055) (lf 7674737348549831868472) (lf 1187973)) (node (lf 1062952877562298508) (lf 1080990361923141637) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12322920481182758518798) (lf 963883578008715342) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1024109) (lf 999900281875922958) (lf 1024109) (lf 1024109))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 1080977167783411742) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449493) (lf 15235022971) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 936836693490270230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707987) (lf 1026916381478387758) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 9298140893534214635566) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 1022431475628900388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675347516) (lf 140752387784730) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 1035930177802911802) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 981897974504865846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 7231790286609372577804) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 140753058922600) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 8560118002699601379364) (lf 548869)) (node (lf 56628540137507) (lf 1080966174210916410) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486173379) (lf 981902372551442486) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498665) (lf 792721504743063564) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1384593) (lf 3539279) (lf 999913478834225208) (lf 1384593)) (node (lf 26941189349391) (lf 1135033558995271782) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945543) (lf 8486529207877977800782) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941733) (lf 8560136005003482988558) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 1026938369496236062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691476) (lf 1022407284762116108) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007219) (lf 140748227002390) (lf 2007219) (lf 2007219))) (node (node (lf 14698111123) (lf 1080959577141149742) (lf 14698111123) (lf 14698111123)) (node (lf 2072765) (lf 1035923579860729902) (lf 2072765) (lf 2072765)) (node (lf 8389369947) (lf 1022425978204897318) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 828753601639153702) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3359023) (lf 7010609516003201613862) (lf 1597575)) (node (lf 3825541159) (lf 1035941173053407310) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1135032458745249846) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 7674692288364302270476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403045515) (lf 3318163) (lf 1153040264479834172) (lf 10403045515)) (node (lf 97318524477583) (lf 1144052852877934716) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 8486529212276024311894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 140752387686414) (lf 16175194287) (lf 16175194287))) (node (node (lf 1243022085866012676) (lf 95666437472286) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93696104730989123407855654) (lf 131949449314334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 882786897469407252) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 1153022669743390742) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894357) (lf 1035926879268028468) (lf 12684894357) (lf 12684894357)) (node (lf 69823216705583) (lf 7896044232040197341236) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520221225040) (lf 140749837197368) (lf 193520221225040) (lf 193520221225040)) (node (lf 140204310257855) (lf 882806692772347960) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1613957) (lf 3309881) (lf 7010609521500759752752) (lf 1613957)) (node (lf 15637815465) (lf 1144031961552699397) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 9371873833230728282170) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 720658413281001486) (lf 909411) (lf 909411))) (node (node (lf 81604190059559036492267526) (lf 3260777) (lf 7969930296323065118788) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 1080962874132037662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 9371972930014716657754) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507191877809) (lf 999900282278576148) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517438318590189256710) (lf 125351036698629) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416614568) (lf 927837185984872494) (lf 12416614568) (lf 12416614568)) (node (lf 9076798001593970114710) (lf 1044959918186889238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 999920073622388758) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636696870927) (lf 117656804573238) (lf 34636696870927) (lf 34636696870927)) (node (lf 175926021685304) (lf 963869284357554228) (lf 175926021685304) (lf 175926021685304)) (node (lf 107598678076773038304280644) (lf 140752723673156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260675) (lf 882809991307231294) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204817) (lf 3260741) (lf 1153024871048380472) (lf 204817)) (node (lf 12684976269) (lf 1144034161180262490) (lf 12684976269) (lf 12684976269)) (node (lf 12249052440094292082700) (lf 9371972912422530613306) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1859787) (lf 1044923084010487822) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 3473779) (lf 1153040265822011472) (lf 5436219409)) (node (lf 3691421747) (lf 981886979388424222) (lf 3691421747) (lf 3691421747)) (node (lf 14832836819) (lf 1144039658134372452) (lf 14832836819) (lf 14832836819)) (node (lf 9445818463007429755056) (lf 1153049057888632852) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877015) (lf 810743599364210734) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 9371783754641110941742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584816600607743361050) (lf 124807858618438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 8117396139432208695322) (lf 1024123) (lf 1024123))) (node (node (lf 55528894275619) (lf 138547525812278) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 1144013269855305780) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 140752723837016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 972891879459455056) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286731) (lf 3408159) (lf 1153035864822644772) (lf 286731)) (node (lf 88859811120682653817520134) (lf 102263642062906) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 117655797940278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 936836692819181580) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1646761) (lf 3473751) (lf 1153040264211398712) (lf 1646761)) (node (lf 34637904994319) (lf 131950456012912) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 8855473096552094679118) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 7674728318260832927758) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 1135024762163740702) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022425976460066828) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 8560036930209727168534) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 1135002772669693998) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341791) (lf 1135002771931463726) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 140752723427366) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 140748629737510) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3211569) (lf 999903582021468198) (lf 1335443)) (node (lf 7046766629) (lf 113258758340686) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 131949449314358) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 8560145011103226118156) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624369291) (lf 3473761) (lf 1153029269497610302) (lf 13624369291)) (node (lf 131403519221903) (lf 963865983540641822) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965263) (lf 8855473100950141190230) (lf 7583965263) (lf 7583965263)) (node (lf 17114718415) (lf 1153003977911222292) (lf 17114718415) (lf 17114718415))) (node (node (lf 12147925139) (lf 3624124421) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 139646433427486) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 972858890016981012) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072821) (lf 8117423158830949711894) (lf 2072821) (lf 2072821))) (node (node (lf 14832607393) (lf 1080962874132037639) (lf 14832607393) (lf 14832607393)) (node (lf 69823216607263) (lf 837768494790950964) (lf 69823216607263) (lf 69823216607263)) (node (lf 23623041104) (lf 140754334220348) (lf 23623041104) (lf 23623041104)) (node (lf 9445881521099733975230) (lf 990893083829436472) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 319495) (lf 3473723) (lf 1153029268558086192) (lf 319495)) (node (lf 3959808043) (lf 1026940570868416602) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 963872582892437562) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 1153003977508569102) (lf 811051) (lf 811051))) (node (node (lf 113811198697611) (lf 3457387) (lf 1153042464039993412) (lf 113811198697611)) (node (lf 7583703081) (lf 102258474139678) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 1080983765390327898) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347153) (lf 8560136008302017871892) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117657945956486) (lf 126452763508766) (lf 117657945956486) (lf 117657945956486)) (node (lf 101716906541208) (lf 1035923578652377134) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401625) (lf 1022408385213284378) (lf 5973401625) (lf 5973401625)) (node (lf 17114783975) (lf 828750302701617178) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288063580368977934) (lf 125353251864630) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4765294659) (lf 981883682867068980) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 124809469542470) (lf 130307766132901) (lf 130307766132901)) (node (lf 3482023) (lf 990896382364319806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598057) (lf 3260743) (lf 8117423177522647384120) (lf 598057)) (node (lf 12685025421) (lf 1080989263955099748) (lf 12685025421) (lf 12685025421)) (node (lf 1695823) (lf 9371981919621785370682) (lf 1695823) (lf 1695823)) (node (lf 9224444023323630321834) (lf 7674593210272011567118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3375481) (lf 1153049061915164752) (lf 14026940559)) (node (lf 12550840499) (lf 102262634922014) (lf 12550840499) (lf 12550840499)) (node (lf 14832787605) (lf 9372026979807314968678) (lf 14832787605) (lf 14832787605)) (node (lf 958515) (lf 738678309885607958) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 837765197128482862) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 8855364992568851546158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350171) (lf 15235530912) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072827) (lf 7674692296060883664922) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414891845003001860) (lf 927843786880041018) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 981886979388424246) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 17181925598) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211535) (lf 140751448309840) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 1153018272770555942) (lf 548899)) (node (lf 783718705347707014) (lf 1144016568994218042) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 1035947767908483126) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 140748226920460) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812045835) (lf 3211609) (lf 1044957171689521208) (lf 1812045835)) (node (lf 61026049777679) (lf 1135039056553410672) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491847) (lf 9298239990318203011150) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449927759) (lf 1153030365788028942) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1144034160575987742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788998) (lf 1022424877082640398) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859795) (lf 8560081966206000955414) (lf 1859795) (lf 1859795))) (node (node (lf 14832378011) (lf 98965106638900) (lf 14832378011) (lf 14832378011)) (node (lf 8523341879) (lf 963869282075590708) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612367) (lf 140754334122032) (lf 140202699612367) (lf 140202699612367)) (node (lf 1720444884832141374) (lf 936845490254381104) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1153035864956862502) (lf 1089541)) (node (lf 11342766245) (lf 1026938371710943318) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 139646433427510) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 999913475881435148) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155211) (lf 3424613) (lf 8117504245614475083838) (lf 1155211)) (node (lf 105015105872015) (lf 95665565057054) (lf 105015105872015) (lf 105015105872015)) (node (lf 925777) (lf 9298239994716249522262) (lf 925777) (lf 925777)) (node (lf 1974385) (lf 855771900063236116) (lf 1974385) (lf 1974385))) (node (node (lf 1482901) (lf 102263507337246) (lf 1482901) (lf 1482901)) (node (lf 3825655833) (lf 7600869301964008489006) (lf 3825655833) (lf 3825655833)) (node (lf 122609976533143) (lf 124805308399638) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 999907978994302998) (lf 2007221) (lf 2007221))) (node (node (lf 14832607373) (lf 98965107179572) (lf 14832607373) (lf 14832607373)) (node (lf 17047216314) (lf 8043708256622689763380) (lf 17047216314) (lf 17047216314)) (node (lf 811075) (lf 140750239850558) (lf 811075) (lf 811075)) (node (lf 141304291885296) (lf 855787294031331388) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1368199) (lf 3375425) (lf 1153042462697816112) (lf 1368199)) (node (lf 1400971) (lf 1080983766396960858) (lf 1400971) (lf 1400971)) (node (lf 5033730061) (lf 8486484160886587736122) (lf 5033730061) (lf 5033730061)) (node (lf 1941731) (lf 828750301896310798) (lf 1941731) (lf 1941731))) (node (node (lf 927837190414786694) (lf 3408241) (lf 999917877820325958) (lf 927837190414786694)) (node (lf 11879702673) (lf 125351036895262) (lf 11879702673) (lf 11879702673)) (node (lf 1794259) (lf 1144034160576233562) (lf 1794259) (lf 1794259)) (node (lf 141303419314353) (lf 999907978860085268) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410071) (lf 8926461982) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 124805576917028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528305946681) (lf 990879889287249946) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2886000675) (lf 131948911968261) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8855464075059188760628) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1022435876628267088) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 891820489096872004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3440973) (lf 999906881764360248) (lf 1253511)) (node (lf 1062952877965000868) (lf 1135032459349426276) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12322785372643846045710) (lf 1135009369001230394) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 925805) (lf 6936804512115580141582) (lf 925805) (lf 925805))) (node (node (lf 11879587985) (lf 3473785) (lf 140752388325468) (lf 11879587985)) (node (lf 12550824083) (lf 981897974504865822) (lf 12550824083) (lf 12550824083)) (node (lf 14832836757) (lf 1144046255204139120) (lf 14832836757) (lf 14832836757)) (node (lf 811091) (lf 846764700942696470) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 963865986829303854) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9298122879135705120814) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 1022408385884373028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 999913476820959258) (lf 2072701) (lf 2072701))) (node (node (lf 15369314469) (lf 981886982408585274) (lf 15369314469) (lf 15369314469)) (node (lf 56630687883331) (lf 102262634922038) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 7674485122781442850828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227925) (lf 140752253616220) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8117396146029278461990) (lf 1335429)) (node (lf 1035923583015338118) (lf 981897977524863054) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 1144034160575987766) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 7674674273965792755724) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3440987) (lf 1153025970828460092) (lf 9597722763)) (node (lf 97318524510375) (lf 138547525812344) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297862) (lf 8855419057754612645974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 999917874062229518) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 125353386082309) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 1144039658134208542) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 140752723230734) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 7674674279463350894614) (lf 2007157) (lf 2007157))) (node (node (lf 12684845197) (lf 981883683873701940) (lf 12684845197) (lf 12684845197)) (node (lf 34638576148527) (lf 98964100005940) (lf 34638576148527) (lf 34638576148527)) (node (lf 139652943790294) (lf 990893081346408504) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304358953151) (lf 1044931881311469616) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 565253) (lf 3506487) (lf 1153049059096592422) (lf 565253)) (node (lf 11879653541) (lf 1080981567373705302) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 8486430117691059191866) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1153049057351761932) (lf 893027) (lf 893027))) (node (node (lf 43432789811215) (lf 3424615) (lf 999920076306743358) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 837768490630152222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 9372081014206750490710) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 140748226986004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 30238650327059) (lf 117656670355486) (lf 30238650327059) (lf 30238650327059)) (node (lf 8120639529) (lf 8855247898978539700270) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 1022425977131155478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 999913476552523798) (lf 8121147479) (lf 8121147479))) (node (node (lf 990895282853200012) (lf 1144013270459334708) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228358193) (lf 9298086853637220974644) (lf 4228358193) (lf 4228358193)) (node (lf 1859779) (lf 1022435875822960708) (lf 1859779) (lf 1859779)) (node (lf 17249059056) (lf 990895282852692028) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 335879) (lf 3522881) (lf 7674692312553558081592) (lf 335879)) (node (lf 12550758539) (lf 1135026961791287386) (lf 12550758539) (lf 12550758539)) (node (lf 7315628101) (lf 9371927876426256826426) (lf 7315628101) (lf 7315628101)) (node (lf 1958115) (lf 936836692953399310) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 3506545) (lf 140752388145222) (lf 3288473615)) (node (lf 16174686377) (lf 138546787041310) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 9298194966416557129828) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 1153040261795479572) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5973155865) (lf 138546786844679) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559979) (lf 8486340039101441851438) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 124807187529788) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 1153018271965249562) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013854883) (lf 8926462006) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1080962874669400116) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 140754334384208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 990900780410830918) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3408207) (lf 8117459206319666413624) (lf 1253509)) (node (lf 1062952877964951692) (lf 1080990363466727526) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12322920480632667160590) (lf 9298122896727891165262) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177957) (lf 8560117990604973473806) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 113257751363614) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832672917) (lf 124807724097604) (lf 14832672917) (lf 14832672917)) (node (lf 2023669) (lf 972865490509299734) (lf 2023669) (lf 2023669))) (node (node (lf 50031738707979) (lf 1035923578652311557) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548475) (lf 8486529190285791756334) (lf 1548475) (lf 1548475)) (node (lf 9224371956382669815962) (lf 140752723410980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675216444) (lf 1153049058291286042) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 56628003282983) (lf 1035930177937129530) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 1026933971449659446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1153002877862707212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 1153012775078117412) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 1153024869706203172) (lf 155655)) (node (lf 56628540203047) (lf 102262634921989) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 1026938369496236086) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 828750301762093068) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646737) (lf 3359063) (lf 8560226100085774745656) (lf 1646737)) (node (lf 34637904994343) (lf 1144040757645852677) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 8855464089352839921742) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072813) (lf 1153024868229808142) (lf 2072813) (lf 2072813))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 1035945568885194782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070428668052) (lf 1022408384273760268) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056439) (lf 6494001593950499291158) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 95666438078510) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 9298194936729743179822) (lf 1564735) (lf 1564735)) (node (lf 1024093) (lf 1022431475763118118) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345131196) (lf 846768000148668454) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3457327) (lf 8560136018197622521894) (lf 1204363)) (node (lf 7046766631) (lf 1080977169192976462) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1144039658134208566) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 8560136003903971360780) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3375457) (lf 1153042463503122492) (lf 11476787339)) (node (lf 131403519221927) (lf 810743593928343582) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 1026938370838528086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 1153049057485979662) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243022086067363844) (lf 95666571690014) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93696104730989123407855638) (lf 1135039055815114782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1022424877485293588) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 8560136009401529499670) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378005) (lf 1035926879402246196) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705567) (lf 8043618184630142189620) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520221225040) (lf 140752723574840) (lf 193520221225040) (lf 193520221225040)) (node (lf 140203773386943) (lf 891813892027105336) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1153024870511509552) (lf 1105927)) (node (lf 15637881001) (lf 1144031961552699399) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 8043744288718243676218) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 6124994650483552600078) (lf 909387) (lf 909387))) (node (node (lf 81605370651179753903570950) (lf 3309929) (lf 8560226106682844512324) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 98964099989534) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 8855473103149164445786) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347177) (lf 8560117993903508357140) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84023517546404981246148614) (lf 125353251864606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416614552) (lf 963865983540707374) (lf 12416614552) (lf 12416614552)) (node (lf 1777753) (lf 140752723296278) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 1153042460952985622) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636696838159) (lf 119852807667717) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926021685296) (lf 9298122882434240004148) (lf 175926021685296) (lf 175926021685296)) (node (lf 107598678076773038304280612) (lf 1022431477910601798) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293443) (lf 891817190561988670) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335889) (lf 3342661) (lf 7305766438277950718008) (lf 335889)) (node (lf 12685025445) (lf 1035953265466703877) (lf 12685025445) (lf 12685025445)) (node (lf 12249124504285802479628) (lf 8855473085556978401338) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1859755) (lf 140748226936846) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 3506547) (lf 999920077514702928) (lf 9731956877)) (node (lf 3959857203) (lf 1026922976333217822) (lf 3959857203) (lf 3959857203)) (node (lf 14564352197) (lf 9372081021903331885156) (lf 14564352197) (lf 14564352197)) (node (lf 974965) (lf 720660612841160726) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 810743599498428462) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 7896134300734210031662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 124808529707088) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1040507) (lf 999900282681229338) (lf 1040507) (lf 1040507))) (node (node (lf 55528894308389) (lf 139646903238710) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543875) (lf 9372080995515052818484) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 140754334482524) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 990906277968969808) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 1153049058962374692) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1135009369605242938) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 1135024762163740726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 972865489838211084) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793767374980) (lf 3490135) (lf 999920075904090168) (lf 7379454317793767374980)) (node (lf 25841409253391) (lf 1135039055815114757) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 1035941172046774350) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211023) (lf 1153029266276384782) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1080983764853276702) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1022431474018287628) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056419) (lf 1153012774138593302) (lf 2056419) (lf 2056419))) (node (node (lf 10805797013) (lf 1144009971790233646) (lf 10805797013) (lf 10805797013)) (node (lf 8523341883) (lf 9372080992216517935150) (lf 8523341883) (lf 8523341883)) (node (lf 2072797) (lf 1022424879364341808) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 828759099197292592) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1153025969352065062) (lf 1597587)) (node (lf 3825606697) (lf 1135020364855738446) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 1135039055815114806) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 1153025967607234572) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 999907981678657598) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 1026916379263352862) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465169) (lf 1035945570093285462) (lf 5436465169) (lf 5436465169)) (node (lf 17114718383) (lf 792721505279934484) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147957909) (lf 8925921310) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 1144052852273938462) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 1044959918052671508) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 999903580947726358) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684796045) (lf 1080962875676033076) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866543) (lf 9297996781644673400884) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520221225040) (lf 1022431477373730878) (lf 193520221225040) (lf 193520221225040)) (node (lf 9445881521099197104318) (lf 122058140024888) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 581639) (lf 3506491) (lf 1153030368069730352) (lf 581639)) (node (lf 1433771) (lf 1035947767908483077) (lf 1433771) (lf 1433771)) (node (lf 14698504331) (lf 9298122885732774887482) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 720660612304289806) (lf 614443) (lf 614443))) (node (node (lf 783705509597364358) (lf 3506539) (lf 1153049061109858372) (lf 783705509597364358)) (node (lf 7583703057) (lf 113254932594718) (lf 7583703057) (lf 7583703057)) (node (lf 6107586627) (lf 9298239996915272777818) (lf 6107586627) (lf 6107586627)) (node (lf 141303419347121) (lf 1153024868632461332) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117657878806662) (lf 126452897726494) (lf 117657878806662) (lf 117657878806662)) (node (lf 1531963) (lf 1080959575597170734) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 1022424877887946778) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783959) (lf 855771900465889306) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805772432) (lf 125353386082358) (lf 10805772432) (lf 10805772432)) (node (lf 5570601027) (lf 9298140896832749518900) (lf 5570601027) (lf 5570601027)) (node (lf 134705812644005) (lf 1044959921408114758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 122058542678078) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 999903583229427768) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 125353252028516) (lf 15906250893) (lf 15906250893)) (node (lf 44535523139599) (lf 1080966173204283450) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 1153012773601722382) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3408249) (lf 1153042465382170712) (lf 10805715085)) (node (lf 12148170915) (lf 1135009369000722462) (lf 12148170915) (lf 12148170915)) (node (lf 14161584277) (lf 1135033558257041510) (lf 14161584277) (lf 14161584277)) (node (lf 974947) (lf 747685509140365334) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 837765197262700590) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 9298086850338686091310) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 127558583844968) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089211) (lf 1153024869035114522) (lf 2089211) (lf 2089211))) (node (node (lf 12148056227) (lf 963872580610506757) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 1026922976333217846) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 140753059471464) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 122060287508568) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 7010591501604692099110) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 963883578881130574) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1080983764853276726) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 8560036924712169029644) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885787659) (lf 3277145) (lf 140752388030520) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 1144046255673950320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 1135020364117508174) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 8117504219226196017166) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1035953265466703902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 1022425976594284558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859763) (lf 1153018271696814102) (lf 1859763) (lf 1859763))) (node (node (lf 10403094669) (lf 837768495663366196) (lf 10403094669) (lf 10403094669)) (node (lf 4228243487) (lf 981883680853508148) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579599) (lf 1022424879901212728) (lf 140202699579599) (lf 140202699579599)) (node (lf 1720444884832075838) (lf 972874287273410608) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 106501) (lf 3408183) (lf 1153040263003439142) (lf 106501)) (node (lf 11879653543) (lf 1026938371845161046) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1144052852273938486) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 1153035863212032012) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1187981) (lf 3457381) (lf 1153035866567475262) (lf 1187981)) (node (lf 131403384938639) (lf 1135002771930857502) (lf 131403384938639) (lf 131403384938639)) (node (lf 663569) (lf 9372026971011221946454) (lf 663569) (lf 663569)) (node (lf 62129454063665) (lf 936836693356052500) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 102263641554974) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 7896017207143898185774) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068439) (lf 1022408384944848918) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 1153030366324899862) (lf 2023543) (lf 2023543))) (node (node (lf 846764701211852940) (lf 1135006071070359604) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139650796044462) (lf 8486430114392524308532) (lf 139650796044462) (lf 139650796044462)) (node (lf 811043) (lf 140754334236734) (lf 811043) (lf 811043)) (node (lf 141304291885296) (lf 891816091050360892) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1630343) (lf 3408193) (lf 140752387964976) (lf 1630343)) (node (lf 12550791339) (lf 119855693889626) (lf 12550791339) (lf 12550791339)) (node (lf 6241787973) (lf 8855419042361449857082) (lf 6241787973) (lf 6241787973)) (node (lf 2056429) (lf 846764700405825550) (lf 2056429) (lf 2056429))) (node (node (lf 927837190347636870) (lf 3441009) (lf 1153040265150922822) (lf 927837190347636870)) (node (lf 16174686383) (lf 126450682740766) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 9372081016405773746266) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 1153030366190682132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 9060679710) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 7896044228741662457902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 124805711134758) (lf 14564384969) (lf 14564384969)) (node (lf 66527500640313) (lf 122056529362970) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 131950321729590) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1026919679140855860) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1044959922079203408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 936856485370658884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3457357) (lf 8560172056890246201400) (lf 1384583)) (node (lf 1062946280492531852) (lf 1144039658604183652) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100949364581849158054887438) (lf 9372080998813587701818) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501029) (lf 7010591488410552565774) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3506553) (lf 1153049062720471132) (lf 14027071633)) (node (lf 837768498751226002) (lf 1026933971449659422) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443449541) (lf 9372081028500401651824) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 855771900197453846) (lf 811059) (lf 811059))) (node (node (lf 50029859659787) (lf 981880385204600878) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107765) (lf 8855419035764380090414) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 1022424878559035428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 1153035864151556122) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15369412773) (lf 1026922978548154426) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 1135009369000722486) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 1152999579327774732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 127558248300648) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 999900283486535718) (lf 1138823)) (node (lf 1384489) (lf 1026933973664432206) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1035953265466703926) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205487591464) (lf 999900281741705228) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403029131) (lf 3473755) (lf 1153029269363392572) (lf 10403029131)) (node (lf 105015240155307) (lf 139646903238776) (lf 105015240155307) (lf 105015240155307)) (node (lf 8191291231262545068174) (lf 981902374564741206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 1153040261392826382) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 126452897726469) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 1080990361923141662) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 140754333843470) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 8117396137233185439766) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832328845) (lf 1026919680013271092) (lf 14832328845) (lf 14832328845)) (node (lf 34638576148511) (lf 1135006070465806388) (lf 34638576148511) (lf 34638576148511)) (node (lf 139652943790286) (lf 122058139525176) (lf 139652943790286) (lf 139652943790286)) (node (lf 141304358887647) (lf 140749300826160) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3522871) (lf 999900284157624368) (lf 1155205)) (node (lf 12416524453) (lf 117656670634070) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 8855364999165921312826) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 720657313769357326) (lf 1007725) (lf 1007725))) (node (node (lf 25840603750411) (lf 3457383) (lf 1153042463637340222) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 927840484519739422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422773448) (lf 8855464095949909688410) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577312604388730732592) (lf 1153012774004375572) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 47830836371475) (lf 117656804573214) (lf 47830836371475) (lf 47830836371475)) (node (lf 8120639513) (lf 810743598491795502) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 1022431474689376278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 1153035863883120662) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853150860) (lf 102263507337270) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228325425) (lf 8043744285419708792884) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 1022438074846249028) (lf 1859747) (lf 1859747)) (node (lf 17249042672) (lf 122058408460348) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 598023) (lf 3547567) (lf 8117414170323392626744) (lf 598023)) (node (lf 11879669925) (lf 1135026961187028999) (lf 11879669925) (lf 11879669925)) (node (lf 6241689613) (lf 8486529196882861523002) (lf 6241689613) (lf 6241689613)) (node (lf 2056431) (lf 972865489972428814) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 3359091) (lf 1153049061244076102) (lf 5435957263)) (node (lf 16174686353) (lf 139646432886814) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1080989262948466788) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 1153042460818767892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893333) (lf 138547525812254) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 8855274920576303972398) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388745191374922) (lf 124807321747518) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 113643491687329514818043960) (lf 6936804518712649908250) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013887651) (lf 8053506055) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 9298239976024551850036) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 122060287008856) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 122059079548998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3440975) (lf 999907981276004408) (lf 1384581)) (node (lf 1433647) (lf 126452897874022) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 8855419053356566134862) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 1153022669206519822) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 64325524332597) (lf 1135020364117164062) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443285653) (lf 1022398488668962828) (lf 16443285653) (lf 16443285653)) (node (lf 2056437) (lf 990879889018814486) (lf 2056437) (lf 2056437))) (node (node (lf 10404224882845061103626) (lf 1035923580733145134) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16980091067) (lf 8855464071760653877294) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1022418281623388198) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 828752502127525924) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 56628540153895) (lf 1080966172666970117) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393167559) (lf 1080977167783411766) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 720658413146783756) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 6789194542823244169252) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286727) (lf 3244315) (lf 1153025969217847332) (lf 286727)) (node (lf 88858040197222780681601030) (lf 102263507845178) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 1035945568885194806) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 846764700271607820) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1384601) (lf 3408215) (lf 1153035866164822072) (lf 1384601)) (node (lf 26941189316623) (lf 1144040758250029158) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 1026933972792016974) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 7674701296663068655630) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1080981565829988382) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269451923604) (lf 1022418279878557708) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023651) (lf 6789149499130388987926) (lf 2023651) (lf 2023651))) (node (node (lf 14698111115) (lf 95666572296238) (lf 14698111115) (lf 14698111115)) (node (lf 4228341815) (lf 1080959576134516782) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1022435873809694758) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 855775199403425830) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3506479) (lf 1153024869840420902) (lf 1335435)) (node (lf 3288670245) (lf 1080977169327194190) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1080990361923141686) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 1153024868095590412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3408225) (lf 140752388063292) (lf 13624270987)) (node (lf 105015240155279) (lf 95661135872030) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 9298185951520720978006) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 720658413683654676) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925139) (lf 98964972404766) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 1144046255204073502) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 1022425976996937748) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1153024868766679062) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894349) (lf 1080962874132037637) (lf 12684894349) (lf 12684894349)) (node (lf 34638307647519) (lf 8486340042399976734772) (lf 34638307647519) (lf 34638307647519)) (node (lf 23623073880) (lf 140749837393976) (lf 23623073880) (lf 23623073880)) (node (lf 9445881521099734106334) (lf 936849888300892216) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 122887) (lf 3391803) (lf 999903582692556848) (lf 122887)) (node (lf 8560118009301034123428) (lf 1144031962157006934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698537163) (lf 8486466146488078221370) (lf 14698537163) (lf 14698537163)) (node (lf 909355) (lf 7305586271203111387150) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3359083) (lf 1153035866970128452) (lf 81605370723237347941498886)) (node (lf 3288719401) (lf 1135006070465789982) (lf 3288719401) (lf 3288719401)) (node (lf 131955422724240) (lf 1035947769116541018) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507057856721) (lf 1153022669609173012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83573018345606) (lf 125351036698631) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716906541208) (lf 981880382318624814) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401673) (lf 140754333909014) (lf 5973401673) (lf 5973401673)) (node (lf 7986798647) (lf 140752387751958) (lf 7986798647) (lf 7986798647))) (node (node (lf 1288063580369010710) (lf 119852807667719) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 175926021652528) (lf 9371909858729212428340) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076771388835266596) (lf 1022435875957178438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326211) (lf 936853186835775550) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598033) (lf 3162439) (lf 7674701319752812838968) (lf 598033)) (node (lf 11879620749) (lf 1035953267681312868) (lf 11879620749) (lf 11879620749)) (node (lf 12249124504285399777292) (lf 1035930176930496570) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2056395) (lf 1153011674090078222) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 3539315) (lf 1153042464845299792) (lf 10805715087)) (node (lf 3959873587) (lf 1035930175722176542) (lf 3959873587) (lf 3959873587)) (node (lf 14564352149) (lf 1080990362460094566) (lf 14564352149) (lf 14564352149)) (node (lf 958563) (lf 8559982887014198624278) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 95666437537838) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 8412643134799017001006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350227) (lf 124809066578008) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007707) (lf 8560117997202043240474) (lf 1007707) (lf 1007707))) (node (node (lf 10773132748219717271556) (lf 139647037456438) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369576645) (lf 927843783054671926) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 127558584352872) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293453) (lf 122059750637648) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 6789194543922755797030) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1135009369739460666) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 1144031961552699446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 122056529248268) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3539287) (lf 8560280143281303289912) (lf 1138699)) (node (lf 34637770743823) (lf 1135039056419192944) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 9298194954321929224270) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 7674737325460087685134) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 119854821228574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 124809469067276) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 6789194535126662774806) (lf 2056403) (lf 2056403))) (node (node (lf 10805797005) (lf 1144009971924451374) (lf 10805797005) (lf 10805797005)) (node (lf 4228309039) (lf 837768490630168628) (lf 4228309039) (lf 4228309039)) (node (lf 122610245099727) (lf 1022431476434206768) (lf 122610245099727) (lf 122610245099727)) (node (lf 1720444884832141422) (lf 846773497706807344) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597603) (lf 3391797) (lf 1153030367398641702) (lf 1597603)) (node (lf 7046832169) (lf 1144027564110495822) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1144046255204073526) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 1153029266142167052) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 3514795) (lf 1153030369009254462) (lf 1155085)) (node (lf 96218744414351) (lf 1035923578652311582) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 9298194958719975735382) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 828750302298963988) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253525) (lf 3624124423) (lf 1253525) (lf 1253525)) (node (lf 66524279136309) (lf 810743594062610478) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 1130531059751780372) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 8560145016600784257046) (lf 2007269) (lf 2007269))) (node (node (lf 14832279693) (lf 98964972961844) (lf 14832279693) (lf 14832279693)) (node (lf 12819316910) (lf 9371783757939645825076) (lf 12819316910) (lf 12819316910)) (node (lf 827491) (lf 990896378270679102) (lf 827491) (lf 827491)) (node (lf 9408965512754617893054) (lf 1044936279357980728) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1153035865627951152) (lf 1171591)) (node (lf 1400995) (lf 1035947770123173978) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 9371909862027747311674) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176133264657432618) (lf 1153006176531857422) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927820697673220230) (lf 3285391) (lf 8117504250012521594950) (lf 927820697673220230)) (node (lf 11216124826914795094032) (lf 117653515976734) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586579) (lf 9372026973210245202010) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 8560145015501272629268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 131950321729566) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 95665565122606) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 1022425977399590938) (lf 8120901705) (lf 8120901705)) (node (lf 16577781975) (lf 882793498230161434) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 126450682740741) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 9371927873127721943092) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 140750776721478) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 1044939577892864062) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3342663) (lf 8560145035292481929272) (lf 1106053)) (node (lf 12684927117) (lf 125352379449351) (lf 12684927117) (lf 12684927117)) (node (lf 44535523106831) (lf 9298239979323086733370) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 7674638246268285353998) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3424633) (lf 140752388292696) (lf 11879456909)) (node (lf 12148170899) (lf 1144016568389681182) (lf 12148170899) (lf 12148170899)) (node (lf 14832836805) (lf 9372081023002843512934) (lf 14832836805) (lf 14832836805)) (node (lf 974931) (lf 792721505414152214) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 927837189676056622) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 8855401021365870575662) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 17181728928) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 8560145018799807512602) (lf 2056411) (lf 2056411))) (node (node (lf 15369281699) (lf 963872580610506759) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 1035930175722176566) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 140754334580840) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 140751985180760) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 7305739406784581795878) (lf 1138821)) (node (lf 1035920284480454790) (lf 963883579015348302) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 119854821228598) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 1153018271025725452) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3359067) (lf 1153049060304551992) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1144046255808168048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 1144027563506466894) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 999913476015652878) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 125352379449374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713690646) (lf 936826794463068174) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1728691) (lf 6936804516513626652694) (lf 1728691) (lf 1728691))) (node (node (lf 12684845205) (lf 837768495797583924) (lf 12684845205) (lf 12684845205)) (node (lf 8523341871) (lf 1026919677798301748) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530088654) (lf 1022431476971077688) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 14093884496544902529086) (lf 990888685782925360) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3424567) (lf 1153042462026727462) (lf 172037)) (node (lf 12416524455) (lf 1035945571099918422) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 7896134307331279798330) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 1153042460281896972) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 3359079) (lf 999917877283455038) (lf 1171471)) (node (lf 131404458745999) (lf 1144009971319816222) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965201) (lf 1135024762164019286) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992464) (lf 972865490375082004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 30238650343447) (lf 113258623778846) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 8043591159733843034158) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1022418280549646358) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 7969930271034297679894) (lf 8523817079) (lf 8523817079))) (node (node (lf 990879889287708812) (lf 1135006071204577332) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17047216302) (lf 8855364995867386429492) (lf 17047216302) (lf 17047216302)) (node (lf 1876195) (lf 1022425980218163268) (lf 1876195) (lf 1876195)) (node (lf 17249059068) (lf 936852087324147772) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 139271) (lf 3440961) (lf 1153049059767681072) (lf 139271)) (node (lf 11745452171) (lf 119855828107354) (lf 11745452171) (lf 11745452171)) (node (lf 5436383245) (lf 981886981401952314) (lf 5436383245) (lf 5436383245)) (node (lf 1941707) (lf 855771899660582926) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3457393) (lf 999920076843614278) (lf 1187857)) (node (lf 132503030849705) (lf 131948911968286) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728659) (lf 8855473108646722584676) (lf 1728659) (lf 1728659)) (node (lf 141303419117745) (lf 999913476418306068) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410069) (lf 138546786844677) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 8043618181331607306286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 124806382223408) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164312) (lf 140748227035162) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013838499) (lf 131948911968263) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8855473082258443518004) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 140751447810128) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 1044942876427747396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3490125) (lf 1153029269094957112) (lf 1646727)) (node (lf 1062952877965000844) (lf 1144039658738401380) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12322920481182758551566) (lf 8855401038958056620110) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 893029) (lf 8117396132835138928654) (lf 893029) (lf 893029))) (node (node (lf 14027202705) (lf 3539321) (lf 140753059430504) (lf 14027202705)) (node (lf 1482805) (lf 1035941170838618142) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 1144052852273938552) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 882793497961725974) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 981880385338818606) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 981880384332185646) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1022425978070679588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675347548) (lf 1153040262198132762) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526037914533249156) (lf 1026922978682372154) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 1144016568389681206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 720657313635139596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293461) (lf 17181687968) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 8560118003799113007142) (lf 1204359)) (node (lf 2751782949) (lf 1026933973798649934) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1080989262411497526) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205353373736) (lf 8560117989505461846028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 3490139) (lf 1153030368875036732) (lf 11476770955)) (node (lf 97318524510351) (lf 139647037456504) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 9298140915524447191126) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114734831) (lf 999920073085517838) (lf 17114734831) (lf 17114734831))) (node (node (lf 1243006692703223812) (lf 138547525812229) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772698647) (lf 126451891093534) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 124805308383252) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131109) (lf 999900282412793878) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832607387) (lf 1026919677798285319) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705591) (lf 1144013269854765108) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943757518) (lf 1044959920468590648) (lf 139652943757518) (lf 139652943757518)) (node (lf 141304358887615) (lf 846777895753318456) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1220741) (lf 3178809) (lf 8560118009296671146032) (lf 1220741)) (node (lf 15637749925) (lf 117656804851798) (lf 15637749925) (lf 15637749925)) (node (lf 647243) (lf 927843785873408058) (lf 647243) (lf 647243)) (node (lf 893003) (lf 999880490666328078) (lf 893003) (lf 893003))) (node (node (lf 43432789794827) (lf 3506535) (lf 140752388079678) (lf 43432789794827)) (node (lf 8781505959783715651726) (lf 981883680853491742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791167120) (lf 1026940569861783642) (lf 114912791167120) (lf 114912791167120)) (node (lf 132507192074417) (lf 1153018271562596372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47832447049751) (lf 119855693643806) (lf 47832447049751) (lf 47832447049751)) (node (lf 94300641405253634983526424) (lf 9297969756748374245422) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076770979996205891734) (lf 1022435872735952918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 999917874599100438) (lf 8523800679) (lf 8523800679))) (node (node (lf 17044242358287) (lf 102263641554998) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094107697) (lf 8486466143189543338036) (lf 4094107697) (lf 4094107697)) (node (lf 1876069) (lf 124809469526084) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1044938478381236284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335877) (lf 3178821) (lf 999902483717783608) (lf 335877)) (node (lf 11879669901) (lf 1135026961925505114) (lf 11879669901) (lf 11879669901)) (node (lf 7315431437) (lf 8855464078357723643962) (lf 7315431437) (lf 7315431437)) (node (lf 1958091) (lf 990879888481943566) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3391859) (lf 999917878491414608) (lf 3288473613)) (node (lf 1080961229026295952) (lf 927843783054671902) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569923) (lf 9298240002412830916708) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107209818288) (lf 1044957169273602068) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780631) (lf 139646903238686) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 837765196256067630) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388745191374874) (lf 138001461280830) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872496543862660726840) (lf 7010591495007622332442) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8338730055520019054755) (lf 9060679734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778593349) (lf 9372026952319524274228) (lf 6778593349) (lf 6778593349)) (node (lf 61029942616103) (lf 124809469689944) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178765) (lf 1044943975939375174) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646725) (lf 3457359) (lf 1153030368606601272) (lf 1646725)) (node (lf 26941189349415) (lf 1135033558256893957) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609573945547) (lf 981897976518230094) (lf 122609573945547) (lf 122609573945547)) (node (lf 1974509) (lf 7010609502809062080526) (lf 1974509) (lf 1974509))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 1144027563506122782) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854691524) (lf 1022401787203895308) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007267) (lf 122056529330198) (lf 2007267) (lf 2007267))) (node (node (lf 10404368998033136959498) (lf 1035923580867362862) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548469) (lf 1026916380605972526) (lf 1548469) (lf 1548469)) (node (lf 761947) (lf 828753599156125734) (lf 761947) (lf 761947)) (node (lf 114852565098911132447113276) (lf 855774099891798052) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724199971) (lf 1080966174076698682) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023060679) (lf 113257751363638) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 8559964867118130970636) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277079) (lf 8560081973902582349860) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p36713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22b2907c58123fd445e88b87b6a41b15842af863f0dd21dda88bc385241a05cc5f08ac5075a1e7c59e920f23fe1d8c88b520f912e22643e887c9114a202c2d481c9094e02dc06084a1177148360b98be10ec62b1421e8585241a0e149078be30f362e6c0c48bcb0ac2225c44c87d10f92229440585a7038e151409a813f17864846268853ca41f1e343db520d8f6e197c562877113661ebc3a68b9b178604fc90583911e59482e087814ca4131a2c903c7430f1d481618f8f46a4071cac28148d38f6e43ca411c4d509ae00c214bc8fd11fe1f443e4882311a60a5c35c81f9040a17f42fa8bd8a4031ddc39191b517a947fe0c48bca8a83225c3e888d10d7514ee2a087090a7547f6350866aa3f711242228030a3f31d943bb91f7905247d63b2873f0d221e428f9c2c90d7547c62dc86a7080e1d3c2fd51ef875a1ea28f6c239046617528f5c5b90b7a0852463c897118e1574379864ea3d31f44463864ea3cf193c47e890d118d3f5e33f8fd704e60b5410a489f8f9a227a8f2c67923c7160c3b291df0eee478647e87d1112e242c89b51df88861a5c3b286e50dd21e3c261855ca3bb240444c51db889a476622580308987130c44c51d78e32475605583d7022e00c28e9c2f3006146b68d68910a3a31bbc3c751cf8b7616f401851cd895e42d28e5c7410f1d4726482887591b221d28e3c8ff1202234a8e2d10911a1470e268853ea38311043b291bf921e1f2444c890b0fa223f42c187770dd215728dec68b23771d943c851b983b6086a8dbc255057d46d62db8683230520a68ce890a8f9f1f3c41451b38d5e2ee28d8c393173546be1df8322a35b23c445d51ab84960a521a2c3450c9d179e1fa85e6911722f446c888aa35303bc16f51a785ce0d428d2c24b05ce0d5a3c7c7650f1d468e3958782a34315742328897121a21c28cfc897233b243447e482591b220928cdc2130d52085a8ccc05304261aa48b25197919e1f622f5c3cf08150a9602985eb054a085218cc041046607540fb430f861e1c0c18c519580a608d41508212821b13642ba410b821a042c38c405f80ca017c04980b0a3270bac1b151918e161c5c29c518f8a32148438c4f9ba31e3e341188f9aa31f08b41178faea31b00fc0b3808ca31717b4217917a8bdf16e42f7866aa3131ccc189518788fe12fa7f4cfc508363f3a7efd1830cd61dbc0c54fd7846a08cc1394fd59faa3f5c20e8fe89fa73f4c7ef84151fad3f4e20d84211fa5123624683d308113f5621284211fa9461624690faa3071dc4128866aa2eb09348ba517b80a645ea8c0c053046e02328bfc3af0d5a0eca8bec5710cd545ee10b802f081945e6298852b0e3145de2158483098945d635482bca2e70154217808ca2e33fe48b7c6b51fd545b62dc876d0e961c628b5c349011218d28b4c8fb1025458e0299162a2cb08cc8b2516782d607328b2c05303aa085a8b1c217003602328b0c053046a0862433c8f910cd457e3b18845109a1f443e688fd113e157c2b086e90c7e1dfa8aec3a1018207228adc6f70ac545661288279033a0da28abc76b0d021ca43c251558eca1d0c1d48796a2a710e404651518c761dfc466c8fd0fa2211446e83510c961be231dc63b0c821be41a888e111e2212243bc8770c9e1f34466514f921a21128a6c76505ce1d0c1ab912b0f21452e89985a2a293243445244c38f92243a25ec4bd010a130a8a3c4a9087e11928a2c4a90b51450e3b283a30d32092c3ca912b06a9450619683c2869f0d3c58e513f85d60c5a89ec72b0d0a33ae3b5838319d544ee2db85d2a2730d941b387030cb21e2a89bc7650d2e110c3c786ef0ab90d3e1a78ce690b71f3c42d513582ee0d5a899d109114944c609f81c6a25f1dbc26c858f088e15ca896c76f09b2163c223857aa23f1d9489648478eca447c3e888fd2242211c3e4890f225b1e4c3ca86e50c721de2890c3530dd64482895c90f22532404423511f8eca211448583530de21e4a66bc2e506a10d3e88f8ce90ed60d3c38d871f19ae1a043dd91278b1a1e0a675c58d0f150d3e1a78c6519d6447c674876b0f76448e342872b0f0933ae88f837d19d10d3e88f8ce919d61cdc3b283a50f26242c3e88853069e0db41c08bd7198b0ce41e1434f99d61cdc3b283a50f26243c3e48847223e33a43b5834f198a05cc1a982e517ae1a14396878b0afa449a662d11f19d233143dd8f6c998b1dac0bb8cc50b161cac3c5865721fd0d3e67587370eca0e943c9890f0f92237c88f8ce90ed6448c0b9834f02ee33142c5872b0f16195c340857919ae13242d786f8a24b12a42d1512399d61cdc3b283a50f26447c6749125224e448c1b78bd6a24f243c3e488990b16445c66251238e5a1dac8915125a23e33a43b5857d0e56448e3dd8786a23f161488f512186aa19043bc511f99d61cdc3b2911f11fa1f4448583990f25447e38e8ceb0eca19e43bb511d886a18d288dc765112e22643e887c911fa243c3bb86390f1d44661288366a22f11042b04345920223221a1c345010e0d0a88ac71d0cf21de2889c2f1042d44462a4873b221f1c8419c875aa21b1d9c0bb8354a217214c884c90d1215441e395878aa20b1634342878aa2071f3448a51018af21c5c1b450ff89a615e287ec57909be138401850fb87a6104287cc5870ae518be21f83f508e118b6316808b0c5d) (ReplayFast.packedGroup 6 0x49663b6874b0d4a1ea28d1c769073e48528a4c4410afe47fc893c5a921ff452444b48c78e92498a3e5c76f0b0e468a3cac76b0e56449a14bd0ff0f2a2eac14b921d17c10a5e3e58296915b03cc0e647cb8f2a0dec5d542978f962f2c3b3879517561f245f188ad21fe19b432c86550ca619449238385075a1e8c5cd8b3d158a19fc5ed82c90d1e1a0c5ea87230b0a11043bb890311fa0a5c478890d106e225c46385610aba0a340df86ef0dee0ca2923d2470f51495647888888f971e545d586590f951e563ca9254a1f3134c87c5225a18e17048055205915e22028f9c0f70119454642e884e8f2b45443b4879517c6161490288fd11fe24344808897114e48945e5844123e62b12912c593228a2ee23cac67f17b61a2c3b4838d0f2a242c48688fd0b0a48128a8c76922a22f8c92c920511fa2434485867f17b61a2c91252598b0649642698bcaa2a30dc48a852659072493e46c88bca2a343fc32a86510f4e1c2492c8b9b05ce48ec5e187350f5a0e143418bd50e461da433686570efe454447e84cb121a2f2c422924f0af5496632b86550afa160c2b98bcaa34f1da41cf91a68f23242c42287650f221bc41a852558d0a2f82927c17306a548de8a788fca41f1c243d7515b8ed20e1c8d34dc98ed20e2c0bb8dc906a619348ad52058ed219b43bb87230d062f52900c4cb0ab947fe3b491f382ee158287fc6850cfe1ef26e4c38b221921e638a866a8f971f2c5f088ad136626bc43c85690ae20df48ed48798f96497c5f047d19202229a3e5c77123fe37248f986570f9615f490790fe8f971f245f188ad0b262ee4254866d0cae194433f8bdb0f922f8c45685911786164c5dc843f24021f4443c84710c5e0fac5ec874b0f9548063b188fd24011f2e2f985fd0d6e235c3e588ab0b5137263e48be3115a16445e1859317721dc44d985b90b761c545ec841107ea37443d0836b0ad6483c6e451f3a3fe1f245f188ad0b222f0c2c98bb9158a1dc44d989af23a62cf406092050cd61a7c3528bdb17b219c425783f508f221e43e888d123e548163b188ad0f922f8c2c98bb9136626bc21e85850ad215c48ed836d0cf212a43be910508ed474e3b883ad0d5a474a8ffc8ad0f922f8c2c98bb90ee226cc4d786870d1a1a6c3498bdb167a2f641d685b90cfe474e3358571089a112c8e9836aa20b23f448688788bcf16c42f347c9a20a22643e4890f23631d948d89204a20b49545f08765220a493c322858523fe2f2c2ae86ef23621e4a8ffd105249e1a5c5dc925517c222b42c78ac517860e6491b5105a3fe441433686570ca249545f087650ee2242c8df87d1179623f4900857d21fd495e39f86910f1d46ce07480cea20b49545f09105167a09543b891ff24ca46cc2db85b90e2a2f545ec836b0e4619d41c291f8a3671d9492b836d23fe499492c8bcb0ee2441459e82552366157437786e924aa2f844d989af0ef623f43e8890b226e493c3c98bb90d0e0e14335836b088a11248e9c2f123a5496692a8be1220a2cf412a87650ee2499c927890b0fa223f492c52698cc61c4c2bc52678d0e1a5c33584471771499692a858517c1498e09f8328a4c30fd42f151ff82e649545f0920f23fe474690691d0a4af495c0b9925517c2441459e82550eca1dc44d989af030206240c28bcb239e46cc2c08560a4af49545f09105167a09543b28771136626bc1b383851736485492b91db237e2f2a92bc765220a2cf412a877106ce2e6c1c2921524ae16245e551b3887a110c8d9866aa4bf0df43b881890b16440292dc241069544161bd925b23fe1dc492f910517c1497e92f925b02e60e5c34c8765241a1e5292fd25f0b062f8292fc6850afa1dc492f910717c1497e907925aa4bb10d4046525b84fa1e343b88251076e0d9a92cc6790ef9476e3b890fd06d2440417882f323b5495e92a91bf17c149563c6925386fa1dc42c6872b220e1e1c928c67d0f75200e47c8802a32f465c03650fd8ee219a412c825b21f9493e3b29224a49b030475148c99192240443d48439146210a925c4cb0a2949263b883ad0f59491e3858362a48b1a2c3c748cb9196193a921c69f0f4d490633f923f888e47f291ec13f1e8d48ee3a687a6a4730fd486d52378ec61d043c951d98ee21c5c17882f323b215ea91ac7710aea1c5c1b552338f9223fa918c4ab0d7546fe3b384410cf246fa917c7d111fa1de2916c2550cd548ae38187170a0548a63b88255075a1ab41b1870b0f5d489e4868896a3a31d9c2b0855f0c8a4742912d1b10f29488e3b28794a443229c2d4521f896616a290ec37d0ee2448a456c8ad06fa1dc4882c72b2209481690a8b9aa2731a5c3ca51178ee244e2456cbe10b0a22b488b920521e548669068bcaa40b064c7fb5117915a1dc48798ff70356429c128836706d20bc45cd8343212a0efc82a80f3232a073481c815f240942ee34f87ac915b2b144568be1222e161456290bb0f6e1ef41d6879f24322cf290dc8ff1202215290cc771136626bc128837b0cfe0da438a82f105e619ac21e91fb1772030434d84a908ee485e2d4914910f1484e3509182a177445c5f087710f6e1ef434f8fcd0f5e1c2c1b2836b035619a42bb90bb0b022f2a88bcbe1241e445c90990bb03263f3290ac7430f2548363b1890b121e1f443e488fd11324832909cac5115b0e445cd47cd8f9a)) (q (ReplayFast.packedGroup 6 0x91e485890d11fa19b43b18683183e1c8c2c2877683e730b42e9865b184e30243a28b4d15ae30ac38e8b6f185e0eac8fa890b121a23ac7898c27169a2b5c61783ab23ea2454457880d122223c4444890b121a229412381f304323c120f9cc2b184e180460f85fd1a8e07ca123cc2b184e180460f860b0c1217f4604874513aa07e42f0820113a60a1c0f9808d0fe21d5428985170992132c09c8c15180e204a0f9c1f3048d2dbe5a68c09184e1aac2078bfd1bb60fd4041904d21b608643d2902f050a42ba45ec3ab2589174e5b78c2718121d145a686950b6230b43b189d5029630ac2e9871d010637bc31685b713ae22f42f291ed916e24344758f138a921d5a4ebcc2b181215642a49050917b30ac6138c090e8a2d3434a85b102960a1414389d71e1630bc962890b1226243446c88eb117a1d5c28785e29e1730ac604876d168a15642a48e9c9bdf1d1434a85b11bde37b482b8f49168a3a94143903b0bca086c45b802f121a103447590dd0a1e1d5a782c3b72059376e5a68c09184e2b5c2078bfd01a603041fa8e928f7f1efc00a4b6f96de275461585d30ab2309c3008c1f0b6e376c3aa8d472069376e2db90211a8f1cbc8f64c078ede039c0e485a71d263a8c0b9857d091a15e25b7cc2703f217f44ea8c2b0ba6180412381f3183d275e7258d451a8e2d12409c81301c63faa30bc0e31f4d174e31a86170432052c04685d316de275c82b4b6f99ce30ac5918b871e0a32c24ebc14b043218d497089d3984e180460f85b7202617845b7904c8ba7052c10c85d319ce30ac5918b8725b632c22e9cb4b029608642e98ad7169a274c81087550ab240d24e9cc270c02307c3048c09045e035c2f0828704021fc43aa8ddb102604e4781481393ae274c03687d511f6204c6034ddb81ce156474e4c0793a60ce40f38b9903ea3e023f8ce7d20fe103c24a90948ba72d2c0a582190c6a301c2e982051bb62c722e9cb810fe218042f08f231a8a2df479a832f081a2cec1e787310ba5376e1028cab027e0cd47914c07866a40825b7c72f081a0f3c2e94b4b8296086431a8b4b19ce30ac5918b87196204fc7854b4b843218d45a58b4d20760a1c75280e71ff12d2e31a92d88fe32dbc09f8ab08c2f086430b8c0716961fc40af8d93a2e23e72603c6170432052c3f88b4b969e2b6461482c920ae17fc61085b70432404c6c985e1209a103c2068395088a41243358251075d1fc63f892df1e251fc696e92df212e0c7c7a446178432185c3f892d702da3e723f8c08125c64b743f886050d6a2d2c6ed8dd9050e3a645a2c0cd014a273e053866a8fe31fc40b68ff8823b01b408e928d0fa91fc61648b448c2f0864971814b011a035c97292d72026415c6c890411e2a012c30c86170c0a18340a989cf180e2b5460e806d027a1cbc3ea85d311f613dc3f8811f1d7d4b9697192e50c0a0b245a552e5859215645a2cb450a9243c2971d2d925be052c0b192d70d6a421c3aa90e2a5bf4b7c970d01320820c7c78a52dfa5ba1ad4843831f1e794b7681d86b520653c4e808903f063e3c4a96dc205027e3c32782c13f040a3c12785c2051e154b6619a9096a5af415c828875520814b565c582c919e14b4e38c8119259d4b46332825b04b21c6426ec4db09ba00c2967c6650cc602b48e75103805a009422748818d2217923cbc7650d2e11dc3cb910311014b3607584812597029c06752c9809e014c15e52c78ece1d9466a52c58d2a1cfc3cb52c3887e12a423b52c19d120a1c8164b858d321a445c24f4f84a20dec0c782769daf13442824ed380ea00840fb4e3f9dae38fc2378ed29def3f1472b846f1f8d396672c8ef7037e3d3a7a9cf531dfa06fc72f48458ec6211247fc5b10d2a1d1c96047d18fa223fa960c2050bc91e463b18790a57f1c8c33a87798ec61de295ec07b00f2073295dc6a10db5442e88583c2a573200c0be52b7872647da95ac20520294676125915a8ef71d8c3bd4cd78496335a3c8c779233a1e4243fc8d910fd4ace1cb838d12d548be2b5818a908b48bc42252b19212216c1e051f78ec647dc3bc52afa4ca4aa294bc03d00824a5a956c2eb06f20c5a955c03d00820b541268274a5530b8c1968322a54f198436f52a58e2e1412945d28b00d94a8e14f82a706d54a861bd8a0ca52f094494b529f8d3e1ea294ec69d0be93df602080431efa3ebc2e08fa2a537453c429529989a622ee2c48506912f225c48688a50b4521f645d88f110f94a5e1bd8278916b236445a52958d22178a3ebc8e90fae01b293ec06d24fa079a949c8b311e2240a948c16101194a3e15082148ff723e43fd528182d64a0246fc90111be1be23ecc7d900d94a3647d87f0a5171f843ea528981f6050a943c163028d20de4788836a50b1c9c470c8f111c21be2417c901105d1fa647c87e8a5070e341c98bf491171d14289888b0bc51f8647d87e0a50303cc046527f81ea0232525c0b504ed29265258a49011949f68b487d48fb31f6408f88cf0fe920564748814a4f729d453b808ca4f303ac0465277a2160f0293ac16f011949ce16a92718d460afa937c76b0b1a441a284c35524c61592280c5010e021422907c76f0aee15d432f920ea4db49a42bc866b09c2137c129824f006149ae1ea83cf09fd499e07a81cd0112131288cc37b223147be3b686ad23dd498e427885d1141) (q (ReplayFast.packedGroup 6 0x170c22a90ea9117222c3ca8c2c9d2311042b0488b98562d3456b888b185d376e2f2827f20ad222e38e83ab184e1bf633c858523f1123633a877e83e7309c5a68695029607cc37e8c2d185649242468681183e1c7c30091ec891b07cc6ed9249185630240a58c27169a1a54246909723da1ba43a992691115376e0f986fd185a309c604814b169a1a5456b8c2f075623c44898911249e22cc61592490d0a46e438d872923d6498237ec1f3249230ac38e814b184e2d3434a8f0523da180460f8683091b309c6158601183e49248b08b4d13b22b5c74890db091a103c5fe8ddb018203a4749448da49230ac60486ab0ab2152486a848d16de1bf286dcc2b07d6178481087550ab240d2748d161184e3a4481c86fb0bc244ec5b790daa3db30ac6048f492476309c604874523da178a934cc0902963d2491dc50f0ab243c28e0c24b06ad3c1638e9161184e30240a58b4d0d2a2b5c61783ab11e2244c4888f05249e22cc8e092610c02178460f923b081e124c2468b6f0d061bf62db913b0bae1bf412e866aa4c31d142f187570a1e3d22924c2430c69491e35587a69d2330245a68c2715ae1e9c355840f17fa0fd40608e91248703a4069523b969a2b5c61783ab076e42ba782c3ab1e0948565a68ad7185e0eac1db8fd0a3832d3456b91a5985e0eac8d249d78172474a24ec65f093907ce4ec81f30d0a27640f98c2b1812309c4eb85fd0c02307c394913b0f0617548b284ef16de152481ad0350bc24352785d0950eaa43ba5b7c3cf0819275e4ec91c116de30ac6048b4d13ae15642a48de321e218d404182391e160a1c81a4b6f93b22dba905c28d119547064ec81f30d0a4702900c6010ead47ae3008c1ea3a71efc3e351c18e5646e65a68ad7185e0eac3c1858b0b3646961db90bea3431dbc936515984aa474a284c7690a1145363b391a0a26b08f41a34fd78ee245625a2c04f1689222e2d8888a8c7b014c7eb463b8c7a18ea890c763224144063a2926099af1db4923490d8ce24702480c771220123ee3b4913491f30e7c8a6462f8d2618ba440c5b1110123c63b292c491df1dc495148e98ed2335a473c049251123962d8929491c7014c94748d984824a0246bc7672401233e1cd91a491871d9490a48b7886e461a1aac76906a9170e2d785c28bc716c42f141e9807207a20f5c03903d5079e01c81e687c300ec1f040b1806a02c20a2c0490289050e0248142828301240a04121806e0482061c0470185031e02380c6818b011c062420980960822105c04b0415081e0258206841f012c1074125806e0492106c04b0419048e01b8122823f00dc08f43f9809a0fe21fdc04d07f50fde02683f68f271d943c945e58b6217923edc90d0fb522be48688b6910b24344424833921a20ca404c90d10111f0e46787c290c7233c4314817919e205a3f2c8cf0fc921ae46788c290bb233c43547f391d21fca41ec85d1079203e42e880e911b22bc446480d915e2032465c8d91195231646c88d6916723c4477483191e220c2432c8f111652146428886490df214443748a391462312416c8a31059207e451881e9033228c40c47c191f61f02430c8fb10c1201647d88048f7f23e43df481b91f2206a37cc8e70df1237647286f88fbb238c37c47db91ba1be2036c7dd00d91f563ed806c8fa71f5403647c78fa601b200ac7c700291f0e3e180148f8b1f1400a47c18f820052427c84f10ba245c8dd4899874a05dc1a986f70eca0d5432686f10c8e46ec48789011132159289cc76522710d463b4835086af1da41ab43538ed20d4a3bbc7630eed1dfe3b1877e8efb1d8c3be51158ec644522b0c7670ac115963b385648abb1d9c2ae455f8ece157a2b1c7670ac517162d785c48b8f16bc2e351b3809e4b2a8cdc051250d46663b6929ea327013c8d9518b8b724a7288cc771223146161269272a1771db485d51238eda490a889c6ad2491441e3b6923aa1f7014c8dc42a5846a0a9287cc23323313c4e029919a9da71dac8834def8ed6448a2f5c0550bd5351e028920a821b1dbc0864c078ee2464a5a5c0552309123602a848c93a708e48c5421380a6084a10ac0530429085e02982168437014c10d440d80aa1032208c0550821102e02a840a88130154204440f80aa103a485c05521f51eae3b687aa8f531db43d447ad8eda1eb23d3c76d0f4d1ebe3b687ae8433014c10c48c980a6444a2bbc76f0aed15d63b7857486d71dc41b5457b8ede15ea2b9c76f0ae515e63b78578917b1dbc87c47878ed61e1a0efc5bd03bd0f662dd83d881a3013c06840d5809e03522fdc5b90bf505260288148829b01440a6414b80a2052a069c04f01a5033602780cc819f013c067414780a2051a2eac5b70ba917662db85d88bf316e42fc45f78b7217da2fac5b90be917ce2dc85f283ef01040fb43e980860fa21b1c77106c50d963b8836486cf1dc41b343698ee20da22ebc5b70bad176e2db85da8f171dac3c547898ed61e223c2c76b0f091e0e3b587829113013c96648138ec64b1a3f8c0411da5174e33f92aa8a2f1dbc934424780a647aa0f9cc2d184e07cc28b82470ba6376c6158c090ab215243f890ee8ba7020c2e9863520ad1fc62c98c150b0219b43b18683183e1c8c2208777233e4802327c8c90c9d174e0418b4a848f309c3b18b4d15ae30bc12388bc8a2f30ac3008683183d) (ReplayFast.packedGroup 6 0x1cbc31b529f95ae2ff45a680c10d3630ac38e81f3258a17cc94f85faa58b110c1f5847b265221ea94fc1f30b7208e4936c21303b6134438c52698472084a930d1ef258a2fc228cc6a50e96147c28c85f30bf608e4109863703b61ca48b6524d920e1dda876c16706813dde1d783590d0a1e12613d1dd0ab907ce8768c27088e07cc9854c2783e6309c60a8f7724ae30bc93693049eef4bd494f41f383e60224926814b18123ddc6168c2721da49a42c98c2f0d22495c4898911249e22cc9739260a5c71a043948782a4d34c14926cf77185a309c876858f182a30ac9778c1f0c5a4be2876c1f3011202145fe84bd039a12a47f54f77984e30ac38e93311eee49342c993049eef30ac9268c090a9207cc044814b184e2b5c5fe859907ea16147bb50d5915e23aa7bbc9d521aa309c3498c2b0e3a4bfc7a092e321da0f9c397856b22763ddc0df9268a5ff10b421b92fea1ab022c044808522e610ec86a524d98561c74613924d266330bc92b932f921e4ca691992d8a49b30ac0f9808b011202144ea874d26520d24926532989a215540458089010a18b48b984350e5e4ca2996cfef1fc2143c78148dd913e2372995c0a301994ca6282853f264f041c0a35325a46623b2981c23d06914ba6087928982c2051a0f9d30303e630ac9748c2f24da3024944854902de43ba936c74d24d94c8e0b78558a6432ff425e84a921d149b6972926ca60707cc9818c2f25d3309c92b890f24662444459873f065630ac98f8c1f25ea305496d92e8a5eb46fc97a531f8e3e18043ac531d86da0dd41b88b9917e20624175931984a20da2981cc27263230246158549263a164c5fe840f26060fd4040855921a94c76982931983e62b5c2ca859117fa305498c8c2d095215fc25e858d21cd4c6e459889aa63316545fe8591182a110c3a6876d13b227542c08c2b06864b14399931517e21584175817325a24c5e1bc8368a62b489c4529144a6271f5440f8206a62309541b15057a0ae1582987c2e506a548e605180d49e173c2c87b5057a33e1dfa0f9d05703e648e4982930d888e4c2e26993098b1215ca983c231044622020f9cc2720ae30240f9808118564c0c98284470b2630bc348925712262444487924f116648cc26992db185a161c97785791a8e4982982cc091856152460a92ed0afe47b2981cc09184e2ff420784c526030fd497fc4a921a104c60988312a0af07cc0438c2b0c6a415c87b8f0b02da3fda97ec14525f71fec3e35057984e07cc0438081185618d49268c2f24ae415c2c78c15237e30b49778c1f25f315fc300858d21e9415e6179257121e48cc48988b50b3a13642ab92db185a1cac977858720ae1f2a97bc6850f29493656b92f725ca4a3c5a680d3249a2ff297bc74d15ae16542c88bfd182a4bdc965d1ef25954bde5fe8c2715ae2d3410c80d3018239b473e8ea50bc21d54749851f1d394bd69778c2ca4c330ac6138c1f0c5a1c7c3009260a5e7028c8c952f18146033a82bc4ff0cda307c1ed871f0c02170a0f9c1f3184e415c6159289253e4b946179257121e48cc97792db18594bbe3408794a5db15fc22088d6a5d7134c2b952e58d5a441a91ccbfd184e30242079238a5c315fc445521d8d5a1eb282bd057243a302461585590a924b8c9728593185e4b84974cc2d25cf1ca4966c68125994b869708c26a5cb30246158549182a132c9728c2d0e521a043c1857d088247b42ae52e5a53a3052971cc2b184e307c316860121e1487682b8ad7184e16542c78c2f182a495c48791dd237e30b42bf844123fe48745f852cd8b161e0a82bcc2717fa4b34617859d18564b8c61687cb0d02307c31684bd20ad4b8e61592e1a4ae4b7e487923325b71c7496cc58525af19e43bb52cd97fa07cc61392cd1812103c1fa8c2b0ab2152486a52cd95ae1d342c891ef182a4b2e5f892c789524522962c71d0b020dc4955d1ff2547467c3bd462f895218ba94fcc2b184e307c316860121ed4a7638e92958cf2160c6ed9273a33e1dda90ac0eb01a5469643f889c83e707cc5a68ad724e6485494491a5251f1aac8835289985630242ac92878a9243ba90ad2870b2a48542635287985630242ac85491fde4a0607a84c6a4e730ac5a68c27098a2ff404180eb0182086431a8e7d1cda3a9475187550bc23a74749923b8a3e156290ac0f5242947e63e685a29bb7132c2c1888b888215720f9c1f311161d346138c2b24da16545fe8ddb183e18b482bc601095243aa6edc1f311161d349368ddb185a1ca434087830afa16dc2ca8bfd0eda47e489d85eb09a248ec82b8718a3f316548fc526d969a2b5c3d386ab17fa030475180d301ce3fda6edcc2b0e3a1d8c6138739111607cc5a686950b622b5c9368c1f0c5a19d430090f70b2a16445fe8c15018216042218ea50eee034c48280e9249e376c465526d911607cc936874d0f4e43a435584a917f949b63978c27169a1a54615871d03e6222c2ca8bfd15ae03042c88c150b0249a42db874d0eda134438c91f9227617ac91d9057a0ae14fa934c66d0eee241443f92c2a47713bc25490e6a3f32b5c5a68bfd018218d404180d309523a628f6d22723d722942d351b9848618c286dc4430ab9415e08881469e0b043c0a3488b98562d3456b8c2f0756309c4788913116a222c3368685185a1c748fc86831856309c3168c1f0c02)))) (q (q (ReplayFast.packedGroup 6 0x242442d880917be4f261bc934585d64d1496853af8cf2227c48393aea7870de4603447b8f7a11ea9e0c4a9176d4e8e0cc81931d654b461bc93a2935b0bac9688c0688f715f40f98391278605cc23d85990d5626b28a0c133231126b68a089ad25b2242442d880926320bac44584cb1781450644f89071eef4b644d6c7250e460dec128836905d60bcc17889ad13522f4c8fd91b488f71d348f785950afa11ec5b584a90b52229c8ee923327924ec223dc59503e60e442be8f7727621ba423d93c112120dec128885b06d20bac5db880986ea450223dc0c10e9a13449e592d9120a23f443f880908f54f2e2a291f89eef13443a6889d1142227c913887f101e241c45293c10b4e03042a2847b83963ddc221869b08f54f2637492d8a78f067c1b553c38afa07cc9e18e91113e241c450880f25b6071c09f8cb0a78716549e153c5866a1d6a9e1c4410ac2489c452889f120e16a425493c1a5b21c7464853bf888247fa9c1d383038d231e10288c6a77b47ec33553bb8eee20a43c953b985ce4e1a9dbd2d106d14ebe9d78cf28c9319242ae53b586d6067c1b153b3813600c29d8c57d11154ebe38e8776a75b1a5c8aa53ab83ea0c3a9d4c1f50ba94e9e3a785f4a74b1d1c10288ff24cb499419153a385d60d929d0d20d0f254e7e39981330a094e7631f8641073a0b9c0bb835724c647fa9cdc7250ef54e66459875aa72f1f6c47e539585ce231a9c9c1730ac14e461e78504a71f0814816538d81821a6c961538b8cd209da925c13f0e92492a9c4c2e706a54e1e8af8352a70b058c0a55383901e22829bdc23704314d962fe85d4a6431ab412a8cd6982b059428241f3a64207cc60a84d3117a161c2ba8657088e3b4c5fe8191097a12a47f34c15a6f6305499081f30afe4d929c0c1911f594d969b2937f87024df63428ed2a3af1e7c3cd91d723054dee2c69320a6f302140e653778e6604cc281537588520fa29b9c5030a024dc639783e8a6df19342b2536d89a214e29b5c4d10a054da68cf8560a6cf05ac1a4536598562e641a1833921194d8e3e688f4a6c30204263535f85d60c4a9aec4a921c94c661bd9318a6b7057c0a3535983ea4d5e34185daa6ab06248ed53538d0a0e0c3c541f383e64d4689e8c2ca69f22cc424531d8f2644cc2d34ad78a0e05b4219855883e72b5c0f98773263a1ee29a6c25106c54d2e1758718a63b164c5fe8585263a4d1c48393498cf21df29a3c7cd22894d161b4934384aa0eda99ec7730f794c9e19c8304a22f227c48a879295af2b5c88b51ed825e4c9a88bc7bb03e5302633a87230eed2b5e60a857f15ae07cc99e8c2d18561e8460a911709522ff42ca8c09229315248f692eca22f11042d49149114e2fc48ee856102e616341be9116a67b1dcc990c7bd03e54c2e05280d4a5cf094460352cd84b2497e12d88228a3307b413941f38a3207cc9868519264107ce56b81f30a321dac6178c1518564d0c616857f0b1a43ca443c8bd0cae1f2a3b5c74b0d4a1e9a28cc76b26162b5c0f985190ed630ac4438c2f26864cf460a48878e361bec35385950b26302460a84cb0e7615242c092e7110e23b4966511ba236157431f86450eee20a43c7476b8a322b5c3b58593088e134c6178c2b267a30b43e585870cb21e1c2bc838124be06445cc834307660e6419c8fa0a67b14642c78c090a921c742c285190b2630bc2c78c090e824ce699c85a68ed707cc28c86a70b7227644ea8ad7182a4cf4617859b080e1d3c26885f30bf608e46159343185a1dac38c93450a7e15549778636a68b08e40ed82130ed604448fd81470112020431b84c70d02127c157866aa6871cdc9a0d1bf267f0e643c9533d8b2a30242bf92ed244e2294615933b8a92169a99cc8a7114a48cc8848777266f18e43c75335a2121574322878ea59b1d5c289929f8bfa0fac2f9451997fa4a7c617851926161c6c34b8c2b0e6e2d36997878e8a332ff494f8c2f0d2e30ac39b878f122621fc28c81f315ae167c26c874f266a30b421f84a9258611c406083eb169a1aa42f985fb04724b3431b843b086a161c27f53358d2e1cdc96f878ea667134c27f533190521de2962c6a90be54a7e94f92c526171cac61652c58a321644604929f1856152438d91f917f94a7e28c8591181207cc5fe8c2b0a924c2c61684bd0952438c96284d30f96161c2ac868102d24a7c2839329879e1022985c591181230ac982c54925ff1c748fcc58525b212a48fc8906a5f31de491b8352a5eb241c3e685a6a597030473e52c58d4a1d2c216843b0be54a7e352874b0bf617cc936c2390c6d3dde1f581350a7d14665fe81f30b3a16643b6874b0d4a1464042808901160ffc2f985fb087210ec93682131eee00ac38081470a7d49b60f9874b0d4a17ec92c82b3039a49867f58fe108de39927bbc1f30b7249b228cd261185a1cac56b8bfd182a16740f9874b259649846168ad717fa16742cc81f318561a943a5876d0b722d3428c80c11eee17d42f9917903b6084c041823701a639f475287551d393dde9308c2d0b3a16640f992590d4a1d2c3b685b9253e17ec7bb9178a53f08e41098637005e009c0ec8681089e19aa930cad717fa30542ce859903e630ac352874b0eda110c2c0871d24c22d3434d80c1253e4b9c43d847b07d64b142f952e7a4661ddc33a872f183d4b160f985fb0472) (ReplayFast.packedGroup 6 0x3f2aa3cc08309823f245b7806900ce13dc75980b10fc61fcca3bc12505ee0bfc1a38fa0a8eb019c0359463001e07a4a39c8150fc602c2a31c4c11f9201a403384f71d66517e05893f3023d130621184191f8e3f1426080eb1cae518ca2f44c1883e3f0c20c8fc508463f1c2138fcf08260f3c1f494630981517e2138fcf083e3f0c20c8fc5079e104c1f485cf1efe16fc2118fc700d6102c26085dd0bda03dc7c38f9103a20a1ca2f547183a207a2a37c0fd023d517e104945f03d15166241853308112dbe2098b6f1f9210647e284231f8e02042138fcf28c65162a32ceb305fe5192a36c8e70ffb1ff4a35d28d023d1306205862109815196034806b03d651a4092545f903620425b7d45f0aae51947e3841d1f86105c7e28b6f084a3f3c2f68f8702c63bd40b48eb301f605bc7d0808700d201ac20986370b7e173c7bf82ff03a204840f5946990321fdaa2fc55728ca3f1c20e8fc3082e3f145b784251f9e517c20984030c420fa2a33c7e10fd55196a2f946528c63fa2130c6830cd609842ea54658102516e209945aa8c7120c7e6545f8826155ca2f8fc728c3020425f545f8826105c20e8fc526523f0aa2ec2ef00615166a2c84c4a8b7131ca2cc6d11fa1515e04880c6a8ab147c7e65453812602c40bf88030fbd514604d80e5019d1bb637686f5289f46eca26d12b06a1512e128931906f60bac178827704f2512611d81f6a82b47eca0a544785c60cb418154458b024e82a21c0f322cd4976021925ca883465c03687ff10de051400883f6a87f136429e543d91661d62a1dc88d11e950e639988230a0950de31c91baa86b1cf439d8c0ca8671f6c47554318de20d427c9c0db1f2550be04c80c4a85b0374728542b8d32092c3c8542982ce0c5a6c3cdc71b0e17846f0461f8faa228c30f5427810602041a5542582c20d22a11c73f23ea46b4472542181120d225b7c42916dd507e39f91f5263e50764598910a83707440f341ff8b1207faa0cd223281744cc2d448798ee20954357887906d14d0e1b4934306c93a0612883669793057c0a54b7581ce3a023e0c0e701a507fe2c681ff16ea1ee20ffc1ff0f82163466647c183fe2dd43e087cd101a333c1cc857d2816245c2d4885b179207caa0bc12128074a343fe4bc990122f24175931902e6064c0ce8199038e07247098ebb026e04ec06e9402a82b1a9c33554138d3246eaa06c1bf1cad50264188304a75f203c4414b758b1a16245ba4c7d87224eba5bac1ff199a2dd463e87a1193607cc1c8813f2232064c6a38ef498fb326c0f9813f18fa09441bd836905d60bcc5e4814d06ea3c9a63ec1931a8e3c0a5bac1ff199a07cc0ff874d0b2a31f45ba87a1281244649fd88b103261c0c38b885b2819504612a93c296eb15f48f78b75242f12a490b938ca81f08ac8cb540d8ee20e444048d5d26962f22a05d3ed199d1f062be87c10b12333aa04c1ff0afa16442ca914518f9501e38e877aa80b0d941b3870b0cc21ea2a01c09102424fd605893f38fca1fd29f4c2e506de0d4a9eec08105bd4f5e12a836aa7730b141e35255a32e49529d8c7370f254ebe09f874928014c861d69320a4ab22542a950fb86863e820ffc58d03fd1f061cc939c88f7043c0a441ff8afa495423d81ff18de05dc1c591ff0abe193432284430dde1bdc2658357192632cc8a88595122e46ec67a41ff88f643ec67a857d0ab64f743e685a90b4e108c1cc859d0b362a34548925503e64f943a18911122e20dc459885b19e20cd42a883c701c611042ae85610dd21bdc26784cd02ea1d6419185fd044a1f4c3e081ff04062e2467486af27d143ee23d92550afa07cc1c893d702e64bb46598595192612f425485a9115621fc9f983ad04aa3f1c0d5836688f711ec87d81f30afa4ee463891bf27c943ee23d92550afa4ec474886e9099605dc624859525b21f449fa4f778dde19142ae447b8ab615f40f993af08f61d0c1d4859d0f72230c9d0890f122e05cc919885b1eee198424c86af0d4e0edc1b3836b06da0bac87d83c52582202459d5255913e4f743de9254a8030cb49ffc2e306494f1e12a93c726214ee61c8817727714fee128837b06c54f7648a93eca73b245448392230f2618e43728776a4ab227c48388a122a2495467a939d18e244860bb838b22414e7667a855b275d495644f890724aa4e749fd817727ba31ba9fec13f06494fee450857d03e64544407839127f60b9c9dc83571966193409f9382a7f70e448988c48a73b489c452859509a24fd49ce81f2a7ef12a461e53f58afa05dc9fa539d8722489c45288a122a2227443a857d27ee324c6378443273a0b9c1a9836f17ba12a423085a527f30f6c2a2939ea7ef0e442be93b927eb451461e5255913649542ad93f503e64ebc65984cb027e1d2428a854919e14fd644e887f0ab616543a691ef275e4fce649938d171144861b89120a7730dc49dc53f18e6e4eea9f7c7330e314f7e450889f22a224549ef53eda7ca07ca9f5c6a727d31d3c20385f2a7cf10ec31b53e58752230a9f1c64d06ad4f861d58792a7bf0e9491187930c8e1bc41ab53d987564f629eed2db18d94f6e1b988e8a7b31a6491153d78afa3a429eac73911c14f4e1268276a7a3093415f53cf8d5a0eb43d75383a70615829e6c1f5062d4ebe0f9847b072215f422093af0aba1584374817325b2)) (q (ReplayFast.packedGroup 6 0x18ca27ec72f14de1d5474689b109fa0bfc72043dd82c60f724eec04d1d26022c04389dd1d3a149c206802d029127760258e6d046e39f411c8ea50a6e1d544d8832d13b914de0268e930a6e14cc7514537aa365464399804b1cda01347498d1d1a3614daa8dc15f1cc901660268e9300b2017428585270aa63a72a8cc133009a3a4c216842901121ccc282951789a2135c0a44a6f8eaa1704537486390c622524cfc2ff0b82267a29bc149005a527c2f8840c8a5f14bc29b8718a2f70224043917aaa2b08dc10b5513846a090c2fc551185e209641b1550f8bf649a42f9550d8bb608fc89d550b81ce4caa451c6cf0d8619aa30ec61d11461fda8ecc71723b154262658564a7330e4c461833527322442a83c13f1e8554160b5834aaa071d0c8dd54a9a95223aa9f7c4d127dd54063a084cb0dc553fe998878e8dc7160488d46e18dc6194437051018b6244022b7c1c51ca9159e38b85670ade43f41b5519fa33e158aa7ec777233e436aa7dc777264a1d5aa7cc2e30e921f6aa7bc4af0ce21604a7ac77729e7241ca78c7cd0b5153be2f1875707d6151429c54ed880e4faca6f85430bf6466c11c802b042553ae2c887aea9d304fc77f54e787d6129c24d54e582c2052a457c8af11f9538e48288c50d6d47662bd844d23b1538626c8538a9bf101c3a78538a9bb48cc3bc54db8d0609daa6cc43f08e1535e3068756a8bb161c769482b849e094ca2e42cf845e037c05882cf0fc220aa86ac75721aa178aa6ad1bb0c8e0d42a69c75929a322cc46a54cf8c421a7436c54cd8d3e441a3eec8cb0fb9532e17187daa99310d41f454c78b02436ca62c89f120e1df2a61c17727d14a6e94d83c0a9831a2c33984b30d6d52fe0ea8212a97b09141a454bb8d161cdc30691c52375497e38b949924be0da2a5cc44b07d152de1d49130a96b07d43418272a87b50f448854b382da52c607a81cc921b1a2c486878ea95f0bbc0938312a95b09ec13b81ed04a600c2a55c4d30b124ddaa54d1090f1d529e39283730ef152962f090f4a7531a0c9d449ad8ee226b28e2d1c50d6d528e17f81e6a9430524a4fc11302221c62a4ed4910f8d526e07d8120a9330bc412c8368a92f1784104549583de1a0c2ea549382c208dc1a3482190de2082a48c81b040e09f406648018cf618ca251c86f1001127624e84a2a91f1a943d7482d8faa20b41675473a8e63fdaa10c08b2841523607b84c6a91702042ac5035a06a43c2a44c08b010e15629eec08727b9521e0078206a90b05b49bc947aa8e751fca395483885e103aa40c6fb0e12140aa3fc0f50d66131ca3ec08903991fe642887f8a8f705b42ac5473896643a2a32d14f28c7214c1e1545b8d6a43daa2ac16f06913fa635984bc9eff03cc16f808703993d06087919a9caf106c3eb4d5f81160b7a5b7c80924362166338872506ea1de227ac13f17923d02272c8c510b1130632b866904e51216396878a861308a401c804902a6465a130c24527cd03be27284f50e3101862608fc900c23e4413080f701de3f1c704841d28f63f0a130c2611f8610847e780611f2210747e386d50826131a130c0611f222dbc02182611f8e105c2128fc51f9e090c8b9426180c23e4420982610daa131a130cfe900c23e44209804316de0154046823b1efe08d47c381d104823e841e784c11f920fa427b85bf28c901861848fc5082e3f1c0308e0901e2516c2098d5d1abe3f3c7f4842508423f1c7e180f1079e0fa439784bf090a11f4130451b822a1c62030c0610a35149607d811e8a373fa4184c4c11f922dbc2098559098251547e4406189823f2403084f509e2518a030c0611efe08fc2608fc916de104c6ae8d5f0a363f1420a8fc309ca173c292871903ae0c240fb45258c661d3c2ac451b89823f245b784130a3614942ac451b96de13047e484131aba357c72b851b28e61c6228dc51b0ab151ce0308f7f06130c2418394729caf01847bf823f09823f246ae8d5f1cae3f0c27285cf0e3251de0eb81f69caf01847bf823f16de01048b994771d6610747e380eb1cae02442608fc916de01a4033841301621f8c3f9811f01f63bd4a3cc5270ab151de2608fc909ee13cca31d4631f8551d62e681f6a8e73ecc1df8fa08f7f173c31b40618f7e3f0c0308eb309823f24279946388ba3f2a3dfc0611d66130427b8fc8839f048400480b080c31efc0308b6f28e6517c0e78fc5082a3f0c92e8051009e3bd472b80fb0122518aa2fc06900ce002c007945e839f01843df8b6f00aa51cc92e8fc300d2073c3fa9476839f01ac40b81cea8e701a40358239048a3e1c7d081d105fe04943f3d46903cd1efe2608fc900d2019c03584131f9e3fa42108fc3079e13dc75987bf0fc602c4004800b023e0fa43fa85bf102e07a23dfc4c11f9210847e184f71d662dbc03487f3023e03e407d8ef507bb149c0a4406180c23f3c7f4842508423f1c7e180eb1cae02441e7841328ea16fc1f44061a8f23f0c20e8fc701d6395c048806728e6020ca3c8fc3083a3f1c0758e5700c2003c03581cf87be07a2030c091082a3f14033806b082602c43f187e70fbe2054416806103d2073c0e88f870bda085413e82cf0d6618d2030c4151f8a019c030805d00d6104c2df83dd0f7e073c0e88f870bda0854318827d0d660b3aa3cd4790122395c0758fc709823f24a3dc4ef08b2) (q (ReplayFast.packedGroup 6 0x4ca63989358a34f10a499450f983aa43e22f5c4290bd5213e1cf884f234d58763a5950eac370dd416492b110b1579617795e4aa074cc4a815619866a1d62b0bc17326314a6e1c4929b11d1585616a93d2ac270e0c3d88788ac23453c1a8560f858a0f22b06c6390c82513a93ac24124e9218e0aa83cb0a1e0f844318552ac1714a40a448df91be20d419156098a3a0522b03c42301c61f1a2ecc72f0bb158162158483081d56d621a95b4a883143c08181448bf3026ca2886af0199000e3a785f8800301342879441000600043ff8144ac0701240aa87d6ac03022c04286af018f1a8416f400d801a031a15ac257056a273aaffc0eb09124bc2afec657094157ee357849eabf309049ee8348abef173c0fb55f582b61f5aaf9c67f0db957c6074932aabdf198433484a480d319443308272801301a40338008abdb008c1f455eb8fe651ba8a9c24322a557a605580a90cd5579e3979562a4931b5492455e585da00c2af1c0f7097d578624480eb097d577e33c84410b06118293fc15f24fd57763a69198a6971dc49a555db86ea0ce495f9325263d576617682ef23f5575eab895d581d22d12ae9c43f08c157468e386baab9f0b2435c548b8856102a160c08529150ae61608661057147a62d8868923d11cb63c387890e5a0a5a276c68109d957362bb857909b2167aae5c1ef03bd572648288b50b8d571e07392f0ab8b13642c88572a96f4f94a5b880d1229570e25780c11d31570638e94fea1a7094c05648f9849623e274dce9b21be11bc86955bf90061fba3fec0fb0ff956f60a88524ab7714cc0a455638cf61752a35c08701060732434d46b10d1146e3f69562822f045c28d55b9885a0232adbc49528a109ee24480eb019d09c6138865904f551e60b19478a873009400f8019005650e2251c14509460feaabdc16d2af5224e2a9946b112556d62e78632ab67085c78985f2ab6305bcac855af88761562ad6d17b03ed173639985ccab5703ec0a8850b28d956a607d81510fe6047aad3c74d0b2a55daad2c41707ed568e122808cab431624acfc4d30af156760b6959b81ce0732aa9c16d03991ff60a887fd2aa556660b6958e818b024406c80c4ab2f1e843db559582c61562ac9c4d30ae9257e4b0895f01195646122834aab1f10dc2ac4e57809a395aac6c019003e0232ac5c017003a02320e7c7e1039d517e07a84be902b11fc68d406b87a20fa2004c06b28be07a440a88170fc61fd40588009023d56261228632ab0f1a9c2fa409f813e0284335557f8a4655faac2c5cf07d1560e0df942e8fb300dc3ec5581806e056421187d8aaff058c23d557d89a2150aabdc03d01da0232240c481091619aaabcc437098d55de35587ae91d30dbc1c488e8aaeb1c743bc55738b2a4f3a947c595251d49de3a18393065a49dc8dd4497891e125c3355571853e0aac335556f8a1e050aab6c0fd05fe04823dfc4350f7d17362e683188417207c105540f807205540248427281d55ae24891b2aad3125420441eb843e07440f5485d892a4bc2001c85d232e000c1fb41058206041446e8562aacf10a424a9328a2a703dc8a955658546085401380d0aac7026406155618e5a1ca40fb555f8a1e350aaaec0a3239d556e3328279289209daaacc6b51ac933ae34286ff19d5555e0ce81a91a91555617d81570241554e07d8140aaa316dc2dc8bd117aa18145e95541aa82370420e8dd4aa9f0c04a0d554d8da618b2aa5c7f5023d5526072809b0199551e020803d04f1551604980b0a89316dc2de94489a33038c06d8d18aa6354c45ec5429868650a41a45543807600e46ba5541884a10846dc553f83a249f2a9dd53b0fa554f63eb87d30fc6073e94681ceaa774a340925539806e00ec69255378fea0482a9ac30d13b9548635a9520aa670224045834aa97719bca5d55318bfe2f6aa97cbd30c022f5aa96c5b70b7209143198089069527762db85bd13b954ae243840aaa5317046b055278e0e1c4c2dc85bb0a7e14f4241840aaa4b37b46f187551b49548e2db85bd047e07daa90c28710594abe3a3838f11fe0814957551f88620fa2a8dc3e90a09524e16d82450db54ea618f8d329bbf10c46e5c0f1098d34760b7808d048234726a0c3190575347611e82749a3703c425f4a6f90361f1a4eec23d03ed267e39385c1060522566ac8d5305fe347a435cdcb1bbe143c6a0461b85aa1b6a2f8c7b1224514de21c86d501ee131227ec38309db1ca43c543dd830e060c018405d8d161cdc8dd405b8e624ea202cc0491c96346c68e804b1cda013474989dd0be213f4a4f805907ba3a7202cc4ed0b7e14dc0258e6d292639f468d8d1d009a3a4c4ee85f109fa527c2f68ea50bba017402d87550c3621ac44a80592a360522276c537009639b4a498e7d1a3634740268e9313ba17c427e949f0bda3a9418c8e67133e3a74537875513620bfc17c8e411d0a13b41bd87192a3b076c17a499f809639b468d8d1d009a3a4c4ee85f109fa527c1ee44fd809a3a4c0258e6d13ba17b475285f10a6e347468d87030e5e524c18c8e7d1cce13f474e80ef09f23a344cf8e40aa330c648bdc683227529be7528e8d1cce176453749dd809639b40268e931a3a346c4ee82170056076ca8c852f22f60522a8cc04d1d26012c73689dd042e00ac1ee8e9d22ca399c29b872f292639f427e8ea5085e) (ReplayFast.packedGroup 6 0x12faa70c59129c15c7e3a7840729be3d042a1571d865e4242b8dc6050bc55c6639b9244a397130c8e557178b7218b46f6544f87461a64125944e890b0e042425715a9d6197cae2569b88865a6ab89c7a90f561aac2cc57118d060c62b87c66104ed44ee33d913aae1b19fc13a563b89be58ec2b9570b830e11342bd57098cfe09daab2c2352ac95c1eaf481b4ae0b039c067570383124c62b80c683049a1a8c16a86df0db609dc3148d1aadff0e3442356fda14642a43aa9062adf719a4225844d2a8e00c2b7cc58b26fd5b6e3a68718a2ff5b6c8bf96d4adef19f43d88782ac7b1eacb1e87aea68b06249a256f5866a5abab79c1890b160da4b78c6690af15bbe0c4912caddb010401f8316add71ab4a75c74d29d558f634f87bc82bb0574b1e56e9880e1d3c353950ea8270e5ca0956e78e161eba928c90725ad1e1e3c392510f155b9631093ea8abf05dc9ef855e8c971d9432556e3ac1a588ab70d10900b91be61b888468ddb2124376464b8c961be447091510ddb2444a6a464b8c961bb2916c6a3245958863519620adbf1db4356922cadbb062496856db8e9a16443d54d5f810a357ab6cc593248d5b5e0c490fcadab164488354c38716530ab69c2eb06f24c42b68d32527895b3ead38bb2a6cb07843949364828303ec0a88140ad9b366ca8756cba78a532c4755311875a4c42a65c73d2995598e4199662a8671da4173873d28664f12b64c2c52d755b1e35285f290ef21dcae956c587120dbc19c946511d15b0e46288aaad7f0b24b5f56c191664f12b5fc68f0d755af602180410bb55aee1c883c6ad731d3429c56b787220f0ab5ac0e716895ace13881af061d4f1639e93c4ad630cd45c7454185921a3c2a056af9f5a0e443d08fa0ad5b09349e8919328a2075413a56ab8312095498b53d58b624f528e9c6a3076d0fc61f891d2ad53058492d56a7866a58641e085fd058a1b72b52c3710ec60e1c17387490c7623343bc46f5a29e1bd2b51d5e50e311bd632586f506a15a8601e803f036d4c5e1759316ad3f10943eb53fd8e924ff2b4ec43f11955a6e34d88caad330cb4182569780a601542fd56958cd209d2b2fc6892cbd5a4e2208464ad230624b1945e58d12181439c85e4a9c31d34a70568f877a3f2a0a0d41702815a3607e8120ad17181439c875896b72d4c5aa93eb16b559ee2d8967aad13498c9f451e9a3d22342b43c7390bc55a1633b85c2ad0716c434988caad03136438c567f8d5e111c3354fbf877e3efab3ec3b3232558ae1b7962aacf71d14470567990321f12b1ac2ed2c6959de352874b0be958d61279634aceb51949c45673808200f4138567183f217d29e6d3cd15da0e2455a566f805a062ab36c11703154f361c5839516c11cc639893ccacd71d3c8c55669887e119ab33c19504f159961e8844eacc707e495452e786ee4b9a918c68d2461598604180810691597e30286b8ac9359245f0832d1861592619a9648acbb0eb4b2dc25506cd337e6788cdf0c0233a2b2cc60d19d9595e384857aacab2c8456d820515694f5e1d693d691bf16c43a3820511bd594e41988ea82634a240988146aca309041a45235886a18da619c5fd03c217525cfcb9f17c60cb46194d9b80aa10140184d999b3636643ed4b9f86720cd45cf4577a46a19a42bb51938576464c161564fa32259368cd8542ac9700a4067550daa1a18d489d4b5196a20e3c1c88ab496a32b6c1ca8b50ac930ce45ce564786920c52613d1cb0996309c48748398cfe1b7a14ac20506460a5441288388a33093c28c564584aa301ab1ec1070291573e39195cf29a258f2ae7c60d2b9d590e3a19109229e46ec323915a86ab4afc47e914f22121c8c33a92f906aa1bc4b20c647237558fe2fe82c50dc1171633a87230b8958f63069618a86f1cdc38e885510a648cc88494370ef1573e34795ce89c3137c1ee85750aee1384b1dc44d0061137e26f844b0ae5586639e9618ac7311042c19369181158dea148310ac6b07b40ef563385d64c62b18c67f2c5f0944139543da87a0172b16c2450c6d58ae196838720b158a6196838f20b1589e1b8824b257e589691b915aa4cb081493288ff8c0223fab11c3710ef223f48a7838d0e86456c3239330ac2323f43239610ac43093433f866a8a1305dc91187930c8e19143778508ac3f10bc20447278e4e1834b0e52138cfe111c90950578882160c82b54d3a9a61ae2998d33123754f6ea53923727b55876197873d0eb104162678104a82b16e4a0a53b78ee24edaa81c6712a05000620c80009127056444953998e6e4e628a6c4412299213e3a1884ea5370dbc94d48638832218aae7c6712b9d570639b95c08ddb190c37656138d4a5872b05c67d2c2558260b19608a8830554a20527f80a249faab6c1572ad955be0aa956eaa9f087caa7556581d25592a49c67f2925525e1129496a94708a4a51531f8e724c7aafbc1632c1556d611f95b4ab0b122490a5475847e57da924c439249150e611f9474825704aca1c47bf847e1efaab9c4352b09556e3a69572a837087ca0d44fd8d0213f2a67c6532ab544063499100a97f19eca67545988565162a2bc0d928ad3e4e06e8f92a85b038ca1653078e7e4c1a440c73f1101239e0a888e691cb1cfc47248e3846a238a467c769119d17e607285f8a91f08cca5f4059808e01629acc74b291d))))) (q (q (q (ReplayFast.packedGroup 6 0x22be39c86710c0a53ea2f2c6710bca22bc3bb4c5387265d2a61dc3a917e52fbe30285ff19c12e9e1cc931c95cf12cc8a549fb885a10324fcc2c92ee922c622385930ae511864fc89fb08c244f463487250e462e9c4158c5c88c311845f7873d18cd11864588c530b12134c230872f0e5631746348ae70cee16142b984471876319625494f488c322c46298589227a31a433c858525b24d04230818d032e3eec09997d488c322c462984d30af211842238c64a683241c3e688b118a61624269850318d715142d34c65895230ea623c5892b2622f40cb865724dd2b9e57388b118a61ccc3958ba718ce31a419c83750cea5114aba8c6b1206164445997cd188d118648387cd120a21d42698579087a168cba7846091632b9c4588c6b18ce1cdc632934118d14c9e27f81a50a0931964588c6b18ce15fc5738399276237bc488890f267616a441891dd188e12cc97084d118ca1ba437b9326a4e719e42bf86ef0dca49cc97057c78afe487e8df939d0f26227c37792e09bdf229c45291dd22124b8437787929163319c45888a724664b6cbe348b18afe22c46f792ed188e1d3497086f70dde13242d385a90a8a12a42598c3b18ca1654ad387b10a7a0e14634813525b6240c41b974717dd37be44f9227120e229496d8c690f62487c63248b18afe319c4588c3b251e452462348b195ce319c2bf84a90b52229c458923310b64b6c6348bef1bde0cd41b696b6afb31c94a7b54f58e4653d2525c67f149559b6af4966ca88b0e6488593b0a49b4fccade51d1a41a4744a229223113e1b9431c924cafaf11bc79e57d586ea2e9aad1c4392b455f4e19c87210eb15f4633e87b10f295f3e339977eaf9b152488757cb8e824912be4c7370f1d5f1e89e8c688bab1cbc2ea57c58b023022be1c67d0f2907760ee82f4af8348cc3be55d5872615fc2b084c311854c9e395867d0b4e15142c697a324de140c5d3836d02364c9a0ecc23503b20a6c109553f843e54fa061c0910185031e07495d5018e034a93ac4330086013c074927498671c8441888b3288e30ccb0e57bf82b203f408e56d787223e8246ec76725da132c46e54d1a9a2162cb6b57bd8e660c5abddc3b727f55ee61bc97b782664d7e399935ea4a3227c92857b58996436abd9c5fd2f3317149498c0890570dfc09993292f321cc41f2882aaf631c741c3833506e25e74bd7c85507855eb607d87d8af3b0dc4bce57ab849a0b541bf94b4af5344f45f257a78882232abd2c54927895b062a496c0af470e0433e926eaf43132cb52579f8e3a4f14476979da25248cc8ad86410ef15c5e09987330a0615149e24509874a1422a49c2db29255bce2db9716acff0df4b79522d8ee248b2b04c76f2cfd044e0899608a9a3162c1be818906d21c0ca688900a93b012ca4e51d78ee2475abcdd13d0f6d5d9689e9764af331a0c1bf8133265207d413c873107ca02ccaf25765870e5d92bcbc0830c6d4df6220857f08c94d961c1937c8ebb20c4459830326ca1d72bcac651220d5e4e0539664af230b54b56578f886e12fabc6c4a921055b1e3a596c6af1708fc1874bd38c0a18045e95789873a0d5ab5ec6812d795e1e03e8041007e01ec1a4830eaf0b1834bbf4877887e21dabc1c4a92ba5534632b878a8cdf19bc30694d729a25dfabc0c8a70b4548de91b919caeff1a3425786b6aefb1a2435b464f887e193a23cc6a50bea5b1c0fc83eb053211e4902882691ff302445788fea3231db43a687190a8646440b1977ba93e051abbccb210c0a2c92661d32919855dde1258350aeeb19cc918573d8e9e5cf2bb9c78d2ee31cacbb8576fab7a3b32bb3c2d52be5207ebb3881f2ede1e34bb8c58d0f0d5dbe3959766a75704cc9d5576d849e084abb5c3cf07d14f8e89491dd27c55da6397917aaecb0d34bb2461b8cfe1a8c30d57658f6e5d92bb3c78d0f6e0e7c1a6976587660cd48388fd12ec759848b357618d42127abafc6e925c15d7625986730d755d6e34586b6a9b312a4a6c5759896a16a2babc3db273d4ef635093bcaeab1624ac957538b024eeab3cc0392cf207aa9f1d3e30ac95a7633c969caea30fa4283561d8e425872ba7c3db0a8a13faa6bc71f29ad1bb645986ecae9b10cc2835749962204fc64f481f873e0db41c1881f2e920cd4b2188532d6e0dfc563574b866a41c2ba4c36d073e0b9c39e86ed116620dc418944f065e1c84b0e830506060c94191822503d21fdcade41e983a207a244cc5490b45142644c912b0a115d1e19a8324ae8b093435182d5057519168a88917109a227c26591bb0c8a1592ba1c6a305795d0633482bc903f1cf438e96e284130cd41e141e9903e2064104931f03d152ee25994baae7f1f34892573d880e150ab71c2e7073e5b8ab9dc24d05795ce632b865f0db55cde3a786a90be9097612e82690cd517de34e85f68c4b469c2fb43ff8c4a1d3c34e83ff0be523e634c88f88b6b2b7c9f58ae685d316d417487daa9b70944a6d53ff865e4ffab9ad60d26615cce34e874f0c4217cab2bc593088e595cb6c573182220532b97c67f0db55ace0fa96b2ae5b197c15e55038d16540ab38c6a50e9659c2b95cd9b0bf55ca63388776a72f16bc9cb8c08ae4f10041ec5409a812240aa49c23d00d2524a94fc43f0d6e4a7c23857258afa4b8a324c90311fa23849138648ae47527c0a657218872) (ReplayFast.packedGroup 6 0x229c45291dd2212436c46b9137099227c4509874d0a8527de0378055009e15144fb849d13d62b9e254852093ef151425385208cdf1d3426888b88a431604658978080df151433789eb13ee283c63489f30b0249cc03786ab15ce284a037c66f13d627dc5078c6913e6014c00f801d00de00848df8cdd11fa489c6ed89f10b2a1484b958a1319cf495c2304cdda5b6282a658d1dd24664b84374982298d319bc4f5807300ee31a2573c6870d421e3c5738a0298d3163c2ac49f797b632c45018c6913ee19bc4f585450b2a284ca0e8a0a999707347a94cb18cde27ac03980770a8a1cac2c696f71426282c2ac87370b1e27cc49a857f174d31a633789eb00e601dc2a285590b2a24d46348a0b142632c43dd9725174d31a6505866f13d601cc03b85590b2a284c49a8cb10d021514b72846124ae24444598ba7221e15f424289968cdf19bc2a28a0b18d24bbc97f8a0e99631cdc39c8a13170e1182634c073141601c403a8c690e3a1c845078997137e32c449a81cd06925bd2658d7a30f7531a62a2913d23f2283a337c5450cde31a45074c918e724802636c6972f9131a64fb8c2b8e4647e2337cc2b142615144fb8c69170e1184235807500ee282c31987390cde280c33e869f2bc531a65c384610f62280cbfc8a0a985727dc2a28a0b0e3e4e644df4bdb80e601dc2ac4b878d4a1d2cb4b4b239fb611bc7f24a8b8d42195c23f86d895131c74338868b0e6e2a2454583b90776534a545ca890e3a19c4345873700ba50f46348912951319c438e97e92ae9139616484e52d7d23063a18393255122e602880550a85209e5138a2500612096385964e8f9f16248974787aae22d12396c3a527c244ac8e0464580aa56e22f3c69b05ce0e1c3a482050bce22e446091290f9e20f48ce91af2355117e0c4911884c7098c636982919962a2c54494d119e21ef4615826318da0944c148ccb03124c5c1bd981084c7117c67883830e5660a4665858704c61e1a22fca8b1512117c487923308f20dcc5ed882b19ba188e39192d888f316149a4445f84c633cc32283a51645098ec0b826285331364b8f4263b052332c1318b870532164cb2b921d02e62c8cc148ccb04c62e1c35696d5196230ac09f839d038e202c8949389288a4fa41b68cf10b161cb214ccc913052332c89e8589097a33c4254858521cd098e59198291996092c1d082631096209422f85912daa4a3c3b586871922339c0608299040a30aa22fc263109220dc425887f164660a46658cb108be5b649c68c9088bf1d2c6158ce7040a4e52131cb230742092c13e87693052332c3b7882719ce16e43a586a52db25b54648869b018212f421f84a90c9e4b0c23c8cdd10f6220c31187cf053207e42fd85f5234e102401480d51a2e3a2c1a2845f0cda19e46f9866b19e2098c8ab482798561a5459183a1049660a46658205119e05ccb2b8c9101820a644139205271960a689e9827b04e2f6c678858106ea4d24484885b1646482c6155827b04e05ccb198c6d02ee2c8ac13ccf115122a2c2c084410ac2227c4838c0910563372006c06d0fae21bc3f6800d07f11e4634c8790b04b0d0c838581197b60d0c1ba9810b047160c96b5395873a4e52a22cc2b070a0eb4a228c6cb0433bfc3d08f02b03f134cb20c589116146b635584a48c8b230c6154357899619149f18357121e5902440d1f5235a2202c0ec42b0819606e3a091ba8bcf1d142f356a38e661dbc331844d2d456066223859311791bd63b48779120a23f437a97d4a3cf16bc33a91e7257d11a623d81b888c711a431f8462ad2716e42db8632ac4719e42c19692a89b1c8cb1147918f226064375944cb03346ec3728790ac3f19c43bc54d585ca53522fac5fb0bea0f4cb0f5817a27a1ef2c0ac733291e084c11b831084b30bc412c836aa8530c4411b9428b0271ccc18b8313047a4d9a95ac3e50a0d179e34985e6874f0e9c95a520b87222022149c293241560461969062b01f0e3cb0d5117a22e1582b40c76f2d01603635987ba908b1bdc37486470c7221141a8580b8dee1bbc37483712e6b0e34b08d60d2e6a58443bc58098e66010401f8314ac8f1ccc03e8041007e01ecb2358078bf64d042fa5805896619ccb5f44e589ca0f12c01cfc9300339740e28efaafff1a7c1d794eaaffb1acc3de57fb809654fabfcc7390cdd319633a858518c95e7e1b8979eafef486cb5b57f5a38e5dfabf9c7bd251d193e2d786770c9e4b0abf8c1770886457440591dd2252159437b91c0afdf3fcc3d08ff0aa1f1a74a8756158cfe5852a77c73929dd578e36c95e30db55fb62d487d11811239630088e4afd7316440f8c18a1ab180486a57e98d161cdc482890311fa231445991090d721d641de805c98d3231463457e78452171299ad22726695f96616881f18dd5bc6200849aa9af0624b789316a83b1cdcb8c941d29ad5f8e1b8846094df29bc10657e18e6e4cfabefc39311855f761c69430afb71a641cb9222905320a49115431a4461e4c3239430afab092cb4d547d810a51f2034c67f00d21b7aa0bc0fb02a2505aba7c8171081593638086fb2c9a14e2ba5c5ff163d0d561c68354adc71a2c91154f58806543aa76c7432dc550ae1b8942aa88b0dc49c45437888e15ea9a0c42f047e18da98ec90722414ae635394ec98d30efc35c4c67a5721fba62ed4370785)) (q (ReplayFast.packedGroup 6 0x35d40208cf31a9a03f409082f705f60c64a918da91b02370413788411a121f849f040059b761fd43188db904861f5c6de8d9502ae00dc17f8121000a003c93e527f80a236f46ca8157023620746ba82ff2ada04846a680f924fe33ca121cdbd1b2a055c06b80e301ba03846c68d131a123584121809b1b020a8c0664dbb8c6236e440b8dbb1caf038c06e94971b1a344c6c08dbf846a091e15182469b7718c46dc87d71b7a36540ab80370cb6194c8cb804d0096011c6db8d811a2636fc045842d085e091c6dd8dc105461d546c686dd0d6a098a6dfc0370c6236e43eb8dbd1b2a055c8cb80471a2601346db85b90b76102c24a8dbe8faf104c2118417281236ea318cdbd02361c5437f863106fe0c4a318cd611b7a36540ab8631048657246c04631a626353407e8dbd1b2a055c31881210fea1f946c687d727c234223ebcd8d1b7a36540d383bf1b5118c69898d4d1b7a36543188157023600dc38387130e2a1c342db85b90b7a16ec37f82ff05f635d46d48041103a07dca9187f1063209bc6c6808b1b82360468480df009655143f187d71cae50746db952b25a54c4e9898d608c6316dc2dc821d046208b46e08d8d0daa10e43184dbd9b7a3582a9cc22f1cad36f66de931382361c4c37f9312a4ff01ec0a34dc3854e4caa6decdbd1b86353407e928d024536f66e187e11a9a36f468493e124fe36329f0c0df2a8949fe6b082f702d6496a6decd4d1ac236f4b9280fd1b864a3409082f7060227746ba4dbd82d636f4078803d1b8645a40ac81511b7634e421b918124fe360411e95391ae936f66b08dc322d24f846c094970fc2046c38986ff1b7a3424967c1a90a0d36f605795451a9a4b3c0c98dbcaa9b0244058554386020482a9fd2cf033e36f2a9cc1a72a9e36a2a4bcdb901c603846c68d091ac2069c1338da92a9e35d26e1d3e11b854c4e0c985068027525c2f0801307f5370e6c095391a720544989804b006e370c04280d70fa654fc07a8d60aa7f16dc2dc95892a8154e608d8dbf02c21c4c37f814b0a461412a24c0e10fa54c4e11082251b1a55346e04dc3a2ce3582420c04b044a1f4a121c0f304860c7c41f8d388487090caa68dc10eaa36ec408c16d1159184e332865304f1090e1218d7503a2088cb7b833f2e9e079a121c24304fa088c025823b04ce512468482f7067e21046e1803501e60b7c36986d71b72550407091968487090c0a788ad1ac1090e40886130486088c025931304ce342401a87d30f8e1f8440d8207001602c2989c04b1aea550c0e893128c27184c18f91ed1a71090e2db85b90826370c1218dc12a82106c07b86d71b6e45dc6df461386562074309831f1a7234946ba82ff02ae54e402588111b8654fc2db85b9082650741218dc0a83b104ca0e841b2813149c6db483f82be073240ec7150dfe099418994488c2734940ab9539044607e40258d7503a20bfc103881d103645a441f9409067e2044aa687c70c26370208ec0fb02395bde17b94491aea0bfcbc0554d8b6e16e4aa68dc2a5df104c977954090235c7c6ba81d12e5636344088d6110365bdc69c941b82be22b2408cd6110225c7c6ba81d12836528cbc0c2f91a4a068c6d4571fae3e3634b95c0df077e35846849725834e36a2b8fc32b0e2a1bfc1329449062635840b288ac8487090c3698630adef088c18f8206adeb0e4c5a05137807e44da880c03f22015bb630085ff04c5593e32d86652bfb013c02982c2abb70e441c38aeeab9316e42de8235042d4ea69d48d58ab7360244dc555d9a6606fc6885559807e16f42dd80a3021200c29c3c1770b024e1a69dc5b90b7a08e410b4d359a6a350c2f08d3aaa535ecc36e53a9a7523552a71d4e31b895346a688d62aa2b16dc2dd951ea9c737542f08d84a9a335542f08d6c9b17362c6f65445847a5152a1ec6750e465724604541d8842109c6dd54099aea07ac6c053e18b7216f4a8a4d779b6e17046bb4d8b9b1617846e85395a2ae35b2958c43325614d7621d92ef84865a4a967cd0908b236e2958c5b70b760fa294dc339253549e61b78c74975f0dd41b88baea43b1c4c37f8504a4031ce4aed4215847208528e0c43b2d2546be38986ff0a0d149e2dc85bb0a4e10328d6cd730b8236028d5d2b1257d455ea948d52a26f06840c692cea2571d1446e4da58afe33526bdc6650ca609d416a82db048d145e2de85bb0a2d34c66bd8da505fe34c228bc3dd0a2d44060cb8129035a4b3a6c8c6b51b213f6e6ad8d59077e355a7a9cd6d2ab2355a74fc7130dfe37ce219850299e7043caae4cf1886e131236dc6590cc21b6a4d6c7332dda26b2623c43724f127de32895fc8eff50243bf49f186e21df243ec62f10fa440245ec6790e3a1814a7192d6915f439474f846f21ad161e38e88ae80df01bc6788a1280df01cc03b855913ee283c03780770b0e15f42bf89f3117a1cac269912f188e282c32b89eb0a0e51742428c6d00d60db44cb89bf186624422c3c9f7141e01bc02885450b0e27cc67988a7114a27c48ee910913d64b8492b84c92e7a1182679c055009e168c89284a7093a27aa2c3c06f00e201dc45e8587088e27ac25f935c93ef01bc02a805113ee27cc6788a1317b613642a1874f08c2282c4df871d07261bf2678c06f0cdd33763a684d9117131a622391ac8cdf01cc03b866f0ab127c6221805500a2) (q (ReplayFast.packedGroup 6 0x353c07f8d3d1a52079c68580d901ae16e4ae48c1516ce0fe469f8d431a6e34d468a4b679aea35621fcd5c901fe1bfc69481e70ca633cc69383f92a4a091c0d181a50f150fe62db85b9184230a46058b6707f135d62dc8d671ada534468ac755185133ce675881d2b9203fc69481e70b72091ca928c291816361c287886b1a2a12246794c15ab924ea460a88ac9a531c1c3898d290a7d305637f800507b61c4c60a4d4f9a7a342c07080d7000a0f6c38986ff1aca30540e64d1982da346269ecd0b01c234f46b2816d01be22b46c74d3d81ae554c21b8d0b01be036406b8d111aae35ac24484c50dae35ba3ebc00507b61f5a694c42b2a4d349e00283db2439342e6858d011a4e00141ed87130dfe05b42824d279a02346606b81cc9a17340406b8cf899e7013c01f87070e26069425f8517086e14fc2cc4bd7890e27725b3c00507b635dc2f091ac86af1d0c173835693bb16e42dd948a81ff10e407f43f787960fda471c41b232d22560748dc29083091492e47e7809a012c6c143f99bc2557c6e642898dba1ef2123c6d70f79073e3c087bc81370224acd40118b7255441fc96ed0c1a2f5a002cb67000a004468885b70b765324a8a809b09ee359c6b284fb11c5053e1c68460813735b46b284251a3e026c68080e1029e073c0ab81591ab249d46b341cf839e354c6df8d5503a2012c6b6822b0072010c3e9928d048e51bc6a442479b7e3554074804f014633cc699949d0642370c6ae414f8136073c072c6650ca609d204dcd1f0136053c0a881591a66359c21985590a4635aa04dc04f0b7616f4021809b006203e468f8d651ada073c6a9822b048e038c6ab8dbf1aaa0744aa482a701ca0a243f3812085130bdcb54889481cb35746a98dbf1aaa074407c809b01ca347c38987151a660464190819b2922356c3f79542848f35b40e78d53045635942128247009e16ec2de8043013600c407c87d91a3d091e2db85bb009a4dd46b141cf9082363442081cf1ab235b4a8a84f70512359c3aa824704ce09940dd48419ada073c6ac951509de359c3aa824709f62072123c65b0ca63d4c36e8262839f35b4a8a8d65084a16dc2dd823d13ba54d417b830b1a3e00dc9588d6702b236340e7826707d2355c214955701c608bc6b1804d2f7d073e01b84250cca194c680827701c2073c42082471aa93236122918c985b36446f643f98b7254c4aa84011800a00441fc8b67800a16dc2dd947d07d117fe0d18c2c87f316e423585eb1ac611bc1fc4011800a00442ff8b671ac52da62418d6a91c716846b445ff800a16dc2dd951f000a02dc47185ff035236322ffcb671a4e17fc06e85b70b76342c04883e91b1a10cc6e381590326353c9fa946e96cf16dc2dd93748bff16dc2dd93751b89004605b800500220fe42ff88e3834a36022ffcda92a2a375420d866307d6196c05b849f0cca16e44718dad0bfe5724a718d8505860a445b445ff9b5a375405b865b0cca16dc32985b90dba363c15f828b16ce2da42ff8b6a91c734a4331865b016e127c38a85b90b7a1bfc64688e329c6510c6cb881d1af20c5417f8bb4991b375402380b70cb6194c36e8d8f1a3208bc64692b11ba6056464787d91a7a03e49444c8d8b6e16ec646843307d132366cb8dd50b6e16e46e98755191a5bb46434cf982ca0732647c1512f5903fe2db85b901fd320e07a916690df1064afa43f98b6e16eca8f8d6481ff1b548dc40119b2a0014253866307d6196c05b849f1b5216dc2dc85bd0b760fa4045801101fe320a008c5b70b760014253866307d6196c05b849f1aea36546b483e9011613ec68f858d09de36a46b68d6719f2037402385b90b7a004464780ff842e5342008c159006e105c3918c09287a240c115958100da004408080ff10de0fe4b3d95a49b5316dc2dd94c89b2b001405b86650b6e194c2dd8d951b0206ac1f48089115a09da6cac1a91b2935d605b80050afa36046ba4d958342363638985b70b761bfc6f983e89b0316dc2dd83e900ee3a7c09491369aeb16dc2dd83e9086616846b34d618f4216726a6cded1b22376269dc31f138511ee0af847a9a73519c0584527885a149a692c7070e26344e02880550a7d342603a80772d2500160028d25026635840d081a3299d33ee2ca87b6985b04cca6747d78e261bfc27f4631809e4eca189c6d729190a26027955884870784a1e41e78b7216ecc0e4005800a36f46ca811b045a08a46c6881d1ae900163188db91b7a36540ab80051a7203ec1218d09051204843fa81e7102e395a144cdbd1b2a0bfc17d8d7504de36a2121c0051a7203ec02486311b7236f46ca8157023600dc67d865b0b6e194c07081e702420bdc17f82fb1aea207418c95231b1a36046e095410dba33ac18f86b5183e20b46168451051209fc8f341e781f601246dc8dbd1b2a055c01b85b90b761fbc3fa87fb232e104caa084171b6e10342858145063e34ec6c040058c6236e46de8d9502ae00dc3eb8dbb0fea090c0028d13008e1f4c8b483131aea0bfc090800f03cd0c4e3188db904861f5c6de8d9502ae00146898dbb0fea014408d87150b7a16ec37f804124fa0bdc189812101f203f40188d4d013a54fa93ecdbd023620746c680471b2a055c01b85b70632548c6c095211b8100163188db9048636ec3fa87d700a236f46ca8157006e16dc93f8d8d000a) (ReplayFast.packedGroup 6 0x82a49bc5d3144924ce49380190f1a18c42e985bf00f20104021807d00fe098c31b84c70f6612cc91290ea925b1bbc92249278082010c493892d14d9249e0208043124e24b63979356924f249c3188a730e3a4b6c48188b32c32272a493c0190f1a01e4020804300fe17f42ec85d314d2131c25989cb14da01ec03e87bb06920cd484346318e56249a105ca3927d60d3a00cc0190ba62a5403e807f125a082c31b8a9d126618c417b8a9d00f600fc01e8041008601f44f28347065e41d48018ec51c3e425c180845d20c21e048474631803218c2496c019007e010c49689b90e6624dc94c8a60926f24b400c85d3152a2a74550871d1266608c48188b3126e1cf44f2493793721ccc01f80430eae1d642a2832b0a0a1c5cadc493380f601e4020804300fa01fc2fe860d0bb249ea496c0190ba62a5454e8aa10e3a010402185852e52240c459892d0bb217f4b0e89e4925b2a7454a807900fa01fc53a86370c1a131c3d984b321d5249e03d803f008601fc49384d11a79249e01f80431a7d18c631889b88cdb0104021872f0cf6176a2f8c58900f600fc021807f0a0244bc2ac448f8b5e4a1200cc48f12a6123c01f80430be2140400c870109a6134449f893b1a1616344ac4019807e010c2f885010afa123c33689370a0a1c6c399872f0e56249c4a289590cea1ddc48188b30032444449d401980f600642ca81470a7917c63368937091e01ec00c807f0a8a1564268955b0b2a24cc0a3892d2f3e5cf42a1873d12b2252c1f5820b0be225144a7871f0d12435249bc07b007e010c03f8ca28cdb01ec01f8041008601fc6998d391a86358c49b84d10ab214042be8a15147a28a452a97b5113a227c4628907181229b42ec85db0bfa19b433d977f304d28566998d39126e13446a18a51142a4a7450c4a519a6634e46a18d63126e1324268803f008601ec03f85590a0215f438e848f0082353c2ec85db0bfa19b433d877729fa5fd452849379ac634cc69c848f007e010c282854512a64bfc49b4d639a8634cc69c848f0e5e353e4a9893f126e25142c086751812241446297850ba6253a6a1cd331a72123c01f80431a8616242804d4380f601fc2a285592dd6254c1d6892d2f3e24ca69fc58d0a0d34f62ac858d0a0134e624789589a6b449c9764d298b0a5f02685c48f0082010c2c08d0b18124d5c4a24d0b91fa489c6ed48c98ce21df2247c07b00f2073424746c58cf2415a247cd331a165e1c39982f7119200fc02196470e2e14140cf807b00fe156438b87150e1601f41a48019028e1ab46948d350f4e1ebc7d688251eaa1ab43b68079007e00f400b80431a6e398415882a70566033c243848f0cd61b147cd8fd51a72012475c8e0f1fce03846474d39807e00f401980411bfa3a9c7758ef91dda055c07097fa9a6f06fc77f4d3580f200f400b804300fe165406784bf1cb234d469b8df108ae396a69bc1bf1bfa115c77c4d359ea2115c7004d298d5a01e400b87bd2fe61ea40678d289a6716344644d299cca60840df8f569a1723244ed807b00fa0d2c2c685d30f7a3ec24edcd29135e0cb44ed48c98d5a01ec01f804300fe140468588c90f4e156426885070e56174c3de4d29866a0ce44c84d158e2e141a464c03f0086140495e88c900f601fc2ac8019002e16440c596a091931ab403d8079007e005c021807d00fe09541d688c90a02342c8f793cf0ab21654268851f019e464c28382bf0e561ef436985f322c5342e01f804319e71bec3848506919301ec01f804300fe23249e78ca38df61c243a685590a0923261d6803f00864f1c38192a50e1647bc1d682550d5a01ec03c801700fa01fc2ac85950a3e033c8c982bf11925b1c36987bd041618da60ac39116dd2da67a6940d1de92d9e1c58ef693bb1d34a1f41e9843e07a2436c593019d1ca604880d91a72030a318ca9d13ca591cbb282eb1421128e992876084171ca4b5e41eb87060934342954683cf014c02786690cbe0b0a0d6c4292ed5049ea5194692ad903fe1cc838b16c5018e2ca94de80af4fac230400f800a0f6c38986ff001e015c69981a90342141a02bc00f00c6068402b8d6501ba07aa02bc00f00c6068410582671aa606546a481030e2a19940d683691ab6194c37f81af0f16015c00283db0b7203fc9ca81271a2202640f38d630796128cae48d5529a2074423083732cf1128e6a4955d0b6e2c620f3cb6913b9049e2db8267000a0f6c0d080ff272a1c540ca8665035a0da46ad86530dfe06bc3c585b91b7e079c5eb94d1024e11845e8837319b5082e00780630342355c06d81eb9a2204a40f34063801e00141ed87130dfe018c0ce850680c7003c031800507b61c4c38a811903ce082c68f8d1101f6037406d8d651aae099c07f95c91aa64e546aa83f90366356c180812128d207aa1fcc00507b646ba105c713001e00141ed86ff259d079e01e85bd0b7618c2007c00507b61c4c37f8d0b01be34f400793271aad003e6a78d3d1a52079c68580d901ae00141ed85b70b7203fc1fc800f2b92510c6998d111ace35b46aa94d11ac60c842878d5d19460a9c8ab932b04ca54d40da400f9a7a342c06c800507b61c4c37f800f1b7e4c9c688400f87f2353c07f8d3d1a52079c031806700ca00145b394431ace3554a688d630796143c1fd84a310da003c1054b6787f2035c8b38d3287f3)))) (q (q (ReplayFast.packedGroup 6 0x4f9419782e30eba24422f8c73718da2444459897912ba24a42f889290e4231b448888b30e6e258c4be875b065e24c24bec05500a2152449e84d90a7e1c2c498967f103e24d24bccc6d122222cc41b873712c601cc02a805100ea13f44db872112f213642f8853f0e9e278c1a38a8307520cbcb0e82e30eb60c8c2f090790b4241ea4bcc07300aa013c03b859f148215642a48e9a929f07344a749758d021212256c43f095a02ec23b496f89b2015402893330df614fa4b1c59d12c525ae799846f1e75259e03980710399258e0398071227a07344a78a1b145a16047f84959928216044ae495386fa49ba4a7c055009e3f9c730846f1fb9252e2d08fe6915f015402788ae928b4bb48d2862e924755c406341d183a2049a474c499092219aa18ac73306292376291938491b7509c0e648998b0a2bb2427c0e722cd21260b08147029614d4a4f46f1a40a236a336c0172b4518c61e5841507c1185e01a80d90f8d033e24380ce8ba7021404186348b8b502cb714313886e0c4a2e0c037006a37da2dfc68d118a21fc255929e88a722cc41b873d065e587419185fd2ce10c5e21f868d08e1079689e87b8828719fc13b82710cc20784a9440d189664bb491388a5113102b63998377062101fe39982ef062d01f60af8f0480f305540a1404384ae032c0564041a44e453c6e44033802e014494840179396005a00dc46f21b9006675290c1052240ea00bc0190066006c31889891246005c42c890910b6482c4b3403380660b2400b403d86f609c200bc033058a005c01e804100f209c4021801b002e18c45478019130219e49ed407b9cea0a1c80a4079802e00644c0838f13a9010e1bd89fe807f0714777403380fa01ec1a5801900f2005c16f863113b61ef4820401b802e18c400c8041008626d44b189a90ce21a3c1648991135e254c4ed873d2b9e534c4ce85fd0bb1005e00b89af002e18c44da803f002e252c4ca8631136a0dc438e801b006655d201fc675129d00ce48188b32c32264200dc017135e005c2fe8033133a00fc4dc8019003601f430089a3042659da00bc631007e006403d807900fa01fc00b898d15420dd406885fd006649ec95f88fd0cfe453c47492971421034601f8a9d01a219b453a40d18c6200fc55083750e4a4afc48188b32c322792019c0410086174a00bc07d00f60d2c2e080170cda29b400c8017130a0dd433f92bf11fa453c4749297140d005e1ba87250d6601f403f833901a216fc33a92bf120a240c48488b5106222cc42d84530bfa18cc3ac85c50b861d8437881e5083e0c140ac88490da20f0c1e4801900f601e40198017019a07347298617008e0a2c4164849a57e242442d9259070a0f0a229c33901a201ec03c81cd1ef9034602080431092174c19c80d1003225e403d8079039a25141ca8fa10f423eb2068c01912f201e400b8453251e0342229c07b00fe15642298a3281a3034450e92cb1289212619c807b00f200f402181cd1f463ec470286d108ae3e9a2e0c6310b8219b453945c18c622a6419c8721003226244a58a0d11d221244598631263e2a042e085fd2c3227822e0c74b0032006c03e82132315114e2a4908a87471cec46e403fa27a00fc2e08a8f07460b244278959007e2a6403d807d2ce6114c5068377136a0d2c19c904092b3170400c807900fa0b7a427c5c10f1a1ee23c8c733227d17061d1803f0b8244f454c96730cfe0b14aa3978704a226d494d8a0c8b830e8c34c803f06da0e0c2e0824b109e27822e0c03f2541114e39b836d074600fca2782e506fe26d21d1c019007e44f44c4428186e201761d18958807f010c01f890525b64b643118953265229b201fc07900fe00fc35984c7007a12cc3b9878d0f6638d402190c708a601048058dd70d161e442be896b0ce21d9400c88c511961adc35d85fd0b8217645368979050201724b5c4b30ce2244c48788c524661aec3be82c506da59ca3c8c03f0d661dcc3c6807900fe131c3d985850966439a01fc03f04c61c7439b801913021a645a645f18a8a443a01fc03f008225bc39992ad12de010c994867f0cf200644ba85f112d627d434c83970e464cc43a189bc8be319e400c92b306fe010c99480192a8e17c4124879112f125d61b6978692df19e450c896f12ea50ac33f897d06da551c1288375132925f64ba896f0d32286433c93310e6e252c50349758e461c944a7496f943219e400c89630e4a19b44bc8375257e47dc47e897d2212453c2dc8a2523761a5c4b794d512d6484cba98974944b006439b898494330e3433f8019072e4a5c4b54a158e8253fa4e5c37f2f0d2566125879092a71c7439289ae929f19b44ce494b8cfe4a5a49bc205118124ce8a79109074a50c2493c913118a5d6a2f8c03f008259cc18782c5065646aa2ebc049191d174e33d85d683d711042c18c26803318c44a58927126607ac96d88fd2212174c306801927da253a105c04925f907ae0f5820b0be2296a0f5c9271266252c30681eb0c1a006496d88fd221231b449b494b924e16fc00c878d00f201f403f85d30c6e131c3dd803d008638ec866845721d524fe892913318d9082e00c8927126624fc10581eb8ba607aa49fc6770d16183425991c52e3107ae0f58a8e92770ce47d8420b8032249c499871f0e6e16fc3c6807d00fe479494a91bf121a495c49b85d30c6e) (q (ReplayFast.packedGroup 6 0x191600b8644951f005c9aa482b802e20aa540c017277929d600b96cc94e7005cb1d4a6d802e366a270c01709c129a600b95d894c3005caf243dd802e0f7252dc01722a5295600b8d1c8acf005c2b34a51802e52b251ec017259928ee00b925e9473005c8ec4a33802e5052514c017276d137600b84dc944b005c8eb4a1f802e4b4a50ec01723a9236600b88d89433005c87e4a13802e4682508c01722b1283600b91da940f005c8fd4823802e208a4ffc017239d27d600b918093cb005c8b94031802e00c2046c0170119278600b867f2959277634f91d293b702ac227448d8e4612321f9c3f311d5275e3b696da9247005c38882f305e209449de48ef84aa1dc48c982c30576028c05382d70d9a23bc38a892293ab005c966871724be0d8c0b983852741272e1609578937b1c4c384870f0e025c8a3c8c3770e6604cc10097b90f2251142814785aac21e124dcc017086e47ca4dace65038a3c0a4b1c67f12c5236e0b588da90df013443749ad85d626b2412c717104926be1d097f093531cf4ba349a38ece5f52480c72312010c5e255831681a315fc068499d8cea51324ccc3932bb517d632f85f48533163c14c45e58e3a17924cac1512935264607e9554819f03ac06743f7882a0fda4c6c2eb0159010e2248042931316444ee498589b65c9a4c0c59318d1030e06c80c292fb1ccc9a549798e6652ba188c733062125be2c88cdc92cb1ccca1c49638d465e424a7c7212d9524fe01396ac82631ccc09849018ec64e5a324c7670c9123c61bc9344918f1d1c93241058ece041227ac50b09e922be3a792b890431d8cb4e475d86fe5aca320c6572df517c63b3969a87e71c84a6543abad1e3e5a1a7c3932c8500060aa8000841f48cc89482e5294e19041a84201802e58cc1bb87330266061489f81ed104504f63a09734817b013c02a820f093a13b405e813d0b36111c24f95fb0d421a9c10083f3130628ec1a783ab11e224444878837246617c4549838328b917c61d592d90dd6231c0f943f3809e015410784ed017a127409e859b088e57ec10083f30be2495c489890f24664b6489488c52b3e05cc26981890eba283c037872b1da6065c281475d874a2084339875c90433b4c242836d06a6450c17289648ebb262c25996be8e5b062448045f1817a083c02a804f093a04f42cd8447093e1a9c51b97cb12262314afd980512fd0fce02a804f041e127405e813d0b36080422395fb0dca491448a87cd07e612cc2c285a887e71c6c1f9935313150fce38d93530dd61b94acf817303121cb45074201927a01540278447093e1a844a897cb122657ec49288c5300904f605e820f225e04f44aa89410e6e08049b2895c840346fc92b878f129a1a1c09c413d841e44bc05e804f00aa13b409e8a570402161489e8a5e840301cc038801f003a013c02883f314be08042f843f38e6e19e438e93bb0752272209ec20f017a013c02a84ed027a15fc100807300e207341a3c7b71fe508061be8ed2827b013c02a84ed0afe110409e8a0b0e6e1d744df8def0f2616a4488890f122e46fc25988b323ba216c5078a0325c23b4c35086e906da5a9a09ec17727be47fa09cc74f2d2d02f610783470d4e2a1c3508a970d5e263c4908961009e015427684b3104244bc52380bd0b0a2a8c0f287ca817b01540298045009e014479c9031219e3a5409c813d040207ec1f783f3017a275a410c20f068e1a8454b867309661a9c54386af131e1a1c027805500a6298c3b3857f088240c48678e950bc20a348f486b6868f25840278055041e13b4039805100ea127c21e8669088e298c2bf882115462a7c96d88fd244e47fc2b08a1302e64c5c4f3834713760cbc73b81bf1e392086769896100e601c400f801d009e01441be85f18316332a276c6510cae127a107c20f145e44f44a78aa2841f13b44b1802300ee17c410783e9104222bc2cf896f0a8a24fc4aa48218b0a44f44ae4623941e2a6c40f89e288b7071477c420f8be21a5c276876512c601540298023009e01dc254843f07d2188c4bc92c31d2e3a3c7358d171d1621ec43f859f08b60f2c20a83451226142c0e993ad27b2495c1fd8821041d25e6254805112f2259c77c49798952188c2c28697038a44e4489891510fe1f34a6c85ab0a8a143c89e896f14811be637d87010a7d188e02786f88be313b449c8a1f0be244f451645f192fa243c919862289db13b42f8897912722664392932f12fb4f944e0497989da253e027858509521be674a807300e201544a745f18be21be449a8931103e255237cc4ed0b0a17c44b1807300e2015402786f909523a544a7c1cd16451be64f583a50df205ccae6866900e60dfca5a8133115a06e23aec3a9074a26fa340c07300e2253a2f8c2eb09da16dc4b1805500a2161433c85f112721a042cf8a1721ae3d0c3a0850f174d1a06399968113821cd41d493bb0e3a28aa2f8c4ed0b0a258c457859f09b2535a276c5b712c6013c276873312ea28b44ae85f105d612a421f96ab13160eac0608e970f2e167c39a96808be313b44ba895d141e0e94516807300e2015402781cd07663bda27ec39707322492276c4ed09fa2a6a276c96300aa01442f88939145a2664276836d12f21a042a48a1709b214fc38589c12cfe207c4f5468186da270439086810e6e1d724bcc7210d021cdc2a289c10ebb) (ReplayFast.packedGroup 6 0x112c22680309627229c8a24b01a8ca4fa24f8d4f313e12a561f58545238529e65e48f3086a30b941b78350948b112c54a46438b0a190a3e8c5a90fa21df2521c6b3267927860c98f9c93ab1c6427f896187b60012486cb8526ed2406887934f27d123862598a9690270cbc39e875a8d7b19cc25986bc8c870e4c3a1837105ce0d3cb06856391fa27c2275c4412ba907ae044936082f306acc09414f847e091418a413189da1b7a00ac4d509ae13ac38b858d0afa053c00a81310ac6190c5518c7525da2284913885b114a05e41b6836f17ca5ef48c481ed0656208c0598b2d07160f1c2d482c50966278467a4179802a158c2c6814f0c864bb444d81eb09d2204c0bc932917c9204e00a85630b1a053c32192ed113604c463a81eb0b12204c2648ce511c22c045f248e1802a158c2c6814f0c864bb4450885b026231d438b8b2d07160f0c19586e386fe4502321c563026200540a784e90afa190c37183710d0d1b8e63187232529190e9948baf0d0d158e098801503d6053c2c4858d09d213242be8cd518b6158c5e78c1b05ce2404661456389921c94b528c1a85d319cc259977c826300540f5814f09a2135c38b858d0b120ba455183e119aa4bb444d8c3502f22f941bc8131165a166ca744179916605e2174c14f0b1215f42b18c1b0cf20ba43be890910b6298c1008bcf065a5adc58942e994c60dd41744563829e158c4b086428d0f19e4a6292ec8c87158c00a814f252a1c941008ac88ac700540a784d10b1a16242cd89bd0ac60f842d9c7b71fed158e038807313ce0734a7443e18356064c51d42e984022f3a0bcd7cd19ed00560a784d1181e16240a784d1194211045238a43148a163465d81eb1026138c27484eb099215f43218bc70d0e240c47e92270ac605cc5c28c4f0dc60ba4173817902f623842d785b30f8600543fa88510246348c695841f07c11b8e391932919511a1e33c84d1148e27c41008c4e8c871344264870105c632e496d8901120632a4459961d0bfa45ea0f5c14f09a216342c481eb24e632843a48c1a83d732ec3a48c34829f13442c4814f0d0e190c0f5874124e62ef20f5c643029e1a1c37184e909a2132438085890afa2f0c5e58c2903d62434391869104c62f5453c8bd88c87053c37185890b1a204c2688717099215f43928cbf185219e496c93bb120623f41c291090f1e190c34c88e116ee0b949e38c568d0f053c37184e909a213242c4857d0d0e098c99489d4997f1b943a08c29193927564ea8c290dca2432343c4e909a213242c4857d265227543438723185349cc88d49d5993a32fc3a086790e464eec1c98c168d0f13a427587170b1215f41bf8731197e1c24264870124e6446c8df872324ae1e3c3438d3913aa30a48d1846114f23182614cc2114f230a269cd69714f92e161bc8a3a96030b94247414f8b12163426486e3029e227c9708cd0829f13442c68915029e2454bef8c0c829f1d043c9878f24ae0e1434387170b1a2c045c293c7029d2c061c287090e2e1634b4b9283147a4ed253cc62122751b8e2c4858d0dc6132438b84d114f215f458089151a671f3499d4b018e6e15f43c787930d320e145808b79278e5faa580c7370a924cd48f54a79993e4b8444f891514f25f241c2869916e64f1c626881f18191b8e2c484d10dc634cc96d88fd22122c02699c57d0e3a1cdc2a4933896032c049f28c028dc71c7439b84c90dc53476ba685029a2f093cae54d0b812605f266ec24d2ed9332e120823d04e1328e1f4872f0a05323e07d955498d30364aa24c47806a037c8cb4ba78092510420c92fa969b0e4c88597de96470da4a4c871505e62a02107c373041d0a6614c912c9543040c0df817e953b014c0ea84e0950b230c3c99223113e3dda532c2312fcd293611d831091872454b7188c32762098a461c8c3122a4ec45328a4d1861299648a93b1120e160453248c394f2230c53fc67d1da5230e48a88c3276221341b6943106fa2fca1a9c6f706a529e62c68915276215f44838a658f26488c46186e50c721ddc6184a4d922a230a37ac3890de9288622098230b06467a4d0c6eb2c3d1bd61b886f492f710e426341f586ee58cc12882eb0e621a0c0fa9666923b1d9cbd345c7a01a40242f08ffa891b19d42e3848c90e74c648c182f3140d1cb6ba095fa88c70b8c9d24039807244f453f403988c6288448e8039007619e42c2872d287a21d4532890525b21c9441589a08b8f4a4c2e34865a5b644149c6472d806a00ecb344463806a00ec396867908c62a7452644638cf21cb42318a79007600143b7844709a6484cb10846112f60174b208a848e5b19e401a8aa100761cb4526844108ce21cc43285c714ca21c4913846314f22474591882b08c20dcc4d045c7807200ec39185c6964719fc48e803b000a248c9c9931895432c8c396c46314f200ec00292132fc5118e2c2872d0ce200d401d877d120a21d425984628e5b2d34230825106da2a8452684470b121cb25a6c3731342247401c803b105629942c2943c964716045264aa18d662a842308671006a00ec2c1844108ce21c443a9227120a608c37487250ac626840b9963295432a8448e803900760dcc4d08583287a20ac5324aa194f219c401a803b153b160c220877d2392119a54cd54f0602205c3fa8994802f005c6234517802e145a54ac0172d45))) (q (ReplayFast.packedGroup 6 0x109c7068efb1a8702446cd4d2f94c200c40ea97bc9a5b02c4359833e96eb238c09287f5232e311c06d8df091c705640a88efa917f036c73243ef81621acc399813307de00546e5842b2d8e1c5cbde807722ca1cc6b1a80b3104502c635980b101ea55e439848439dc637347a44731826603d46c1850088074c0cbde40f181ea55e409993770a021354218805b07d102c609986b3037a03c4abc813326ee140438b84d508621cc41f4400b82661ccc17b86b300161ad405884031086064c0d481ab22821c5c1198ec11ec2386c446c0fd1baa4f82421c0b11f621acc19f8403880602c400586b50d66605c84347f7809a238a201c0b10d66100c07a87f7212222340d38e2108ba360c83b47f7917e100e0588fb10d661fda058c00b0d6a04cc39982f70d66210c0ab81250fea1f9420180b1032606a40d591410e2e08cc1df8e2327c23daa1c0c6b5058a350a058c4031086055c17b81250fea1f9400586b5058a1acc6978d2d02da0b341df8da101620e040c887bd197e551471a40b19c4602c40e6809116e9368607681cc9a5b34bc201884302ae0bdc09287f50fca002c35a82c50d664ddc69687172282069c0c88d439c6a4f8465f4d2f8d66100c1bf888c917f1acc289888c8807002c35984030b1a22fc3de916e917f100c2c6884302ae0bdc09287f50fca1acc45f8d2f033e5ff470993e11ead34be201858d2ffa0efc7e048bf82661ccc0d983ef0e2e4502201c00b08061ad48b786b30a2622fa696d3770e2e1ef41c0914088071acc1bf8402985b10842eb48bf877e3eda421c00b0d6a04cc39986b31086163461681ab22821c5c45f823381ea08ca616c6b30f7a3aea421c37f108525e61c097fc9087210c00586b502661acc44688bf877e3b22446d1410e2e1ccc0998d1d2501210e359813300163aec35a8eb50fef100c289c3810f79100e8a08717080508ce2638d830465100e0998733037a377c283400b86fe002c7d7800b1f7d0fbe6e58ddf046710dc282400b8d66002c1f78233034e06ac70f908f08ba116483a908501ea360a119c1331d8a014c8a0830f0e161c5c87c823322ca08342f185f31e42387c06f8d9b011e02440498a611cf63d9c20195c687df0fbc09986b30fee0e040d381910a26210cade87f50fca22349f087bd1ef522360d383810f7a38ea421c6b31dc63b7c3d087b88fef0fbc0058053026645044bc830f0e161c5c17690f904664594a4785f30bc61fdc15988432b7a1fd43f282cd077e3894aa68e8290870efc76547f7858a04cc3fb8513908656f43fa87e5077a144a2f1c1330e6606a468e85e290870ef476747f782661ccc0c98d430a0e0f3c01845139c564f847b743efaf720b14099873305ee0fbc2898157024a1fd43f287f70702069c0c883b3185a37fc9f08ee68fef08341df8f248bc755ec9bb45139a5a34bc6ec8ea887df1acc1de8f2f1b6243040af8dd2841b057c4bc814680175ee4162813305ee36f46d0820d1d8a407c005906f0766425c3d09092867f16343de420d9b420b146de82f702a6375cade80fb0fde1fdc3fd881b10860b2416683bf0bae378418f8145067e08343a283ef0a9a1a242f188bf249e223447987570dd2144a6f0d025034e064470a8f590126366a6ebd7b902660ef47678ee307661e8476f400bab7a1fbc40d8321050a050410381c100163d9c0c78e1f01be366a6d0c1330d6636846968ea902be374c7714da1af720bdc6f08dd71b41378616682f70d660ef40ab83bf024a1fd43f28de11bda3c940d381911bfe55147734ded858a37b26f9c15f2b3537b60af8c2d028e0e044bc4c2d8eda1ccc359815f0296051c3a697f324ce1ef4a4f8c2d21d53786bdc83b30f7643026d0c7331b3e36848378f211bb3057c1d9814b028e1d34a4f4dd787760b3483081a70322387c7b3954501fa37563f187f30245374e399814702960bbc26b89d70f753736ad5855891cf239ca0195bc9b8f10b4a3c4dc58a1e28da6e1c31f13a137063b6876f0b3536fe7d68f99077e3ef26decdbd1b7e08bc110901e9b7f36f48078225207d36f61118231045a40423fcc7f90c610036023846f082e00326ddc2312d3d36e60f581469b6f15249254dad8966098a251c71d06ea0ce425195749b532da40e181c11c8534de7aa8d371cc1366e92680b09b2f055c3ec4d919b22365c71b84551c5d365e22b84592195365604183409b23431c71a845d21cd363e35585952de1363625485a31152229c45991dd2ebe1d6a44bc549112e5ed26c3c57f277d3616257868d0886160423891052e51360e21884c69b0305dc913914f26de44326bcc60529dd1bf639286fc86af05dc1ab466d82d603d43364d77849a16dc341866a9aeb13442aa8504802f013c00b4d67886252326b1c7030e2e13fa6a7c15902b63aba331c6630cb6127a6a1c0a301520afa69fc163046e191410b8f132bee17ca69ec0372a79173e0739569092a592a009c81b10ce004a152c1d5054a10d42e7806b04b934ae1c591ff02ee5a2209ec2e506de1c9409e4d2391665f4a17ac02705e933960ed821685eb009417a4cc389664fda65fcf5b1eea1ad47bd4ca98cb21944afe4ca1a2c2077a614c74306450ac615888890cd51dd6220857f0ac118fe31f86e90eea1572607c72506e653b25ecc7372fa52f562fe97d2978f0e940bb91d0970b) (q (ReplayFast.packedGroup 6 0x1ccc35984b70a26359c25e948d0a0a0dfc03b96010e1e1c5cbde83810369144e25b80f1001a04cc69f8241069205840bc44b781e20034120833f001604cc35981b3235208ec0598717273e144c38586b30482099c8d4805b069206b40b092c51b622a621c0c71304d207b41c0423b8366099cbde400d8d661ccc099888d001606ac8a0871704660cfc9cf870b061e08ec07981a90b12163417b82df275609a413e81ad0f7a1efc9628ddf1b62181c38884b71bfa37ec76d8ed91c823b1c76a8ee31d7a00d40ad800c8e231c54388804f2ae229a4bc94dfd9bfa016425b8df69bfb055c0ac908a896f37f425b8e349bfb038406c8e989bef00dca9d488d867e04cc39986b31bee359c44685049bef03c466c46079b62181c81d8223212d33662598fea96eb08942eb461981c2384a308c15702a23bc219fc6110d66002c21b948d0e6604cc271823300120cfc7ce4611801618440d484ef00121864078904f2096115c70b46199022184600486b3001616343de8b751f39181e30c86110c0e33625bac13306fe08eca2a8b7495333aec7c08f8b1f822a6478141799cca384c048817896eb00245ba8df181e23e725bac37f02660c3c00584ef0b1a099cbfe8e131fb2115c7f544d78fde1fa4255945681e31acc19f800b80161acc26b80f116e9375e665936696eb135c005805b06fe04cc5ba93770a021c5c26a914102d64de41f44b75801230b45ba8df11bae385a6f8c4d71bdb05b46d04b759022135e005805b06fe04cc0de8ded01660dfc09993770a02135426b8b7507d201dc3984ded86fe04cc0de80b50016016c00486b3302e37c46f682671f3937b639997bd061e1c5c0b785071a3a37b26f8c23b1f3937b6af6808c9bc316848284ddf9bbe43ac20d90d09bbf109420b90dc9baf00246eb4dd9ab7a04940ac8f10847708ec120830e818b1fbc3f484ab0189375e827845920a500362f0800c9b73394406c8e029a7f36e469f445b88b6396a6dcc0e101ba37c269fce0b01b2396a009c41b002534be7ab8cbf9cca06fc781445b88b63f1a519cf93285a39ba40bc1331a5e45022f1d1c92bbd044e2cd8ff680171acc1bf8113197e002a2e5c98b13c623e4551400b82661ccc8a0830f0e2e002a0bcce131d76366c78140b1907a2282004cdb91a7e1c5c0998dd702f2375c00485e3048a1acc8b58d3f0bc602c400486b306fe005435284d309a2135c38b870f02665ef40f68817146637642e593412c253766389870f013e5c1a519c76b170e091412b83490b3228cc04485cb2c59375e00486b306fe044a6eac24526cd34fe0048d3f0012178c12286b3273e10d4b16834900e620aa6dcc0091a7f178c65fc16f297927d603983488c1f16043e845e386fe183a289c5130c5a178c88e45138d52144a31bc3b327a1183e35980090c1e04cc187823f08764eac31b49cf9e463da40df8e7c92f33f044bac3bf1f61183e307888d8e2e1b8a40bcb8703da208a307c6b3001204cc9cf87bf06fe0c3a2f1c07507ca2982289c70b086a5a5c53083cf07ca49b42fd40b18d66144c0584381abd2208a091c257139e0af2058c00901621acc19f812284c3036c72d4123822609844ba87bc822704cc9bb85010e2e1efcbde40b192f2002409986b322820c3c38b833f02661ccc005c7bf0a0d0026162813305ee02c40048c2d197e002c08986b51db203f409187f50fca0e02089c2f71c762234771400b816200241628c2d197e002c6dc816b02660bdc0d481a701da27d435a822f1db200dc07e81230fea205c0898f3d02a2178c307823d0c8a3754868460fa1423b6439997bd1bbe402a2f1c9f50d6a04cc61680b11db2044c79e8049006e08bc00482c5197e0bdc8718427059a5efa089c2f713ea1ad40998c2d01623b6400482c5197e03f409187f5102e36e40d381a901da002c028860f1a7e08f408985e29a7f428476c97bd00fe34fc80549f59b7203b40d381a9016200241628c2d197e002c0b5813305ee3b8c07e81230fea205c6eb8dd921d6038c87a8f491bc208f432290dd082e11542eb90cd044210cc4fa4de1a1523b8c39997bd201a377e38b954f1a3a27d64fa92dc9bb3375c17b8133016230b47718009058a32fc07e81230fea205c6dc80ed034e06a400580511bb243d46ef823d2af610cc22a90cc9bbf42a477197bd00fe403469fc2ed2a9e34fc96e4dd9816230b48754dd7816230b46dc81a921d643d42d090f09bab0b343fb460f82d6545c9bb4009801636e40b580b10266064c0c78c2d1baa1ad41178ed91c6a037c7828f3d0bae366c209841b0c1e024486880091d32015480580e7047a02326eace3b21d6116487a4db9816230b48b84db199ca4594bde4d2f847a5ef2696c74f22c930b6359981692c31ccc0958961293d2dd60298d2e81630dfc05848bf808e391a2e0c0db01be37c21f7c0fb028902c605880f522ce002a058c0b10d661634005813307de06d42e0843709de131c06b80eb0f7a4ba475d8db9045e3c0c6168fd88b830fbc05886b3097a04cc17b8d2d117e36c46e9939f1b06035c07585c11d762dd47fa4dd38e12491c00a4db182660fbc0da92e9001522fe696813307de1acc25e82f7091236c42e08ebb1b7222fc5ba4db99e02398c70880db1a8536c609981b5021e36e25bac22f16ea397472184270bad2dd6117804716ea) (ReplayFast.packedGroup 6 0x1ad42ab86368d6b1acc2ab80ef09e214a42918dc707f612f4333977a8c6f3aec6e68f0287f703acabc43cb879610541fd44ef9c4a0eca092c0ef03561acc31b84bd27d6147407784ef0aae13c4279819f1a9a1ad421b86b3024a210a6a6c4bd27d610dc6ff46b58a4614a46f5977a8c6f147407781ab1b25147607786b3039d084ebbc8b28824b3fdc0928d2e81df1acc61680ef0b7216dc70f862d1a990496244812481df1ad42918c2d01de069c7fb40ef8d6a058c78286b50a46058c71b8dc70a3a30b43598dcb2b3a554c0d180830ba64f9c3b5872f0a0e051c294802b0222527c07787710cba18dc1094e37985a387c74d86b49c3f1ad42918c2d29663fda6e5d1ed036d1ad66168dcb1c6e069cace816d2aa6068c0c8855501ae1ad470f8e23896638ba70fce23081a387a711c55b1c451ad671b9553010615540c881a302da56740d38dcb185a1acc97186b49c6f372c71b4e1f9e8a373476e4aa189ee364235ad3e71c3e2a8435a8e2e9b9730b43598437296612f46e5957901d63fcc8978383081a34bc0cb8e5a9087144c4214ea9a17a3d140e28ea09d37148c74d4487860e1224243957c92471c5449145c5873217124b1c02712c539de9bd8e7693eb01d44fa4357873e0d5a5e3c581178d3a7e338977e86ab0dc41aa43ef82a20fba6dec4d51b79363e2228d8e9ca3087ca384985888a2612512c36114491dfe392877e917b1a2445e4a758e9e29d201fcf91007e3942712ca1f06b20c1a678c38f07122b2a07fc39501fd199e32e866709492a8671286b51b9a3cf2092c0eb19e103c609280f08133026455046b588b21ad274dd0e928b6415274ac66903be281a747c59b0b3e111cacf4dd99bb23eb2745c6510cb20aea077c0ef0cba17ea168c2d305a20232741c0dd01b238ca73dc1890b3539dea47821b05da0c425c2cb852b3d112622490d29cdf2164992910e9cd704cc1a14e6998820dbc5dd4e63877e425a2edc1ef0bb5398606e80e31ce1397e1268d829cbb037c070904e8807100c8c44e5b8b8205e2722ce45205d36e633895d12c3d17062e08db89cb32984bde4e579a7e05e2726c7a30e21391e15992389c8b0c7c79a4e438b0a15fc5bc401b803643aa71ec6ff0e2a1c4c50f4cdd99ba523c13a4e3b86420c7c838431b9e623c3418d8f229c6f30b466c4e358afe297a717ce991eea06fc79e42a7854e490a4bcc9791f3938ae7ab8f0303823f4235ace171c761ad471a4e259c563afa3c3c4910f0d272e35989cb1c4938ae77186b51db138961608c2d2aa63362711c4b31eea3cf471a810328a5387e87390530d6a43d270ac68908c11a1e2c086869c233bf40e28e5e9163134c4584e0fa36615ea672d16519ca0c52706cd1d1bf9382e1de8f8e88131c5438984089c0b29848c44e038f420c1a700cf971f760efc7d548bf809222fa11dc2ed062903c6078823b1ffa08ac81f4d979fa635646cb8d1e9bff1a0ca864cdb82de336a11ac23519c937f626984df2ea1097e12f826d0cd537ee329866504ed37e632b938a9be31944b874db1904636c2216c42d081d1d861968bfe8bdf093498540c58eda59dcb6380c50bdd1d7e3af86e50ec137667cc83bd1f99374e4cc8acb071a2b726dec72f256936c639792b5006136a6ac6958b0315360e35682bc9a2b281c24f4bd38cae5a525e8c6b317a618345e84cdbaa6615625f7c03110460f625bad6c30d752da6ad687298e5e07da135c2830e5106e60db826b03712bde5f7965919b52bd6026804b008e39a254cc037007600d46fc4233ab5a51dc1194a3380120d0a4ffc23719c926d62128df6917f013445f46118c223a9c0a98eae911b16440c547bf9f8e3e9c1dc8fb681e308ec0784731889e00a4b37471186c21c62387c49d085a0e0230cce630c323c02289c513162e181458a4705885a48ea30cc1c51f9d185e7538eb3038a38f2303c60720ce3ca418f90288c0f181c78d831b1e11181e18e83212031144e306974a89af099c9ab44b78e063452206c57f0b0a2c42204c11913fd002e024800a87031aac250849d088a103219fcafd15ee2bec55e920115e90c1e5b48da91c9a071477242619466038c130429f816a023211dc22f044e08b4092900281e3049407842338b7a1c62092d5191b7903c611482311ffd03161e98408801b185c3f494568017012c0238e4480130024006833f00161acc3998133018a03c409284b3209d049625e80eb1b0612246e98504818b04cc39986b304760a7c0af80c52a2e08ca062c29f01e2002c11d81930352003419f800902660bdc828904f1d7e01647388f5b1c2e108c0ac80e1024a135c6fb80c504fa08740e19049284a5ee41d7429f84761acc14f82ab83d652c214fc0f1001608ec0c9800d00120a7c151ce711eb606fc78a429f81e2002c11d81a9001a0cfc004813305ee413c75f8e711c2e03146ec423b801200346f8407f936a3f42006c00d04824d9c0068241067e002c2c481330d6603c41c0804f01d20b7c1bf882b05460a9cb1a9411047606d40518823273e359c359824101d20b7c15582a3246a0f6c0029635009e028c411829f0e6601fc1838269096e1c1412e83d113b601ac50388e90826043c77090e91e8e40e487b861916e912de6b8871880ff028c03f818a84770a8c0278589026608ec13687310e224e7a1c0c33f0266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f218dc31b063a3dea53fca7f165937066e08ffe8477523c11d92689ff7098c2a48b068a47148c7fd500d8ede45f2805cdf104e237e48da81f6a0133bac55c83351589400e56c8549159d3ffe2cd923f0b3d3d2e77881c11e953ff67fe873d0e862caa7fecad90e6e2b727fdc4372b293f76350866b08fe1b7a7eccf4b1ca606fc77846cd8ee20944366866a9fab03d48bb4fd388fe1b02129c027003a00941298a809f9f10ac68d4fc5a05a38ec7984fbf8a9231da7dbd0a52146168485048018dc2200436f4faf89a64dca771cee321713ea636f86e10d3a18ca4a1d373086a1402246c943091a255a077c0ef13953e962cc95dd0b393e8e34f86a10b393cce37d8f329f3737c46fc849e9f33098c0f98b27103e2ba27cbc4d12afa191429e4f93844a1fda7bdc321204134c612a927080235bcc698801085170a2c8249013052239c2776c659254d3ade35089f70dbd08562f68214965f2cbc9b54ea78a7a2cbc38b8a289a9b0ce45f94b2f8df61c0429e48e3965e0ce45a747619ef635343b0442591c63bb40aa8ea6884310947c990e10842430a212c4230849353e6a78eb71f51328665082749d6f055c75b4425883a10948644f93883e109c8624f2f835a14fa342cceb0d093a561c68f2e96f718143068b7a894b129424e8e95088a281c0f7951e8d0b09443428df11bf219aa7c6c4d30a052e4e5c9833517853e0625993c09efb54bc1314f7b9a9a2ee249dc93b04c53dde196833918153dd61c788089edf12cc69a4f6b89662dd65ba85a89ecf0e1c196967498ef12a42598c769eb31814b9491c71d3d3d5e2fe83eb2d8e11827a9c0b725853c361628f0c8c93132c32448138e42204a1d1c71f07453d4602780550949159626585649733098c19c8b98877b3f141de8fa4923b16c434a891c9e9b17f416295f29e9319fcb534f399e722e5419a8bca9e8720dc4604f3b8e3a1c945e14f3986722f2c1968c1699bf2bdc66f4f338e121412286c3870a191d5e38e87569e5f0e5cb7a4f2d8e6e1d04625450d8e3a1432794cb9d103e2f82792c1ef2ac5212e4258bd68a1b0b9cbcf96a52f3a143441a89a89e430f4c4ed4f1b8e5e44ea229c2e308a53c4e196980e8b7f19cc2df43f187da0fc24eac70713a93c4689d83e72bc53c3605b82b89e1316bc38f94328e0b05a43824f018d460b5441c4047a0da3c04796400d808e0032780c31f20553bf632b865f0db13bee54597609ae335c4a3d4eed91c63ada774c0d91cc933c66788ee89dd70ce41968ad89dd32aa41c38aa69dcf0e541c583911681159e2b3857893ab1bfc38a871313a93656a9981eb1b2a131a688cd4903863442767cecf06e20dd455d4d779f723f241dc8fa88f0712cc3c14d41999609c4186834a8c5735dc1268d408c5318ac314808c9d933b247294ee19dc23de2361c8890d9e1b0caeb4ee1a0aa38e477090a7212a26449f993e09dcb195c32f86dc81ff03fc6e94ee3a16a168485e497ba4061eda36ac0f70daa25ea76fc6590cc21b72090c15902413b267a581c31f41382e7648fb31c163e7a76ec6d70f7138467088fca8bb71a0c2ed4edb918a5d7276cc4470979249e49396e29dab0214bcb40979f923f2c2d08fc6812b025c04a88ca9da71c749f84ecb8cb20af262dc73729521d6253fcc5b16511f5ea64951f0db90d1e3eb83468acb1a2c8e585649297252c7f84789afbe2fc2234c38b17ed0d1e1a384690d0a1eec3c4446994fe0d1e0898a8f068e1ee408984690b0a3fca234c7b91d8e3fdc2cf84831f8207ac2348eca9d9f2bb41b78ac69d9752ac9968c4d06de2f12234c15d08d13b1e7638ff28b670224a30434782262a3c2d983469d6b134c747ce8f0ae916ce75a81130ede16cc2cf84472c420ed43db8fd101fe22641b893cc9d933b241dd83b91f193b267d083bf1f213b1e7f785a11fd5252e4a58fec9d8b1dbc92041138f6e044a75ed2ed113e230a75cc8fd22125f7c5f54eb58f6e3f0270fc4a918811b063608e1e88eb12a423a4eaf8cfe47f274dc6570cbe1b7a62dcaed103e2b6a5a6c3351699306e60d976518b530be1318c712eca30ba72dc3192e66459271ec3972216504a71bc74f2a1d0eae1d58faa9a1b001422e84551a191bb639b838d05ca1bb48874e258d3e20e20b7c16f24b5387e365866a9bff3cd47a485e11e1910de21d84370db9373634e86270be5129635084a49b9708bc11690929b8f10dcaf04d71887610dc3704d4d866a0ce45c84d0799ee31d4bb28c349a0b013c02a849c9a074364a52903685b3281c25042d785ae0b640464bfd85b60b740464b6b96d62ff45db92af191533fe33c858509521f4267ec77d0c7e1dea421c58110852f5e1c497769087477c8f0877a8f570cb45a6478389522be235acd0719fe33f468181d11a0918debca87828ba746ccab840ef870603ba092c589170903be077812510221acc3de8cd88a3b1d343d5429d853a0aa433541cf8ce2574446441258d6603bc21b948c81df1acc07781cf01de04940d58d6e89df2f5c71e412581de06ac092428ba5820a141458e6c890f4bd43be43fb87f6121c0e081c31c95121e72781c51dd10fee7448f31037e3dc2092c0ef033e147407781b319b203bc35981250d6a12f421d84c70ba613443a7928f00e20fec27884f30c6e35c427784868c6f049421d80ef09e6) (ReplayFast.packedGroup 6 0x9e2684c0f12f7534061bc935e8abf0e942af817708821bbc88b4cfb8166010a675c73d27fd334e8f88460814f029c33540578bfa181402b4c2b89a25ae247fcb03160a23fc5554c1badc22342609c2490cd52076128881c856f485415b82b097b704d44d44005800a40325d3c0051ef514b6002852c84a700141294b93800a3f4a5a2c0051b812c8e00296b48d9b00143664a81800a3f72361c0050d85097e002825e8d8300143604a6b800a3b12512c0051d5d0a76002829c8f0f00143c34a1f800a5282091c00502450ac600282b0854b00141524873800a21ca424c005109123a600288e884bb001412e49d7800a275a063c005018d2846002966c93ab00148c8497d800a2a02491c005245923be00295e891930014b6f48a3800a5822435c0052c410ad600282b4905300144be409f800a027a240c0050901045e0028116892f001424b481d800a228a297c0050a5d1f9e00293ee8f170014a4f4781800a2892398c00516891c660028a10821700140854715800a45e2389c005231d1c4600291828e1b00147ef466b800a19aa383c0050e311bfe345971922aa30c2231c32f08c51bb60ff8b248d6b07fc593404186e20102332c6590cc21b6216cc6ab05b1198e002876d0f361c4232dcc1b19a5194e35197668c7b00143b68e4c8c271ce419d860b0eb117fe19a8c188bb719fc12880328ba7001433f877104a61a848c182510e5e4d5c2ed8265140e208c01981090a0916f61c889a88b770b241e345b9827e351c77f45638d1620a446440418082158a2dbcd7908c115de5fc94df1825159e921800501d2174a293c3912261148e344971a8a2f3eb47fa87551fd913be19a826288eb34bc1538e2a873f2bac1cf8ad888133ddc5c943f98afe3dba185c36f1ecd0a2677d849c8467159c2bb4225887e11d20e8c2e72f1105be1b896fe824f0dbc37640f18cfe248a050c0a12cc903962c191bf248a1b9422086ef24a21572055c57f1b19012e35188ee8077195caf140338ee22c8a008c155174d001e0558730800b001c00283f9034217fa002c0070b72001402980551a1235a4a688ceb0b0a2a0a007c50b17b5001601d80e5000e145c019804b07f2003c00286530dfe11740088d0f0f16371c88040118b6e16e42c2857f19a2004466440e58066343401dc5bd0b76001c01d83f88097003c00383f90cca194c2de85bb1ada4d748e0823f025200c40598274807704a405980308067001c6b440118c023302007c70d13aa001e0078073000e06ac4568a1e800f1634007801100e601c403b80330ab235bc0038cfb097d001e0078011006601cc6b78d0900aa013c32d86530cc600ec36e804b0f425944003902880971edc6b7403b8a8a16dc6168a6b152630ac5134033806600ec123800f061600ec69080108077003c6928d0900aa014c02885b91bc635146c58dc51ba100ce00786650e2a00cc693819906d235bc02780550cc6004403895972c9e3442019c00f1ade004468480730512594400340119a12015402887070e2616dc2dc88b917b621ac51f8a35146e18046f3400f802206940078d6a802300cc008803b0356012ca1088d8806700cc332865304ee00ee0d48010806706ac008c0f1002200cc025803b006500460198225006603c41328ceb0022067c00780e51af6049c35a401180660dfc00840f18e2a067401985bd04ce06ccbde86650b72349c078863d02de352468f8d531ab207446aa40f1801e33ac072c7bd1bd100ce332865301e209dc0788fdb01ca196c329819d046608f467580b3016a10246938033086e1ef2119c6650ca609cc078c233036634040cf86530cb6148c07287810f7a1b7400283db0e0e199438685b70dfe0dfc13a831901e2349c309852709dd184e3f38d491b2e347a119c1b30ca6148c332823304e9148e2db85b90a4608fc319843b1a4d148e2918fdb0e2a5ef4a9645238cca194c0d9901904e9049e00284571ac903966f4800f81ca003c0d281ab0352049a007c0e5001e08966b78ceb048d003e00781ab035206940728127a886012e40e8612801f1634025800f1ade565c814404b81ca049c01dc24128aa349a008c16f1a4d003e2c680e50a46001e0d882650366067c6a5800507b64bbc00887bd1af6089418588dd000e001401d800f0c224a2c0254d119a223572008c715062a196c32980109a974d74693452381ca0904a2a830a81cb039429186650ca606bc13b4d21ab2e35746ab83bb1ab5148e0d880e58b1a03942918a1f8cca194c0d482768a4706ac072cd2701ca287c2918dfb0166409250fc7bd1add03960728d6f033e06cc69387070cb61c4c38a870d0ca61bfc3de86dd0a46371c50f40e59a4e10ecb49823f03660392688c0d31a2233c2144c7810cb6194c144412782ce5942025cd510d69001e02580071afa35cc69081271a95004636c80109b13161471a42259b1208c41128d7c9b13367c1118d88a05335746ac83b91ab540960ce84089b2f00141ed80fd1b2d0c2e0d88d26846700141ed87070e261c342db86ff047a0c2c1194d019aae037c680501f8a66052a6a8c0052a8a115c6a8501986fe548a80ac23f06211cb6357872ca02301dc03884c68a47196c329852290031a7c4004ad789a62b5c7c64fff9d365d827bdc4910d421224aeb86de8a5b14d4296897c9eb31c747ac431d8912)) (q (ReplayFast.packedGroup 6 0x3e947d186d30e22599425b95ad1a19002e01d82d52be206140c482db05ba19fc05a825106f627741db8711018e111400587a108fe165436c8d47037607dc19581710a0206740c98e5683ef06ec01d82d5076e0dec05a8189030a031c00585951a8e19fc4ee871108fe1e8436c844504a20b6c16e834302e214040c98fb082e34974ab98171031e09e20ddc03b05aa0edc1bd913d016a06240c280c7001619fc4ee871108fe1e8436c88112b6206ec7d88d651fe506ee27884e30c79002e33f803b13ba1c441bd8d59227a02d40c48185018e11143b8825112fa0b541db83612be20b6c16e83430376002c40881f7093a19142ab89fb0e961dac369958703aa3f5c0ffcfad1e7235747f841f790220c4c7fb41bb85aa06ec252849d22c21b54b6341bb85aa06b43978d171e4a17b48b0400b85aa00ec1db837b068644f405a8189030a031c33f89dd0e2210f41b083852be21acc2e985010afa06740c98fd71532353c18c81f70a0a3b5c38489bd2246002c36b86d31a7e10840dd8fad1fda3ef47fa875305fa08c430f872317c107de0b986fb0e36448c36b86d3037604d40fb90831c3a115c83941f7a0124e0c79c41bb884234fc6a78a9900163eb479c8fed1fea08c43aa9255252a5922063c67f13ba1c4416a83b706c20b6c4ed9665005e0f5c06381bb0a0214143948fd683770b541db83430cfe277438889db005e0f5c1b082db102206ec39786631fed06ee33f81f71fae3eb479c857f1fe1031e1b082db0cfe18f42cc872f03ee3f5c28085550aae2ff201dc2dd05aa19fc05a913d1ab209441bd91192632526451d80330e0604944ee83b70e2200ec28288112f1e466c0da80b30062135c1e980c70f42166436c8d750aae08fa063c70b05aa5264a87867f05b61dc406383431a6e402419f81139cf2420c237907c807719fc88c82dd05b6277438882d50ee2031c1bd9499232a356409293190e16094401980b5227a044c050966507a22ff425f8279036a023c0af9573288600ec8c595970bd606ec0ff426d9a9242220ffcf1f1cf238747618e831b3506ee3b08e3f037656f43fa87e5095238cc7b98c691d2d06ee4b58e4882270deca4c8d5907c60f9c01880b3289502d6097913d1ab209441bd87710226446498c9499024a47b405a867f00660b5416e8bfd05b6277406388ad24b61c440ff81bb0142358c2aa85991a6e1034804908c83ff19fc98c870306f65264097825109f606bc13c944b0c5256b205ac113263247b46ac837b293204943858703223204bc3b888ad24b607fc27b84fb1ace06ec13680b501660ff4018966507c649ac12f829d011a544c358879f097107fe6ac811306f6526416882a9025e22b48f68125223244f40ff81af07fa0a9c2cc8d37081a1e0c7f243fd84da52643b88a0704be21e435583b683ff3564089837b29320b4409788ad227a07fc0dd42d1a91a12f46af842b140e33ec5f741ffa4b622b43de8fb120123fac7fb84b303fd0aa60899319025e496c45691ed1ab20deca4c81250e1628ec88c82a909e63a9c29f82d1097a358425c42d18b2a0ff416886f4897311d43c19009210d0aa6456913d0376358c05984d500621ef44c284750f0610348734113825e44f46ac837b031206140cc818d032a12e427b84f909ce135408982a90f723642154c18d09ee13e427384d50226094427384f909ee1ef49908d5f0ab2275c17883610a3a335c382865f17dd044e128867f05ba2ff416d827908761554ad6951102260aa433186d889ab03dc4dc82db2af112e60978d59028e06540c68199030a0624097913d1ab20dec6b5934d112a35b4042808b0df20eb41548d5f0cfe1c4427f84d5089e12e44b2842f1295259625c849d0f423b1a27fc18d269a0eb41288d5f0cfe09e4045808505521c4427f84b912961b4c763494b92963bf227fd66513b613fc017896516d11be6097837b031206640c68d59227a06146b58d6d2f760d1c16a84d10f7235a41fe86f909fe359c7634d6d825e2ff4a46913d033206346b6494b8f42252a6b6c7bd1d8d35ae385871705e20d846b18031079e0f8c29f8bfd068e1ef4b894d698b3a3fda6b2cf391abb1604b244d5b811222b2154c2a90d3e0b7a6acc2f303024c626abc00904c535561db89dd057904960c481249aa71ab43d446a98d5e1aa42f5424588760234122978a9aa3051c7cb4d1f9cda0c7c7254bd78a92098a2fac1730bea56825c1c56b1a5d18263c5919a87db0fb4304942290971e2c0a646f5876e44621a9d14f02ee0e2c1a98d808be30dc412586f50dce1bac2f8884a869f0dbc1c6832d069e518a5c0c7bb21d118e61d487430e4a0dd45c087790c7246ec48b885b10112e0647e910927c92dfe19683750e4a49dc1e0863929ba2152088c14d0222347a4d0c3a506e624cc10788fd121e447a429d129246626845eb420986e2092c8ad914f10a60e2410440a7a616029c06a4b7d8b020dc4951855c853f132ca19423f97fa19fc128837b2c6209dc11f829e965f05940af8b2e96f72decb768b810c1a2e0a5bdcb7f16f62df26a5c15501f651b26a4c50f20f9351638e94fa9a4f1a84250422b84564012692c25106f64c640ce97089a431cccb1b46df853a1b7a68fd1ed29ca462261dc67f0e21304e33d8c12873f0e7c1d28c3b15d534467808d0f90d622248c24d0d833a) (q (ReplayFast.packedGroup 6 0x241a169c76f28a20aa416992f32366567a1fec24d05aa5854a28927087df2ebc93c43e7975e2f921a9c24f2c2a1a8ca288352876b0ecc93843538cfe0b54b9d81d504e50c4e5f28f2917590bfe094864085bf26dc1b88996852f1624535824f04921dbc223886b0d4219fc14b8bad167e26dc50984e102e6164c5f288f917390a5e223876306e219e44cb8b31142613842c985851d9e0ed45d7839927b236bc7e586991226232c0c7941908a238a201dc6730075010616f800b17c20a5c3ca400b80162eac1b8804117962b14189817302de2f8cc0f82fe8627002c5d5837106262f8c49988fd08f10c4e0058bab06e201045e582df2cae0bfe67f8bb88083160c33c800b1756010456242fd86e202e60bb835311fa44842c0915e80170b7c14b89b300162cf43e48be322264c848f7871906da0df43a68bcb05fe2f82005c00b24a62f845628be304fa4f6437a81730312161490c400b852e254c005403b8d1e0b247b5400b958a0b7c1ca82fd00760d0c05c800b06f625e2005c9b3001502e613e82df04c60b240478d5f291a12cc137403b84fa0b7c01d826305923dfc047403b97c20bf413e877105be0a5c4d9869f164602e42c8928f17962ee42c080c11d420dec0c981a90076536ca2540b99736236c1ca82df13622f0ca428bc9027e13d47918f311c96152c2a383310f46030405c8df717723aacb6c81a5179616047a242fd85be51cc5cd8263299a2f0c09f8ff717923d1a16fc2df07ce0c4a16fd13d17c62f843de829705fa2eac34f8711087a0b7c5e58581136619e465888a7228a2ee407883ef0ac2227c483877d06da176c00583431e9e349470043ef85fa585c5d543e785be2f2c8df91b087af2274489892d0ab90bf617e8313a27a2f8217ec37105f90c260b9920c85fb0b7c5e58581158a05dc8af82fc85ff1a1c5e142fd9b92227c98e42df85be0bf417f85930f6d0bfe16f87b717720b7c5f0858505fe22ac8a242ff85fa12a416f8be10cf216145628297136621fc9c68b3d0e3227c45d542fd85be1edc16f8be10b0a16244588bb9095243942d994b11fe10be67e4926721610b7e2c59364810b0214044808b1aa10b6e395858d185a18da151c22d04621ae2137cfc70f423faa04fc4b30b89010e04f804284cb498c6c3420b87220e1c57441f79ebe3c640df8e7483774d6c5e4817f8e9a1e2a0b8c6090a524e120abc7b10f95040e0d48df8813311042b2400f801e27d473e40118ff2047a007c05300a2392c68f800f0022040c04c8e40820704cc008805300a2347c4c940118206399c008826f04ce3a14090c3bf011d004617b80210206399c007805300a2347c73682231c96054c02a8e9300b237d401a80111c820fbc17d87ff1d0a099404780df188e1fdc20a8ea528ea3a32008cdf5006a014c0288d1f1cda088c02a8e931c96048427981a503323a7477480111c9d04860398df51d42399422c94b11d31040e17f82f91c823a140d18e64801f014472580551d26143c0078e9c81af0b7c0474099a82e0fba048c223063e082a047c0911f3a02640ab808f0546039c67c40999f3a055c047809105463c547ad81c12092213c82090551d7e026470b81a72b6e5524822904d0566323c80987ef063e1feca20959d20a102667ce8157011e024482a82a301ce02640d59053039a0224af082fc81333afc7ce8157011e02441518f15109e41048228c8f0fde1fd43fd809907de142c7ce81571e2a023c0488f5b20aa0a8c073959d039a414404494410b9e413204ccf9d02ae023c04882a31e2a3d6c0e09049109e410482a831f20260accac2948f209e397480081bb0611024682a8f9d02ae3c540c6818f1d7e385c04c8e71012203646cd40999f3a2784829959d2bfe41442d0904e811f3e7406b905120aa0b6c0909053011e3d6c0c78e1706260bf2047cf9d02ae3c5406b905102aa040c0fb8ebf023e1fbc40187e905b6143c826850b20aa05c42cc855b02fe026404797051ce104867ce81571e2a035c82882db0a1e413482a81931eb60f5c0b881210fd50f5e7ce81a91c2e064c7ad809302ae3c5406b905105b6142c82a81f71d7e040c0aa85990ab605fcadf811e82e312540b841219f3a06a470b81ab208a064c7ad81f71d7e040c06b9051251a2014090836f1a150b6e0fb8ebf1f3a035c82881571a963c520fbcf9d02ca07dc16d43139f3a03d40ab8f150a1e41342158483097d07de7ce81a520a6378406bcf9d02da52c418990531f3a06a470b81931eb6069475f81ab208a035c82089910fea1f9472e954481af3e741899053035206ac0c981571e2a069475f815122ce035c2c681f686273e740b68313209e11646f68e16862752c47ce42fd88b2413a16dd4b1209d0b46076916684a717a4249948282e339c42358483285e3984827410382ae3c5408180fb04a63d6a0abc15f02e237cc41f8e7101da385c0ab87e318d1055e8f68ebf28d6509482081572bd50aa61388df11bf218aa0fbcf5b208a385c14e87f32d1a264417b830120823b3c800823d293207da14ec7e32a89094e0c68ebe83ef0bdc80541bb8846105c20e9051209a412c24a851f234d05c67828f5a818f19fc12940b581f60c2417f9536801700ec0c28189016a44f41bd800b27f61c2c07880c7068658f43db90bf212a0ee485340c78e06544416d867f04a2) (ReplayFast.packedGroup 6 0x27ca146ca57237e495c3c987351a7100e604b97c3007104e604b97c28073025c027800f070a014c028849d2272244c488890f116616e42f485cf007204e42378f3d20660c7c4f1413980aa014c0288e4513c500e639b88b50d2e1d9404b804f001e0e1402a805300a201d403b83ed007217f431987570d3a04e41a2846f0846373c8178e450446273448c867505190d1602a805300a2434479e90330a1e34ea01cc6970eca015402980511bbe17dc01c8a670b5e19d4532828d1e7a370c819428d809e003c02a8053008a014406e846f08da3cd48178e45068a054c1468a6e87db493c04b804f001e0154029804500a201d403b85dd07da4c1c3198dff02a618dc48d86070c82434406e8dbb0faa1f8c40c8097009e003c02a90d101ba014c81786e11ca2171c133954d1c61190623785e12065181e30394228c6f1804472860788de43aa2dcc0970b72174e54d85d30bd3015402785e9001d174e19a89e28b73025ca5f85b914fa1c742e9833513a1174e34b804f001e01cc02a8c5b0ba617f4370805b24b516e62dc85ce8bd327d42e945cf812e173c78089868b9f025c027800f018225520a2c7fb1036521c0a245b9870a44e448888b31226025c027800f00e6015403a85b90bfa016c1a585cf0ba7421c237907e8b73025c780871d0e7e16c434b804f001e01443ac9423110211bc79e831f12d2025c027800f051a208224ec38514564ec44879233145a28ac38e92d70b0a28b20fdcc091491025e2e987730f6e174c3b9849d03f61ef40398071039a164402a804f13021e84028807713ea15642dc83070ad638442be8097009e01442f485a1300107ee24e85d303f61e844fa87730f7a1e7431b85b992aa24e4029805112620cd430385b9070e0e3c49a804b124918de0398071039a007c00e804f00a20c1c0c58251003a007c0398071039a013c028830703164f0c31b807500e60d2c79c96af139118de00e801f00e601c40e6804f00a20c1c0c593c300ea0d2c3b987bd00461604708819f089e1b3470541fb8ba61dcc3de849d0f422e1c039807100aa014c022804f00a201dc2ca97610ab207346c4843d0cd2079c31b8a3f146225cc51b893d0e3a49cc1ca85b10bd238441838ef51f0e4e8c7e484b5020a07ecac046378ee636240398071039a18dc31ec955253a250231bc073003e0074027805100ea3844183818b033e4f0c1a4862b0a9235da315c07500e60d244ef84ff2d5d18a62688d128c3f007c00e922e8ba712742e9913d0f6e1ef430f807300e2013c02880770f4207344ae86290b2a15645208549300518a64ae805500a6013c516804b1dee0e544c5461f941e1edc3d0861f00e601c4027805100ea01dc0e6895d1b520c1a30fc07300e201540278981039a25745b38a2c8c13014c02786a3058517ae3398055009e21d446284652eba02bc1628f9a8bd301cc038804f00a2073422d45d3a27a2a6a2e7c339066a264a2dcc055009e41942378e74893b5e6c5c3913d009e015424e805300a21a045168a231272259c69b85b913d6062450d85811fe2067c4e0922912e208147c445b980a2013c02a849d127234dc00f801d069a062c4b78a170b7227022c5ccb11625159640f80408ab716748f8859a8a97013c02883071a5e565c69b40d78d6601c403a827d0592035a0bfd4e5251205fc1d9454783125d5221dcc2d110d08e6a40936b0a0214e4064c72f0359005e9f5843b23e208e43a786a72d2e1344b9e8163011a005c24e80c9115d005e268973d02c64fac3a786a72d2e10ec8f88239011a12ec00b93e70cce1cbc0b8445181821142294c37506e201046258a0b18ae4a54391882b18c1147e65b92ed19a11476310967689ff0cd4196804087e7152426588131b3a0fca279c71d0a9213ca27cd6c1120513ceb6892d889e31c1c25b82ed29e9139e10788ed2221138e9f580630bfa15143af44d78d0e302a260d2370ef512de3998a610e0d10862c0864886a7529c992881286275224a2a42f99d9e0c4c17f838b052e0dbc0e584b706a6164c2c88f81097a272c5e282f90a9201021a9c1cb052e0bfc25b87bd28e50be617c82d38f42438a0e5c29705fe0db41b785891d9e0e2c189869f303e39a41a995932b3e16440e58b3f2c2a0b5416994512e76108426041cb978a03049c68883101e072c09f8b9c86a716244db817309c613841a984d689c705cc3b7857110d6135e59f938d275e457225bc36f17b90c4e14b82ff06de0c4a17fc29706da1dbc5d68a0f1d9e12dc6208e1f09ae0fbc34b83992832488c2be8913122a21fc3e685ab0a8a4e345b084e305fe0ecc85a42ff89a61dbc3dc897b10d60d4c17f44e3988212f49c68b610766343a26bc297096e387c7678bad06da135c271859109ce16cc25e94b12246091c6df96612a6612fa273c591175a3f9ca358bf5065a541484144e3852e31345d68ecf096e387c27185ab0a9231ca271c8a9106e31f45fa44d78e9a31345fa8c7309734444b298c7c896f0a5c25b981f18e912de2528ecf052e05cc2c4912f189a52dc5fa44a5888e5682249c71d00810a5e2498baf1d9e0e641b883750b0a027c9ce8ba90f9a0a5c8a28ba089270dd41b8981f17420dd42c284a90b52229c91992db008111464fc86f1083910863d0970106311076346843f095611da169c2d3230910562c292d9268e)))) (q (q (ReplayFast.packedGroup 6 0x5e41c296e31db6244a011c0e5017a025c00080190036014c0279175052219c4011804f00a60ae41c280550e5a003c259903321a2079c32089268523025c072824d00a6013cb9d865105220154396813914590a46010807507061e1413940e5817a025c000801900361a2c06b8977027212cc2bf844101ca25c41eb898b070617aa05ec0190b1202f210fc6730d1601540298971096640cc86881e7058a1aec4689109241227020f3c68b00a6013c8ba82b914460e148fa85e12389008e0728a4e8037079c5498055009e087c00f801d0042008c00d41e7803e0074010802303ce006e00d882683cf2a5c039807100a6013c0288d0503ce47c42c78a7b12a2073405e8a5324ae34bc2be830883cf34140398071009e01444a881cd017a2e0c2cd417980aa013c0f395fa8033000404b813900322544a39829112ce05e2148c595127105e64e58b8700aa014c0278ec71fee15f449c894d127a1aac2c9849f0d12035c4a0843d124a235c396889d058a3b6a00cc01900e601c400f801d009e01440e681791fee34bc30f888d13963b1a0bcc07300e2073400c801f003a013c0288a271a0a164c0c58d2e8273025c00dc04f00aa259c9304019827204c400c8291003605e48e6897080370a4409c8019170e013c00d894d0526288c06084af1d0d0a4e5c38d050b2616545278a3701a229f200dc13900360064029938e852304e4098801b00322e1c0298a7b271e260a09cc01b170e0eb409c8a7b13060814039807100a60d1209cc07100e6073466c401b93b2006c1d680d712d1006e4ec8b8700ea01dc09889690c6a006a00cc01902720e3c4ec413980320e145c3807500ee18d41c7801b970e014c02789df0272274200cc385003204c44c38385003204c44c1817912e22e1c00d897e82f334142c9859512ee25cc06889868263079c65488c880332e1c02a8053009e014403a8077026218d400c897f001e37fc0e28924803301d45c3807702f218d4098801882f304c44c383891415006600c8a030742254200cc385170e05e41d080190c0a253210fc4ed0f2900661c28053009e00620bccb8700a6013c4b684610273181400c401b80ea01dc31a8055009e181400d800e82630e143b681e719521ab4126866a8003025c02a804f000204e40bc8131043e577485d82910526079cbb08a171456270428689ea85270a4c2c9801f003a062c1cb839b8c7a24f21cbc04f00a20fea149c9c112e20e6c4f54291a3320a3638593fa843f01cc0388055009e014403a8077043e5d8422381e709fa298c4af858300fe0fec0c98ea8843f28bc1cb897103ce32a4491838d13d504c604b8001027205e410f95dd026201cc02a804f00ee260450b828d145504c6aee807300ee04c45188a57051b15642a490b882632e1c02981310c120a3438e8a7d130e4e3c4ef4131abba015402786692ec204c450b428dabba2e1c3048053205a4a544e18973040a28da10fc1790ec604e4000809700aa014c027821f145e5d8421e844703ce19e4531898f153e1c74c11800f1b6640b41498904843f000404b821f051a04cc768428d843e0bdc0008097216a01548578417009e003c06e8053205a014479881790272011401b8151132a42fc3f787f50fd23e4c8cb9583218208847b885850cf2023c85e8ed30d7e15ac146421f8002025c85a81790272087ca5f82911da20144798804f001e037485f83e90fda560c7b885852f8e42f42b58a4f0dfa266a1f4c0512b523cc2148c001012e42d422a90ab09ee13ec771421f804601dc3f89007043e0fa4855421f80a640b410f8055215e013c00780511e620a44768845588aa115c85e81af1c590a4620b80dd0bad05e609c8001012e5f0c0278055145a5d840f3817913c6014c81680511e6201cc03a83491c7505e64c5838f13c504e6000809700aa013c028800f007204e40e297d71e6904e60bc804f001e015401c82911e02249201cd0b508de42ba000c097000200e409c97c3145904e601c80970272174a24eca83131608144f1446daf862a8a1f6c1cd07d90d160e68f8a82f3013c007805500a640bc2379032807300e40008179145e025c027800f00e601c403a807712be0304780898e82f3000404b817912de01d403b8b87100211b450b8345145511b603988ad07d905e603a809700ee2e1c400800100e6015402788ad24c205e21f6c04f00aa49820bcc073115a025c027800f00a2286c49c858108ea3fac7f9819d033203740bc434592722704039805100ea0cd409f83491e4504c600e8023089e2e1c02a813114364c0452741318d3e2e1c3b6929d252a376c5158a7d0dce1c8c44e86931042304c53840018072025c0398055009e014403b82891a0a1a84bb085fd026210f4223834507da2e1c2ca88ad0ab24cb403980770ab211ac027800f00aa014451f8a31146e1c746588fef1fd623b47818fe101ba5864309800087db01cc038804f00a201d403b8a9f14c61c742c188ad304623f4913895f197e15821a2c04f00aa1a840988d052f8601cc02a805100ee2a8c2ca88ad0ab24cb45204039812e013c02a80390d425d84098843d088e5f0c1a28a9b0e6e297c1c28073009e01446c488ad222e05cc697895c868b0e140278055051217f4bb084470d420a349d887370e3a244445987590656243c91991bf222a0ce41b8899b2f72) (q (ReplayFast.packedGroup 6 0x5a2c00d82a30d6e056c21e96071196206c13f81d3040d006e34486050a46539c35b40198bfa016c5bd400f895e1f42006c69f0cd5000689e80008007452c3c74001801e000c006878d00021edc00c895c801f000400680030f1a1edc00c807500e6003c1a5801b125224d44aa89310e4a0dd41c98c530046540c5bf83b706b62544162801e80370e341b8801b181e159200dc99313be1c9417287372c210066039804f00a252c4697400f801e006c00c8003000201c4029804f00ee0e1474a82c30c121abc2624019803200040388077097e1a84808401980360064964800100e201dc16a84c68033003c001878d0762007400c89be803b00743a182e70042190c4c54021a89e0dc4311401d93c625a433c82808037003c001878d0002014c027837f049a3a541d88623003626fc4b483712136408c73f8edd050e410a00dc003001e09343c683b11d2a0066039805300a201d43db83491f89003eb19800d801e00342be80010032006c03790110cfa15fc4f9945d0e56065c7c6401b80320df4bb980028033003c0068d8903121614507400f82e6000c000807100aa014c03b838d0032006c03d93e922a2245c8fa801d001e131435385fb0e6a1e4a007c78d00aa0084022800f0b9638dc1aa813d146901ee0b9800302de26da022c24d05aa007e35192c8803b000c54189a51342253200dc00d0afa4d9200cc00d12ce0dfc2be937f000201cc03b8133037a346c6c4912f2b1e52aa006c019001a05cc001878d00a6006c4a0855b129a495c48791dd1d21006e0b98003031224d41c6816f12ba006c8a889172762255200dd3e92df224a200cc07300e2073400680030f1a013c02880190ad606241d98e108033003400c80030f1a0004029855b094e506434885a91bde293a00cc399000500364b38ff71fe2000c3c6858d0f6d000e006979b0005003603d800300320004039807100ee0034ac7866f0b2a12fa006c071008a1ec40008055009e01dc006809700e601c40e6801b170e007c00e818b0a9625744a68935125225544a0893d12b21c74a03873905ca108205dc3492281025e4c084be808b01cc03881cd00021b5c02286d100b61ec403a8077012e02ec2a58da912de1564a5540bb9262249449a9627129101ee001807300ea02ec03d409780e601c40e68b8700a601d43d889e3093a2a6c1a483351f0501ee04b8b87000201cc02a8053009e014403a80190dae1ec41a080bd1506278c4db849d13162a6cb2482e3201e3c1c80b838f0e4235fc46f807b099214443d0879b1172290205ec01900021b443b6807300e20154027805100ee094425f8b93039a2604337853b073601d403983490a2e18aa05dc3492f71025e1d68130808b014c0278e5e80370b7c00d836f141d008e02980511e4e409c18f906280370dd416f400f80aa014c05e400d8e9a18a2001c00100e201dc00184bf001a00640008055009e2604947801b0afa129cbe18077170e01d431980bf00e6156402a8053001e293c52b85492069003e03b8b8700ea18cc05f804f001e01540298051004601146ff80970a9218f405d8a70817f2e1c027800f00aa014c0288a41146e24f451a8a311bfe02ee0df9638808b01cc038807500ee01142d188a723ba48cc97681fb14bd0116520852114610036000928f00e6563c00c801b00aa013c4c080010cf65f0c5c3928f08d615f43b6800f094e011492485fd011e02ec5408023049202fc5208a31147e148433c8cb124e61c742a792db0aa223b4482875910ea2474116800d2c4502fe3a28d3514be295c33c85491a8902ee000801b00320154027867b2f8601145c392490e5e448c7a895ef0e1202ec13981b317a502ee00092492b6a14140d781b12e11011602a804f13024a3c2be8b87094e01540298051004637fc81a8045012f29042a48a9a808b0114518809199624882022c63d027e272494e89de8047293c5418a37253a29f200dc00100e201dc2638055009e008c4c0928f0036000425397c31482297c6c48d348047006c5c3804f001e01cc038805500a601140288023145a247c541895d017602fc0e689e31f163c0c7f0820303fa04dc09d83f08047000403880772c16131200dc5850035000e0118a6325ee2a8c2c080910002129c0398097148e13440018a9f0a4215149bb89e713765644b8e40978002008c53192f7154602442c0805521b201447a284a70a1e1482001c05500a6000c6818a8681234bdc55180230002025c53b87230121025e04b89bb00324bdc551802314c6035c38e8a9e81af19e400a85810002129c96c80d7020a241454385fd10ea2a7caef873927f2351204bc00100e201dc26392f715461c9404b802314c60394082c001094e3c6c1ed85e325b1039697b8aa30e4a17f454f92d9120622ccb0e89e681af01540298019017b18842fb409780464bdc00080919546298c2c08a77181223f491389031166241443a85af1242013c00784a700e20154029805100ea01dc22095df2c464bb425f83df01b2291c8f88a9f150e18cc39c86010eb237fc082903b02a60242011c01908da16142c4801b800201cca588ff280334044000c07300e2025c00c802300020fb451740018032025c000801b01ae008c4c7804f00e60154029872d11c222b47f5402381ca025c00080190036035c01180bd0272087a05ec2c50d16) (ReplayFast.packedGroup 6 0x216cb0c85fd15c25adc1ba8ba30c360024624443b8e4a1c746ab800a884305749c2814d029626f42818501005a02249b841cb82ae3164639857f039610848a48c4c884331cc3b684d10e9a4a3c2ca97f317ea0cd420387330fce039417789d505da100401880cb04ae1b04693440786863eb484681a9035658520e5c15718b231cc0e58c4d15da1d342688c411c3e15fc2209145115622a4453887f106e22cc8ee855d0ac21ba437b8bf5278a16f42a28135037e14fc1f584728397387c62081718afe225a0abd81f080e055c2c8913d18e6313470f873b0a9205c45d6910f26c616aa0b8d81f1c3e313457685890eda1ccc09994ab15ae05c41608bf52f1e04fc77c41578b124bac32b981f0396055c242843b068612f466181f309de420a0e5d755303e2fd46398e1f066a114c21081cb06864e0482f4453897a1ef487444218b1204cc26987331a3a52ac97581011bfa04f417681f10e9a0c4c18a4407b03e101c61f84070952161433c87730fa2319417c810518c1101e3b9981f09a6162496d890910b60fc42038c3715be1d34ae28be7027a0a5c3b096b6880f4b6c48387cd0b0a45121f8d2db120e1f342c2933a84772aa489e8b6116be1c7411d8b5516be152439d83f10eb62d0477388eb027e20cc44283250dee14521f6c58119f908ee11d913d16c108ee11d8b5d0ce22d7c38e84d107da2d5c2c08777120a240c47e924f118a22cc884971916c610845a98595080e22bc70a44218b021c746c28f591eae3a7a203c74d0b2a22bc2db43ed96be08ec5ae92db0b0a12cc48288fd117a4424230874f05322d4c6368b630d4a16fa11dc4d1080e2d5c1f697c5120e1f3448188b30b0208ec5b18b5f07e24c7c23084e30841101e11d97ff16c50fc65af833516810fb611d8b6316b20fb448189070f9a0fc42a288370b0213443978407084345145a9440793ae0b843a68b5f2b4e16541c2853d026a26a45a043f18b02169a1f6d2db16bd08ee1f68b5704762d648df83f0847708ec5988b5f0e6e0fb45ab850b0cea5f148f1890311fa22cc884925717aa2d6a1f8cb5f18da495c5a996e508c108ee1f68b57026608ec0828b5884772d7c39b871d0a1619d4be291e3120623f45a988b32212495c2308b5b23e217f43ac832b04750fb65af92df16be31b45a9829919cd0fa635394f4812b00a401280b301290f865e8804087bf0e2c1e143dd896616a487f8d8685430a8413943cd8b6652c21d8c04f18750e6e0d49614872f239c4d4438d895216aa1c1c15f29610d6e1bc813a86ab0e2c1e1820f10a90d1e1b8838905920d1c42a83c4868f0dc442943458d3e30ea1a0c6a305d61ccc12a87710cfe30ec16a96152c5e1464027806f28a21c1c69682bc867f4b9cc1242118d3a189c10893a6802f101c00b43278cc21964075873086130b2404742dfa44e436a011d2ed2636444200fc01f065e19e42c292db120620dc45988130a92008a16dc37b0275000600084f085b3000425b42458002091216bc00109a904960008124847f000411f42c380023422151c0010bb50a4e00082d885230004336428180023452119c001046509fe000834684eb000416b421f80022ff2103c0011709080e0008e048403000472c41fd80022fba0fdc0011b6107a6000890c83cf00041f04033800200ca0e9c00110e506f6000884082f30004100416f80021e42078c00101e1054e0008c8c827b0004522413b80022a3a09cc00112f904c60008a72820b0004415410180021382072c00114d1035e0008a60817f00041ee40bd8002296a04bc00114a902560008a50811b000451e407b800228ea03bc001147101d60008a2880e7000426e407180021e02037c0011439015600088d880a7000450c405180022832027c001140d011600088228063000401840218002023200fd2db120622ccb0e85fd1026152441888fd0b0a0bdc1a182e30e7a0cbc390801f15560dd418181e100422c0c02285d9099213a46cc4021a5b6240c459961d0bfa204c2a4832f0c1a4c7c5838b050d4619fc30d82d50f6e1b743b68453070a343a00fd2db120622ccb0e85fd1026151441885850cf20b8c197872109a2013c1ba877f0606046c0f0802127d6144c00f931f155e2c7433f861b049a0b543db827504e616540d98238803f4b6c48188b32c3a17f49f583750cf21c8458a801f0e9a4adc58d401fa5b6240c459961d0bfa4fac58a83751026151419788fd221220dc2c2801f0bbe481c58d85952b4e14f41c2813519d500862c282e3065e19e402783750efe4b6c48188310e420c0c24688b32c3a241443a876305ee014419f843f228e5e0c4cf8947162a16c49ea86932d06008408083cd012a074c0f487c480a34b6c48188b32c3a17f41978585004207e4b35973715621c9c556404f89a2011639792db120622ccb0e85fd102615142c2867905ee0d0c171832f06ea1dfc619811b0cf6140c3de96fd03563ec2011c2e306ea0e3c3bf88e719d500861ba801f8e420b8c285873d0ef6240c4188837060a239c193401d80020de44d6401b95b2006c56d801d159e165416d401d80362b6cc0c80d115a1006e495892f0d561d8c56c801d159e1d342ca858500362b54203801726d900762c28ad90e3a19c43bb8d33120d006e38e86710eee240c4598905118a493c2d886890c0a17942c387392cbe))) (q (ReplayFast.packedGroup 6 0x465c036850f213e142c7db8fc100be023c117822102b501b607690a300223edc7e0806d1d0a013479380f91d9a03ec11487ef0ff601e40df848c80233f040528011213e10aca2f4011814a03b4851804d1e4e03e476680fb02a2012420c87d91f8203d404d909d01da428c0268f270a1e106407c8ecd01f6054444980110c2a5c8485440a5809a03b48518f27014a427c287846b01f23b340aa8fc101ea03ec0a880490fb2026c84e886907ed055607690a30832427c052c483214d01b603690a6813710c40aa406d81da428c036841308465784850406d81da029484f806d21423f047db80e70352389c04d841f01f23b340268f270bae055610e82a502d60082036c0ed21460134793848928a257847138431087201b2052cfc1092a039cadb97052ad6389c3e080a502aa10acaf04155809a3c9c07c8ecd01f605440248dab2142107c354866b035a17242e881550fb108a60268f2701f25dba076c2291f82567474280f91d9a0134793955301da350c71342299a323f0202fc1a900bd06f607c88e71d9903e67e080f9214203d467c415ba152274c81340f981f2129c7e081a503422a8207ccfc1034a03e20aac22b215103e62538fb6817b063c7b6404da14e23747e0804d017a389c0708383214102f67e081a907063eda026d0a31f8202f471381a107963db476680fd079e418c0ad80f9213e013420c87d9045a08a48228267200903e61e58f6d01fa3f0407683cf20c6056c0af95b702aa01643ec821d0462279485440bd879e418c851815b1f82057c05e909f0a660554add815d005a03e476694592142115c84e81bd054a1f6205ec3cf017a0f2c14e8f6c817b0f3c8318fc102be08b411882a5208a42a420f80bd21410a76851803520c621bc14e43cf9f8251aca12402b90921ccc37d82372512407cac8802b2b650f2e03e8fc0854b418c11482a52009055621183cf28b24282036c1550a1e4274854841b006a01242149045098a18c4431885f10a2219c1e583f70bba1784305846b204e10cc03644c5809242a484e850f02aa10a482285450836131443388910aa65bf4a218fc0898b10a4822841b006a0f2c1fb85dd0bc21804301846b204e4954219d56501b23a12214c41b006a037c11787d30f8e495443088670c6218041e542a5a0c636ac111822d0462409c82282a5215106f602680592ace427a02fd0a11c4e05ac079805f215206f420f405fa142389c07080550482017c80284332146503ca128f2680bf389c85080550852428471380550866427c120805f1d9a0c34876405fa146428471380e1006a05643fb8459214a017c246c1931ed9017e3f2805f1c4d10a6214841e886710cc20fc45721390f3e20c841f213e0f3c84e447382b200dc211944883d71acc0f5423989a208e218ec6c30639102e268853d0a861554205410fa9c2043c042840a88a71a5c23b440786e25f721f7c68b0d1a32621f3c8290765000e2c280030dca47e2135c43f0d1a19cc43a887f118a232c23292c304d648c219bc33707850f762bf83dc878f0dd4be982ffa64a445208cc11900610b3e16a824d2e190a4e1f783e683971f0caa5417d86f658c20bac84b270a47b4a40415784b606141b34027866a15243a4813f0b5622a441b88b30b7a1bac3ad400ba27a072c00592db120e1f3447e9227120620dc24683c7059e05f4359858504fa055c0ba85a905fe129c013802505250bfe3a6876d0b52169c25385451b1e0bfc9708beb066a134416c840685ff132437b853d05b204d420385bd08e5002e1e387730016114c61f8c6519fe3184bd582fe88a7002c1e3876d088d002e0be82cf17e612343a685850eda315c2298cb1187e2154453920b0b4e16a4268800b0a8a129c29e87e71b1e258417682d90527032c14942cf891a16542c882cf08a630fa167c48d0b2216540be83c70d6609f40bad2db1212216c48387cd11fa489c48188b3120a21d4268871d0b0a19e422985a90b4e27a461c84b50a8a1104939888b0ac21bdc2678175098a2e849cf8be707b60cd4b0c8467059e5aea0bec48d0b0a19e43b98aeb0e3a4b6c482890311fa21d441b88b3244e131c2ca859115be2b8c268843f09522b9c8a395d329fa15842a2855101260f6c37b84cf02fa4e7c4038ecf15761fcc19c946f0efd131e575871d0e9a1dcc3b6963d15960e149e2801f0a8a2aec26887e70a7a0b845ed4447888e21aa246c3c7091a312c96d890910b6241c3e6890311661c744f789ed0d66161413e8be9278a0cd4b0c854f0aa22b84b5d822f2eb220b2262c33906ea5f4c1e4877f045e56021e3c7730f7a0f1a25bc4b30121127626c970b05b112360ab848d0a164a742948686891b161462b854908df4bd496d44538b0a451467f8c65114e0dd46588ba5020a31421e3c46f08a60f1c89e848d17ea0cd4285946b290a15249b3908a891b2bb45fa813f090b142c2a48fef270a3c0a239c339171d11be229846da27a31ca229c77302ae114c63983c718ae376c44f89070b06142c294934888a7072c229929d078d114e1e38c5909e62faa1e3c3c7227a072a1e3c3c7189616148bf928f18ae162c61f43c78d5a114c3a6928f0f520e141e3445589925d5a1e3d2db1212216c48387cd120622cc2c2871d228a2f9c2d483352c32129c661963f078d114e38e8be925b60cd448189091166) (q (ReplayFast.packedGroup 6 0x20c612874d1052049a04ec0eb180a136405d8c1f0b0a4d2447e8907121244243e6885b013a309434f874d29d620a46108385198a2e5a04ec0eb180a495c8a2809c81d703ac611812b0293020c612412b81d6308c610812b1822607c9828bfa825703ac611929d1841049e1ba8b9681d702ec60f80eb01f35f4461240eb984215243c68c210176307cbd19771172e0df40938bec8177308405d8c050e7644f461185491cde04aa05dd13d1846308438e80bb019e30942c8859501d502ee07c80ba825700245cb40f9948651ca075cbfb29ee3042067c083017744f461140a38f76004204ecc1d05322fea043c3992dc5020e0438bed0106027460881890949027693991bf267e2b4a041cbfb01061052043c08325b2105447e8bfb22122b4c5e383a527b25b8c6088b49183e1dbc22340838e3a3082034c0a3019e020c04382eb00923bb41b486e11d3607d433f883900d237c428c869d2b6a0274319812b085e07f2041c2eb0092028c37080bb0116020c075814e81770bac05d40cf8266033a075c02102a6405201bc151006d033e17591890092028c370814f28a9028e09982eb23120524024873301461a7cb19942103ea19fc06786d922da18ca051c2eb2f7a028c13381b481474b9c17597bd231201243998771112a4ba405180eb1fee1c549b5856b0b3a3e8c24f828901f21114ab982a881f31dc439982eb0e2a470a075c2eb02920baca2a9188814739ec7fb404981460a9415a82b100921b3c1288b451fed012615882b5054a028c12082eb01d61b6c1b480f912f2539417b842504fe023c0ce8ff91fde3aec7818e13045e109c02480df1a7903ae15a82b112f20a9405182410d8e03acb18830d12f20bac17b827f011e3aec73294e51e0626543fa87e501b6384c0ce934281b7036caa642b181ea52c48b382b081d71dc444480eb1246055215cc3bb1f710ad615a82a582660bac152869f04824624a1081f5187601ac79942a585d61a7c39987710e0e033c03d4117959e23fc58540a385d61ccc12980a2819f0bac3998c3b00de07b4a1496348147028c09982a48147094405183b7180d028e1758369010e09046908117025a1a8c8c4816101460b5415e40a3abfe028c067853a822f0bac1b487330ee245943a7811706810ad6bb887b6856304b49af42a982663cca152c2eb080509061758133023905261208a4c823b4624a2297bc80db00c40a4852f00d900de024803702390a767688301200d00ae0b0802a85370dd4008429787ca02cc0184277a01209a61a1909084af087c41c425389a2275a091c25702460ad415f424f971a030464c423d8ca23b2a115d5112015088e15c85f90575066612682770caa0aa2052c19904a20da405281a90342088c0b6922a8447368405241d582d644d20ccc18f014903e60cc827e814b088c115935f04a203e43858369042a5c2405287b503a908ae115821504a25c2405287b5011e004407c870b06d20d8c1118df91be2536c13883bf1c421ed40478011077e25e418c83b72e76571c0c9909108ba41dc0d6849b29665202115c21504a25c2405287b5044603e4385836903ab06344bc40f98446085413882512e1202946f894db045607541278319300e18b43da823d01f1093e11197b683ab0944b848df129b609c43b885fd049e601c2f9831903aa1cccb198829022e0f54039424f84460944b8494db04a65edc1274253842a0294128970929b6059c66f422b84a25c24a6d82711be2088c9af8319300e18b410a80a504561ed411e8010845709c4a6d8df104a25c24111935f0632601c10a80a519be093c0b3c37502cd088e1288ccb042a5c2405287b526ce3fda10ac2512e1202946f894db03ba0e1411186fb0e161c243a6874b06d208ac6eb92292a16064c0c6935f0a0656644e5870f04c607cc2168335022608545b5424f87c23df211ece63011d08ae1118df103ba08a63cd8ff6844737c41289709014a1ef43d3421d99960d2210acb7b19be08541318bb7190a48046454215ac360f820eed6e7269906f62c28da4801b1db400641bb8cfe09e2002c18303120774002403980723a220b3c7b300210326a4085030a0203242f9415b8696496c11e827282ab034c350873081db0dbc1aa40e98ede127203cc49900f1038638f8c90812b0dfc04a404391de010a06ec773052d036601783e8817b1db40dd40b582da2cba052c7710d09005e00b94de8137093c650407d82ce350203cc0e90f0d01ce0c2803080db01cc1ec406786363f1202fc07d00bd015602a8f3080cb1c0c952405f86ca0bcc9ad4055863e40b2026c48b05620c9c24040119f8203b4851804d1e4e017c853850f213e004474295b700d9004607690a3009a3c9c02f850f213e429c285801100ce019407c8ecd02a2037406d90a1208a10ac2418fd52c0a015429b86b30bba149485496fd0c39017e008804d1e4e017c03c8e8501b206fc05e8e2680f303b4853806d035251442448fb680db00446d58e2701c2037c850831d2089017e02681bd1e4d00460268f2701f23b3407d8151023e03b4851804d1e4e01b4287909f0a16004485090a7084603e47668151006e01246d587f5232e017c83180b5044608b41189005204e411485481d50bda0854129826916960a6c335405f809a3c9c02480f91d9a00dc0a880ed2146004485084230fea) (ReplayFast.packedGroup 6 0x451402082550b4e15245de8bb11d2216a40b984b305462f0212ac589027508d61ba83712f3616140258545046a11bc02040dd81ba2e9211ac74d0b0a20a4005826d075e485cad3846f187d012e3a68585302e1a7c3b6837106da262402582350e66134429e88291dce0ebc2ca826d242e30fc5f3867f066a029c50883072ec607da11ac36d06e20dd44c4874d0b0a010496d88fd120e489c3e69145242216542e38ba117663a0408ac4412725012e3a698170016556c12a83ad2cba4c4460383432a22012c08a87170a7e06145368217046a51ac70545ab8a9216aa303c2372849180e2fe86528bff1cdc4818911266e55d22fcc86b047517de34e867b0e5e44ec2ea948f2cd618921b2c65b023f0d945e7811f05d65eea08fc365179e0de408f8255262e58540ce816e823f0d9408f417d865a511c1e081e1058a05f21b2c65b06f610cc1ba85ea84b70b8cb4c425984b2596c1b383650cc2096c1798a748be73de47a381bf1d4517aebcd80108bd304ec17c45e58cf2098c39d92db0b0a23f46a292272dda4bb465e45e188ba0b9c9a842818a7e0a042cc425f8cc2097c76f42958d2a1d1c14a456d8ada04f20fdd13d03f5052689e814882cf44f40b3424fa27a093a1f7d13d07dd007e89e801e852744f4149451fa27a147a17cd13d05f1177e89e97e48bbb44f437f45dba27a17fa2ecd13d1a0d175e89e86ec8ba744f479445d1a27a3b3a109d13d0425173e89e8e688b9744f472141bda27a06f22e4d13d15ed103689e840c8b8f44f4acb45bfa27a22622ddd13d2fe516e689e97488b6f44f4b1e458da27a59222c5d13d25a9161e89e8b508b0744f4a1a4569a27a256a2b2d13d12ad157689e8a5c8ab344f452c4553a27a2a322a5d13d17e914ee89e8c188a6f44f4606452fa27a2de2294d13d167d149e89e8b0a8a4b44f45b94523a27a3102290d13d18f5146e89e8afc8a3344f45dd4517a27a2ad228ad13d15b5144e89e8ce08a2344f464a450fa27a32da27ed13d165113ee89e8c4c89ef44f45d644f3a27a3342278d13d162113be89e8c5889db44f464f44e9a27a3322271d13d17b9138689e8b2c89bb44f460044d5a27a30d2263d13d15d9131689e8b20898744f4676449fa27a30c224ed13d1715126e89e8cf6893344f45924495a27a2db2246d13d195d122e89e8cba890744f46774481a27a32ca23bd13d192511c689e8b8888d344f467a445da27a31ba223d13d190110ce89e8cd4885f44f4666442da27a33a2214d13d1521109e89e8b9c883f44f45634419a27a2f12209d13d1799100e89e8cc087ef44f458c43e9a27a3222119d13d194d014e029825904660dac225844d07c30bcc018420182ca0684456970883e3137c2698733040234740f88dfc87bf44f453f43d9a27a59521eac4ff17310f3e27f88e2822f44f408b8b088797061498c43a39f7e36b21cfc74328010df62d783a2857315249e2943b1b6d047e6678009179d033e257847708e2033c28d40fd81fa319c08f41238d5a048a15bc2b91f29013602682b686e7063456b436389522e821aad0e50f4242ca1a5c38b00163b9a105c20b03e50c9e4cc8dd304ef0e64234416382c6287a0fdc7b70e9a58f2001c7730b0a07ec3c6800311a507ee13b81fb0e461c940208341020a338a0fdd12f25b223f48a781fb187e0d2c64b41fba5b2241443a85850cf25e0c1ed93cb0a01000e2c2912f000607ec96c88fd120e44243e6836283f7161413b912f0ede1c6c37287230e4a3e3419380410a8a0bbc1768207073e061c3c981fb122a5cfc643400395f612a434b841500061c6c2a28f8c84ef19e489784d10ee60624a6b813b2b2601041b685910e4a1de42c287b711fa241c88487cd06aa09dc1b1d14527ca2ffa1aad145192d0d2e2c89715021a03a41c2817300820dcc98743418b2203a2193c7131f1901de09d9703031215a403b40718e664b9c038963280ff01fc91c8e2a863f16c4895431d872a16ea18dc36f07bd0c467788e53038a3e82186c1bf1ed10c061b7817707162c0215fc3431e723eb215ec6a30dbd09ee3458c1b0d6d02ee3619215017609ea135d13d165209ac59585850ce21acc21d82bf0eed09ae359913d0f7a2ca43b1858509662b64004804120120d0c13b872506ea21646d19087002224140cf837b097a09acb2b8aeb057a5e8458742bf91fa44249048ad8857b2bec9478b088577068c0d58502856b130cc0d42b185ce0e44265817727c6202c29342a981ce571c70742a58d063b5200ac133273e00542804021887203d4010429986e21c743b4863b119a55d2144d05f0f42416213fc00b075d09b6005823a81d31d3426f80e883db0bb4b1a81ed062208dc6904267959e0cd4584424786f206340a842418d5a46da0ffc26d1e3d07f6265894e82a73d2c7d0415185d6604a0a7cf651cf206fc78f4149868607fa095d1ed04721082093d2e721f503e6211960281d744f4123401380261f1a067d2312a725dfa05dc6a30245010e3578042813b02ec60f80831846033c07c40838292020c5f680bb183e03ac602812718220dc4bff867f049a228c04e412781062fb417e8ad28107020c60881490ee203ac602874d024e0dd45cb82eb0fcd049e0758c050e9a160461094071212216c2688829172e0ce41e183852b4e027667f8bfa810702740758c0509b2))))) (q (q (q (ReplayFast.packedGroup 6 0x164c63c8b09018209f40c4850f2c660dec7408041068610242e38375017501560c4805511fa442402d40bb9ce60a9c3e0897881072c2402d890f2466020a049c019279d020e2878c0b010607d46528c090afa05ba041ccb90a1e18e4020405fa46611e4287405b961232e49f28c0a80ab143cb198f3b25b100a61cb825a803b016c3b68055022e00a43cc802f29d6146c00e841f0686145427e83350e7a13c4285840d095202ac2a8808300be024c36b86cb01760f347d08515070e161c69884c6812742048338ec10366067c1c38e1b1ec2024c07e405f8a3612a428a962b098e022c833905b0f7e3b041dd858700be239c16a8f0e81171b5c1e68e0a8107145427e83350106022c0d287bf0dae382a045d06b2102343c2c34083834606c41d580eb1f4d007628a84fd066a1cf4278801d098e01b60368545015501b6173838709a24e7c20684a929e220ec4d48135020a3cba02dc117005e53ac02d806d01062b645668acb15722b4438e844306e216045be877b0992241443a8ae70a8a4e7c1ed84a92bbd020e0419009066a2bec58781590a8a2b9a041c08b02f62aec041804082f715140ac808315be2b8c268939f07b64b6c25485e281071c741b8808282b32bac57d8b0f06e21604268939f07b612a42f193488117022c57d8ae7161d022e38e979f23f22b7a036ceeb00da007c0454125a3ba48cc1f6408b8e4a0dd45758083af3a0e1cbd7406d9dd61c941ba892f12562b645668acb15a2110c172858116fa1dec37784cf099a240c47e88311166489c18183050eb65f4c2b081e102b217f40bd95e70396078c041405b805e53ac02a80290f3200741a1806d00b62afc5738abc80db045c01480550f3200bca758545187644649fd8f2113b61c0c8e183d123da3b5a02dc37b06ea016c00f8cff1599016e392837515b22c3cb148ab32cba05cc362402f8052166422f80290b3201543cc81170eda011c017851509fa160c26383350a9201b49e291110ebe1c7c20f85fd00b60fda036c51505ce0e1c47688eb225220cc19181f92e8a145c1ec85f5119d00be3b68117008e0494017876d00aa045c0238125005216643cc837100da2b6404587250e46010458b856d0cf6003412485852c4a4d22045cad9070e0dc4b52979d108a21ec0458f532309022e56c8ab30bce589c58f8b170c4217da036c047260a0492023c527159e2c245708209070e1c741b88aab2f3a21544768d0f1e9100a602a87af03f61bec385801900522b3c1338ae1070e41b4bb18fcc805300a428a84fd098e0cd41c38549216e0c4c8364029824a4d643b68029005f4c145754029a60a2b6458f838707ea42b420891a7081e242c014802d005e0224045942100da085c023412595f6146c5668af10a1a2b7a085c1db09a6140ca55810b024a547208bd81700ab49643d4874d003201540a881170426149c262887d0a3505461358262822f045c5828b0715e216147ac41178a924c1456f8af9159a19c41a98009157901563d687a90e121d3400c8054817b20446b840558b3249643b680bd00aa3f44a3593670b124ddc804907080ab5224189938520e23cc480481331da2339402a87fc817b34446784067874205dc74492391ee1006605e80670e164fec0a887a30f3643bc00c874b0e9a1524801849f0a7e11ba05ec74d0e164feca4287a3045102b62c4805280cf1d3405e806706264e14bdc80190e164fec3cd923d20124252033c0bd00ce00643a5874d0e164fec0a893192e061e6c6a3923d28e60dd408b824703ea01a405685e51639045e9438040817b1e8c146406986f201a2056c54904d63fea033c0bd0f461d3438580671a8e09441b54067863a086405e87990f4600643a5874d0e16019c8b280ad0b1a369c8388da31e46045c09f85b90a9207f420f431d817a1e8c9738342843302f43cc87a30e165b740c483430b1a4f5c2c39070822f0e4427e40bd80321d3437d828d0f36045c2a484fd027e3fdc05e8f46822f43bc18997b90b1a425200cc74b0e9a045c10c80190a4d08661a1874d022e14dc28783350e961234385852707220c74a35815106da4c44292821927f608143cd9020822f045c3a6846f02a10c767d8879b1f410546385837b02a24d3208bc70b06f24c440fa874b0e9a1c2c00c9703081a045a0a8c79b0021006617580190a6e58cc0fa970302e60274b1c8c0280335b4c1bc8e77072200642468525040a1824099815080330e441bc801900221e643cd9098803316141c896d306f239dc29f871d25b60cd44818907121222cc3e6885b2c324514b5d85fd058a006418e860902a251ac0d2936720350066b69837916ca00646ac81ed0d560ec218ec31d040a32ac34f8c3b00923b92304c6091f0d14fe1b682eb262239dc29f8c0b195a2dc4b1992e7040a091c304c79b1f1514fe1b6811105d614fcb1981f52e0605cc04e9639182d14fe09f83910a7e1e8c3cd8f468a7f4b441238ef4848711bc1b681110e660dc42c2800b06960ebc01d8c4b17e604fc77a8f2b2ec6521499381a5020a0c3c1ed824318c100ee2c2837108de4b6c48387cd0076169c99d85452956311201dd2db1212216c48387cd120622cc38e837104da161494e85a9007631245f484a70d3e0cd4b0c8f4d2d7511be1ba837106da161402092db11fa241c91387cd08de037494e8ba288df) (ReplayFast.packedGroup 6 0x146c0018af10412134c414821283fb146c0018aff03fa0e4c56642198d5a0072109cabd05fe4442108c38909cd082656f851b159a5ec457d41fd8a362bc43a08793121e19e469441e38d4a00720bcce95078605e442a84fd15d6083c02041798e6e317471e851682df07e47a1412b8b123ad208fc6790b0a121a08ac8a112120fb2032c019302e47ba025c0032736486c90540158d060944178951103de345c15097ba8007000c08a82eb0cf2012c00a836d25ce0e142c297b90256047c40b816f02f2515441483b700ca1cd421d93ba8257000c02581152f3658cc12392e7070a5f1c0b7806900121ad47fb411580965e6c2c2837500821c7496b88fd221200540018115023e2afc9f28b94822b000c128836d068604541c283b906ce3ec40c99090822b0d0c1ba80410e3a4b5c47e910900060db45428b9f01220cfc8488fb117be0e6c1db404b80060db412881e300960d9c0b9837500821c742c292d711fa489c748837500821c7496b89070f9a005423791452d9d012e1ba81e3008200542c2800306da0eb40258f39079e402427f92db0122485c47e83d51722489c08a82a2809707f400183ad070a078c00a837502564c6438182e104122e54237850b0095082600183ad070a0dd4020871d0b0a000c1b6844125ae23f448392270f9a235c025914501222e4415181f280970dd4001836d00821c742c292d7120622cc41b873d064a0c8cb0c93c5026a07e42fe85452cee08243008605040a2cd45528b3b1672012c34f867f05463c42104c37500821c7496b89070f9a2b045df9145046a4a3c5da412b80060dd40f180410e3a16140b98361025611049b492d6825707f400183ad06ea078c020871d002a2afc59b8b9508de4b6c432873d120624245d988b310b64a3c2ca875b2d76605c11a8545058a349409541fd86ea078c020871d002a000c38084c90e2e4c640b981fd172a4b6c48188b32f4a094c5de41fd8e3a28820f1c003014300640bc882880cb1dc4435961505aa06740d78d250546028403241cb85ba292a0a1cf7f014903fe1aa90e68123160425b403b8b2a128200ac00306da0952001c37101221ccc0048133020a005401d876f2956134c2c485450a0e3474a5c95a102e6000c435823b2fb624543e685850b4d000e62f8ae917e21c8c2c49399296e000c624403b80760dc4048810518a21c8c96c837100763ae400a403b802a0244004837100765f1c1c98bf0807703fc0a1867f002a0dc4048810500760db48df92572fb6118411d83ff049a585416a821103525e6c7d48ff72bc20ed20a1c371002a00ec8df97db04760b54bcd808f1e5a0eec3c940ff80765e6c2c08371002a050c048803b0012041407f81330e660db46f290f30b2e031c02291bf0a0e3474bed806b0bf1050e1b8809100760024082801501fe04cc399836d09a24dac68e85572f36087c04783bf0b024244a49945481ff317cbe288fd22121e2200ac371007602440828c63001231c41b685851812241c3e680150286037407f401586e200ec048810518c63024482887518861c8c33a978307b64f2c00a414380760dc4048836d0b0a050c1b28c6b2955050e0048c71020a318c06e823b0b0a1c8c96b88fd244e241443a86a10cea19fc09992ed189e078c0578143094e12ecaef83db002a155c16b979b048a4aea0a1c10518c61c8c0048c7125ae241445a86a10cfe04cc3998143058a072c3918675287a170c0f085fd061e5ef413c93eb06560b841248461052a2fda0f1c44102661ccc9be8467094e072e1ed80151aea155cbcd825681bb161439192d7120a21d433a867f049a585416a88a3015e09cc1b2937d03c2129c30197988077037433f869f0eda0244399803b0e9a0dc400597ff142208ec2c287e709a20ebc17795a72bba00740539217046a30fc5f3928926b60cd4764403b812203741b8826d0eda0db42c2803b15d6090c90b8c3f018e011201dc3710e3a4b6c48188b3007606ce57097a51595037606e809106e22ba40d981cb03c631541368585242e607c61e41cb9892330c0e5981f18a9072e94a8723039506ce06e8371012207f400581b3198507f60f18c550b120d020f1c5812fda072e0828c5e81bb0024048c09105260dc41ba80dd2f8e0e4c5c7409186e20dd406e80911742124c0059295174606ce1d795a681230dc41ba80dd08d60d8c2c080908363382c2e3897882f716cc25e9739087208fa07bcd59097a1db407b881d00321b5c89185b32f1e051c1bd847f00ee167425f8599003210ac8e1415986e246742f884c1109a227c31f40fd895e073a05dc50b027e29e205cceab034a3d12041c26511f5017600480410d66605c2c5837b0535016ea6d831880ab016c65c80551896143c02e8041181e302a02ec05b1972020c02a8c4b0a1e0dfc008981701722dc433c805c81730154625805b1972143cbd58ca5133a302a041c05518960dc4287405b96120154625850f06e2016c05c8c9c80b7016cc0f8c7880b70154625850f06e233fa02ac50f00b62dc4584839506f6020c02a963300820d0c204837500bf0a2400840558a1e2c2402a8c9d181605cc658963910aa32949058105008101160f6804480b72c2428780832da601041ba805f10aa482c605405583120154584805b16e20eb4b69965d00a6302c1a1840903565b5a02dc0550a8e)) (q (ReplayFast.packedGroup 6 0x12640f983a922aa243c894812108ba4e24234849903e60ea41d981e5006904860c4805181b6041c2c7847701f211a424c81210bae014cae68051070a10f476c836d095207cc3a18797016e07943d58e2f0a5a138a090c0f908d2036c083858f08ee1a5c24c81f322aa244c43f8121271a11c2090c0f908d2126422e83a502420ecc0f28f70824303e423480db020e163c23b8697093207cc8aa89150f9a244441b891310fe1d0c2f0845d074a4b0c0df832903f20484334865f089a59f2090c0db020e163c23b84a901f257342be85a8820f03e406d84d9020e11dc090857b1db212a45c0412181f211a40c48120820f03e423481070243177c1314107adde036a07cc0db01f216ec23b40f988d6126406d859109b212a425e8fe705523a5c060847101e7605c97240df86f6050a06dc48117ae098c24c81f3027e605c242948509e9032600c91ee81731e34001820880fb4c240c540678ba613da009c41b00250166104847108ba11dc21780c100cd00d601a8fd0807300a41ef403586da00ac01a818d032603cc8b388112456462201acfd1031a3b441b6803501920bec83881d51fa100d601a8fd1032642f417c8003028900d600192e7006a1634838403586560cfa015c08f042638b406f803502423f4403e90b902d636d48b38c8301ce42d402c8e8901b61f8c3ef87e10fd242fc015846b007202e423980f91da23cc408395ba817336d4113822f0442401c860902d0b9a17b4a4189ff0e2900ae02c808f01be00d4a2b82c7051611cc07c802b08b202e2109c12105a23f42090c12120e1074e1b7823a819b0064abb4025804a03320dacd47137a50da0b0c003280d05162bf841280f301e42b341418db210c4af1411d9ef207047a340fb8b0a15fc27940f5818211da061d0bf1d4607147a3407d82da59840e6406181ea074a01bce0b00fa382c1a182f702c2018401b80c30776023c7778ead302e585408e40c3806e06d4705834305ee05840308e071de63ac408e827d018605041a5827681870d0c17b89950fde1fec3f480fb2cc20e4419080c31f0a395411b9455056e55bc7da885d1f7904767738141070e0e3c11d40379c160d0c17b816100c25444b2282eb302a047415b84250426381c7c78ef31d623e1406f8995050a088419087ef006e2d3c2a681448427000c2c34209805213820b0ce0b02c20872030ce0b068608247598fd1302e382c33f8ccb2c2a0d2417b8f911c12037c030816119ba3bd47c38221006d08267358e0a83a703cc0738eb681ef5e6c07b417faf3605ee00180f786f60042074c6692e590386001801081930a7400840b189a2005a017c58905b500a60178029093207f42558515097a13f4c0b8335014328cc843402f805216ec2938029005e607c278402f87f21262014c0290a4e14543a480a1098e0b9c01784f109961d9c27e8549016213142d880c907ee1c7c3ed88eb01c1032605884c5014213f4263851505ce00bc014852709e20c7c3908105083d02c6014852709fa152405085150e92131c173802f09e2132c1c383351e120fdc28e81f925da02c4191406d8c421474a4795e6805313f4014859503fa1d3405084c7005e1a7c3b68515003a1cf41c387a1075e01b420f867f049a0b5430d8f010bfa0134b0e8d832cc623aa036c3350e7a131c03684f08053145427e80290a92149c3a685b7070a1514268853d026a14e42a8854f0142131c359876d0aca15a4173833523da0ebc4d4827d107a23dc33f886b049a0b5406496190bfa194c026847d0706360c3038fcf207a17046e5882c81931c6c390871f26d605fc20f875d07ed00a627e80a1098e00bc278851501920fdc2d7871f00520a7c293402989fa03241fb871f0a2a1cf405084c705ce00a434f876d0e9a1f9c2db8385075e0cd49e288eb10660c8c0fc837f10d6093416a973b039603948d940c9820a00a627e841f0e42028426382e5005e13c428a881311da23ac41788330192142c3a685b70ba20e1401440c9883e13f428a881311d60cbc39087670a4e132c1f994f919b63772050c02f0192149c0508599005e13c434f867f1ab21c441bd804f09fa07b4011841e8193028400c869f0b2a134427e81fd1052107c19c84a9003a0d0c3d0908701ee05ec1a240a1805e13c43b384fd0a2a0cd4050841f06860fcc29380190b6e1a7c06482f305e20d841af8359010a19fc0e981cb03fa12fcbc640c9805e13c43b384fd0a2a0cd4050841f06860fcc29384d105c6024c2c385170d3e094c39783f7118e131400b867f1ab21c4498c8f212c9900be0648547019200642698829068613f420f83390d3e164c2c881fd005e149c0c495a109521e842a4908721160b0445b40c981d20324293811b8b221624a5582392eaa17440c681971f790326064981f03f9032627e80e9098e1a7c26985892956082420f85d1098a0ce439082e5222223cc47688b5105e0c1408d8f8d0192140439785fd07b65a141fb40e9b03e03a410984fd290a0c4c34f8515005e0cd43d08fb08427607c0fe84a905825214bc78fe681d316242a284c70d3e1644a7580e9021a13f41c2841f02e6240439e8514841312a4317887f115616ac27e41fd959a07f428d800309a22bec1048213157a1ccc175837913ae17aa109c01f0a3507f657882090a3607f400c8afb04264a74579421395f6) (q (ReplayFast.packedGroup 6 0x344401a426f857a00d2133c2c300690996687803484c70a8c01a425d9e3600d212dcf01006909665d38034818f031c01a4257950200d2122ceed0069090eb84803484833bf401a423f8d66365211cce9b006908de5358034846b289401a422f8fae00d2115d72f006908a613a8034844f10dc01a42219b9a00d210fce250069087672d8034806700cc01a40f181e200d210cd56300690856545803484271acc2dd420babc600d2102d50f006907ce30d803483cb585401a41e392c600d209cc139006907564918034838f21ac01a41afac6200d20c5d5dd00690616a6680348303462c01a4159a30a00d20a8d1230069051635992668287188401a412b8da600d2090c6d10069045e3658034820f1b2401a40ff8d3e00d207ec67f0069037e33d803481b70b5401a40d38dae00d205cc6d9006901ee370803480cb1c94249400f81a6003c0328d5f291a3dfc1c2807b0069023e3d08fbc80f712cc1378fe680df0bc41f0400f805e019401a806f001209441bd800f017201ec3d080db04e2536c047946b032651dc1b4408f86f600d403780b900f6003c3d08011011e00241a1897481b735641bd81a9033a55246979289036101ee1bd8d5904a2085406f819d016606bcaa4807b06d2526469b87032e622094018919b272102e61bd80b880df01bc2e5837b001e0e1401a97ef055612cc07f40d386f6003e0378019017203f4973845f001e034a025d46b031e064c09094431022419c83585a120d1003e01a86ab0d5a012c2948b37166619c40018581001d012e356803500962d1c60a852e80971ab435580350096161c083404b8b025f640258b42817302e406d40fdb02e501206cc219154d034ec0b87a880ff082407e81fc80e70604a8881850062062400c80d900e61662012c14b029a0204012406fb02e01bc095827d0f1a045c0a18599031200d40a18771028a01fc3e092671c4501fe01a807f1a5e11d43d280d3242a029c1528d92828b35640a6414381be3fda052c37b014901be0378035025609f400c96d90592023c9ee88ad06863ec479c858d081210ec94a406f803220a4095803504fa0ddcb1981ed00de5a440a186ab06121dc4afc825d1319050e2cc81431fed04ae01a8009068609f494780350f1a045c09587c124ce570c3b084b3210d045e01a868f041205440fe871d095e0b2408b412b86860dec7d88011024b000c2c6412389be3eba090d2e70455045e0018db8822b16140a2404586fe0112079c0030bfd038eaad800a80771aac01d40ad8eda048a03bc0030b9d01d61bd807680b30eb41204051800655d2000c6a7000100d603a8051140227f402c80ad006a07cc10580e280a3014402c837901b7605c008405180a2036c1c881f281b70164056803501b6269c4d581f301c716040928855114e0f0c1e285a70b520cc419a833301c6108c343925481b700d402880db009607ca06dc0350b0202b203ac0ad00a20d3402c803503e6082c173938680e75444b098259080a0604039405183e600d40288ae92f62098a028c0db006a02b42c0805900a20e1490f8b270e9a045442d84d110520eb45618f751561014601a80ad024a243c08a883d0b02134402881fd10862c9c3a681f300ea078c3568b1d156208143a38159071e2ba4954882915850146ad38051164d036e0798b06815b00d42c281170242607c06d8035097a02b40f985890842071c0c582630e3a1ddc48387cd0256312463b839d01fd04ae2a4813f2a0e168c7a2812b1985045e0e38121015a07cc01a81e51f32045c09f85850b1210847a241c7805e048206dc263015a036a0c5c679006904ae3d0839d1e5504860568c9b01e7098c01a871d03e6016427c80f2822f098c05681f31892207c65a40f5831204aa05dc0bb1fa102b613181f3015a2c3401a80030e3a0cd4bfb80f4815b02b40f9410f8b221d342058f41021d02b605685910a8e02b4c0b917e815b02b401a800304c62d3461740ad83ca00d40018011031202b41ac970281eb00d433c877881e711e401a40db806a2c1c98281fc80eb569c08b4059800600d2028d7df03e500d601a838509320144217807508ba05dc6c388a1101e071c09a857f01b6227c46184690e9a489c4529151113a21fc9a883af03a2191c079859508ee12a4a6c8a950b4900d603a845d09320e2cc0b807500a2036c01a84690e9a569c6a98058806b0144217807508ba12640bb8509006a3dc203ac49900ea4d441c8812101ea041ec0b80f9806a004207ac18b01f2138c0839351065a01d424c80db075a11c4a85981711b64a3c07a8e7c831703e42719817068624ea058c5950161048607c84e326a20cb424c839100ea06441ae90fa820f01d40b9849900a2041c21740f980ea05cc24c8051085e03e4083c4690732230c44f877481f30bac399825301b501d606d80f90e9a041c271873306f20bac03a4107a23203e41d6847126a21264028842f01b60cb408387a106f6356498c9499104a15fc90b84772dd21004216821b0062081480e80b31f12213c224410781f2036c947847722320eb4238849900a210bc2bf921681f344641c2849900a210bc2a9842908d2230c3e69351076e4f249f2874304fa138c488891705c60cb441b885b18520c94b5d8221026e15fc2d385a9084612d44164051820e01440b980f908d2036c2c784770d2e) (ReplayFast.packedGroup 6 0x146007849b09e61a2c220857f0ce612cc61383d700aa21d4462937d29825d7405785fd058a0174a6d8df100a206642e482b3274d017e1bd825500be0dec61680e080bf003cbd48427002a0ea4bd4868b022a12cca0c405785520042023c0471f6501469e982712e2208f2023c56f1de500a685f81c31d45007e78b8f5d037e39ca00ec7a10021006e05781e4802b0054001801b01ee007c0288ab9003a2a941c7834301e2006c00a800306f6017a00fc0570036014400a80031dd60d0c014806301fe0a6c1bd80750022007c5688023159e011c1c2828880c7006c0bf80148053006c00a800300521e3407b402995b20054595801d156619e41c7801b00a20054032805700061de448189091062216c0be401d80ae006c14d80ff01b6024c1d680590922007200dc01b011e2bbc00580290bfa006c0478aef00a22aec5758015000619e41e384a30dde1cec39c854515c21184268806303fa531c08d8ae28053006c11d808f15de014455d8aeb0672005403280570006033c4828903121221fc41888b310b64444570802915ca16bc90084610b6a5b1c34d83eb10420894141828f0781033e00d8aeb002a000c2df9406811f014400d8abb15d6005407988b317b217f43c6833900ae000cbcd81f302f101fe0c480fd0dea01d40ea4057802a014402b800f00fe2b2456e801f165501fe00a80030ce21a2cae0826a80af005433880510036000c55d872510b223f4884807f15de1a2c50a8ae115d62a24636805703f901fe00d8acb00a2005400d8abb1e2609b2028c08f00362bac067801500a2240c45980dd002a1c74047807f00361344b8b8aca81bb033c00a8051120622cc38e801b011e06ca067c6790029023e047807f002a000c1bc840d1f7651ac9b397b8811f0d6c03fc01500060234047801b019e01fc23086a504fe011a03fc01b019e15f4005878d00360054001823b075e1a5402395a701fe0b2403f40cf8afa006c00a8aef0b122b8c193921e811f162400d801500060234570868715c502361bc801106f217ac00c8829011a079c0478c068073031c022401b802a006c01c80cf01b35ec402040cf803600540b783872f3a2154404401b807205bc1a6801500062ae4172801b064e2b74c058ffd0c95006e06e8acf002a00e455c801b01fe011c1c2820f10aa000c07883c2803700e455c82e5125605bc00a80030ce2216400d8347120a23f448481fd01b221fc462914f10b61a341c2923125f20d44166864d066e033a06ec0391572005406e8859120622cc0f040dd80722ae400a80ff01ba00741c2820f11da07868888ad881bb00e455c801515b2444410888ed154e48cc1268161046e103201cc1050e660054001803909a6037404e81e1303e00242c4813306fe03fc68e8011003a1e846fe41e1802a000c95f88fd229e4424bee8adc81bb00540b7979d11da0b9c1c380030072134c3998589026652ac2838d1d0a8a52e49e2857902e64be433a8b1680731ccc0b78015000603743b6803900120dfcbd88b0f162e5e842c08675257e589c02a89051566094c43a81c703ca0394057914703f900e606e80150006027433a92bf120a23f443a9227069a00240f083af00710786568801500060dfc0088581001203f43b6873301b6079401c8095015e4bb43cd87a1008a451c56789d505b210040fe40dd82de078400a8003257e23f41a683b303ea2b74b138ab700120dfc06e829c83eb453c88484070029078600a8003013a53b458d416f802a019400a871d0e46041458b4047ab4e007201cc0ff0eda007456895a725da011a014c29f0e5e078412982e10605005601c85150052082400a841f11e24f24278817309d5005600a83f70a2a08241c982f7065a13f41a1941f098a13f419682f7005208241c987432f3607d43c99095122205bc2ad41f585522d3200ac2a3054200e40fa841f0d0609443b880290a2a08241c987431ab2005409c81fd0d2e46ec48888371182082428a8743072600a434b91bb122621fc21f803904a212a422994d9016e0fac143828b01b65eec1ec870b04090a2e0fc803904a214541048393005200d4145904707b2117c2ad4287816e07e41628287006a145a151c2a1007207d428a820907261d0c34591bd122621d446282a30ce65d7425982c529b602bc9be82a909e10a8e01480a305430dec01c4223849a3a2c11193d2824b104c196853a81e3402405dc0bb0542607c79c858d00ca4b6422088fd024a489c007877502e603c498c42a18b1a019415241258b1a1604032812525560a84b58804081770a8c05d42a986da16242f440bb973e4024bcd858d00ca1024a808f3909a6162474780f502e60be41cc83b3108e02ec1508b8e8547163403282a3054b10543b042a3854a163c79c8b9f20120a8c2c642a5973e40242c6930d1e720a8e1cc97c6854313fc6a64035ae8600d2007c6b3001d05060a0803480c3018401a406d80da00d212fc25f0069037606e80348117022c01a429fabce00d214ec3fd006902f605e803480d301a401a41cb839600d214dc3450069011e023803482fb05f401a4201840200d214ac65300690a4e35983a2851b3ea401a4049809200d2006c00d00690a2e6aa803481471acc05141bb837600d20b3c6b302cd05560aa8034850b199401a4279859e00d213bc51d006909d67ff803484e7)))) (q (q (ReplayFast.packedGroup 6 0x742c480350b2203fca4285010b26134c3d080372b42195c2258943028100de0c8803500661e8402b4035803a134c2c4975525d6137c01a8191031e00dca3e9372806f20446fc40358066162497586690cae0aa4baa801d1f7a066c01a94272a66025c091403581e23eb200ec03301fe00fc0cb82a9003a5b54a758385068603c4144401d806a00fc0cb815d032a0054c0f80330552007402392f3006d007601982a909a6162401a803f032e012400e8572809300cc2b882a91f7900fe0948589303e00d407f876d2b425d541038657089a16440ae80490f4200fa025c35903ae09e41d74049802a0c1c06a8079127d00fe0ae80150eda34bc01ec65700f2005a01ac165031a56840d181a1115a37e2019c1330066134c39988ba8067134c09e95a109a604f43b680ff006603f433540338eda134c3998707035a0bbc17680ff0cb202a401883e3006a00ccb6c820a806700cc3b684d30e661c1c17782ed015200c41f1813d05ee607c2c4813329560d0426f801502c60c4ca3d82c129121e84308886d097e085c188861708b62bd430c825f1a7e08c44da40358eda134c3998707035a00cc17782ed015200c41f184d30eda1ccc38382ef027a20a403e94ab0b225224319403381521db426987330e0e0bbc176813d10520bdc07f85fb2c265b1c11081d9055a0abc00a807d29d649642c48133021655fc56b81210c2e515422d803f117e18441308311045a37dc20b83bc805f01b40a1825d2d8e037c2ea8277303e162454e81f3234e1e84b8a4019af36005408e90be802f222411c400d801a58cc1bd8017001e03f412381ed00e201a200bc00d04a20dec603800900925e6c12d83b6801b09441bd802f039603f40198017001a1dc40aa91b311d2024a00bc02f0066005c06d8058802f00f400c803306f60d0c078802f01fe014401e8019002e00cc128837b068603c400a802f01fa003403a85c72232544403980350436331c5bb83a7182d00f60bd801984a200bc07e8033001a01d400b837b068603c400c81cb1ab200f42794017806609441bd834301e2006401780fd001a072c6ac801700b600f601e81512ad639f400a857f1f620174848403d84a20dec1a180f1002a00bc07e800d00ea006407f81cb1ab2017c01e956b0b8e16549fd91192a22055c38187171e425994025935b2aa60f34140404b862247b446e8504807b017c128837b068603c401780fd001a01d40e58d590ee207ec0498155007a012c7b283611e42276cb2684db13ad00f602f834301e23eb4128837b005e072c1319553032600f202fc25106f60d0c078802f01fa003403a8019039635643b8814d00be024c0aa8fad2aa60734052808901a604ac03182630702063c0c0948f0375018e062890b03fe044c290405b806609441bd834301e200bc07e800d00ea03fc6ac805b02f6017c028c05103b9017e3b885c70b32544409c405b86f6016c070405da6b6064c1868f2280b7005c019837b068603c401a81fb00a30e140018288809739e400a8fad037e4d6c78f403580ca171c88c817300061b1200bc03304a20dec1a180f1002a00bc07e800d00ea03fc0e58035082614ec1c884b909da134402d8051009607ec049852f242e111c13180170cc613a439784630c02100a025c37b068603c401785c70b2a4464093808b0095016e00a9107251e0324ab58447259614ba028c57d04a200bc07e8033001a01d401a801508260dec29d84b909da0d0c07880510a8a168401e8fa7057e03ac0d8405184a200bc07e8033001a01d400a841306f614ec25c84ed0e4203c49e288f511ee1f3442d838d2d76111c16282630b2a3d3c0a44035806609441bd834301e200bc07e800d00ea072c0328035000600447cf82012aa6073401e922b0a0202241e593fb26324c44b32806b0f423d3ca85806d01a60e0201ec25106f6072c10081cd016a48ac2e393fa806b094407e800d06f615f496b800312123e7c42d960f020500ce01e8033006a5f8400a4035922e216c1a180f1005e00f400a8399006a0144bcd8771038e036c1bd897904b607cc05284391029014600a825106f6072c07e877102aa1bd41db97bb00a206540ce83110e061c5c7a08502806b0dec0f283b72f360cfa019c17f005e01fc01e825106f6072c07e8771002a0e6402e8911121e20dc8ee805b263200cc37a82e101b6071c0f280f1093e06bc05993fd006a015202ed7df093d016e0b9802f00fe1dd42794035a366113c01a83d3043900f60bf849b2f520dec19c803d2f36016c01780fd06f6094402e909102d6056a02ec37b032606a488c81e5076d016e0bf849b2f520decbcd8339005e0d0c02d80db12f1016e00a84d5072209441bd81cb01fa1dc40aa83b704ce093c73a4051a7723d3a01ec57d027606f2017c37b001e017c0b3805f001e0decc06802f00a201740de84330882034433984b30916018c037848309aa58744798875118a119435b86bd015e0fbc162803d00b647c2037c2e90e72348c46a4063801e10cc068848b096617f4302848327d63fa42ce90e880bb0dec017805100ba4fec88c8157002a05cc03785dd1226243c46291dd29821dd42fe860d08060f94bb4405d896619cc1bd802f00a21cdc3458d59070a46eca5d827b122617f4462975d058a01742bf84030e5e5da4a6d9495052d017625985c50029) (q (ReplayFast.packedGroup 6 0x14e00a800f010e245c42d80090a760494b5b404983a614a2007c009002a014c00883910092003c5b780d90021003e006800e8093014c006800f000609b434782c909660122029c00d001e0034c0683270766014c2c480578b0a42f2029c09106c901461bd80a2809316140e7403fa6324fec0b98385056a5422014cdf30051009612583a10105003e2ec800f004a01244e5803f09f6152c00a813f08da15240288593036a3cfa028cfe900a100fe007981f007d014679b8bc91fc500fe004803e801f012402884ef0a7616e400781eb02960024092947f047e3bc2007c53b002a0e7425989cb001e437c16990b0801f13b42a4800e80a3012402884fb07ba0052028c05101a2127a028c05104da0ac400a40518ce612cc2a092ec809710fc22084468093084c7f484b3009230b4050404980220124616917e809312cc196867300960efc024826d09de1a3c2bf8b748093012400a404b802a0e44259867309ca09b4024c3dd0012104a01dc3911b6e0ae419a888f0dd620f49fe403781fa087c11582572e4100d64e785c7029d00ce06b8118804b12cc002401f89aa14ec04c8536803b045c4fb4011802200d401295a70e9a005400e803305fa038c1d784d1105100460198585001a004400f8c17006a0094ad383850066000c0b0890910b60f0c19d833d078a241c3e68905249e27144e38595003a30b42358beb075e09f401b85ad096a12c441640378e9a000c3b685450eaa1d443f384d118560b842bb83eb05322114b434025803a004400f8033000616140128161120e1f3401b933b180500de2c28161120e1f3447e9227002a000c17e85a71d224cec2a2817317d202340f4402589ae305a00ec0330022007c01a801500920074ad380e3001a0eba00ec0f1068600440198003002a00747cf8bc9004a064c2c2905c804b3c5c7ae81c1051100760788343002230b40198003006a1db400a80370afa06ac0cf801d1212216c1e483c3058a0e147a58dd91d92009424881c6806f03c41a18033006e16147d5403781e20d0c0018015179206442c2801d1e3a24247b1885b03820f0a008c033000600d400a928f00760d0c0788011006e3ec45e481910356273c84885a1212a1224843403b8066000c01a981f00760fc43438c16807700cc0018011006a607c947801518060bf41bc8be8806700d424f981f0a7600cc9478050806f0d0c078908b1f62272c05e4033806a607c29d8015006e012c0194037806a607c29d849f00a6015c3cd8037105213440284037870a005424f876d0a9605dc6c3857f006e22849138537101e22943f381c90b52039405b84a70075015e00a8035093e0334ad3854b0a6e0e2c2a48fcd290a42da029c53b093e1654028c537006f132c2bf888b21fe4cea01ac037002a014429d803502ee00bc26e4051806e005401a82fd17f2000c67f4047808e104c29796c509e5011e0238529135e1462023c1770716530c426880d0392011c28880c10939012e0788301084d012617e80f101da2e52023c339060100de01a8037007f001400f834d05f2004407794730b2200fc7f482931fd6236c0789086807f007c7f781450966438a01bc009000900d60068033000633fc5f34033801a152a017c57f262a1dd2007c015001e11b41ee84f2803f5e6c6168004803b01943bd4005800a007c3d1879b0e961d3438586fb09a603fc017803302961624458857525d63e3499986570cd204240a081312b6a04cc0cb81df1c8e0072019c02f0b12001437d812f1f1900be002801f0f461e6c3a5874d0e161bec269948505820c4c01781690b1222c497585072f1e0904ada8fad062a03c2017c4d32b5e563c1209308803f007c002874d0e161bec2698589026652ac68e93230dc5007e002874d0df6134c07f8589003e00bca42932706e600fa017c02f055200ca017c01f000a00543a686fb0eda16240ba981f01fe00bc3cc8035006e065ca4082c119b64bc40244037802a568401e8306806b134ca429327032200fa017c58909a6483c0cb8e0c803f00142c4981f0e961c2c06f801f241e0404154834301e2417c0cd81e303de026a00fc0050eda1e64139800501be00543a686fb0eda16240ba981f01fe029c00f834301e200dc188401f800a1d3437d876d0b1205d400ec0150b120aa41a180f100660dcc00f40058eda134c00e872f0e0e1624002818902760d640294005803a1db4269872f0e0e012c01780150b12607c06f80ff006a1084023800505ea0aa41a180f102a65214b8282bb003d012e2c484d3027a0bb4099959f1b7a02fa023c2f90eda00d43d084d3003a1cbc38380df01fe0014ad0803d005e1624b988015068603c47ec801f006f068c56b40358b12607c00e876d09a61cbc38380ff0f5e05449758101075e04f40eb81db06860aa407882190256048407494510096386482e845920b500be2c4981f003a164408684df005e043a019c34301e23e7a00ec0ff006a007401b80470ae203f40c181870e1a164c2f7876d038e06242c480150b2200cc21083af068601260788310808f162400a85930b2203fcad081b70cae112ca2881b9045e140411382c1291256548c38e03051900de2c48035002a164c2c8801d006603fca428501006e1ea415488db007e571c0c8847b01e20a2478b81c51ce500fead08657089652e46ad822e806f) (ReplayFast.packedGroup 6 0x7400fc19101f10076000859f002a57341fd85350ad9006e00a81ab0ad608341fd401980025a441d9876f001209cc3e040178002001c0079691064e0eccbcd8fd0801f0004bcd800f0002001c00b818903220be42f540178002001c008859f09b25e6c00483cd002e068c0d381ab2b9a364422582390482204421a8ca2802f000415485ea802300440039755000206240c38191032606342f5810103e20be2008c0012f363fda003c0110002167400a979b0012006400d8017000e030c0c88383283609141214019800216746f995c70032005e000979b0b3a37ac00483cd21d2013c00e87c1054e005c137401d800251ac00a979b003638e422c90f30356064c0d285f3284a506c770401b80020054bcd8da1031e057c2f9401180025e6c6b4400b80020eca003c001002a5e6c00c8ff700523de2002c0f5000300040048005002a0044003832b01760cd419883332f7211b462b8a051412000c33c86870c1e047c25a84b124a9001e0008009000a0034005800700220054000826d242e006c00197f72691006e008801500020024002846d09de148c01d801d09f5001e003801500220e44000800901fe00143b6834301fa003413f826d1f422c8c73a80c1001641ac0d5819320b207dc03b95a71791002e2c2857f09dd001e000800d00150006004800100225ec400a82fd000e04cc00180050eda16149a488fd120e24248a787cd10b646748a296b716ee31fc195837f038e03948c4400780220004bd884ff008203b400a4001800e008c00080b1003d000601180070e661d2c004876d018e00e401f801b0001008e003834d001203fc002876d002a00441c582e700460cd439e8025003e1d3426895a70b2a0ebc01385bd064604d40fc853d0a8615542ab822901fa093424b973a803f005400880230e7a0cd4173838b0012001400f8325004f20d441b91dd10ae361c18d8412803f007c00a4025802a0044011833505ce0e2c003834d001200143b6801d01fa031c01c810506fe07b40888025004e00b409c8249010613a429788c70805009e099873304065084189951a804b00241bf81050eda00e406380fd026603fc06d81c7088a0b640f28033033a08bc679401d8e6600243b684d12b4e4a3c2ca825313aa0ebc17782ed080200c402180cb0039008e00a8011000e0d3400480050eda13cc158817700aa1d34ad383af0616010401f801b888a071a003c01b093e006c26e80070012001400d80230a75001e003801b0a6d008e25481708037001c00480050036008c27684470952009c00a402380360024002804b000e15fc0118025083234ac00a40258036008c00383350e7a148405585450afe0024002804b05ce1da408282330b5e1c7c33b80250a4a092c34d804908aa1f72012c00901fa00143b680db038e0254b328045273d008e39e833505ce0df401185490156146408283e880370e1c1738009000e1da4002805501f613cc28f85110e92132c44e889b128a12a441b84c3003616340208323091e07e413b85128037002400284f306fe041428985af0cee268c8a6801b0939007e09f85b906021062003c0150ed20024002801105ce001c023801f0a5e111c12580c10d3604143278402803f05dc012802f0929001e00480050022001c19a84f3258e1442003c03707160024002804f003e1e841a6876d038e001c01a84a9088e05dc7aa97631ec9007e004876d038e036c00280ad02b20994b3294512e0a007a01ac009000a1db40e391030e9a1e840428035097e0a547f38dd5210500d63b680812cc2051c01a804d210500de1a6800903160ebc0c2800501fe1db402884f30bb6036c12681c704b600dc8818007007a16ccb3081470069014600882e70716002407f876d02ee361c04188a1049245449c4836d01b6072c01b404f801203f2024c4a90ece5e0c43b88710de60b7a01fc0090eda031c01c82d8803f3f0c70484571f8d004e32a865d0171003e07883431f6100260048003002a003c1cc85850ac50026007878d00120ecc007878d301a00541cc84b31fa251fc85a400980120054007837b027615f404f4009802a003c0438911106e244c462887f00120e64345801f007e142c024853b082615742ac84470e862304a00813708a212b4bba97cf062e0b2c0094049801a003c3c6801f002a021c4879129122220dc48980090766019ca6185230a9623040fc88c510fe1144bba841d1e1a08ea01fc015001e021c4879129122220dc0048051001a00fc024842706ae13da024cc7d2986152a01fc419298613ea00fc015001e021c4879129122220dc004868b0f1a1d94024805100a6109c29b94c30e82132c2a5837b1ab2007c2208173007e526437a82e1009e1abc24791b50139014e0078009002a021c4888837009201441cc80531d7a1062029c015001e021c4879129122220dc63e94c3001a13ea028c015073214ec2dc839f08250126024800f0012104c29d834f001a13ba024c051002a003c043890f2252244441b800900a6530c006854b00b2230402481f9126e334a02cc015001e021c487912929860db448b885b122220dc3c683b30a96230419681f92d92088a029c015001e021c487912923ba0024213800d09ee05dc0e8864d022a1582028c00f00a601643d58015001e1424004878d00a213da02cc015001e14243c680510a95))) (q (ReplayFast.packedGroup 3 0x85414280130469007e00494b1115a01ea00cc005000e005c00a83990042006485f800f0012007ca0d85331be609d200fc0091b6a007c00a83fb04b256740838ee3005606ac0004019800e008c00481cd115a01840738275001e14c42958018804704b40b58d010015008600b8015073251ac003802105220e0c0968d010016007c85f848907f5001600b8023000e129400a80050732002c00fc01f1fa1008e3e78006803b005c9f280172762127a00bc00d002d000600085ea80370004193401980020f9a00bc0010bb10046000979a801f00042cd400780025e6c0038011001e5a441d98327002e51ac9b380190036) (q (ReplayFast.packedGroup 2 0x6ac2c28006800b005c00a8399000a03c41a19071001a002a003c0f104d10016004800500d2005c00a839900163f42002c005002e006400a801f025a05ac0b68d01000e3c2c279846d01f6157a003c015002e006400f812d073205b40028733001e007448a87cd000e129c2d4857d26d5001e0048019000e) (ReplayFast.packedGroup 0 0x880050006000400383790036002c7e881ab00ad001e1a180f11f62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36713 : (runProg 6 (evenMask 217) (s36713,get4 s36713 0) p36713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h38 h47 h48 h64 h78 h79 h86 h91 h96 h102 h106 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R Z7511 u64 64),(R u1 Z5 1)⟩,⟨Z930,Z4407,Z930,Z930⟩,⟨Z1802,(R Z5462 u91 91),Z1802,Z1802⟩,⟨Z2668,(R Z6764 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z168 68),Z3686,Z7719,(R u68 Z168 68)⟩,⟨Z1131,Z4702,Z1131,Z1131⟩,⟨Z2007,Z5730,Z2007,Z2007⟩,⟨(R u117 Z2784 117),Z6995,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3875,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1305,(R Z5021 u79 79),Z1305,Z1305⟩,⟨(R u106 Z2184 106),(R Z5970 u16 16),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2933 121),(R Z7200 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4238,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1545 78),Z5303,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2351 48),Z6418,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3200,(R (R Z7410 u16 16) u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7587 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4533,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R Z6838 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z208 65),Z3741,(R Z7758 u64 64),(R u65 Z208 65)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨Z2027,Z5795,Z2027,Z2027⟩,⟨(R u117 Z2835 117),(R Z7033 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3970,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1358,(R Z5049 u79 79),Z1358,Z1358⟩,⟨Z2221,Z6118,Z2221,Z2221⟩,⟨(R u57 Z2950 57),Z7246,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4293,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1567,Z5329,Z1567,Z1567⟩,⟨(R u48 Z2465 48),Z6528,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3247,(R Z7435 u16 16),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R Z7642 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4616,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z5540,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2725 53),(R Z6900 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z301,Z3792,(R Z7796 u64 64),Z301⟩,⟨Z1180,(R Z4947 u79 79),Z1180,Z1180⟩,⟨(R Z2079 u102 102),Z5826,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2893,Z7122,Z2893,Z2893⟩⟩,⟨⟨Z514,(R Z4092 u79 79),Z514,Z514⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5208 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2240,(R Z6222 u47 47),Z2240,Z2240⟩,⟨(R u57 Z3011 57),(R Z7286 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z717,(R Z4328 u91 91),Z717,Z717⟩,⟨(R (R u32 Z1628 32) u64 64),Z5386,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2576,Z6622,Z2576,Z2576⟩,⟨Z3319,(R (R Z7452 u16 16) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3633,Z7695,(R u4 Z151 4)⟩,⟨(R u86 Z1108 86),Z4646,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u38 Z1945 38),(R Z5574 u124 124),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2745 117),(R (R Z6943 u16 16) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,Z7835,(R u4 Z347 4)⟩,⟨Z1235,(R Z4970 u79 79),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5860 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2910,(R (R Z7171 u47 47) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z580 68),(R Z4120 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨(R Z2319 u47 47),(R Z6318 u16 16),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3078 u64 64),Z7347,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z864,(R Z4362 u91 91),Z864,Z864⟩,⟨(R Z1736 u42 42),(R Z5415 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z6682,Z2623,Z2623⟩,⟨Z3373,(R (R Z7473 u16 16) u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R Z7551 u64 64),(R u1 Z12 1)⟩,⟨Z940,(R Z4411 u124 124),Z940,Z940⟩,⟨Z1813,(R Z5477 u91 91),Z1813,Z1813⟩,⟨Z2674,(R Z6784 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z172 68),Z3719,(R Z7724 u47 47),(R u68 Z172 68)⟩,⟨Z1136,(R Z4710 u124 124),Z1136,Z1136⟩,⟨Z2012,Z5741,Z2012,Z2012⟩,⟨(R u53 Z2807 53),(R Z7008 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,(R (R Z5026 u79 79) u124 124),Z1319,Z1319⟩,⟨(R u106 Z2188 106),Z5998,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2937 121),Z7221,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4246,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1555 32),Z5308,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6442,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3208,(R (R Z7420 u16 16) u47 47),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z7599,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z4542 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R (R Z5500 u91 91) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,Z6852,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z218 65),Z3760,(R Z7768 u64 64),(R u65 Z218 65)⟩,⟨Z1164,(R Z4923 u79 79),Z1164,Z1164⟩,⟨(R u48 (R u38 Z2032 38) 48),Z5806,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u117 Z2845 117),Z7051,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4060 u79 79),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1367,(R (R Z5054 u79 79) u124 124),Z1367,Z1367⟩,⟨Z2225,Z6146,Z2225,Z2225⟩,⟨(R u121 Z2977 121),Z7259,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4298,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1572,Z5336,Z1572,Z1572⟩,⟨(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),Z6538,(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64)⟩,⟨Z3259,(R Z7439 u16 16),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R Z7659 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4626,Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z5555,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),(R Z6914 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z317,Z3803,Z7810,Z317⟩,⟨(R u32 Z1191 32),(R Z4951 u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨Z2898,Z7131,Z2898,Z2898⟩⟩,⟨⟨(R Z543 u91 91),(R Z4100 u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5216 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2248 48),(R Z6234 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3015 57),(R Z7292 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4340 u91 91),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5393,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2598,Z6638,Z2598,Z2598⟩,⟨Z3331,(R Z7456 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,Z7700,(R u4 Z156 4)⟩,⟨(R u86 Z1115 86),Z4678,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u38 Z1950 38),Z5579,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2751 117),Z6964,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R (R Z7841 u47 47) u64 64),(R u68 Z366 68)⟩,⟨(R u57 Z1250 57),(R Z4975 u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2167 106),Z5864,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2917 57),(R Z7187 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4196 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,Z5263,Z1498,Z1498⟩,⟨Z2323,(R Z6334 u16 16),Z2323,Z2323⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z887 u22 22),Z4379,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1761 u102 102),(R Z5422 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2645,(R (R Z6706 u47 47) u64 64),Z2645,Z2645⟩,⟨Z3382,(R Z7477 u16 16),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7576,(R u1 Z16 1)⟩,⟨Z950,Z4418,Z950,Z950⟩,⟨Z1817,(R Z5482 u91 91),Z1817,Z1817⟩,⟨Z2679,(R Z6791 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z176 1),Z3725,(R Z7729 u64 64),(R u1 Z176 1)⟩,⟨Z1146,Z4715,Z1146,Z1146⟩,⟨Z2018,(R Z5747 u124 124),Z2018,Z2018⟩,⟨(R u53 Z2817 53),(R Z7019 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R Z5034 u79 79),Z1336,Z1336⟩,⟨Z2204,(R Z6042 u16 16),Z2204,Z2204⟩,⟨(R u121 Z2941 121),Z7233,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4254 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1559 32),(R Z5316 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2439,(R Z6490 u64 64),Z2439,Z2439⟩,⟨(R Z3233 u64 64),(R Z7425 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7619,(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z4592,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R (R Z5506 u91 91) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R Z6868 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3764,Z7782,(R (R Z249 u14 14) u22 22)⟩,⟨Z1169,(R Z4933 u79 79),Z1169,Z1169⟩,⟨(R u48 (R u38 Z2041 38) 48),(R Z5811 u124 124),(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨Z2857,(R Z7072 u16 16),Z2857,Z2857⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4064 u79 79) u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 Z1399 32),Z5194,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2232,(R Z6166 u64 64),Z2232,Z2232⟩,⟨(R u121 Z2981 121),(R Z7264 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4303 u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5364,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6594,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3292,(R (R Z7443 u16 16) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,(R Z7681 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4634,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u38 Z1928 38),Z5560,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2737 117),(R Z6934 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,Z3826,(R Z7822 u64 64),Z330⟩,⟨(R u86 Z1209 86),(R (R Z4958 u79 79) u91 91),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5835 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2902,(R Z7144 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z548 4),(R Z4108 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,(R Z5220 u91 91),Z1469,Z1469⟩,⟨(R u48 Z2261 48),Z6270,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3062,(R Z7301 u16 16),Z3062,Z3062⟩⟩,⟨⟨(R u1 Z814 1),(R Z4352 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5403,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6650 u64 64),Z2605,Z2605⟩,⟨Z3341,(R (R Z7460 u16 16) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3671,(R Z7704 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1123 86),(R Z4684 u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1998 u47 47),Z5583,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2755 53),(R Z6981 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3861,(R Z7848 u64 64),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z5003 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2174 106),(R Z5869 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2922 57),(R Z7191 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,Z4212,Z595,Z595⟩,⟨(R u32 Z1504 32),(R Z5282 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2336,(R (R Z6348 u16 16) u64 64),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z899,Z4388,Z899,Z899⟩,⟨Z1777,(R Z5427 u91 91),Z1777,Z1777⟩,⟨Z2659,(R Z6716 u16 16),Z2659,Z2659⟩,⟨Z3413,(R (R Z7483 u16 16) u47 47),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7582,(R u65 Z21 65)⟩,⟨(R Z968 u91 91),Z4522,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5486 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,Z6829,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z186 1),Z3735,(R Z7738 u47 47),(R u1 Z186 1)⟩,⟨Z1155,(R Z4722 u124 124),Z1155,Z1155⟩,⟨Z2023,Z5752,Z2023,Z2023⟩,⟨(R u53 Z2821 53),(R Z7026 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z436,(R Z3914 u91 91),Z436,Z436⟩,⟨Z1340,(R Z5045 u79 79),Z1340,Z1340⟩,⟨Z2216,Z6078,Z2216,Z2216⟩,⟨(R u121 Z2945 121),Z7239,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4272,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1563 32),(R Z5323 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6517,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3243,(R (R Z7431 u16 16) u47 47),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,(R (R Z7631 u47 47) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4606,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z5534,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z289,Z3786,(R Z7790 u64 64),Z289⟩,⟨Z1176,(R (R Z4937 u79 79) u91 91),Z1176,Z1176⟩,⟨Z2062,(R Z5815 u124 124),Z2062,Z2062⟩,⟨(R Z2881 u64 64),(R (R Z7079 u16 16) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z500,(R Z4080 u79 79),Z500,Z500⟩,⟨(R u32 Z1407 32),Z5202,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2236,Z6202,Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z7279,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4310,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1607 32),(R Z5370 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6606,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7448 u16 16),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3617,Z7688,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),Z4641,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1939 38),Z5564,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2741 117),(R Z6938 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R Z7829 u64 64),(R u4 Z335 4)⟩,⟨Z1218,(R (R (R Z4963 u79 79) u91 91) u124 124),Z1218,Z1218⟩,⟨(R u121 Z2121 121),(R Z5854 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2906,(R Z7162 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z561 4),(R Z4114 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z5229,Z1474,Z1474⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6306 u16 16),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3074 u64 64),Z7330,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4356 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5409 u124 124),Z1706,Z1706⟩,⟨Z2610,(R Z6670 u64 64),Z2610,Z2610⟩,⟨Z3355,(R (R Z7467 u16 16) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3680,Z7712,(R u68 Z164 68)⟩,⟨(R u86 Z1127 86),Z4693,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2002 u47 47),(R Z5722 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z6989 u47 47),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨Z1299,(R Z5008 u79 79),Z1299,Z1299⟩,⟨(R u106 Z2178 106),(R Z5895 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),(R Z7196 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,Z4230,Z618,Z618⟩,⟨(R u78 Z1532 78),Z5290,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2346,Z6378,Z2346,Z2346⟩,⟨(R Z3180 u64 64),(R (R Z7396 u47 47) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z917,Z4402,Z917,Z917⟩,⟨Z1788,(R Z5456 u91 91),Z1788,Z1788⟩,⟨Z2663,Z6740,Z2663,Z2663⟩,⟨Z3420,(R (R Z7488 u16 16) u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,Z7520,(R u1 Z7 1)⟩,⟨Z932,Z4408,Z932,Z932⟩,⟨Z1803,(R Z5473 u91 91),Z1803,Z1803⟩,⟨Z2670,(R Z6781 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z169 68),Z3688,(R Z7720 u47 47),(R u68 Z169 68)⟩,⟨Z1132,Z4704,Z1132,Z1132⟩,⟨Z2008,Z5738,Z2008,Z2008⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6999,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,(R Z5023 u79 79),Z1310,Z1310⟩,⟨(R u106 Z2185 106),Z5974,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2934 121),(R (R Z7201 u16 16) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4240,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5304 u124 124),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u38 Z2356 38),Z6422,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3205,(R Z7412 u16 16),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,Z7588,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4536,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z5497 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,Z6842,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z212 65),Z3756,(R Z7762 u64 64),(R u65 Z212 65)⟩,⟨Z1161,Z4732,Z1161,Z1161⟩,⟨Z2028,Z5802,Z2028,Z2028⟩,⟨(R u117 Z2836 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4054 u79 79),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1363,(R (R Z5051 u79 79) u124 124),Z1363,Z1363⟩,⟨Z2222,Z6137,Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R Z7247 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4294,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1568,Z5331,Z1568,Z1568⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6529 u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3256,(R Z7436 u16 16),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,Z7643,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4617,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z5541,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),(R Z6902 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z302,Z3797,Z7803,Z302⟩,⟨Z1181,(R Z4948 u79 79),Z1181,Z1181⟩,⟨(R (R Z2080 u102 102) u112 112),Z5827,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2895,(R Z7125 u47 47),Z2895,Z2895⟩⟩,⟨⟨Z515,(R Z4097 u79 79),Z515,Z515⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5211 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨(R u57 Z3012 57),(R Z7287 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z719,(R Z4336 u91 91),Z719,Z719⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5387 u124 124),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2581,(R Z6626 u64 64),Z2581,Z2581⟩,⟨Z3323,(R Z7453 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,(R Z7696 u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z1110 86),Z4648,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z1946 38),Z5576,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2747 117),(R Z6944 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3839,(R Z7836 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z4971 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2163 106),(R Z5861 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2911,(R Z7172 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z581 68),Z4190,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z5234,Z1495,Z1495⟩,⟨Z2320,(R Z6322 u16 16),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7349,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z873,(R Z4364 u91 91),Z873,Z873⟩,⟨(R u106 Z1740 106),(R Z5416 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2634,(R Z6686 u64 64),Z2634,Z2634⟩,⟨Z3375,(R Z7474 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3462,(R Z7556 u64 64),(R u1 Z13 1)⟩,⟨Z941,(R Z4412 u124 124),Z941,Z941⟩,⟨Z1814,(R (R Z5478 u91 91) u124 124),Z1814,Z1814⟩,⟨Z2675,(R Z6787 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z173 68),Z3721,(R Z7726 u64 64),(R u68 Z173 68)⟩,⟨Z1137,(R Z4712 u124 124),Z1137,Z1137⟩,⟨Z2013,Z5743,Z2013,Z2013⟩,⟨(R u53 Z2808 53),Z7010,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R Z5027 u79 79),Z1325,Z1325⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z7225,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4248,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1556 32),(R Z5310 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u78 Z2384 78),(R Z6446 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,(R (R Z7422 u16 16) u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7602 u47 47),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R Z4544 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R (R Z5503 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,Z6854,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z219 65),Z3761,(R Z7775 u64 64),(R u65 Z219 65)⟩,⟨Z1165,(R Z4928 u79 79),Z1165,Z1165⟩,⟨(R u38 Z2033 38),Z5807,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2846 117),(R Z7052 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4061 u79 79) u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1394,(R (R Z5055 u79 79) u124 124),Z1394,Z1394⟩,⟨Z2226,Z6149,Z2226,Z2226⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7261,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4299,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1573,(R Z5337 u124 124),Z1573,Z1573⟩,⟨(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R Z6568 u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64)⟩,⟨Z3260,(R Z7440 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R Z7666 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4628,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z5556 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),(R Z6916 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z323,Z3806,(R Z7814 u64 64),Z323⟩,⟨(R u32 Z1200 32),(R (R Z4952 u79 79) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2095 57),(R Z5832 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2899,Z7135,Z2899,Z2899⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4102 u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5217 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u48 Z2249 48),Z6242,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z3036 121),(R Z7296 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4346 u91 91),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u1 Z1663 1),(R Z5394 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,(R Z6642 u47 47),Z2599,Z2599⟩,⟨Z3335,(R Z7457 u16 16),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,Z7701,(R u4 Z157 4)⟩,⟨(R u86 Z1116 86),Z4680,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1977,Z5580,Z1977,Z1977⟩,⟨(R u117 Z2752 117),Z6965,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3858,(R Z7842 u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z4976 u79 79) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2169 106),Z5865,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2918 57),(R Z7188 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4198,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z5264,Z1499,Z1499⟩,⟨Z2325,(R (R Z6338 u16 16) u47 47),Z2325,Z2325⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7356,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z888,Z4380,Z888,Z888⟩,⟨Z1765,(R Z5423 u91 91),Z1765,Z1765⟩,⟨Z2646,(R (R Z6708 u47 47) u64 64),Z2646,Z2646⟩,⟨Z3384,(R (R Z7478 u16 16) u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R Z7577 u64 64),(R u1 Z17 1)⟩,⟨(R Z964 u91 91),Z4420,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1818,(R Z5483 u91 91),Z1818,Z1818⟩,⟨Z2680,(R (R Z6792 u16 16) u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R Z7730 u47 47),(R u1 Z180 1)⟩,⟨Z1148,Z4716,Z1148,Z1148⟩,⟨Z2020,Z5748,Z2020,Z2020⟩,⟨(R u53 Z2818 53),(R Z7021 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3884,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,(R Z5035 u79 79),Z1337,Z1337⟩,⟨(R Z2210 u47 47),Z6070,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2942 121),Z7236,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4256 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1560 32),(R Z5318 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2441,(R Z6492 u64 64),Z2441,Z2441⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7428 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7622 u64 64),Z35⟩,⟨(R u68 Z999 68),Z4598,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),(R Z6871 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3778,Z7783,(R u86 (R u78 Z262 78) 86)⟩,⟨Z1172,(R (R Z4934 u79 79) u124 124),Z1172,Z1172⟩,⟨(R u48 (R u38 Z2044 38) 48),Z5812,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨Z2859,(R Z7073 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4066 u79 79),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 Z1400 32),Z5197,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2233,(R Z6174 u16 16),Z2233,Z2233⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7275 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4304 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5365,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6597 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7444 u16 16),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3614,(R Z7684 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4636,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u38 Z1931 38),Z5561,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2738 117),(R Z6935 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3827,(R Z7824 u47 47),(R Z332 u79 79)⟩,⟨(R u86 Z1211 86),(R (R Z4960 u79 79) u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5836 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2903,(R Z7155 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4110 u79 79) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨(R Z2266 u42 42),(R Z6294 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3068,(R Z7303 u16 16),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z823 1),(R Z4353 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5404,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z6654,Z2607,Z2607⟩,⟨Z3351,(R Z7461 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3674,(R Z7709 u47 47),(R u68 Z161 68)⟩,⟨(R u86 Z1124 86),Z4686,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1999 u47 47),(R Z5584 u124 124),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z6982,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3862,(R (R Z7850 u47 47) u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5004 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2175 106),(R Z5870 u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2926 57),(R Z7192 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨Z1507,Z5283,Z1507,Z1507⟩,⟨Z2342,Z6350,Z2342,Z2342⟩,⟨Z3158,(R Z7385 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u86 Z903 86),Z4392,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1779,(R (R Z5428 u91 91) u124 124),Z1779,Z1779⟩,⟨Z2660,Z6725,Z2660,Z2660⟩,⟨Z3415,(R (R Z7485 u16 16) u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7584,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),Z4524,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5487 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z6833,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z202 65),Z3737,(R Z7740 u64 64),(R u65 Z202 65)⟩,⟨Z1156,(R Z4724 u124 124),Z1156,Z1156⟩,⟨Z2024,Z5792,Z2024,Z2024⟩,⟨(R u53 Z2822 53),(R Z7028 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,⟨Z1346,(R Z5046 u79 79),Z1346,Z1346⟩,⟨Z2217,(R Z6098 u64 64),Z2217,Z2217⟩,⟨Z2946,Z7242,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z686 78),Z4284,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1564,(R (R Z5324 u91 91) u124 124),Z1564,Z1564⟩,⟨(R (R Z2450 u79 79) u112 112),Z6519,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3244,(R Z7432 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3578,(R Z7632 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4608,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5537,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z6883 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z290,Z3787,(R Z7791 u47 47),Z290⟩,⟨Z1177,(R Z4938 u79 79),Z1177,Z1177⟩,⟨Z2066,Z5816,Z2066,Z2066⟩,⟨(R Z2883 u64 64),(R (R Z7081 u16 16) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z505,(R Z4086 u79 79),Z505,Z505⟩,⟨(R u32 Z1412 32),Z5204,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2237,Z6206,Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R Z7280 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4312,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1608 32),Z5371,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6610,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7449 u16 16),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3619,Z7691,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),Z4642,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u38 Z1941 38),Z5565,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u117 Z2742 117),(R Z6940 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3831,(R (R Z7831 u47 47) u64 64),(R u4 Z340 4)⟩,⟨(R u86 Z1221 86),(R (R Z4964 u79 79) u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2907,(R Z7166 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z566 4),(R Z4115 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1475,Z5230,Z1475,Z1475⟩,⟨Z2295,(R Z6310 u16 16),Z2295,Z2295⟩,⟨(R Z3075 u64 64),(R Z7342 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4358 u91 91) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5412 u124 124),Z1712,Z1712⟩,⟨Z2611,(R Z6672 u64 64),Z2611,Z2611⟩,⟨Z3357,(R Z7470 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3682,Z7714,(R u68 Z165 68)⟩,⟨(R u86 Z1128 86),Z4696,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2003 u47 47),Z5723,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2780 117),Z6990,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z5009 u79 79) u124 124),Z1300,Z1300⟩,⟨(R u106 Z2180 106),Z5923,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2930 121),(R Z7197 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z619,Z4233,Z619,Z619⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5298,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2347,(R Z6398 u64 64),Z2347,Z2347⟩,⟨(R Z3181 u64 64),(R Z7397 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z924,Z4404,Z924,Z924⟩,⟨Z1789,(R Z5458 u91 91),Z1789,Z1789⟩,⟨Z2665,(R Z6747 u64 64),Z2665,Z2665⟩,⟨Z3422,(R Z7500 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R Z7530 u64 64),(R u1 Z9 1)⟩,⟨Z935,(R Z4409 u124 124),Z935,Z935⟩,⟨Z1805,(R Z5475 u91 91),Z1805,Z1805⟩,⟨Z2671,(R Z6782 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z170 68),Z3716,Z7721,(R u68 Z170 68)⟩,⟨Z1134,Z4705,Z1134,Z1134⟩,⟨Z2009,Z5739,Z2009,Z2009⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7000 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3877,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1311,(R Z5024 u79 79),Z1311,Z1311⟩,⟨(R u106 Z2186 106),Z5978,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2935 121),Z7215,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4242 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u48 (R u38 Z2362 38) 48),Z6426,(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨Z3206,(R Z7413 u16 16),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7595,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4538,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5498 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z6846,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z213 65),Z3758,(R Z7765 u64 64),(R u65 Z213 65)⟩,⟨Z1162,(R Z4921 u79 79),Z1162,Z1162⟩,⟨Z2029,(R Z5804 u124 124),Z2029,Z2029⟩,⟨(R u117 Z2843 117),(R Z7036 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4056 u79 79),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1364,(R Z5052 u79 79),Z1364,Z1364⟩,⟨Z2223,Z6138,Z2223,Z2223⟩,⟨(R u57 Z2953 57),Z7255,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4296,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1569,Z5332,Z1569,Z1569⟩,⟨(R u48 (R (R Z2476 u16 16) u47 47) 48),(R Z6530 u64 64),(R u48 (R (R Z2476 u16 16) u47 47) 48),(R u48 (R (R Z2476 u16 16) u47 47) 48)⟩,⟨Z3257,(R Z7437 u16 16),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7651 u64 64),Z88⟩,⟨(R u68 Z1016 68),Z4619,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5551,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6904,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z303,Z3799,Z7806,Z303⟩,⟨Z1182,(R (R Z4949 u79 79) u124 124),Z1182,Z1182⟩,⟨(R Z2081 u112 112),Z5828,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2896,Z7126,Z2896,Z2896⟩⟩,⟨⟨Z517,(R Z4098 u79 79),Z517,Z517⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5213 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2242,(R Z6230 u64 64),Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R Z7289 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z722,(R Z4337 u91 91),Z722,Z722⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5388,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2582,Z6630,Z2582,Z2582⟩,⟨Z3325,(R Z7454 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,Z7698,(R u4 Z153 4)⟩,⟨(R u86 Z1113 86),Z4673,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u38 Z1948 38),Z5577,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2748 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3840,(R Z7837 u47 47),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z4973 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2164 106),Z5862,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2914 57),(R Z7173 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4192,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,Z5259,Z1496,Z1496⟩,⟨(R Z2321 u47 47),(R Z6326 u16 16),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7350 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z879,(R Z4366 u91 91),Z879,Z879⟩,⟨(R u106 Z1746 106),Z5417,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R Z6700 u64 64),Z2635,Z2635⟩,⟨Z3376,(R Z7475 u16 16),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,(R Z7566 u64 64),(R u1 Z14 1)⟩,⟨Z942,Z4414,Z942,Z942⟩,⟨Z1815,(R Z5479 u91 91),Z1815,Z1815⟩,⟨Z2677,(R Z6788 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z174 68),Z3722,(R Z7727 u47 47),(R u68 Z174 68)⟩,⟨Z1141,Z4713,Z1141,Z1141⟩,⟨Z2014,(R Z5744 u124 124),Z2014,Z2014⟩,⟨(R u53 Z2809 53),(R Z7015 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5032 u79 79),Z1328,Z1328⟩,⟨Z2193,Z6006,Z2193,Z2193⟩,⟨(R u121 Z2939 121),(R Z7226 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4250,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1557 32),Z5312,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6462,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3211,(R Z7423 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R Z7604 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4548,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R Z5504 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),(R Z6855 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z225,Z3762,(R Z7779 u47 47),Z225⟩,⟨Z1166,(R Z4931 u79 79),Z1166,Z1166⟩,⟨(R u38 Z2034 38),(R Z5808 u124 124),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2847 117),(R Z7070 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4062 u79 79) u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1395 32),(R Z5056 u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2228,Z6162,Z2228,Z2228⟩,⟨(R u121 Z2979 121),(R Z7262 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4300,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1594,Z5338,Z1594,Z1594⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z6578,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3261,(R (R Z7441 u16 16) u47 47),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R Z7672 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4629,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1917 117),Z5557,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),(R Z6917 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3808,(R Z7817 u64 64),(R Z328 u79 79)⟩,⟨(R u32 Z1202 32),(R (R Z4955 u79 79) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2900,(R Z7136 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4104 u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1447,(R Z5218 u91 91),Z1447,Z1447⟩,⟨Z2250,Z6262,Z2250,Z2250⟩,⟨(R u121 Z3037 121),(R Z7298 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4348 u91 91),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u1 Z1668 1),Z5395,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2601,Z6646,Z2601,Z2601⟩,⟨Z3337,(R (R Z7458 u16 16) u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,(R Z7702 u47 47),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),(R Z4682 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1981,(R Z5581 u124 124),Z1981,Z1981⟩,⟨Z2753,(R Z6970 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3859,(R Z7845 u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z4977 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2171 106),(R Z5866 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2920 57),(R Z7189 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4200,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,⟨Z2332,(R Z6342 u16 16),Z2332,Z2332⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u86 Z895 86),Z4385,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1771,(R Z5425 u91 91),Z1771,Z1771⟩,⟨Z2649,(R Z6710 u64 64),Z2649,Z2649⟩,⟨Z3385,(R (R Z7480 u16 16) u47 47),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7579,(R u1 Z18 1)⟩,⟨Z966,Z4518,Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z5484 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,Z6816,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z181 1),Z3729,(R (R Z7731 u47 47) u64 64),(R u1 Z181 1)⟩,⟨Z1151,Z4718,Z1151,Z1151⟩,⟨Z2021,(R Z5750 u124 124),Z2021,Z2021⟩,⟨(R u53 Z2819 53),Z7023,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3885,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z5042 u79 79),Z1338,Z1338⟩,⟨(R Z2212 u47 47),Z6074,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2943 121),(R Z7237 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4258,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1561 32),(R Z5319 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2444,Z6502,Z2444,Z2444⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7429 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R Z7626 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4600,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5508 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),(R Z6873 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3780,(R Z7786 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1174,(R Z4935 u79 79),Z1174,Z1174⟩,⟨(R u48 (R u38 Z2045 38) 48),Z5813,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨Z2878,(R Z7076 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4068 u79 79),Z493,Z493⟩,⟨(R u32 Z1401 32),Z5199,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2234,Z6182,Z2234,Z2234⟩,⟨Z2999,(R Z7277 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z699 78),Z4306,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5368,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6600 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7446 u16 16),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3615,(R (R Z7686 u47 47) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4638 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1935 38),Z5562,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2739 117),(R Z6936 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3828,(R Z7826 u64 64),(R Z333 u79 79)⟩,⟨(R u86 Z1212 86),(R (R Z4961 u79 79) u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5837,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2904,(R Z7157 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4112 u79 79) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,Z5226,Z1471,Z1471⟩,⟨(R u106 Z2270 106),(R Z6298 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3072,(R (R Z7304 u16 16) u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),(R Z4354 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5405 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z6666,Z2608,Z2608⟩,⟨Z3352,(R Z7462 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,Z7710,(R u68 Z162 68)⟩,⟨(R u86 Z1125 86),Z4690,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2000,Z5586,Z2000,Z2000⟩,⟨(R u53 Z2758 53),Z6983,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3863,(R Z7851 u64 64),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R Z5006 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2176 106),Z5871,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),(R Z7193 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z614,Z4222,Z614,Z614⟩,⟨(R u32 Z1513 32),Z5288,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨Z3175,(R Z7387 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z908 86),Z4398,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1782,(R Z5429 u91 91),Z1782,Z1782⟩,⟨Z2661,(R Z6730 u64 64),Z2661,Z2661⟩,⟨Z3417,(R (R Z7486 u16 16) u47 47),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7585 u47 47),(R u65 Z24 65)⟩,⟨Z970,Z4530,Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z5494 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2691,(R Z6836 u47 47),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z206 65),Z3738,(R Z7747 u64 64),(R u65 Z206 65)⟩,⟨Z1157,(R Z4726 u124 124),Z1157,Z1157⟩,⟨Z2025,(R Z5793 u124 124),Z2025,Z2025⟩,⟨(R u117 Z2833 117),(R Z7030 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3954,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,(R Z5047 u79 79),Z1347,Z1347⟩,⟨Z2219,(R Z6100 u64 64),Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4290,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1565,(R Z5325 u91 91),Z1565,Z1565⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6521 u47 47),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3245,(R (R Z7433 u16 16) u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,(R Z7640 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4610 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R u53 Z2723 53),(R Z6886 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z295,Z3789,(R Z7793 u64 64),Z295⟩,⟨Z1178,(R Z4941 u79 79),Z1178,Z1178⟩,⟨(R (R Z2077 u102 102) u112 112),Z5824,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R Z2885 u64 64),(R Z7106 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z506,(R Z4088 u79 79),Z506,Z506⟩,⟨(R u32 Z1413 32),(R Z5205 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2238,Z6210,Z2238,Z2238⟩,⟨(R u57 Z3003 57),(R Z7282 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4314 u91 91),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1611 32),Z5382,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6614,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7450 u16 16) u47 47),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3620,Z7693,(R u4 Z147 4)⟩,⟨(R u86 Z1103 86),Z4643,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u38 Z1942 38),Z5572,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2743 117),(R Z6941 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3833,(R Z7832 u64 64),(R u4 Z341 4)⟩,⟨(R u86 Z1224 86),(R (R Z4965 u79 79) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2125 121),(R Z5857 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R Z7169 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z574 68),(R Z4116 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,Z5231,Z1476,Z1476⟩,⟨(R Z2316 u47 47),(R Z6314 u16 16),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3076,Z7343,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4359 u91 91) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,Z5413,Z1715,Z1715⟩,⟨Z2613,(R Z6677 u47 47),Z2613,Z2613⟩,⟨Z3359,(R (R Z7471 u16 16) u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3683,(R Z7715 u47 47),(R u68 Z166 68)⟩,⟨Z1129,(R Z4700 u124 124),Z1129,Z1129⟩,⟨Z2004,Z5728,Z2004,Z2004⟩,⟨(R u117 Z2781 117),(R Z6991 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1301,(R Z5010 u79 79),Z1301,Z1301⟩,⟨(R u106 Z2182 106),Z5958,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2931 121),(R Z7198 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4234,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u78 Z1536 78),Z5299,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2348,Z6406,Z2348,Z2348⟩,⟨(R Z3182 u64 64),(R Z7400 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z926,Z4405,Z926,Z926⟩,⟨Z1796,(R Z5460 u91 91),Z1796,Z1796⟩,⟨Z2666,(R Z6749 u16 16),Z2666,Z2666⟩,⟨Z3424,Z7501,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3445,(R Z7538 u64 64),(R u1 Z10 1)⟩,⟨Z938,(R Z4410 u124 124),Z938,Z938⟩,⟨Z1808,(R Z5476 u91 91),Z1808,Z1808⟩,⟨Z2673,(R Z6783 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z171 68),Z3718,(R Z7722 u64 64),(R u68 Z171 68)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨Z2010,(R Z5740 u124 124),Z2010,Z2010⟩,⟨Z2806,Z7003,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z5025 u79 79),Z1316,Z1316⟩,⟨(R u106 Z2187 106),Z5986,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2936 121),Z7216,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4244 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1554 32),(R Z5307 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2380 106),Z6430,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3207,(R Z7414 u16 16),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R Z7596 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z4540,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z5499 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,(R Z6847 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z214 65),Z3759,(R (R Z7767 u47 47) u64 64),(R u65 Z214 65)⟩,⟨Z1163,(R (R Z4922 u79 79) u91 91),Z1163,Z1163⟩,⟨Z2030,Z5805,Z2030,Z2030⟩,⟨(R u117 Z2844 117),(R Z7038 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4058 u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1365,(R Z5053 u79 79),Z1365,Z1365⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z7256 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4297,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1570,Z5335,Z1570,Z1570⟩,⟨(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R Z6531 u64 64),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64)⟩,⟨Z3258,(R Z7438 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R Z7657 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z4620,Z1018,Z1018⟩,⟨(R u117 Z1911 117),Z5554,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2729 53),Z6910,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3801,(R Z7807 u64 64),Z304⟩,⟨(R u32 Z1187 32),(R Z4950 u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5829 u124 124),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2897,(R Z7127 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4099 u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5214 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u48 Z2247 48),(R Z6232 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3014 57),(R (R Z7291 u47 47) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4339 u91 91),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5389,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2585,Z6634,Z2585,Z2585⟩,⟨Z3327,(R Z7455 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,Z7699,(R u4 Z154 4)⟩,⟨(R u86 Z1114 86),Z4676,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u38 Z1949 38),(R Z5578 u124 124),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2749 117),(R Z6958 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3841,(R Z7839 u64 64),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R Z4974 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),(R Z5863 u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2916 57),Z7186,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4194 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z5262,Z1497,Z1497⟩,⟨Z2322,(R Z6330 u16 16),Z2322,Z2322⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7351,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4368 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1752 106),(R Z5420 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,(R Z6702 u47 47),Z2639,Z2639⟩,⟨Z3378,(R (R Z7476 u16 16) u47 47),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,Z7567,(R u1 Z15 1)⟩,⟨Z943,Z4416,Z943,Z943⟩,⟨Z1816,(R Z5480 u91 91),Z1816,Z1816⟩,⟨Z2678,(R (R Z6790 u16 16) u47 47),Z2678,Z2678⟩⟩,⟨⟨Z175,Z3724,Z7728,Z175⟩,⟨Z1143,Z4714,Z1143,Z1143⟩,⟨Z2016,Z5745,Z2016,Z2016⟩,⟨(R u53 Z2810 53),Z7016,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,(R (R Z5033 u79 79) u124 124),Z1335,Z1335⟩,⟨Z2198,(R Z6018 u47 47),Z2198,Z2198⟩,⟨(R u121 Z2940 121),Z7227,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4252,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1558 32),(R Z5313 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2438,Z6470,Z2438,Z2438⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7424 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R Z7617 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z4552,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z5505 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),(R Z6862 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z228,Z3763,(R Z7781 u64 64),Z228⟩,⟨Z1167,(R Z4932 u79 79),Z1167,Z1167⟩,⟨(R u48 Z2038 48),Z5809,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2848 117),(R Z7071 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4063 u79 79) u91 91),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1398,(R Z5193 u91 91),Z1398,Z1398⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7263,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4302 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5339,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6585,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3263,(R Z7442 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R Z7677 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4632,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1919 u102 102),Z5558,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2736 53),(R Z6931 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3823,Z7819,(R Z329 u79 79)⟩,⟨(R Z1205 u22 22),(R (R Z4957 u79 79) u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2102 57),Z5834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2901,Z7143,Z2901,Z2901⟩⟩,⟨⟨Z546,(R Z4106 u79 79),Z546,Z546⟩,⟨Z1453,(R (R Z5219 u91 91) u124 124),Z1453,Z1453⟩,⟨(R u48 Z2259 48),Z6266,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z3039 121),(R Z7299 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z811,(R Z4349 u91 91),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5396,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6649 u64 64),Z2602,Z2602⟩,⟨Z3339,(R Z7459 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3651,Z7703,(R u68 Z159 68)⟩,⟨(R u86 Z1119 86),(R Z4683 u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1984,Z5582,Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z6976,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3860,(R (R Z7847 u47 47) u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z4978 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2173 106),Z5868,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2921 57),(R Z7190 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4210,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1501 32),Z5281,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2334,(R (R Z6346 u16 16) u64 64),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7368,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u86 Z897 86),Z4387,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1773,(R Z5426 u91 91),Z1773,Z1773⟩,⟨Z2658,(R Z6712 u64 64),Z2658,Z2658⟩,⟨Z3412,(R (R Z7482 u16 16) u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7581,(R u65 Z20 65)⟩,⟨(R Z967 u91 91),Z4520,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),(R (R Z5485 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,(R Z6828 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z182 1),Z3733,(R Z7732 u64 64),(R u1 Z182 1)⟩,⟨Z1154,Z4720,Z1154,Z1154⟩,⟨Z2022,(R Z5751 u124 124),Z2022,Z2022⟩,⟨(R u53 Z2820 53),(R Z7024 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3886,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R (R Z5044 u79 79) u124 124),Z1339,Z1339⟩,⟨(R Z2214 u47 47),Z6077,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2944 121),Z7238,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4260,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1562 32),(R Z5321 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2448 u112 112),Z6510,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨(R Z3237 u47 47),(R Z7430 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,(R Z7629 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4604,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z5533,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),(R Z6880 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z281,Z3784,(R Z7788 u47 47),Z281⟩,⟨Z1175,(R Z4936 u79 79),Z1175,Z1175⟩,⟨(R u48 Z2050 48),(R Z5814 u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2880 u64 64),(R Z7077 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z499,(R Z4078 u79 79),Z499,Z499⟩,⟨(R u32 Z1406 32),Z5200,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2235,Z6190,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z7278,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4308,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5369,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6602,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7447 u16 16),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3616,(R Z7687 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R Z4640 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u38 Z1937 38),(R Z5563 u124 124),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2740 117),(R Z6937 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3829,(R Z7827 u47 47),Z334⟩,⟨Z1215,(R (R Z4962 u79 79) u91 91),Z1215,Z1215⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5853,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2905,(R Z7160 u47 47),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z560 4),(R Z4113 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z5227,Z1473,Z1473⟩,⟨(R u106 Z2272 106),(R Z6302 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3073 u64 64),(R (R Z7306 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4355 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5408,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,(R Z6669 u64 64),Z2609,Z2609⟩,⟨Z3353,(R Z7466 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,(R Z7711 u64 64),(R u68 Z163 68)⟩,⟨(R u86 Z1126 86),Z4692,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2001 u47 47),Z5721,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z6988,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3864,(R (R Z7852 u47 47) u64 64),(R u68 Z379 68)⟩,⟨Z1288,(R Z5007 u79 79),Z1288,Z1288⟩,⟨(R u106 Z2177 106),(R Z5872 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),(R Z7194 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z615,Z4224,Z615,Z615⟩,⟨(R u86 Z1531 86),(R Z5289 u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2345,Z6374,Z2345,Z2345⟩,⟨(R Z3179 u64 64),(R Z7391 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z914,Z4400,Z914,Z914⟩,⟨Z1787,(R Z5430 u91 91),Z1787,Z1787⟩,⟨Z2662,(R Z6733 u16 16),Z2662,Z2662⟩,⟨Z3418,(R (R (R Z7487 u16 16) u47 47) u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z7586,(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4532,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5495 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2692,Z6837,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z207 65),Z3739,(R Z7753 u64 64),(R u65 Z207 65)⟩,⟨Z1158,(R Z4728 u124 124),Z1158,Z1158⟩,⟨Z2026,Z5794,Z2026,Z2026⟩,⟨(R u117 Z2834 117),(R Z7031 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3966,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1349,(R (R Z5048 u79 79) u124 124),Z1349,Z1349⟩,⟨Z2220,(R Z6110 u16 16),Z2220,Z2220⟩,⟨(R u57 Z2948 57),(R Z7245 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4291,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1566,(R Z5326 u91 91),Z1566,Z1566⟩,⟨(R (R Z2452 u79 79) u112 112),Z6526,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3246,(R Z7434 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,Z7641,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4612 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5539 u124 124),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2724 53),(R Z6898 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z296,Z3791,(R (R Z7795 u47 47) u64 64),Z296⟩,⟨Z1179,(R Z4944 u79 79),Z1179,Z1179⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5825 u124 124),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2892,(R Z7117 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z512,(R Z4090 u79 79),Z512,Z512⟩,⟨Z1418,Z5206,Z1418,Z1418⟩,⟨Z2239,Z6214,Z2239,Z2239⟩,⟨(R u57 Z3010 57),(R Z7284 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z716,(R Z4316 u91 91),Z716,Z716⟩,⟨(R u32 Z1617 32),Z5385,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2560,(R Z6618 u47 47),Z2560,Z2560⟩,⟨Z3317,(R Z7451 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3632,(R Z7694 u47 47),(R u4 Z150 4)⟩,⟨(R u86 Z1105 86),Z4644,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u38 Z1943 38),Z5573,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u117 Z2744 117),(R Z6942 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,(R Z7834 u47 47),(R u4 Z346 4)⟩,⟨(R Z1233 u96 96),(R Z4968 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2126 121),Z5858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2909,(R Z7170 u47 47),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z577 68),(R Z4118 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,(R Z5232 u124 124),Z1484,Z1484⟩,⟨(R Z2318 u47 47),(R Z6316 u16 16),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3077 u64 64),Z7344,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4360 u91 91) u124 124),Z859,Z859⟩,⟨(R u38 Z1724 38),Z5414,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2620,(R Z6678 u47 47),Z2620,Z2620⟩,⟨Z3372,(R Z7472 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3684,(R Z7717 u64 64),(R u68 Z167 68)⟩,⟨Z1130,Z4701,Z1130,Z1130⟩,⟨Z2005,(R Z5729 u124 124),Z2005,Z2005⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6992,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3874,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,(R Z5011 u79 79),Z1302,Z1302⟩,⟨(R u106 Z2183 106),Z5966,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2932 121),(R (R Z7199 u16 16) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4236,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5300 u124 124),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6407,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨Z3183,(R Z7402 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z928,Z4406,Z928,Z928⟩,⟨Z1799,(R (R Z5461 u91 91) u124 124),Z1799,Z1799⟩,⟨Z2667,Z6762,Z2667,Z2667⟩,⟨Z3427,Z7510,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36713 ok36713)
