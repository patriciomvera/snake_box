import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s41168 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440943) (lf 8560226095687728234544) (lf 155653)) (node (lf 8412490009117514285188) (lf 1135032459483644004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 1135026961187029076) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 7674566187574735667212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 1153035866970128452) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 9371873825534146887724) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139599) (lf 1022431474018287628) (lf 44535523139599) (lf 44535523139599)) (node (lf 909415) (lf 1153011674492731412) (lf 909415) (lf 909415))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 134152365310100) (lf 981884782378696758) (lf 134152365310100) (lf 134152365310100)) (node (lf 12544308434414017740820) (lf 124805307662368) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 7010501426313609642016) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698373275) (lf 981896877879017548) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 8043708269816829296716) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 114355853721660) (lf 17114587343) (lf 17114587343)) (node (lf 141304291885296) (lf 8191183121224739258404) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1335431) (lf 3350935) (lf 1044936275599523896) (lf 1335431)) (node (lf 1384489) (lf 1135039056553410672) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1144052852273938516) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 972854491232043020) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 999920077514719312) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 9298185928430976794668) (lf 7449403407) (lf 7449403407)) (node (lf 113813078204559) (lf 1022425976594284558) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 6493974572352735019030) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1252013892092182534) (lf 1144008872278605868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 100617327796375) (lf 1144014369366933558) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716375) (lf 1022424878559035428) (lf 16577716375) (lf 16577716375)) (node (lf 17114783927) (lf 8191147090228696973344) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797015) (lf 1080977169192976462) (lf 10805797015) (lf 10805797015)) (node (lf 3825606689) (lf 8855419052257054507084) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 1044959920871243838) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 7969786164642314584102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3260743) (lf 891817184522125372) (lf 1613957)) (node (lf 12416524453) (lf 8043600165833586163756) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 8855473108646722584676) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 6493974567954688507918) (lf 2056395) (lf 2056395))) (node (node (lf 9961593089371192508422) (lf 3457393) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833321) (lf 8412553067204515938358) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965257) (lf 1022435872601735188) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 140747555176470) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3825475609) (lf 1080963975187660854) (lf 3825475609) (lf 3825475609)) (node (lf 101717040758936) (lf 927843785873408058) (lf 101717040758936) (lf 101717040758936)) (node (lf 52232909905947) (lf 124809335062566) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056411) (lf 7231979448788838760480) (lf 2056411) (lf 2056411))) (node (node (lf 12819030159) (lf 126452897726548) (lf 12819030159) (lf 12819030159)) (node (lf 1613893) (lf 1144026463994839116) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 124809335406672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 1153043561538371622) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598057) (lf 3244369) (lf 17181671484) (lf 598057)) (node (lf 12550758539) (lf 7600977387255553949740) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 1135039055815180400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980517101) (lf 1153025967741452302) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 3539321) (lf 10805715087) (lf 10805715087)) (node (lf 12550856883) (lf 8043708257722201391158) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 140752723296278) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1153009475872096282) (lf 2007251) (lf 2007251))) (node (node (lf 1270046982567772170) (lf 1035930175722176519) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1126002723126591642) (lf 8486529196882861523002) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103053766861) (lf 101161714024504) (lf 139103053766861) (lf 139103053766861)) (node (lf 14093884496544902529118) (lf 1153035864554209312) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11208532131) (lf 1080983766396960858) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 9298185947122674466894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 1044959923018727518) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244315) (lf 140749300006960) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286727) (lf 3408183) (lf 8560262124484747264048) (lf 286727)) (node (lf 56628540137507) (lf 1144039658738401380) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416069) (lf 125352379449428) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461640) (lf 7969732107153134878732) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1812062219) (lf 3408225) (lf 1153040265016705092) (lf 1812062219)) (node (lf 1062946280693907620) (lf 1080958476085788716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 43435743043599) (lf 1044959917515800588) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 8191147083631627206676) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 927836090298646572) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 8855464076158700388406) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352151) (lf 1022425977802244128) (lf 14564352151) (lf 14564352151)) (node (lf 16980549861) (lf 7010510433512864399392) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094669) (lf 1080976069815566412) (lf 10403094669) (lf 10403094669)) (node (lf 17114325179) (lf 927853681478058060) (lf 17114325179) (lf 17114325179)) (node (lf 6376071249) (lf 14764761148) (lf 6376071249) (lf 6376071249)) (node (lf 17249042672) (lf 1153025969217847332) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1597579) (lf 3473729) (lf 1153029269094957112) (lf 1597579)) (node (lf 7046766631) (lf 138547391594616) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9298185953719744233562) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 1153029266142167052) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 1153043564356943952) (lf 81000834017446539126980612)) (node (lf 11142328850567661928462) (lf 9298194935630231552044) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8781587041621250719886) (lf 140752723230734) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419363537) (lf 990879889018322966) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282159251) (lf 918834384642424839) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 8043699252721969889338) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621060246) (lf 1022439172210409508) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 66527500640313) (lf 7010591498306157215776) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805764239) (lf 1135020364117164039) (lf 10805764239) (lf 10805764239)) (node (lf 1441185969377509408) (lf 8486529206778466173004) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1876069) (lf 1022435875822960708) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 8191183122324250886182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3391821) (lf 1044939574134423612) (lf 319495)) (node (lf 15637881001) (lf 9297978762848117375020) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 1080989262948466788) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1153009475066789902) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 9297996782744185028662) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 140752723279892) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 7969930271034297679894) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 1135007170716205110) (lf 10805780631) (lf 10805780631)) (node (lf 33539064422427) (lf 1026922976333430842) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696389844702937114) (lf 96763667513392) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020088513050675347516) (lf 990896382364074016) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 855771900466610318) (lf 138546787287045) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 55531042054213) (lf 1035941170838667342) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 140751447810128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 7969822198936891752496) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384583) (lf 3391829) (lf 1153030369009254462) (lf 1384583)) (node (lf 33538393350181) (lf 8486421102795223040044) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 16845135932) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1153040261392826382) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 3391869) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 9298086854736732602422) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 124804905009178) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 1153022670011826202) (lf 2023635) (lf 2023635))) (node (node (lf 1269907) (lf 102262634921989) (lf 1269907) (lf 1269907)) (node (lf 68723570860077) (lf 9371972912422530613306) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553297944780) (lf 1022431476971077688) (lf 138553297944780) (lf 138553297944780)) (node (lf 115457101795695841518534718) (lf 999920074293493792) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013887651) (lf 1135026961925505114) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9298194954321929224270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 5903597691702104670220) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227941) (lf 8191210149419573297200) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 140752253747248) (lf 548875)) (node (lf 127004935774371) (lf 1135033558256893957) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 126451891093588) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110232232) (lf 792710504258076684) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403029131) (lf 3514795) (lf 1153035867104346182) (lf 10403029131)) (node (lf 1062946280693858444) (lf 8412697176895033917484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644900102929465358) (lf 1022399588314824718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 140747420958740) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 1026915282100977708) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 8855473083357955145782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667271) (lf 1022439171941974048) (lf 16577667271) (lf 16577667271)) (node (lf 8523817079) (lf 6789194540624220913696) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832378005) (lf 1135019264605519877) (lf 14832378005) (lf 14832378005)) (node (lf 4228358193) (lf 1026932871938080844) (lf 4228358193) (lf 4228358193)) (node (lf 193520355442768) (lf 127550328954940) (lf 193520355442768) (lf 193520355442768)) (node (lf 3227907) (lf 1153035864822644772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 1153035866164822072) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 139646433427463) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 9298194960918998990938) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 1153040261258608652) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 3441003) (lf 1153043564893814872) (lf 11610988683)) (node (lf 401453) (lf 9372026947921477763116) (lf 401453) (lf 401453)) (node (lf 1712209) (lf 1022408384810631188) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 792716001816215574) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253401) (lf 1026920777309929477) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 918836586618650682) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1022418281623388198) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 8191183119025716002848) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966595727) (lf 1144027564110495822) (lf 14966595727) (lf 14966595727)) (node (lf 5570601027) (lf 8855473095452583051340) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 140752723673156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 1153025969352065062) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3539277) (lf 140750642249788) (lf 1368199)) (node (lf 352291) (lf 837764094328520748) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 1144039658134372452) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 7969741115451901263886) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 3506547) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 8043699250522946633782) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1022413882503069718) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 999920073622405142) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 102260219002887) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 1135009369000935482) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350219) (lf 1022424879364341808) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304224719069) (lf 1153029267484344352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581619536014) (lf 139646433132549) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 97926681115941660810297348) (lf 1144027563506171982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288167) (lf 1022439175700070488) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 855780690384879664) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384581) (lf 3539285) (lf 1153040264614051902) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 9371864818334892130348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 1022407284762116108) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 1153043559927758862) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (node (lf 12416491669) (lf 1035927976699134006) (lf 12416491669) (lf 12416491669)) (node (lf 14698569923) (lf 1022435873004388378) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 8191291202118238208026) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 1144016568389681157) (lf 12550627475) (lf 12550627475)) (node (lf 4228341815) (lf 9371981919621785370682) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 140752723574840) (lf 8523604047) (lf 8523604047)) (node (lf 141304358756543) (lf 8560036937906308562980) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274378863047984037892) (lf 1080989263820882020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512067) (lf 9372026966613175435342) (lf 13490512067) (lf 13490512067)) (node (lf 66527500738633) (lf 1152999579327774732) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 8560172052492199690288) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 855785088431390776) (lf 1138821)) (node (lf 1035920284480454790) (lf 1144040757645852679) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 1135039055815114836) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 828739301277106188) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3457381) (lf 990910679236673616) (lf 11476787339)) (node (lf 4228259855) (lf 9371927868729675431980) (lf 4228259855) (lf 4228259855)) (node (lf 122609573945543) (lf 1022413881966198798) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 1153040261795479572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220755) (lf 1080958477629521964) (lf 1220755) (lf 1220755)) (node (lf 105015777091735) (lf 1080963974181027894) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005335) (lf 1022408385884373028) (lf 14967005335) (lf 14967005335)) (node (lf 8523800631) (lf 7305703374689027883040) (lf 8523800631) (lf 8523800631))) (node (node (lf 990879889287708812) (lf 981897977524863054) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228259873) (lf 1135019264605585484) (lf 4228259873) (lf 4228259873)) (node (lf 827491) (lf 17181925436) (lf 827491) (lf 827491)) (node (lf 3449251) (lf 1153049058962374692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 565253) (lf 3342661) (lf 140752253812792) (lf 565253)) (node (lf 11879653543) (lf 6863008545114027376684) (lf 11879653543) (lf 11879653543)) (node (lf 6107521091) (lf 9372026973210245202010) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 1153002877996924942) (lf 1958091) (lf 1958091))) (node (node (lf 13758734477) (lf 3285391) (lf 140753059414120) (lf 13758734477)) (node (lf 925745) (lf 7527109351664846848054) (lf 925745) (lf 925745)) (node (lf 7583965263) (lf 1022421578950361108) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 7969822184643240591382) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893719) (lf 1035927976698888197) (lf 5972893719) (lf 5972893719)) (node (lf 8120639513) (lf 8043708259921224646714) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 1022424878693253158) (lf 8120901705) (lf 8120901705)) (node (lf 1007707) (lf 972865486348320800) (lf 1007707) (lf 1007707))) (node (node (lf 14966546583) (lf 125351037140997) (lf 14966546583) (lf 14966546583)) (node (lf 13624729795) (lf 1080976068808933452) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1022439174492110918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 1153035864956862502) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204805) (lf 3457359) (lf 140751447654460) (lf 204805)) (node (lf 11611234467) (lf 8855274919476792344620) (lf 11611234467) (lf 11611234467)) (node (lf 59928551661581) (lf 9372026979807314968678) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 1153022669206519822) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 1499315) (lf 918834387595395126) (lf 1499315) (lf 1499315)) (node (lf 8855378520966094717072) (lf 1022425977131155478) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111830139851395718072385586) (lf 6493974574551758274586) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 1026922978548154426) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 8855419042361449857082) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 124809335144496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 7969930276531855818784) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270353) (lf 1026940570734198874) (lf 270353) (lf 270353)) (node (lf 918844288368394372) (lf 9298140911126400680014) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 127558584336488) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293463) (lf 972874282441343024) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646737) (lf 3359067) (lf 1153049060707205182) (lf 1646737)) (node (lf 97318390292645) (lf 8486430109994477797420) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 76972458213388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 6493974571253223391252) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 101167016476820) (lf 1144014369366638646) (lf 101167016476820) (lf 101167016476820)) (node (lf 12544308436063486623812) (lf 1022408385615937568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 140752253567002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 112155823800325) (lf 12550627475) (lf 12550627475)) (node (lf 8523341879) (lf 1135009369001230394) (lf 8523341879) (lf 8523341879)) (node (lf 1827035) (lf 107758783856700) (lf 1827035) (lf 1827035)) (node (lf 9445881521099197104318) (lf 7674638258362913259556) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15369281699) (lf 125352379449351) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 1026940568519524436) (lf 15503777987) (lf 15503777987)) (node (lf 108807751456828358694338600) (lf 6493974566855176880140) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 1153030368069730352) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 1153035865627951152) (lf 548869)) (node (lf 1368103) (lf 1144039658134208517) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1144034160575987796) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 1153009474932572172) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3539291) (lf 990910678431367236) (lf 1138699)) (node (lf 130304007577741) (lf 981879282807242796) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784583) (lf 1022435872064864268) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 1153012774004375572) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 125353386082309) (lf 10403094675) (lf 10403094675)) (node (lf 134152767963284) (lf 9298140897932261146678) (lf 134152767963284) (lf 134152767963284)) (node (lf 12544308436063486509076) (lf 1022421579755667488) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 1153011675298037792) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797013) (lf 981896878013235276) (lf 10805797013) (lf 10805797013)) (node (lf 8523341879) (lf 8412643151291691417676) (lf 8523341879) (lf 8523341879)) (node (lf 1827023) (lf 124808529051708) (lf 1827023) (lf 1827023)) (node (lf 17249059068) (lf 855774093315112996) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1597575) (lf 3375425) (lf 140749836877880) (lf 1597575)) (node (lf 2751782949) (lf 1144046255673950320) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 8486529214475047567450) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 140746884087820) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3457383) (lf 1044956073788506192) (lf 1155085)) (node (lf 11142112670088564097038) (lf 9371972904725949218860) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 131405532684431) (lf 1022431474152505358) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312604388730732592) (lf 6789122477532624715798) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1252030384833748998) (lf 1144008872412823596) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 105015642742935) (lf 9372080996614564446262) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577519767) (lf 1022431475628900388) (lf 16577519767) (lf 16577519767)) (node (lf 2023655) (lf 8560081971703559094304) (lf 2023655) (lf 2023655))) (node (node (lf 10805797007) (lf 1080977169327194190) (lf 10805797007) (lf 10805797007)) (node (lf 1441185969646010416) (lf 981896877006602316) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 140750239850558) (lf 1892579) (lf 1892579)) (node (lf 3178761) (lf 8560081975002093977638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3293511) (lf 936853181466918972) (lf 1105927)) (node (lf 15637749925) (lf 8412535047308448284716) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1035953266674679908) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 6789122473134578204686) (lf 2056363) (lf 2056363))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 132503030833297) (lf 8486340043499488362550) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583965201) (lf 124809334915092) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 1153025968278323222) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5972959257) (lf 100064618807350) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 9298086856935755857978) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1044959919260631078) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056379) (lf 7305766425083811184672) (lf 2056379) (lf 2056379))) (node (node (lf 14966513807) (lf 131950455947348) (lf 14966513807) (lf 14966513807)) (node (lf 55530505150531) (lf 9372081008709192351820) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 999913473130086480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 828759092486406192) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 140752387293244) (lf 79791760605869320014184452)) (node (lf 837764100167843978) (lf 918828887621337132) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124497688531337228) (lf 1144046255204139120) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177933) (lf 1153029266276384782) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456911) (lf 3187075) (lf 11879456911) (lf 11879456911)) (node (lf 12282388643) (lf 8412643139197063512118) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1022405086678351898) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 792718200839471130) (lf 2007219) (lf 2007219))) (node (node (lf 1270064574753816586) (lf 1035930177937129530) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 8855464078357723643962) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 124806918275128) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529086) (lf 990910676015448096) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 119855828107354) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9371972923417646891086) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 140752723886174) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277083) (lf 7674701315354766327856) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 1153040263674527792) (lf 548871)) (node (lf 6912663591) (lf 1080990361923141637) (lf 6912663591) (lf 6912663591)) (node (lf 5973286981) (lf 1135032458745249876) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461608) (lf 1153011673955860492) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885902347) (lf 3440993) (lf 999920076709412932) (lf 2885902347)) (node (lf 8707655931444491223180) (lf 94566053740588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104534031) (lf 140752723214348) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734831) (lf 1153018271562596372) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 94563637493765) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1026920778652483638) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054535) (lf 1022431475360464928) (lf 14967054535) (lf 14967054535)) (node (lf 2072821) (lf 7674593220167616217120) (lf 2072821) (lf 2072821))) (node (node (lf 14832328853) (lf 112158239719429) (lf 14832328853) (lf 14832328853)) (node (lf 17114325175) (lf 9298086866831360507980) (lf 17114325175) (lf 17114325175)) (node (lf 6376071201) (lf 15235514428) (lf 6376071201) (lf 6376071201)) (node (lf 3162371) (lf 7969876235535350530084) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1153030368606601272) (lf 1335443)) (node (lf 3288670245) (lf 138546787581959) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 9371972930014716657754) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 1153030365653811212) (lf 1958125) (lf 1958125))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 1153049061915164752) (lf 9887797121270128132100)) (node (lf 11142328850567259275278) (lf 9371981911925203976236) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8781650092566125297806) (lf 140754333843470) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 1153009475603660822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237139) (lf 927841584031383559) (lf 1237139) (lf 1237139)) (node (lf 9076626847213796245654) (lf 8412634134196832010298) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004269683425430) (lf 1044959919126413348) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13872496543863466164312) (lf 7674674284960909033504) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819112087) (lf 1135020364855738446) (lf 12819112087) (lf 12819112087)) (node (lf 1597507) (lf 8855464088253328293964) (lf 1597507) (lf 1597507)) (node (lf 59930430971973) (lf 124809335308356) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3440973) (lf 140750239547452) (lf 581639)) (node (lf 1400875) (lf 9371765739143089799212) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 9298240002412830916708) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 1153011674090078222) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 3391859) (lf 1140973581) (lf 1140973581)) (node (lf 131953275011216) (lf 9371783759039157452854) (lf 131953275011216) (lf 131953275011216)) (node (lf 114912858316945) (lf 1022401787874983958) (lf 114912858316945) (lf 114912858316945)) (node (lf 958515) (lf 1153035863883120662) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 1144014369836744758) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 1035930175722389562) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 124806381404208) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 8560145022098342395936) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 999887088542466190) (lf 138547391594580) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 55531042086981) (lf 1080977167783460942) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 140752723771472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 8191183127821809025072) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646727) (lf 3424597) (lf 990906279982137406) (lf 1646727)) (node (lf 26941055082509) (lf 8855355984270085161004) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1022398488668962828) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 999920073085534222) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 3416479) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 9371873831031705026614) (lf 12416606373) (lf 12416606373)) (node (lf 1794259) (lf 1022424877887946778) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 140747823611930) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 102262634921991) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 8855473085556978401338) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1022435875017654328) (lf 1826911) (lf 1826911)) (node (lf 141304358953183) (lf 140752253616160) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8338730055520019054755) (lf 1144034161180262490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 9371981930616901648462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500754985) (lf 6493893502061884063756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 1153025970023153712) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 8560289146082511536176) (lf 548883)) (node (lf 127005875314855) (lf 1135033558995271782) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159881) (lf 1135033558256894036) (lf 7047159881) (lf 7047159881)) (node (lf 1080992018976014504) (lf 7010555458514021908492) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476770955) (lf 3375461) (lf 1153040265150922822) (lf 11476770955)) (node (lf 3288686607) (lf 8855419034664868462636) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644899552838074382) (lf 1022405085873045518) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718415) (lf 1153025968144105492) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243006692703223812) (lf 1035922479140667397) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 1035927977907241014) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564253847) (lf 1044959918857977888) (lf 14564253847) (lf 14564253847)) (node (lf 8121147495) (lf 792721499374354464) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832377997) (lf 1135019265344110668) (lf 14832377997) (lf 14832377997)) (node (lf 4228358177) (lf 1035940071327039564) (lf 4228358177) (lf 4228358177)) (node (lf 193520355442720) (lf 127558583386172) (lf 193520355442720) (lf 193520355442720)) (node (lf 3260675) (lf 1153040262869221412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3227973) (lf 8191327247407931654200) (lf 106501)) (node (lf 7046832169) (lf 139647037456504) (lf 7046832169) (lf 7046832169)) (node (lf 5302214723) (lf 9371981937213971415130) (lf 5302214723) (lf 5302214723)) (node (lf 1941675) (lf 1044956069225103372) (lf 1941675) (lf 1941675))) (node (node (lf 13758472331) (lf 3457387) (lf 1153049062452035672) (lf 13758472331)) (node (lf 7583703085) (lf 1135001672419835948) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 1022413882368851988) (lf 5436465229) (lf 5436465229)) (node (lf 141303419314353) (lf 7674638250666331865110) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1677910037) (lf 1026920779524898870) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 9298077849736501100602) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 91266109374502) (lf 5973385289) (lf 5973385289)) (node (lf 13872496542763149099064) (lf 1153022670414479392) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14966841505) (lf 119852807913477) (lf 14966841505) (lf 14966841505)) (node (lf 13356277955) (lf 1035940072535146572) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022431477910601798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 990899681301659686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3359055) (lf 140750776483900) (lf 1630343)) (node (lf 483371) (lf 8043618180232095678508) (lf 483371) (lf 483371)) (node (lf 44535388921869) (lf 9372081021903331885156) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 1153012773601722382) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8412634131997808754742) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579089) (lf 82470016352278) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 140752253534230) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 102263641767994) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 1144016568389894202) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 936845486160740400) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304224653533) (lf 7674737335355692335136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581216882830) (lf 139646903238740) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926681115943860034904068) (lf 8412697195586731589710) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 882802288551755824) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646725) (lf 3211609) (lf 999920076306759742) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 927836086876094508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 1022408384273760268) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1153049057485979662) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16443187365) (lf 1080963973643927606) (lf 16443187365) (lf 16443187365)) (node (lf 14698569875) (lf 124809334964250) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 1153035864151556122) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1144016568389681159) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1080966173204283450) (lf 516155) (lf 516155)) (node (lf 69825364451407) (lf 104460248924220) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099734106334) (lf 1153012775078117412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773348921001831055364) (lf 1080989262411497479) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 1135020364117508174) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738601) (lf 1153002877862707212) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375405) (lf 1153029268558086192) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 936849882932019256) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1144040758250029158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 1144046255204073556) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 8191183108030599725068) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3506533) (lf 8191327260602071187536) (lf 13624270987)) (node (lf 2886000655) (lf 8486529189186280128556) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967751) (lf 1022418280012775438) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 140752253517844) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253525) (lf 1135001672419213319) (lf 1253525) (lf 1253525)) (node (lf 135802505339063) (lf 9298239977124063477814) (lf 135802505339063) (lf 135802505339063)) (node (lf 14161600663) (lf 1022413883442593828) (lf 14161600663) (lf 14161600663)) (node (lf 7986798647) (lf 7674638256163890004000) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017735316) (lf 1026933973798649934) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094107697) (lf 1144026463994544204) (lf 4094107697) (lf 4094107697)) (node (lf 843875) (lf 1022424880303865918) (lf 843875) (lf 843875)) (node (lf 3482023) (lf 6789194543922755797030) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 3162439) (lf 1153043562746331192) (lf 1155205)) (node (lf 12416524455) (lf 7527091331768779194412) (lf 12416524455) (lf 12416524455)) (node (lf 6107521035) (lf 1135026961187274842) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 1153003977508569102) (lf 1958059) (lf 1958059))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 1153049062854688862) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 7600896327959819272246) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 1022424877485293588) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014896) (lf 1153022669743390742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797333) (lf 1035927978779656246) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 8412643141396086767674) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900403601361141784) (lf 1022425978204897318) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1007675) (lf 999887084515196960) (lf 1007675) (lf 1007675))) (node (node (lf 12819062927) (lf 125353251864660) (lf 12819062927) (lf 12819062927)) (node (lf 14161600707) (lf 9298239989218691383372) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1044959921408114758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 8560262118987189125158) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3490127) (lf 999917870841004092) (lf 204817)) (node (lf 12550774955) (lf 837764096744439852) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386436) (lf 1135033558257041510) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 855761998687207438) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 9298077847537477845046) (lf 1532083) (lf 1532083)) (node (lf 1080978823360118928) (lf 1022431474689376278) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023669) (lf 7674566195271317061658) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 981886981401952314) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 1044959919931719728) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 990906277968871456) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319065) (lf 1026940570868416602) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 9371927887421373104206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 17181671523) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 120958090706992) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384601) (lf 3391835) (lf 990900782826569796) (lf 1384601)) (node (lf 97318390292621) (lf 8855364991469339918380) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 124803965485068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 925807) (lf 7010483405318030360596) (lf 925807) (lf 925807))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 134152768077988) (lf 8412697182392592056374) (lf 134152768077988) (lf 134152768077988)) (node (lf 12544182333624451366932) (lf 1022413883174158368) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007157) (lf 1153043560733065242) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 112155823800327) (lf 14698111123) (lf 14698111123)) (node (lf 1040447) (lf 1144016568390189114) (lf 1040447) (lf 1040447)) (node (lf 140202699612367) (lf 124807723647036) (lf 140202699612367) (lf 140202699612367)) (node (lf 9408965512754617893054) (lf 7969786163542802956324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611218085) (lf 125353386246244) (lf 11611218085) (lf 11611218085)) (node (lf 15503843527) (lf 1035947767908483156) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487591464) (lf 6789122472035066576908) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522861) (lf 7969930285327948841008) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 90119) (lf 3522863) (lf 990910677089189936) (lf 90119)) (node (lf 3691323431) (lf 1144039658604183652) (lf 3691323431) (lf 3691323431)) (node (lf 5973286983) (lf 1035953265466703956) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 7010501415318493364236) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3318163) (lf 8191327254005001420868) (lf 1006739467)) (node (lf 130303739076749) (lf 1026915279752036396) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 124809334849548) (lf 44535523106831) (lf 44535523106831)) (node (lf 1040495) (lf 792714902304587796) (lf 1040495) (lf 1040495))) (node (node (lf 12013707411) (lf 126452897726469) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9371927874227233570870) (lf 1499191) (lf 1499191)) (node (lf 14967054547) (lf 1130507970812559392) (lf 14967054547) (lf 14967054547)) (node (lf 8389566549) (lf 6494001599448057430048) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805797005) (lf 1035940071326973957) (lf 10805797005) (lf 10805797005)) (node (lf 12819325111) (lf 8486430127586663841868) (lf 12819325111) (lf 12819325111)) (node (lf 2089183) (lf 118753900298300) (lf 2089183) (lf 2089183)) (node (lf 141304291885296) (lf 972867685371576356) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1204363) (lf 3408193) (lf 7674701319752812838968) (lf 1204363)) (node (lf 3288670247) (lf 1144046255808168048) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 8855464095949909688410) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 1153025967607234572) (lf 811051) (lf 811051))) (node (node (lf 9887652990688889487364) (lf 3178857) (lf 140752254009424) (lf 9887652990688889487364)) (node (lf 11142328850567661961254) (lf 8855473077860397006892) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8781650092566125297862) (lf 124809334865934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 7010483406417541988374) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1252030384766599174) (lf 837769595309211702) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 7010591510958326464662) (lf 7600977394952135344186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621060294) (lf 1022435873675477028) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16577781943) (lf 1153018272367902752) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819112091) (lf 113258758340686) (lf 12819112091) (lf 12819112091)) (node (lf 1441185969646010400) (lf 9298140910026889052236) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859779) (lf 1022425980218163268) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 1153018272770555942) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3342663) (lf 972881979022753852) (lf 122887)) (node (lf 12416589993) (lf 8855256905078282829868) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 9298194966416557129828) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 7010483402019495477262) (lf 1663147) (lf 1663147))) (node (node (lf 13892706443) (lf 3506545) (lf 13892706443) (lf 13892706443)) (node (lf 97318323159184) (lf 8855274924974350483510) (lf 97318323159184) (lf 97318323159184)) (node (lf 101553901283135817486237712) (lf 1022439171136667668) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 1153029266813255702) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 1135007169977434117) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 9371873833230728282170) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 140752723427366) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072701) (lf 7674701306558673305632) (lf 2072701) (lf 2072701))) (node (node (lf 14966841495) (lf 8053751815) (lf 14966841495) (lf 14966841495)) (node (lf 55531042021443) (lf 981897974504915022) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1022439175163199568) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 7010591507102250238000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187975) (lf 3342673) (lf 140753058463804) (lf 1187975)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9372081028500401651824) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 1153030365788028942) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940559) (lf 3219847) (lf 14026940559) (lf 14026940559)) (node (lf 12282388627) (lf 8855364996966898057270) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 1022418280818081818) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 1153018271965249562) (lf 2056439) (lf 2056439))) (node (node (lf 1270064576834265106) (lf 1080966174076698682) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4094124077) (lf 1026922977675739194) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 1022421581366280248) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902398014) (lf 8560262115688654241824) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476983971) (lf 1135026961187028997) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 8855473096552094679118) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 140754334498910) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178789) (lf 7969849220534656024624) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 999920075367235632) (lf 155659)) (node (lf 88859811120682653817520134) (lf 126451891093509) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 1144039658134208596) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 1153012773467504652) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5033385995) (lf 3473761) (lf 140752253911108) (lf 5033385995)) (node (lf 1062946280693907596) (lf 1135001672419541036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232104501263) (lf 140754333827084) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194319) (lf 1153022669609173012) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 94567060373548) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 9298185933928534933558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716441) (lf 1022435873407041568) (lf 16577716441) (lf 16577716441)) (node (lf 2007269) (lf 990883188224344096) (lf 2007269) (lf 2007269))) (node (node (lf 14832328845) (lf 112158239719431) (lf 14832328845) (lf 14832328845)) (node (lf 139650796044470) (lf 9371873843126332932172) (lf 139650796044470) (lf 139650796044470)) (node (lf 6376005665) (lf 122052435230780) (lf 6376005665) (lf 6376005665)) (node (lf 3187075) (lf 1153030367264423972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7969930289725995352120) (lf 1597587)) (node (lf 3825541157) (lf 138547525812344) (lf 3825541157) (lf 3825541157)) (node (lf 5167996995) (lf 8855473103149164445786) (lf 5167996995) (lf 5167996995)) (node (lf 1941731) (lf 7969930265536739541004) (lf 1941731) (lf 1941731))) (node (node (lf 9887797121270329483268) (lf 3359083) (lf 999920078051590232) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1080958476622889004) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1022399588717477908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 1153011674626949142) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159251) (lf 927841587856785462) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 8486421110491804434490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568620961942) (lf 140752723410980) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 13872496543863466164280) (lf 7969822190140798730272) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14966595735) (lf 1144027563506122757) (lf 14966595735) (lf 14966595735)) (node (lf 4765294659) (lf 1026932873280389196) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1022439174357893188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 855775192826740774) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3457357) (lf 936856480001851452) (lf 1171591)) (node (lf 368683) (lf 7527109346167288709164) (lf 368683) (lf 368683)) (node (lf 14698504331) (lf 9372026978707803340900) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 7305658328797149446158) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 3424627) (lf 2214731791) (lf 2214731791)) (node (lf 131953274978448) (lf 7600977392753112088630) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178595529) (lf 1022405086409916438) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 8191327228716233981974) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 1144014369970962486) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 1080966172667183162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 138000520937520) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065690684) (lf 1153025968949411872) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 999903581619568790) (lf 138546787287047) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97926090784102505085681668) (lf 113257751412814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 140754334384208) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293461) (lf 8560118009296671146032) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187973) (lf 3473749) (lf 8191291221909447508030) (lf 1187973)) (node (lf 33538393350157) (lf 918828890037256236) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 1022399588180606988) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 1044956069359321102) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (node (lf 12416606357) (lf 981884780365381686) (lf 12416606357) (lf 12416606357)) (node (lf 1728707) (lf 1022425977399590938) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 1153025968546758682) (lf 2056419) (lf 2056419))) (node (node (lf 1532059) (lf 102263642062906) (lf 1532059) (lf 1532059)) (node (lf 1423205656064114732) (lf 1035930176930496570) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6376087631) (lf 124809335210040) (lf 6376087631) (lf 6376087631)) (node (lf 141304358953151) (lf 1153043561135718432) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351717) (lf 1035953265466703877) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 1080977168320561230) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642341) (lf 639588116927201292) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 7305793455477668479024) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 1153043562209460272) (lf 548899)) (node (lf 127005875298467) (lf 1144040757645852677) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 1144040757645852756) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 7969786150348663422988) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3391845) (lf 140752253927494) (lf 13624254603)) (node (lf 4228259879) (lf 981879284820557868) (lf 4228259879) (lf 4228259879)) (node (lf 114912858300615) (lf 1022407284896333838) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788341966) (lf 1153035863748902932) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10182981044251920580612) (lf 1035922481355735084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 9298194941127789690934) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667223) (lf 140752723378208) (lf 16577667223) (lf 16577667223)) (node (lf 8121147447) (lf 7010555469509138186272) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832279693) (lf 1144026464598868044) (lf 14832279693) (lf 14832279693)) (node (lf 4228325425) (lf 1080976068271833164) (lf 4228325425) (lf 4228325425)) (node (lf 193520355377184) (lf 17180680252) (lf 193520355377184) (lf 193520355377184)) (node (lf 3293443) (lf 999920074561929252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3260741) (lf 8560262128882793775160) (lf 172037)) (node (lf 7046897705) (lf 1144052852743716988) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1080983765390327898) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 140752253452300) (lf 1958115) (lf 1958115))) (node (node (lf 112711552835723) (lf 3506539) (lf 1044957174105440350) (lf 112711552835723)) (node (lf 401449) (lf 1144008871808794668) (lf 401449) (lf 401449)) (node (lf 62127843434573) (lf 81370504724500) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789224625) (lf 8191147084731138834454) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 1026920777309929479) (lf 2214797335) (lf 2214797335)) (node (lf 8120639543) (lf 9371864826031473524794) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 124805710315558) (lf 8120901717) (lf 8120901717)) (node (lf 1024123) (lf 855771894291857440) (lf 1024123) (lf 1024123))) (node (node (lf 10403111055) (lf 119852807913479) (lf 10403111055) (lf 10403111055)) (node (lf 13624713411) (lf 9298194953222417596492) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1022435875957178438) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260685) (lf 1153030367398641702) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204807) (lf 3408207) (lf 972891874627551292) (lf 204807)) (node (lf 352267) (lf 8412553061706957799468) (lf 352267) (lf 352267)) (node (lf 44535388872717) (lf 1080990362460094566) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1153018271159943182) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 8486421108292781178934) (lf 3959840803) (lf 3959840803)) (node (lf 1080978823360118984) (lf 124804636573718) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 811059) (lf 1153043560464629782) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 981886982274367546) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 8412697184591615311930) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1022431476434206768) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345131228) (lf 990900780410650656) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1318945) (lf 139646433132551) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 8855419053356566134862) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 140752723837016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 891809487940714544) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253521) (lf 3277145) (lf 140752253861950) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 8043708252224643252268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1022413881831981068) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 1153003977911222292) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 16443187349) (lf 100063611879478) (lf 16443187349) (lf 16443187349)) (node (lf 46734814781461) (lf 1044959918455324698) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 8191327230915257237530) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 1144016568994218042) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 124807320944700) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099734106302) (lf 792723698397610020) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11342749859) (lf 1080989263955099748) (lf 11342749859) (lf 11342749859)) (node (lf 15503794375) (lf 1144027563506466894) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 1153003977374351372) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 7969885249331675054128) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 972878680487854136) (lf 1138823)) (node (lf 1035927981128999046) (lf 131950321795184) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027399365) (lf 138546787582036) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 1153022669072302092) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3539301) (lf 8560262142076933308496) (lf 11476885643)) (node (lf 4228210703) (lf 8855464070661142249516) (lf 4228210703) (lf 4228210703)) (node (lf 114912858267791) (lf 78071969841166) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 1153043560330412052) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 1135001673158066220) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9372026953419035902006) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716423) (lf 90166597746724) (lf 16577716423) (lf 16577716423)) (node (lf 17114783975) (lf 7969786161343779700768) (lf 17114783975) (lf 17114783975))) (node (node (lf 120957017735308) (lf 1035941170838618117) (lf 120957017735308) (lf 120957017735308)) (node (lf 4094107681) (lf 8412697194487219961932) (lf 4094107681) (lf 4094107681)) (node (lf 811075) (lf 1022431477373730878) (lf 811075) (lf 811075)) (node (lf 3514795) (lf 792724797909237798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3211591) (lf 1153049060304551992) (lf 1220741)) (node (lf 15637749927) (lf 7600878308063751618604) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 1144034160576233562) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 1153006176531857422) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 837769591886659638) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 1022425976996937748) (lf 7583965261) (lf 7583965261)) (node (lf 8892402629997261095088) (lf 855766396733718550) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 1035927976698888199) (lf 3825410069) (lf 3825410069)) (node (lf 12416639145) (lf 8486430117691059191866) (lf 12416639145) (lf 12416639145)) (node (lf 14564262040) (lf 1022431475763118118) (lf 14564262040) (lf 14564262040)) (node (lf 2072827) (lf 1044923081459990560) (lf 2072827) (lf 2072827))) (node (node (lf 14966546575) (lf 125353386082388) (lf 14966546575) (lf 14966546575)) (node (lf 14161633475) (lf 9372026965513663807564) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 140752723689542) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 1153040263003439142) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3178833) (lf 140751984590908) (lf 598033)) (node (lf 11611234443) (lf 9297996777246626889772) (lf 11611234443) (lf 11611234443)) (node (lf 12248998395249496195084) (lf 1144040757646000230) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 999877188910546958) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 9371864823832450269238) (lf 1466531) (lf 1466531)) (node (lf 1080978823360086160) (lf 124809334931478) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056437) (lf 990879889286758426) (lf 2056437) (lf 2056437))) (node (node (lf 50031738707987) (lf 1035930175722176517) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 9298140900131284402234) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 140752723509296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703836) (lf 8191291205416773091360) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319057) (lf 1035947767908483077) (lf 1319057) (lf 1319057)) (node (lf 1026930679425286276) (lf 8855464089352839921742) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 17181728988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 999895880608219184) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646745) (lf 3440987) (lf 7969930296323065118788) (lf 1646745)) (node (lf 95119232770189) (lf 927836089292013612) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1022421578413490188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 8560009907512451268628) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 134152768077972) (lf 8486484158687564480566) (lf 134152768077972) (lf 134152768077972)) (node (lf 12544308436063486623764) (lf 1022418281220735008) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389599349) (lf 6493992592248802672672) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627467) (lf 112159246417996) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 9372080998813587701818) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 108858295500860) (lf 14967070927) (lf 14967070927)) (node (lf 141304359002353) (lf 8560081973902582349860) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15369314469) (lf 1135032458745249797) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 1080983764853276756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 720652910220017676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359023) (lf 990906279042613296) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 8191327243009885143088) (lf 155655)) (node (lf 3691307043) (lf 1144039658134208519) (lf 3691307043) (lf 3691307043)) (node (lf 7047028807) (lf 1080989262411497556) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 7231862344203410636812) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812045835) (lf 3375457) (lf 8560262135479863541828) (lf 1812045835)) (node (lf 792728653582860428) (lf 1035922479140995116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232238784527) (lf 1022439170599796748) (lf 52232238784527) (lf 52232238784527)) (node (lf 909391) (lf 7674638249566820237332) (lf 909391) (lf 909391))) (node (node (lf 14161191059) (lf 8926461959) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930775) (lf 8486529194683838267446) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564352199) (lf 1022424878290599968) (lf 14564352199) (lf 14564352199)) (node (lf 7852564565) (lf 6789149504627947126816) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832378011) (lf 1035940073541779532) (lf 14832378011) (lf 14832378011)) (node (lf 140200551866551) (lf 8855365009061525962828) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587343) (lf 124809065988156) (lf 17114587343) (lf 17114587343)) (node (lf 17249059056) (lf 140748494700580) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1335435) (lf 3440961) (lf 1153025970560024632) (lf 1335435)) (node (lf 3825541159) (lf 138546787581957) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1026940569861783642) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 7969876222341210996748) (lf 614443) (lf 614443))) (node (node (lf 9887797105876965343236) (lf 3260777) (lf 8560289163674697580624) (lf 9887797105876965343236)) (node (lf 11142328850567661961230) (lf 1035922480349102124) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8191291231262545068174) (lf 1044959917650018318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074417) (lf 7969714098252183502870) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253527) (lf 918834384642424837) (lf 1253527) (lf 1253527)) (node (lf 9076653869361651925158) (lf 918836584202731578) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917878626533526) (lf 124809335046180) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2023607) (lf 828750296393383968) (lf 2023607) (lf 2023607))) (node (node (lf 14966595739) (lf 1135020364721520718) (lf 14966595739) (lf 14966595739)) (node (lf 1441185969645944864) (lf 9371927886321861476428) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 828753594928267302) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3375437) (lf 999903577189630012) (lf 188423)) (node (lf 15637815465) (lf 819749698234925100) (lf 15637815465) (lf 15637815465)) (node (lf 14698537163) (lf 9371981942711529554020) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 7674566188674247294990) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927820697673220230) (lf 3539313) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131953275011240) (lf 837769594302578742) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912858317001) (lf 1044959918052671508) (lf 114912858317001) (lf 114912858317001)) (node (lf 958563) (lf 1153030366324899862) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 1135007169977434119) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487963) (lf 981886979388637242) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696389844703002650) (lf 1022418282294476848) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 7969849211738563002400) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966841487) (lf 9060679764) (lf 14966841487) (lf 14966841487)) (node (lf 55530505183301) (lf 1026933971449708622) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 1044959922079203408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 7674674293757002055728) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253511) (lf 3375445) (lf 1153029269497610302) (lf 1253511)) (node (lf 33538124898341) (lf 8412634126500250615852) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301387) (lf 1144052852273938552) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 1153035863346249742) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715085) (lf 3375485) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 927841586850152502) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 84669039607834) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 8191183115727181119514) (lf 2023651) (lf 2023651))) (node (node (lf 1270064576834265098) (lf 1080966174210916410) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8389107771) (lf 9298185936127558189114) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 1022424879901212728) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 1153040262600785952) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013854883) (lf 1135026961187028999) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1035941172046774350) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642343) (lf 140753059471464) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 990896383437815856) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 1044956071641022512) (lf 286731)) (node (lf 100616656707747) (lf 126452897874022) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973352521) (lf 1080990361923141716) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 6789194529629104635916) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 3490145) (lf 1153043563551637572) (lf 9597722763)) (node (lf 1062944631225090188) (lf 1144008871808499756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 1022398488803180558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 855765297222090772) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 981879285827190828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9371972910223507357750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967054487) (lf 124809335013408) (lf 14967054487) (lf 14967054487)) (node (lf 2023543) (lf 1153012774809681952) (lf 2023543) (lf 2023543))) (node (node (lf 10805747853) (lf 112159246712908) (lf 10805747853) (lf 10805747853)) (node (lf 4228358201) (lf 981896874993287244) (lf 4228358201) (lf 4228358201)) (node (lf 5973352481) (lf 124809468690492) (lf 5973352481) (lf 5973352481)) (node (lf 3195139) (lf 7969930278730879074340) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3178821) (lf 8191291218610912624696) (lf 1597603)) (node (lf 7046766629) (lf 139646433427461) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1035947769116541018) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1153035863212032012) (lf 2056429) (lf 2056429))) (node (node (lf 9731940491) (lf 3391851) (lf 140752254074968) (lf 9731940491)) (node (lf 3288703017) (lf 9298239971626505338924) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 1022405086275698708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057660081) (lf 1153012774138593302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1499287) (lf 100064618512438) (lf 1499287) (lf 1499287)) (node (lf 9076653868811560468630) (lf 8855355991966666555450) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568218308758) (lf 1022413883576811558) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 13872496543863466033208) (lf 990893083829141536) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112079) (lf 1144027563506122759) (lf 12819112079) (lf 12819112079)) (node (lf 5033730115) (lf 9371972922318135263308) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 1044959921273897028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 999890383050080294) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3490125) (lf 972885277557686332) (lf 1237127)) (node (lf 3959791659) (lf 7600896322462261133356) (lf 3959791659) (lf 3959791659)) (node (lf 8043708269824413548682) (lf 1135032458745413732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 7674593210272011567118) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 3473779) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 918834385179476022) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 1022407285433204758) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 1153040261929697302) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 102260219002885) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 102262635135034) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350227) (lf 1022421580829409328) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347516) (lf 990899680899006496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581619568782) (lf 138547525812308) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 97926681079912863791333380) (lf 1135020364117213262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 124809335472216) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326229) (lf 1153022671488221232) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253509) (lf 3490133) (lf 1153035866567475262) (lf 1253509)) (node (lf 33538124849165) (lf 9298077842039919706156) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 1022405085738827788) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 140752253468686) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027071633) (lf 3473789) (lf 14027071633) (lf 14027071633)) (node (lf 12013838485) (lf 1026920777310175286) (lf 12013838485) (lf 12013838485)) (node (lf 1728659) (lf 1022431474957811738) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 7969930273233320935450) (lf 2056403) (lf 2056403))) (node (node (lf 1794203) (lf 1135009369739460666) (lf 1794203) (lf 1794203)) (node (lf 1564735) (lf 9298194943326812946490) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 1044959920468590648) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887615) (lf 1153049058693939232) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773096719422698307588) (lf 1035953267681312868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736546106338197510) (lf 9298239990318203011150) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227529) (lf 7674485122781442850828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162407) (lf 7969876242132420296752) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 1153049059767681072) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 1144040758115811430) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14027399367) (lf 131949449314388) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 1153018271025725452) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3424613) (lf 1153043563685855302) (lf 10403045515)) (node (lf 3288653839) (lf 9298140892434703007788) (lf 3288653839) (lf 3288653839)) (node (lf 122609573945547) (lf 1022408384407977998) (lf 122609573945547) (lf 122609573945547)) (node (lf 1974385) (lf 8560262109091584475156) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678253408260) (lf 1080958476085460999) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015777091751) (lf 9371981917422762115126) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005383) (lf 140754333990944) (lf 14967005383) (lf 14967005383)) (node (lf 8523800679) (lf 7231916398394055458848) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971266199692) (lf 113258758045774) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228325409) (lf 112158239785036) (lf 4228325409) (lf 4228325409)) (node (lf 193519952724000) (lf 17181728828) (lf 193519952724000) (lf 193519952724000)) (node (lf 3416479) (lf 140752253648932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3293509) (lf 999920075904106552) (lf 303109)) (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 9298239996915272777818) (lf 5302214667) (lf 5302214667)) (node (lf 2056431) (lf 1153043559793541132) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 3539307) (lf 140752388325470) (lf 11611021453)) (node (lf 401425) (lf 9372080991117006307372) (lf 401425) (lf 401425)) (node (lf 5436465225) (lf 124804502355988) (lf 5436465225) (lf 5436465225)) (node (lf 141303419117745) (lf 1153018271696814102) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410071) (lf 1026920779659116598) (lf 3825410071) (lf 3825410071)) (node (lf 8120639529) (lf 927843783457488954) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 1022421580158320678) (lf 5973385241) (lf 5973385241)) (node (lf 1040507) (lf 936836688792485920) (lf 1040507) (lf 1040507))) (node (node (lf 12819062935) (lf 119855827861588) (lf 12819062935) (lf 12819062935)) (node (lf 14161584323) (lf 9371981929517390020684) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644037) (lf 124809335324742) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293453) (lf 7969930279830390702118) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598023) (lf 3440975) (lf 999913472794427452) (lf 598023)) (node (lf 3959775243) (lf 8486340038001930223660) (lf 3959775243) (lf 3959775243)) (node (lf 59928820162573) (lf 9298240003512342544486) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 828740400788733966) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 8855355989767643299894) (lf 3959840787) (lf 3959840787)) (node (lf 941365585509941392) (lf 1022424877619511318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 1153049058022850582) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 981886982408585274) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 8486484160886587736122) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 936845487771353136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975724) (lf 1153030366995988512) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270361) (lf 139647037456468) (lf 270361) (lf 270361)) (node (lf 125907840311491) (lf 981897976518230094) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 124809469722718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 936845484885508144) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384593) (lf 3342681) (lf 1153043563148984382) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 8412643133699505373228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 1022418279878557708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 1153006176934510612) (lf 8523751535) (lf 8523751535))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 16443023509) (lf 1135007169977679926) (lf 16443023509) (lf 16443023509)) (node (lf 48933972254741) (lf 1022407286104293408) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1153040262198132762) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 927853682484691020) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 9372026955618059157562) (lf 516151) (lf 516151)) (node (lf 17114587355) (lf 138001460478012) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099733975230) (lf 7010555471708161441828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11611185315) (lf 125353252028516) (lf 11611185315) (lf 11611185315)) (node (lf 13893165251) (lf 9372081009808703979598) (lf 13893165251) (lf 13893165251)) (node (lf 108807456308923179341512744) (lf 1153006176397639692) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440941) (lf 8560181059691454447664) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 999900278654730296) (lf 1204359)) (node (lf 1035927981061849222) (lf 131950456012912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270277) (lf 139646433427540) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 855760899175579660) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3359079) (lf 1153040265822011472) (lf 13624369291)) (node (lf 4228177935) (lf 1026915281094344748) (lf 4228177935) (lf 4228177935)) (node (lf 122609573945487) (lf 1022424877082640398) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510795824) (lf 1153006177068728342) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256632912558071889926) (lf 1144008871808172037) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802102669479) (lf 1135007169977974838) (lf 135802102669479) (lf 135802102669479)) (node (lf 14966907031) (lf 124805576097828) (lf 14966907031) (lf 14966907031)) (node (lf 2089207) (lf 990888685782564896) (lf 2089207) (lf 2089207))) (node (node (lf 120957017686156) (lf 1035941173053407310) (lf 120957017686156) (lf 120957017686156)) (node (lf 4094042145) (lf 8486484170782192386124) (lf 4094042145) (lf 4094042145)) (node (lf 811043) (lf 124809335259198) (lf 811043) (lf 811043)) (node (lf 3547567) (lf 7674638259462424887334) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3227975) (lf 882809985133166652) (lf 1351813)) (node (lf 11879653541) (lf 819749695819005996) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 9372081016405773746266) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 6125039686479826386958) (lf 1859755) (lf 1859755))) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 7583703057) (lf 8043618185729653817398) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 1022431474555158548) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107209818288) (lf 999881586957058070) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972893717) (lf 1035927978913873974) (lf 5972893717) (lf 5972893717)) (node (lf 12416639129) (lf 8855364999165921312826) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1022435873809694758) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 140748226265120) (lf 2089211) (lf 2089211))) (node (node (lf 14966841499) (lf 126450682986501) (lf 14966841499) (lf 14966841499)) (node (lf 8338874188302428700867) (lf 1135019264605880396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 1022435876628267088) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244303) (lf 140752253665318) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3211601) (lf 122060555403324) (lf 598041)) (node (lf 12550758563) (lf 9371783753541599313964) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 9372081023002843512934) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177957) (lf 140747018305550) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 3506553) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 927841584434233398) (lf 1466515) (lf 1466515)) (node (lf 1080978823225868432) (lf 1044959918186889238) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 8191075029336124031002) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707979) (lf 1035930177802911802) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998013082) (lf 9371927876426256826426) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 140754334122032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 8560226086891635212320) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 1080983766262743130) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1026933972792016974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 17181925596) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 1044931877553012784) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646761) (lf 3473755) (lf 8560226106682844512324) (lf 1646761)) (node (lf 97318390243469) (lf 9298086849239174463532) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1022424876948422668) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1153009475469443092) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (node (lf 1098979476094877844) (lf 8855419040162426601526) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 102762974708232082422267924) (lf 87967574491168) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131109) (lf 738678303845810208) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111115) (lf 981896874993221637) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705591) (lf 927853679062138956) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 124807857881148) (lf 17114587355) (lf 17114587355)) (node (lf 141304291885296) (lf 1153018272636338212) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 15369347237) (lf 1135032458745249799) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 119854821228628) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 7010483400919983849484) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408175) (lf 8191291214212866113584) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p41168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1439b871907061d8a8e7c68d0c8d473622484450061472e39b87472393462c8e3c7370e2e19f43b145cd8b3617328e2c5a30d220fec39185dca38710f48cb51c18f4222b431451bf8c520a9445788eb0ffd46f631488e711ee22b28ddc5a30b4e0862440c79d110146e62b98737236e1d1c47387a110f223d488051b78ae610d434187370d8a1b243b084db0a8946d6475887aa36711348d8c44b006110fe221843f006146be3b084db89b621ea8d6c6f9013e0ef40868030a357239c3a351a9857a1a728d3c8a111f546963678760a34716942d38030a34313ac2bc855ea20f1cdc883519f91de2136461884ca33b23a447588bc8f1b1e343dd80c0a337432445d519991ee22ea8cbc6712281465647c879710f623d43d088e70e8e1b242a251938cee464639b8762a31f0af434f518d8b421c2433385bc902b1c9c40a518ba2c623d240ac12f0651201637b852e8f3f1e7c402479b8e6e1e6a3ccc7370ed223ec3cc880b11f21e5c40a825305a645f41a5839b0619462640088a191b622828c3c2530549461612682b30549434e8698628a3070a248c0c28f22ff03a4166479b849a0dec3cd517d8ed2457415248038c5221fc46188b28f371da447e879b10060ac4152517b870a0d6a8bcc0b9051d45de169834a8527186c313869f052612428bac25305a60d4a8b9c64d22e31cd43a3516f883e14f28b6c4eb0e4e15e4097852e8ec31cdc3b0516b90f223dc423516989721a7a8b3c25305720a928b2c87922c723dc47351619186200a8afc73704a60e04155876922bb200c46188fc842f014410b515b91721ea2181c3b307f90be601c813f09ee045a0b3c2f90dc60c0a0b2c167001a0592083c107020a1be28acc2db06b5455e20b849b09b14556282850d0df1454e8a98f6508223d628a9c413081e3d7a8a8c03d02a202028a7c1e10401453602882590431452e7a184071e95452611c82370511451e33486630c1945161ac81e504c5450e20a841708ed45063a1825b0c8d44fe0ac8427227b014411d8080a277110432351398a3a145c37c513780a6106c04051358b461cfc38e86f8a267060c1805131831e0c02897c6b3068201f430847e791ca1f9a896c23700a2078410d483b91c620ea895c735224e15241a688790d9644a63d0874f91ce1d3a893c7351026206c3d0879d11ce22042a385490d9218643a7512584b60a3c0c68360a2471cf433387090ead448621280808c2f185c3a788e70f42204c464834b0c4a1b6230bc6170c361b641a5911f919a236c40b511d909e18a43ce88b4a23705ec0bf8030a1af13ac3a090d70abe112c1fe510f91ee204a886c73705a61c641a990eb0ec5442647b888689b71e5c47c44d589aa01e426d5105896610ac22f50bda17a157a881c3f7006143e681f8e1f08aa410a87bc4b30b29430e39b83810d0a094c3b390eb069d2a9662c8aa511ce23a43d0879710a621e447a8889181e443c39b90c31762431461684e32202441487c8be4a18b1d042b1911aa187440c88787372186433c616816f21f22f9434184b30ece1654248836f03aa02f40e750c3885e10ac6168be502de43e2552d0c318ae3164552873721ee303c86287470cb22ec2878c2db0601431605c86710e0a1d1c3298c4103fe0a3c12d90f116d5430e62c8aa50e7a19bc86186fb0e1231546208c0f0a6a43143c3875aa18b15942b390c5185a2ec443c84e307961e8443384f8a1872a9462c87370cde1cf4887875d218a21ec3cb88f922112a96552910d18ae430c88c8c2ca21f15ac88751198aca05bc39e9118a23705bc88cc57921ff13ac2ac50c3954a443462b8c590e6e15bc88c90c510f61e5c47c90c306de1a143b350c3a18a21ec3cb88f90e7a430c5b5824f11021e7440d887b0f2e23e41b290fe8b7716842dd5119954a443462b873d0f0e1c2c3ac51178faa234c3df51118e4e1be2861c7372186444287fc37521fd44560f682ad04e1444e1568274a21b196c62c910d0f42239c39b836b21ee1d22886cc5910f223d4881910f221944460b6835ca1f3440c87c90fd185943e6881910f0e6e43e2887c56f0ae230b45f2874102de435a886cc5922171cdc884c685220f0dec3b3510582b605bc2a38c2ca20715ac2bc8c2d2202160c5f251018e6e1a0c21a87610d9e151287fc73706960d3c368815b0eca15ac2b78571185a2f9487ec74121ad43e662a8c0f0e22138c3b0861f0a89431639b8565185a15bc86290f890571e7c41550fba192221a87cc5650ace30b45d8842f0a8943de3828c0ea1eb1d3430d834aa1e70f5c01850f186ce1d2a877c74109d615d42238556a1db1d042758575088e157a873c73721ce1e8447390e3102a1e5c47c87650ece1b1430a8748a1c70d3436590e2a1d723e4874c8eb1029439e39b881311ea0d343688764a1cb12cc2c850e3869e186c3a450e18842184286fc73710f221ec3d0879711ce23e43a386150ec1437612d835ea1b71cdc3b288f90f2e21ec217865d21aa1b4c2a250d98a6a1cba86bc44709d6157a86ac7370d0a09343b1862911f2434e47588aea1a31bf432c8748a19f1ce42718544a19b0ac4342837b07461d8c865c823219323dc47a50c78cb60dac3a650c589c6303a861c2e116221c641c18764a183157437b8360a17f157485ec4f109e600c2305c7210ef51826304807f0c15) (ReplayFast.packedGroup 6 0x2192422c8211089221644288a8903f221440f47f1910a1fc23f6c8850fd91e3e472878e9063239441847df91ca1f7a3c5c8e30f151fbe47187ee8db3234436c48b5919e1b62458c8c90db118a645b86288f5b22d431447ab916218a2031c7ad00c51e963d580628f471e9403147938f46018a00bc793002d1e563ca80168f231e4400b478f8f1e005a955c3cb0caa1c1c23080a3051e07b42d951e38e6e478a1a5c73b06950d4e39d8352869b1cec1a643518e760d423a6c7350e99434639a90d08ed31cdc3b445498e7215222a6c7390a99151639c85448a8f1ce42a3454b8e72152a2d8c5990b6116ce2cc85b28773014c1dc528f80a64a3a85ac6652169497639f925ca4b7168c92d528189924a0293dc66324f547ae33891eaa1bb1d0c86e51e18e7e47828f9c73f23e547be39f91eea55308dc10b430380a60c0a8d0c741234143fe3a090fea2b31d0c8ac514f846e453a8a2c09d2289086602882188437014410d421f80a2087a1fec05307f91dde39f87768eeb1cfc3ba47798e7e1de23b9c73f0ee51dee39f877a8c171cfc305421d80a20872100c03f0401156e3a0855a8ab31d042ac43638e860d8a2afc7410abd155e3a085568abb1d042ae47598e7a1d620f5c5a703d50efe2d283be818f013406345dd8b46177205dc03b017516f62d085bc8b8316842e045db8b46176a2ecc5a30bb1175e2d185d68bab168c2ea43db80820f6a1ecc04107b10f7e02083de87bb01041ee43e180820f821adc74306b50d763a1835c86bf1d0c1af43618e860d822dfc5a10b7d170e2d085c28ebb1cf43ae475b8e7a1d6a3abc73d0ead1d5639e8754a51b1cd494652898e6a4a22902c741240946ee02891ba90ab21543144e0b84da09a4705478b8f16005a953c09b0c8d4a9603181130f8e1e92951c2b905622aba950c2b918c14a7e37c810f252d4a7631f826104be1be494dc4ed09de00c294ccf3f20b2163c82e52978c7e18f405091a2a52b3cfc81183a11fc14a4e0cf819b012202ea948c67d0b954a3e24a83b987720ff277fcf7507323bfa946c7390e762d72945c2e1070a474a944c7390e6e30fa943c0530a4d49e621584b3092142d61619278a117398414b8fb09f2b42d47ca85ad21154a162b8856f17b14a0e22480c501414a06346927f887a12aa93ec04f00a20cba93dc68d09921afa93cc68d099e1afa894c735225149de8648892a413166c340871b24ed23d6129838111e923a690488e8a4ef082c2e548f58d0a204e39a88f48f431e84409474f8e6a1d3a93ac7030ca61d2639a87488ff3230c3fc5273886a433a938c33102cd49be3ee8160a4db094c908474b8e6a1d2a8b1c203055a0a9247ac74922c623d242cc8c310b144a68948812a3931cd48e48748a4d7141c37c5269849e0d94908525585624952933c63b0d7d49968b08818a23f447c36c47fd91ee1ff2931c2231a85491e9238062a4c3018c92380aca4bf01b403882c4a4bb1a2c3ba525b8d12175a92cc58523e5495e8878822a4ab0934152487990f223dc44385909133230c44c478d808a1e32929c67d0b911e9e46987a700c521864308062a467018c91981eea4a3225c46d88eca49f052c04047d191c61f42926c1552479232e47588cb0db1492e27b87a98f52018a3e3c8e50f8d492603180a5248f1ec43d2524581ee0482405c8db1015233646d88cd0db11eee47187baa4870dd41bc8ac88f6323943d85241825e0caa91fc157247b03b4040523b81de020291cc7b111ca1f4a91bc0470fa6048291ac3c109f148ce3f387a48f531ea408a88b90f9521863d388d310c148c61618080a45f091416247e991a61fa2916ca0514120202915c0e50101432e86583a2a45305640405227849e0da41a74747a19e1c1430c8746a44b08ac0f750dd82da4372911c2e905ce10fa40ec81d105a220a910c73f0e3a1a3c3ba51998e760dfc4475109a21221e23b3c7390ade1d9a456c6290d364664456485b9122216a90fc629115a23dc45d91a8a43b03c4040521b905a207290cc80d1147230c45151778e760dfc8bb521785620a9a3b3c3750ecd23d647a88130ec71cdc3b186d1069548564448592a427443c47352118e760dc48bb520f81e2137c03f82cea41b221c2ca520b90924826475888890a723dc42952078e2e19f43b052058c7a1bcc2ae52038bc21a72900c4c9095147fe1b582b1074d47f62108080a3f719843c347dd91c61f728add15b00c542fe3a1864504be098485f48af884e020242ac8af11d621528fcc5d30c1d1e863d087f2a3ef198c35c51a58cee46928fac6770ec122ce4598628a3e71a2c3b951f18cca111c8e751ef8e3e1dca8d8c7430dee0b9c17491b10abd1e5e3cb88e8a35712d434f51958e7210bc32c9194a34b1ce443d91ab234947b60b691d8a3d319c48f451eb84b647a605c828ca35721e43b087a10d8a46aa8f3c8f710f1469639c85490a8e187c8d251e58e6e1d9a8f1c6830ecd47863458778a3bf1cd432d836b05621d341d391dd91d223ac41251db8d1a4502447c7190ec921ee39a88f511f21e843cb88e710f6476a3cec79d111d476e2a485470c321b243a3517b8e860b848bd51d98e860b841c2835ca3af1d0c1c4877a8597091c16242c7859601dc16351d58e8606048d051d38e4e04bc197452d90f21e8445d869e8a4f14b43748526a3a3)) (q (ReplayFast.packedGroup 6 0xc4c18d805327c21c3494e53f58e2e471c8d388d0a7e710f42c184ab0b42014c9f083410e1a052c0a883f727e61bac37b8528a7e74fcc37286e90c8e02641c681bb04be043c01853f38a521bbc323929d07194fc612982a6a7cf1cfc3b8876d25614f9603e8340a5630914029843d27c20fdc1f98081029614a437086f70de64f949f392b0a7df225c47d53ed871a450416253eb83be07ba9f4c27f04014f9e89c8647095609ec9f153e580a616842de91390c8e1be40f184ab01324a6a9f1c0e305894f86020803b08f14f7e37985830956070429453dd862e4d629edd1e521f616529ecc65b0e994f5e215917ca7ab1a4410a85dca7a71f1c3e953d18e160b6c3ab863306c14f3e117915aa79b1bf43a553cb8e0a4b429e4c655273d4f1e3da87caa78b01d416653c3885e11829e0c2ad075121d68ad8874a77f1c443b2487590ea14ea9dec6590e994eee367861f0a894ee647f88f123ca1d9430a86c522e14ede59f84b3165d4ed63378756a7671c449c750f58d0a43d29d8c6910e460fec2ea53af884e184a9d6c68523c94eae382874aa7531c2c3ab53a786620ca29d2c71311994e8e38686f8a743194c32d8a9c8a8f138c2a3539f879616ca9cec1ff06014e6e0ff90e2a7330b6c94e9158a72f10d43438492a72b0cd4397539389b615229c8d1cd0c8d4b5638692d4a71f45c48c58764a71b4a741b0538b8e461be29c4c69126454e1e38685baa70b188c2a2538384160c329c0c08f00614dfe39185dca6fb07fc2de537b84160a929bcd1a724114dde39185d6a6eb1c6c9b9c20b2412486690c830ca6e3166c38d88cca6df062c1b0536d85b60d728bec68722f94dae130835ea6d3225c39753678f92044a9b2c6fd0e0a305a8f5c2ad23d54d8e3d387bea6c301fc03d853ca6bf1bf495e535d8c8a0a329adc2d306994d6611d821ca6af1b6c37187750c760d6a8d6c76f0eda46b48a0535585620e8a9a9d1650a914d460aa8340a69f07fc458534d80ea137a9a5c2db05f94d260fb825911614d1e0ff93458cd6170a9a1c0750a794d0638292bd22ca443299fc61922e14cf6220931ca67705dc2ae53398cde1d7299bc365049e0d3a99ac897102d4cce12d835a8abb11042b1855ca6630b6c37c532f882208d4430c8610989437e38886fd21bd4cb647c879722e14cae329870322e14ca62b3875ca64f07dc144531389c64c4a992c3e30a494c8e1fd84a4a62f4c5c2c95321876e0f6298fc71d0d1e1dca98ec671017211ea98dc65b06d61d2286fd0df0a8a186430f91712633462c3b053138e0a4b3486f854511f24c4a98bc889110e1e5c86491710c2a1d8298ad0c90a8a4c4e30f8760a62322042a3530f82ee0d82986c5df261714c439553098f4a4c1e44285f6a60b462c3a4530390de23c2980c68f0e3a106421385d4a5ff1a3c38e85dd0baa08f430952fd9ec23d5c2428e48a5f708f410b52f989ee3a7297bc70525794bd61e692f39042018a978c4b307964202977c89111a94bb646588f8a5d70cc417d52e991021b62963c667258d4b5e1e592d6a5cf1e5c46b52e582b214f2971c6ff0bc61cb2970c25b06c14b7e1248610a42b4b3490a52dd912e21f296dc6fd0a6a4b3446b872ea5b3178c922c65524894b5e948910ca5ab07fc17d52d391f246d488652d18cb61d22967c235044e2362966d1b50f2e1d1a965c78f0f794b2608f87d10f254b1e38485baa58b44242c952c38b5e4b0627c92bf90de226a95ec65922e14aee8b2874aa5731a4c8f752b78a6a164295ac66d0ace1d52959c42f0a894ac61ee8478a55f091c30652ad886a1512948c4f924c321ac43e52598e02494e29a872aa49b19648e55245879616ba913c25306a548961238610a30b1a4c3b9517d849a22ca253c639094d45e67de85c7212545d64408544a2bf0a6c459512f8bc61caa892c0bd242d443621790cea20300cc93042938d0e0a4a87ac73722f91e661c08798a1c71d0c89246178e6a185a86bc73521e91d1e39a8746a17b1d0485e50cd8e6a438a863c73721991e6e342879aa1831a148af48f7848a44ba475c05321ad23963a190c091c715cc88048db86fe443246cc59b2521234e023924491a3166c92948cf8e7e4962464c2452499230e39d9226918300dc91248b98e6a431a45bc67b230922c63389178914f0df48ba488f8e6e223a1a7c73b069d16be2cc85ae822700d408945c98b3617220f8c03703e107ce01b81f283df00dc0f743cf80720f3a1e6c03907990f4601c83d0815300cc05440ab806602aa052c0330149029e01980a6815b00cc0564121808e0482092c0470249048e0238122823f011c08f40c1808a0302106c0490419045e01a811687a700e41e94115806a04521f4c04b07d10fae02583ea87cf012c1f343ef80960fba1f6c04b07d91d9639b87648b97166c2e547f591d61fd2424c8eb109121a64758868912b23ac44a489f91ee22c2448c8f7113d201e47b8806802f22e400b4835917220d23f5c8b90fd51ed645c87b490c722e445347c191721f02420c8b910c520fe45c88408f23234c3c8483391a620ca3eac8d30fa91f2646987c8905b234c41f480f905a203a3fdc82d0ff521be448886e909f224442748b3918622ca455c8c31181225e46d88d890d7236c435483991b6225a410c821107122a641088aa90ef208443b48659042) (q (ReplayFast.packedGroup 6 0x1deaa2ec37b06e60ddc565545b8b1e42c2a2bc07f00f2513e34b82cca89b01fc9f2543581e2137a8bcd17921654f1623884dea67b01ec9e24f0f81e20b32781c4c102293c0612282cc970b08a488044c38ac64cf2260c8210f9d081615c871f0eee4ae498f869709821354a258451202a5134805842309ba01dc06480ef01ca03ac7928e551c2e075c04280a70f661ebc3ea87bb018212347fc83fd0a2600bc75b8219040a048a260c71f0eee513c26084c31ec206bc73380cb1c5e064c85244c18e3e1ddca278f01170a1a5c1638265098212f47b080ed059a088411f82391f223ee40d281af03be07bc7798e670fca1e36044878c970b1a5c25c90a91ec215b407682cd048a40c40d281af03563bcc7338ecb011204dca1744c18d2e3c04163931f2572513c8f786390c7618ac2608f6b263a4ae498f8b850e3e1ddc07682cd04720e2c566820b1f7d130634b82c7098203b40c982cd047e0a3a260c697058e09947b084c1286a0b341108245048e08fc11c8f331ede3c0c78781df0092515c09e8e7f28b306541475457806e09943d191010fce380c0f880b90bc22e12a1ac0e901c6380ca1a8e489e03513c38f877720063c9426184bd2022064c70b901103223a2c780813303563ada780d0110322061c7458ee501f2021c7808112a89f513c80a94558b1a400aa27c1d903ae1a5c1638265289e0b3412294510b1a40c41ce9058a8a7101c3d35451a0760e74831544f81d2038ca2790a91c6e39c425c84bd286b0214a1a80c0a89f16342c58e2f1cce429484f8085014a1ecc3d787d50f7603042b6848d2122144c76588d3285e3a540c58ef2840b0ae434b84d508a2512c7d28049040a5134805842309ba01dc06480ef01ca03ac7928e551c2e075c0428033014e40443d9846b0f4e3fcc2068611202d5136298858b1e4a03bc0d584dd082e149aa25c0f109ba512603f82cc900b1c9c097880523a5511e4558828a88b18c4322828888e719bc234c70b0eb90cb623484730c8d0c9619686eb0649510e12493aea88304fca1fc0f7023d4ac606f92b08217042c37c543d81ee0452a1dc113001a0292a1cc7ed0f6d3d063d980a4802b3d047a3801507fe14f27a1c5b907b93d067a4840b1e820ffc2028f430766103c7a2943788d60f62a1ad14701513d2e04c80c6802b00547a3840b1e82103c7a283ff00ea104c7a584051e860ecca1a943708d63d22a1ac0151e8e102c7a084051e860ecc2078f4508263d2c03d83ff060650d41ec543789be17fc1ed54338f8e0452a18c0f7022a1f14a16c7d111a550ae3f687cca7a71fbc10653c78612077c106514b810a50aa8a3c7b10f793c069e380a68d4b01d426b45b782264f4c090401580ea0ffc00a943309ae3d1420184091e863d041d983d8802b053475281531cf603dc03d805f00ba1144a1b8f410d4a16dc7a2846f1bfe00548a5849d1c8a0214a1688d2802b132423f805f00c20ffca1a86110c263d0c2e285a90b723c0408987c50f9620ec3f583ef002a07ca2dbc6a5087a50dc7a0806700de01ec1ff8d031a0a100c2088f431e96141c288850b07660fec2db91470c221be434692810c8e02640f482df00611a96a1b8f41029a3a940a98e7b01ee0564794805f00c20ffc3528f45080610447a18f4b07660c0c1ee85d30b5216e47848f010612077c08f81f30fda1f62352d4371e8205640a6807500f60ffc23284dd2862452c28883b306061a9434485d703ca50e40f2807b05b2085aa1cc329042d50de03a807b07fe103420084091e963d0c7a2943528621372a1ac3fb09921842a19c3ff286e50d4a198f44a86b0ffc2018409286a3d0aa1bc3ff1e96452c206943587ee0f647a0543389be50c63588f4ca8570304a1587bca85f03f40b181210faa1f82352c3ff1a06341426e84d70cc6191c352868907fa452aa16d42b0fa516de2db83dca8571ec40535429810e02940b187dd0f5d1d8e864910f0ec5509e412882321d243243b154258dea1b9c19554238e76508c459881911fa1d8aa11c6cd0daa50868c8941fa1d60d2a9fbc4470afa157a881d29b27ee14940959102a83b0bf4a0dc3012833090410053fb826a503407e87bf0faa04828fec04123f94f868ad80630fae211408f801307cd4f7e2dc83e0a563023c05d4643a8261a34264843d0b06198c9ef8647094a4ac435e824908364c8c307864327f64f82a03c4f910d2235a9fdc31b0eda0e329f0c68d0992198c21e8583094a12ac95886bd04924f7c32380992806014c9f093f70a52078c0f486e10d1a1324331843d0b06129425592b10d7a092420d93df0c8e4c8c307864327c2501c9fd838ca80f0e2c9ffd40706814fce44b872c8c87014c21e93e10c860d549f9870d0eda4a72991c68d099210f42c19322a7fb4ff49ff505ba0b641542c68f38a82f18548c85415913e23529f6d2510b5d4f9e368834aa5631a34264843d0b0612ac25293df0cc61acc12280e328264ac49f393eca5631a34264843d0956038c252866306364ac2a09c73d0e7e1e0aa08c31b062e496aa07c0fd023d503604480c0a8171a141298812a7bf1a3426486e7087a4f7aa04c40f1b8d501e0a88300a80b0c141a045fd8f4a22142fe54038632052c1a05401a7fa2acc9ffc36714b54ff61b5836516f14fee061833f226d4fe634085c8a7ef4a6c29446438c86) (ReplayFast.packedGroup 6 0x16941ef863f2aca1bcc37a85a3051a0a240c680b1032a55ac5f2824305fa183c035807d23460d04094810e9967050c09d8cc097cb559c66a8d2f17ca32cc6b78cc70482332a5f2c6350262050c09a813b198232b429e85130846143c35e8be49967492c1cf8cb2a4975524665807f00d201ec12091a30a7a351c6b38d3101ea492c6b54ccb8de61bd436f82fd2ada043c8d180672ade03e407b8ccaaadf044c3e287d1073e0d046688305023d55b61cf83932806353aab5c63f2aca1bcc37a85a30b4e1b7c02891490436468c17e831d021d3356aa485a30b4e364c6a58d6319d232dc6bd823301b2090409d80f9081a044c3e5915b0092011c69a8cd52ad30c7410d55678dea1b7c19882fca497036420680492495559601f803b051d558e0699561810e0292aafc1530a79557606e80cf1945454e35982c10d6e169c2d182190c7a168467e8d0d1a0e344c685915319f2051401c82350e520124aad93e918de11e406b845522b62ecc408820b0675556e37a86df05f555666c1858f1b0d346611782291a31555e01c80371a415556208840d1b4d48ce0ef9232aaa74fbc8e34b8580922e12aa7d549197e369c6408d3d02761034069954eaaa304ecaa7c049045255363d387a30f6650ee3e3943aaa9711d41ef5549806a00e465d554781c60b325f2c6350c7a12945f28cc4aa8b00d495255439b8e163c6e94dd1811e031a697cd2f1ab608946a14d2f846608a46974d119ba2343468885891a1537466e88dbf0b1637126e8c58f0b1a3742aa0ccc10b1e32faa9fc159083214f265ec7d702412f962d18cc7197e32cc6588699197a120c2e38be4aa7b013c08491a2aa7716842d18c172a7330242f08c10aa6f2e5c5c985e3172154d66b687291b9d54ce2d68d06aa6304d40904cd98096011c66c552f829654b637386f30b461694295852909320ff2a95c4270c1d54a6a1383a2aa4f030c25555258ee21e1aa91cd0f2a4337042c78dcea58719541e592c2aa3f36c427b8dd4aa3b341c27b8d0caa3716842d283dcaa3322143d2551786620e8aa8acdd51b96163c68a551388d6544620e83daaa1f0b0412486baaa0b00f4a82550d883a03ac23784dea78b03ac9e2550b81d6135aa84cd151ae20e846ae5507847208621e1c655078610b42305505820602448d155038efa47caa7fc4250d6a4df607884dca4af1c243ae523d8d26161c30551f986e249a492b83a6a1fb19dc388919093f31c349be4907883647e202bc04700ae38ea190c66b0b75015e190804b1cca241c02b8e630e1a32aa02bc9f91c72241c0258e650a2639a428f832109ee39c4005800700aa015c38581150f9620d41e684510b1616247378e491cce15a407784d7030e43f24fcc907009639942898e690642012472982f705ea1c347258e591956398c4fc8e7323f308f48fc49f98e5216b44fc4cab87660f72483c04b1cca144c734851f1ce2105c2c48e668643012c732851329fe39240a48e690092394c0258e65009e0c8465585d31ce60fd40d58e612a064d4472c83950e523954483923c99570124729804b1cca32ac65485230356079c730821b2a0708e411d8e55072a3962190c0491ca6012c7328cab19520c8429154ffa9fe39a2291c51b0a461be2a80c23b043553fe0258e650b16147c73854fd85ce097c1ad54fb8bba4bec2ea54f98b86090c2dd54f78cd20f5c2e154858dfe5212a3bc0e901e211e2357c5350e2251dc2c946ab8d5e1aac32354f5809e01340e954f1830246c4a7854f3a9de0d82a78c18129de0d8a8d8c6f7236153be322825f04c242f29b4c379111e0cd49b488faa9db1c648c854eb887a13249c45479a8f22352a74c4410aad539e3e087e2a9cb14d490a54e38cc24ea2a70c8d50e5d1b0e1ce872e8d831b0c31586c0a9bf45c48b292aca9bb1a4c2c391d6a9b721e495654d9a2124adaa6bd17129ab4b9c39554d39fd20e4c7ee54d18aee1deaa67d4b30d35224644888e6a99b14c429451b18abe11348d854cb87f61c8c29254c98856123aa63c5ed0e554be684792f9216153161e085aea987486c4809190a9831df43ab54bf847e0b12a5ec583025e149aa5dc72b25de1722a5cc2df020e0c02a5bd1910c420d2aa5ac72d2967225c45f54b1857a09c2a57c2e106b546a632891a8a95b17fc34486b8a9571a2c8f754a98e5213e2a53c8b3116952969f79190a947226443f54a1909e226aa4fc67706ea508aa4ec3c108b5526e956888111e21d32a4cc88b0b21525e19a837124d2525692b83a2a9271cfc390949185b21be2a47c6770c9e12f434d548d84920d02a45c8fd11f6226444b85b10e5a4bae0f692eaa9131bac17d547ba8f623f244ac89511794fce9f988faa90f17b42d894830e5952162f685aea907225446b5481a1924642a3fc2df02320bf2a3ec291051a07dc12e8030a8f722ac34e534f84b64d3aa3cd0c90ec151de87d8760a337466c3b054758b8e42e2a39c17728e313ac2ae537d8cd64df29ccc743273151be3829170a8db135426f80e5095d51ae1f387c3908a1f0aa34c4f72879519e173825f06c14dfe20083ad022a13041e6401b8492006a457c7d1023d16d629e807b26fe1842236c5b508da0f6a00dc021003605644575465884e183c2e186110cbe183aa31c70d0b85518642287da895b13dc1d683cc894f129c256545f8d1e)))) (q (q (ReplayFast.packedGroup 6 0x2f9604b91a2930f03349fd47b799e2163c677469989c6536a2fac58f1ad51166864876485f31a6468540138cde1b7c3ab875d0dce1bcc31f85a10b4a09942b383df0bea004c3db8d0705f2062c0ca8ce3051a31bc043836d014a342c06586b7286a13546498423082e127c29242f98bea1edc009866f0dbe1d742b285670eae32bc17c85a10b4a0f7c683863f0b4609940ad818d051a31bc1568ccb1a260db468586b7286a498c22c84232a3a301c40fc5e718090db622a80d701590be62fa87b7195e168433786df0eba159c2d283df1a0e1d5c31f85a319c6065c07c80b105f2344c30486b11996342c1448cfb081255ac12180dd19f2183c0248225084e343409f954485f31edc0cb80b10bea168433786df0eba159c2d283df0c7e55943a286f30dea0be41b6810f23461f3603580670a790db637a86df009e05348d1853d025a01fc1a082fc85f3338c6578d071a021bcc37a86df04ca3434a8e82f90f9a207c1b683451a06261c8d1810f060209fc67d839b19fa0904a0149878b42168c4e389bd0bc627023dbc5f50cde1b7c3ae85670c7e55943ab86e70de61bd42d085a30b4e1cf40c3819303220a3c146823f055a332c07682fd066205549a8830504320b34620877d0d6e31cc1b7940303664a7c035853d0b4216941ef87b717ca1f4c3eb87c71962261c63f8da7193e36b404380d7090e1f040604cb19b5e331c17c8dd297cb16842d283df1962261c6638be519bd32c665d8cd717cb03e4099811e8f6f16842d283df19ea261c67540138bea19bc36f875d0ace18fcab287570b42168c13287450f661edc3e4881f19723304147828d047e332c0098187032233d46588be4802733042d085a507be1bd42d186df1a02341c6378ce31a260db40c5840d195e0bf467280971926032c67481170026547422a81590a7a108c6854ce982663334a0183731a0533966728113026654f46664ce581ea03dc8d1804f199933060c6819319c532e63d987c90bea19bc36f875d0e8a32e40c98195195e03e46608cfd198b04f40894cc1995e03e468087b7103e1ecc3e486f50dbe099418081fb06da044c1a281331a06500c6664cb99972056c2fa866f0dbe1d742b3863f2aca1d5c2d085a3051e0a346378be5047e332c0c88cb1191132e60ad87af0f7617d433786df0eba159c31f95650eae16842d185a70146021c147828d047e332c5f282f1032e4d440768219059a32c462086b7194e31cc6e380cb018206cc2438de0996303b49a8830506620ab43d987d50b4216941ef86e70de61bd42d185a70dbe1cf410c82cd0efa3104639836f28064a7c4c39551197632b6099943e930f16842d18987120220ac1d4498798fa32b44c383cb138132b62f191c7146531f64f791c7141131ce37386f5065e49f4094929698831b9c37a81af03520cba5f2c66f0c7e0a3414785a30b421b7c3ab823f0dea4b842fa875d0ace16941ef95650dce169c17e947f0322046c67e8d01071e340c10c8be5252e038c166877d24820e325f2c63f051a0a3c11f806b00ca14f48a982cc8beb168433786df0eba159c2d283df0aca18fc3ab85a30b4e09945f28ccb24960a3c11f85f503160bc46208d9319d235ec63d8d63007210340699563028208d43d987a70092086469a4c418cde18fc925828f17ca1b7c3ab875d0ace159411f85f505e216842d283df18820e746b34c4184ca2f942d185a10cde1b7c3ab8ccb0c7e492c147823f0eba159c2b285f503160bc46208c72970b2e143d94c73873a35ba620c0390b46169c206839d18ee339406980870432029469887b3009208a45c2c1d70f4d17d62d185a1199607542d283df0dea1b7c13281972a920bf40ad8b852a9e3c3c2fa8c7f081a0e4c63e93dd18e6032416645f58b4216941ef95490bea32ec62083931971310620680d30f0e168ca0193dd0ee232b46588cc5008e04d4114910108aa32fc2c59435084633022fac0d302b60ab42d085a507be168c09d8c410f661ec43e48113000e03dc1c9955124c6103422c85f50f4555466cd940319ad310609d80d302b60ab42d085a507be0294002800d010a044c3e58c412a8e327a620c5a10b46498c206845922b617d62f585f518813c3e6448daf198e034caa880ad08aa3c3c6e3555182765542aa7c5a30b42332c2d382650d6e346410c954f191236bc6638dc701a6115409d80ad2aa31ecc3e4811301ee0e4c66f94031b41553eaa4954f01b631ccab68d392aa232eaab6c0db18e61154ab74c7398d631cc09d956caadf036cab78c6b1962012411481d7220155be2d1813b002631ccab6c0490452456c3e58113072603dc63e940318d9004e05687b30f9220cc0898007002644041e785f30bca2eca5c2c5a30b42332c2d283df0b4e09946c98cb71af631ec206813b01a655b435b8d83043211545c28d34aadb16842d283df1af60ab42d1926308b255b45d48c0508aa14d46c18d87084650d2ab6c5a10b4a0f7c6bd92630bce2eac603853508aa361c6c1953b82b213d6211853c88b3498c2d085a32a76310c6138bad189213d433a842f0a96115422c852caacf22ac43f52638b46498ca9d83cb177255562f08bb2a4c717b42f18bb10796303a925c66f0dbe2f943ae86f5032a09fc1804d19aaaa36bc2048dc699ab34649318d2a99971acc3044be58b4219bc36f875d0ace) (q (ReplayFast.packedGroup 6 0x2e4b3cc67108f9590638a964080df00fc038803d00de0d040b35353885e4d4c9955677a7fe0beab3ac03100a65912b39c02f07765912b38c1f703d559be1c6966d82da59ae16d92e0acd359a437b8556acd3156c2ab86e109e20bec0fb911aaccf51ec388839b2ccb17b49f9d3f321f9598e37f870318395986a3392e10401597e1248612a8f719dc32590fd0bda51eab2ec36704a649d49099210a433082c90c965b8bc64822b2cc3670e92239c88783750e3248443109304ac73239c3109638a4070ae490151db8cca111c8ed56578caa195c53154b5a96a1a72b2ad3ef21f9594e3fd88f2a60b4c148c85651802e1f8c0b1481f8bda207a2dac4270b69440e2c19102a71b1d0c9c6532d8c9a4cb204ac423012921ce09f8872aae31004ab840ab844602aa9b4c71126d155ae316956aa93715b4a4d529d8e864a723ccc6850f31530e38c94c2abc71934af1543f86ca50faadac0fd2b6951961249464a7fb1d149fe52d78e0e4b5ab22c68f2c8953b633b94ecac0f1074b03523b809e48eab27c13d286d553e068954e81530354054555181a25542aa4c40d2a914e8e2d093a2ac9b04e4090550f8cca543a67ac33119e9592e09d8114a297032c8a544ad880a12b2a34c13928d1592611681eea5c71c4c97152578cd2495ab14c71d2c5158960749624ab3f090cacf561588365852236c42508d9126e20d849aac071094b0140b5888602d2ab6c4212ad9567611e959ca7d7088c9f554858c965212a56c65f29594f5639293d4a7d308fc9f452cf8e2e4b3a9d0c64d2741236638b88d891a704cc46948d18e2e2342467c71f119d229e39d88a69e97038c7a54057808a015a655c4151955374606f8dd0a47b0e2c91e5647883e546aa2fc71d28bd4d1e3869346a51f105c94752a983c24aa2181c4150605453e01f914ea9870dfca619176ac8b1c74a7d56438bfe1e1aa57c387295d4cb699694ecabff0b7caff5223887e488c0b88360ac830cd439652578ace495ab1fc77d224558f690d88f30e9558ee0ee81db010158e6887834aa9ef1c340ff88b129ee097412c803105be046418056378882158c2ad5635ab321752b19c5730a9158c62a4962f89b61da2b16c6150c365082b15c7250bb958a62c2945ea4530914914562787b600a405d5625847e09fc1675623884a1ad4b10c2470c25587ea338216ac3b232c404830cab3f1084acf53e180fe01e413f93e9004e02ea001c7230bb5000602593e1000600043eb811eac37011c09c87a6a70f4e1c100561980fe01e416241f183be07c2953c0e3018e3d2c95356178b06149ab0ac5d307f9584e31884aaac23091499e8340ac1f199435e560d807220cc3d3800b0799582e31d8645095d5826315863b0511581e02080eb08de020401183daac0b0394063410d81d60432787c78d0f89027e1238f0e813b027c04e86468b9f03bc26f449b8b9e126c1fe56038d6a4892b00c46f2b3157fe16e8030859303c416455fd805e0802afdc3b31a8d57e607284d6abef1a3421e86630c8d57d632c842f08b548ee0a4923aabe71c7c92e53318e864cc2a4bc365292d57c616e82df239957be2b38468abdb4b848a095eb82e657a60b891a2abcf10ac22d55e58a6a1cbc36784f8abc70ae434e55e1882e0ff288bd40d01fa445aaefc67b054d57762cd86752381576e3339256abb3456438595d78c661d72aeac90123c9574e47788990b65574627585770aad02d605a95cf84ba028246dc25311b557362bf8776ab97058c3ee87c4ab9306940d9855aab8f10241d6848307cd50f6099943cab8b0f64acc83b50949570e3d89592ab83197c2de410d88de02ea085c10d021556fe04280cb014d56f603f853cab7709f432355b9890656329fdc089019a04d49fd856d285d56de20c8080aa9f0224aa755b58066036c09a80472b4356843c955b388a2564aad8c31d068156be4228062ab5b107423783d8a85b50b43c955ab88a2029aad4c69709a9569e22883d8915f044c45787c48523055c29e4287850e18cc14855a59fb2568e213853cab431f440905433a8c20faa88bd117023d21ce29d943310e5567e2dc860eab3b174c10d559b88420f729b3d3670f7d4e8e16c93a2ab330ecc20a83d8ab2f11bc26b559581ae11540535593810e029aac8c71f2b1f1604a8e558d88060f9aac5c2490101562631884aeab0f021406580c0ab0b197c35d558382b20d02ac0c3ad07cd0c4e18d83130df155fe1219136aafb1c843bb54538096514aabdc019003a0202abcc2f305d61be2a1dc7b1287555de03a957580f214f2ab9c42301de135aab8c04b075a4bd2ab7c2490c1d4f7e17682f50df1025623793de8127024c04a8646aadb16e41ed5551890e03027a1c4211e85553e24280c08f5300d43d45549875a171c1f455458846137aa9ec401075a0f9c1e6883110795476349877aa9b71bf43a4543f86ea093c3b152b98b024ae2251c3b707bd128625084a30c8d02ae055943927d550de07c8112815309ac054543180ea01f426e866309ad4f7601b8139008e104c9e7524b8446077c0f95153849209042de5121826650c2001c83f22b6000c1f34f0f81e244826b2c0390816456a6a3c41d286d33d665883971ae933a61cc83931a9533968a48218997332e46a583a11ac53306640858f190532e61ce839f1a8d32c61ce83931ac9) (ReplayFast.packedGroup 6 0x187c2ef949cacfb1e2438096c3165e2ca455c8b2b0a6a138c38a83350b3259f480c88d703da21a4b4c84fd05a20444b89c70b06015b0e29a97a92d865bd63808b63158a0f2c38a872f16b2235c2719712ad8714d425e96bb073e5b0cb7a8ac0ad87193c38087150e5e237433d96c2af530cd41ce96bb158948d6380886b112e1ccc39785df0d9e48d42dd522588e64d1c4fc81ff2dc25664210802f2c8a489496f97a7850e5e960ca8166ad7714d438084bd0b2e22344458899112e5ce49cac71527294b5e27192d6a4fb5e9456096bb158914b629687890e42004c385847305b2524c0c58301007e07dc1c5816b24fa4a6ab5dd6bb157d14b6bd1815b0f1214b40ad8473031a062cbd381672c220a1abd3c3350e2a1c040f681ff2f4a2cbc80c8b2aaf4b0cd438a97a509c62d64b768b54af4b1c0429a872f11ae46d44348fc509f20f2c5aa452d958a2ae455f864f1f8a12f415c867b0a595e8eb35878904b619bcbd1818d051e0a3411f818b0ea252bc99e834126955e8e2398788af430194018579f85b24b52bcec6310abd5e6e43584f8ae1f196c98d82b1049a5c3c47757998b3619fc21a88b2af2f04b4277810ea95349141e594a8af2b080c92d53a58b364e9288ad1150b795e4ebb184f8af231c9c920578f8bc62edab8ac1ff28c65c549ce578d8226005c3e5535586ee4d52b4ac5ff13f157a637382e1070a5a540be927d2bd15e2e393929caf134d54538578793f21accb91578582da4db2bc1c2b115695e06acc85baaeff443cbba577da3665dee31e86f8aef30ab414451b385ba46cabbbd5ff0df15dd631286d506955dce223855aaee31e2c3d7576f8cd211e2bb6c5ad079d5dae1bb8b04aed30b6c1b0576788221e9abb2c5df24895d8e2ef83c10b755bde0ad96f68f1b1e3442e5761a47a2fb2bafd21326355d7621588b293bf277c4f096f918495d6e34388b2ae6f50340a09736aeb3014402985dcaeaf53dc5dc575591da1d2aba9c7d30fbe0582ba8c2b115255d3e1f185ccadef138cb7b574d885e117aba5c1772cd522de10588b6ae93056cb35574783c20862ba2c9f916755d0e5aa88992e315d061c390dc92ab2554a7b8b54ae7f187c22f573d806a00e4280573b8bce1c4c396573995725c64560573788224d8ab9ac67b06e6093c3288819221e1fe48b088ab104609c4b4e93f10d3e1a741d183a7045a032cadf84110282491ab74d6e905495cce25a95e6ae6304440518196ae5f044427e572d86e6094c1a745c98e2617229adc37126b55cae00b87d6a94352849e146d989f221bc36c57298b3619fc459572789d61be2b92c67f23815c8e386934713f207fc9ce92d522a6108414380b722a15c86172803086a3056c1a8571f8a965c76313834eae3719e4b8657198796521244ec5ed11395c5e33695eeae2b0f0408885009e7b0e6c1d08f3cae2721a427c571180f6184a44ec6510b62227441c87fb117e09c4310869cae1f1fe413a570d896a1a6a44ac6790bda192c1e584b5290a225434d50e185b24d1c4fc96e525aa454c39290e0ae17177c39956ffadfe3f12b47c5d72d1e1772b84c6750bce5a6a8c4c2a52312172ab83c11d0a5d525612982b9292a0d2a3cac7ed0f295c162ef89f8ace30b74b3857038d1e1c742eb5701849622cab7fc73b10fa220c466921b2dfb18941a956fb883e0f62b7cd4f72dc95bde21a854aadaf10bcb6b56f58cf65b02b38c2592ce15bce3188645051d5bc61db96e0addf0af4a4b56ed8e020f2cb3e948329095bae34785d6add3080c2eb56e788a61a7ab6fd4632dbe16f2b72d34713f24e8cb71c3b72dbd5b869a389f92dbf10841ec539d8e1a4e727a4c39f07223d22b60c3cb2d8144ee331913a8b7f56642df56dd8e46496ab6dc42b08c15b6607480baadaf200c7e256d583120a3ab69c65d11655b460fb828ead9f228cb2d51ab8cf246aab66c33504165a7aa77c07700ea0d028d8d4ef23620d82b65c64506c143ce38690f2ad93318462585e318ad5b1e2f68c5aad5b0934328867b2d595b161b1863b0c8a1dec374855ead8722ac34f4fc589c63f12a43c899109a4aaa80cc64b290d3f16217854a9e5340647e2839f1e515b0632585ed290a225434e43b5876a0f7ab5fc24506815af620f83dcad771c1c32585ed09c60f2c21785af2946152aaebd5d706c15ae633d869ca1e719a42dd90f30b795ade0fc8030a93b52742dd56b5876a0f62558c2b105722ac2b59c05307f200c2b58c23b04315abe31c855ead5b179c90f56ab8bc2317ab54c5e7188d5a9e271854aad4b56642dd96a3883653e430885baad433f641c98f1cad3f1c4c33a85e70b964bbc396569d8ca209d2b4dd1a929665902b4cc73909c6232ab4bc5bd21c2170a879c1f921e55a56170838506c553b61bc94ecad27470445d56918bda192c44c87f91156521413a84550d455a3e20d8612ad1b0c3415291611019458e34486bd22c6496a7c4cf8904de3892a44c6db29114c9e12c9326a8f70ae4a3d568b8186129aa79c18129e55a263819687296659f2b43c5ed0ab15a1638c90c9221e46443109210ad071c4438c8af4ad030ab4360567f8ca61c0c2d8567d8bda59028d9c6f705be46cc2af55e38e221bf441288230f2e4324a0b87488ab319ecaf144f389e2446c2ac855b09e6113401844f189e2112c2ab567b8882))) (q (ReplayFast.packedGroup 6 0x1a7435083a90c3216342a24bd58bce5ed45d449f38e0217b432589f30e660cc417d92bf05f927ce46e88d7113221a42d884fd03da044418046c389c614d436184e30a6a1c04569837105a61c5419a939504a60ae446e88d711aa23848b091b521d25a64403882b2bbe229c311830f07524fec2a246c38e0217b432582b90cf61a7445f883924e116d636185b493bf107c1f045b58a5a16d429a87890e7e0dcc4f9872117aa16a44ef82c715265d441b2838b1fa12f56129873b184a166432a83cb185a48f45ea4c2d896610ac3438a7ba23a579a4f9c3730e022bfc1698715066a4e5446e88d711aa2264874880724d20c345498203041648946168c250d1e1c74bb285d68b6b14d443c87890b6a27cc1638373071648f453d836505623f424f9c5350e7e1c0433796f50e4221e41c5923d2f362f722dac53510f210bc3c4870113e65d14163901915ca291415883650cba1a4c12983730cce1c2439d8fd92f5a4ec41fd93012b4616d4b22955f02b2079c17e57ad9a922c44b5287130d023f5445990d311ba1ffc39585c70549406629a870106e20b4c38a833520325cae0ae815f2e555e6e21784e307964b5c27c856b10da1dec44c884d0c764aaaba2d22513e55cae271870106e20b4c38a939511ae23544349699100e5cf427e859d0b3e0c341878049246d4136b95812093e7138c29a873b0e0227cc584825307964b5c82684f90ada1a044368ae516222264bb293b093e714d4271870106e20b4c38a8335272a406446b88d502ba057c4349699100e5cf427e85990b3a167c18789f3246f1e3c0999236a09b10bc27185990caa0f2cbcd87aa8d87413436157139156223280ec4e12e5d1b0e296901d0a6a1c0416386c306ca0af429a84bd1fb252ce9a18fd68d8712f432796ad0d8622fc215889714ea4e5491e8a408d875ab4a5986c2adff1c242e1c6670b855bb616c82fcad3716143bd504d8a5a1e2439f87010cde14d480e969b209a5bb4b7ac70921c15bb625e864f2dda237491e8bd308561b0ab76c64f11565ab615c9744a09b14d438097190bda413444c86cf11ba1caab4dc52d203a1e2491284bd0a6a193c38082b90cf61a7cb6088bf15f6527644b9394a03b12f429a864f0e0210bcb8986c38e760dcc12982b90cf61a7c45e88c521d2434c3ce86cd2eea1b0c2cb501989c65bfa445c7c5022514b63c487010a5a5ce480e8b2f1652293429a84e320322ae4bd8888d111622ac43584f90782527433d91a8a93b177c2f692c71655406627185350e021c5419a872f11ae21a427e84f90782406459587090cce16ec2ef969aa0330cd438a9018a03b5ce43c48535203a2d64a4e923d167e21e6259856d10f1527629a8b5909c61c045628715066a5bd439787090cce48d446e88d710fa228c434910d09f215b41e08b3f0e3e170c2dd86932552177c9048b6b07f6177280ec5350a5a5ce43c4864f097a407452982bd293a2afcba288bf118a20e43ce97190b2e2d543848667246a0e5c163838b247a13547f1549d897a193c29a87010e2a0cd4b76872f16aa237446f88e1112e1c2433388ab0f3a20aca4e869f0b220e8c33a856b06de517c5ab501d897a14d429697390e7210bc43c856b0ada40741c5923d28be293c59e859b2d5949f691e8b3aa03b14b4b9c927d2f5a10bc39c84bd0c9e14d4bdc901c90f321e488657b9857a0b1c126867b0d3e22f446290d30f3a3524bd7c39d0b2d5eb651c833520395eae0ab95a2ad6f010401f85c2ad3719ecb4d52bf822207b427e92bf0b6159f62d0967ca0ab5adcb6f501d897a1e2433387090a6a48d4a4e901d29de454c1a0807d02b24152bd1c38926d95d1633d869eae870e24ac8573987125e12b98c3892c515c4e25e864f085e138c46e88d711be21348da88690f3a117c7e284fd0b2e028c0ad96bb822207540cb567da6620b6c276938d2dbe05cc0fc929aa8871c7c292504d8e02510a296c73f2f4614d4b3e87210a5a2cbc59484e32f624134b728b2aa09b17b432597ae8a5b59f4390873f2dca59f4bd185352f5a14b419882d907162052296d67d0f1214b4bd1853500261c0425e901d0e16524c270904d16aa510e1e592c12e31415626f9054a09b12f429a80130e16524c251923d09aa5eac82a904d0b22510c1e5856d2e8959f63c497a30a6a1c04b3e8b2f16522ae42718715066a1cbc46b886909fa40649128b2aa0330444380859920325a640f682d12e2559f63c497a3244a49f629a870124fa056cb3e8335158a2afcb9c8ac109c6226c1e5886f09f159f629a87012dea193c25e96bb03aa5cc446e967d2e855cc6399872f0bda1c54560567d885e138c46e88d7109a21a422f973109f94426884910ca03b407480d9343aa8a108c9a14f0187124372296c73f2f4614b4b3e87212dca3c02bdbc56d24e55ed61c59628af67177c9d84f019e022cbc5948b2b0a6a138c2f6864b2f5e5ec691e8b25097215b42c857af8e022234445889924e321ac44b85b109fa1ccc0f6811124e13c0629a8f012f5b2d8c5ac92d70ada48f459f4f018a6a12f41c5923d09aa3c04bd5c88d2f565d0a780c5970b2207541c9839f0ad63f8c0e780e3073a3c0481257ab89c622344448899236a5c64959856d167559f6bd18789244a59f2bd4c4f92d870f049a3549d897a193c425888b117e165c1cf869f0d46) (q (ReplayFast.packedGroup 6 0x1a1446d43d78cd21c342dd83d70b7a07e4879929b2bfe04640b4812b021d606694d843f303200c2b34c4410ac659a2bfdd7fb29b161ae12d82c4b0d3197c82ac70d20a9619eb169304b0cb094c8945863849a09ce1598272a717168c9c558618caa10a43d5585fa3164caabe8c7232fa1617633286baa25344a41a558238d12608ac2dc1ff2f4d61660ad88a6add7177c10196eab0af049c29e5855848a4542994c66d26515a668da84e30a96188cb4c584f8e46613ac29c3f7077d6146027804d0391613e2ff86890cbe53ec2df925aaf03197c2ff97808b7f4aa42df584d8a7a14aabcac5df0e465e52c25c3832f7560ae214982aa71713ac9c554c3849e530ac24c20b102e202c1865781af021762c23c6610e1258d2c22c7230af213ac29785250baa610e09395a2b047197cc115841884a135a996c677265960fe0ad855cb07b094cc105199a3324e1447d861d119960ee909834ab073456431993a8ada710acb6952d98e024b62c1bc16f2fe560d62bf94f0b04f04bc39386e10dc6609ac19c71123e960c63859398a70b1ce43b088fb270a23e2c17d2ef25c560b62d186091bcd5d8e44b886b0e02140cbb1872ab057056c2af582989625a02a10c3810d0a094ca105827b0222052c12c8cd10fa1512930c4fd24c21512ae8d4d10c725742c11c5ff0d756086343842b23815d6e21a975ab03f18ec146581d8ac653a2c0dc65f0b75505ea0b9170b0335acc1eb83be82eb05d4226855eb02f178c46c530da7624c34a6558158cca0a32c09c67d0b994cfe8da8797267e5a9ac08c5292a7e14babe4c70d2f920bfac07c4412ba159ee2b1967ab01b0da49e5580b8e425b2ac04c17725c1601e39384eb025e15e4294572185c65c82a66c1b7299960160b797e2b0070ed4251855eb00353640b797faa1cf0dd4873539f8caa4e7abffc64508961134ab28030affb159423957fb8c725fcabfcc71f0df15fdea1f87f28eab19843be8754afc715e487f48c3a426230ab5bc65d2fc54156b5b9054afeb107425257d7a1d25dd486956cb8eee5f5c3bd537b849a0ac49bd51d583025b2c8ea57f389d65fc62bb855eafdf05dcbb4864523a95fb638897ceafd705dc87657e98af213ac3a08529036e5df48d057e7807e00f418057e58aca43babf1c6830856508abf0c70b29215f7e1e5904eafbb1c2c2b291faa5d7477497557db8562525abecc80b112e0c3c9ca811d2999534638f94d0afaf1a2c3c4539f86620f2c380883910d64e7c92281ed0e52059c0888502afab0c3c08e8528afa70fec391869129f55f461fd94faaf9f0decbdd57cda5a61d92b1ac6892c695c06391938ca37f166c340820b237d47ee3ac91fb0eb94aae42688990b321954b8092aaa35f46bc88657158cd65c52be5c5ff27615f260fe81f9043158d62ff96350b755f1e440910caf8b0d9c83057c382da4b82be0c20b0b995efe2b99272a70b23348da9384af7b1a3426486bcacb358b4b2c518f8ca2463a22cc45911a95eee3429190af731c9492d57b184960d3abd6c4db255952de40b88fb296d5e6e2f192e325de2362bb2c1d1039a025c0635745a0ba414427b8e90ae6b196c1b59304ae4b1084a8d56f98dc214ba672c28f03c23392b7acdd103955bb62cd84352e495b160bb936cad7315fc912544980f25122ae6c72107165732b1bc5850eed569633685670eb542fe0bb90bea9b315dc8f754158e420e2c92e54078afe0e240c096c4a7f717fc35e535b8e3e16148eb535582ee0e1c9b653358afe4c060b79636a5d70dac9aa52c58e02501c9ca52bf899210f423c5271899210f498e522385b6096caf688b103ee488a912c38b0c15487e20e83e0a23b4b9c9ca50e1871616143054b87866a0dc45c39394974315b496297b6970f238441583a4915f03dc09988ae93e727cc9ad4a65ad6653ea530c331246927ce99a939493074b142a3452d8f125c5c296498181ee22ba361c4b90ada5364bdb45b5a5ba5eda296c7890e0214b42da86c3174214d4271898117561c24333898315ae48f45c397b710fa21ac91a84fd06620444b7649838a6a138c380837105a60cd449392350c4a205cb958352930314d427187010b32249c56b838b247a2e1cbdb887d10d6225c27e811113020cc438596ec93034b8cb148bb0924f1cec1698715282a4e52361c52d0f121b0c4938a610e42199c384898113061cfcb7c93a314d213844f94a6195a25bbc9128a64924f14b43c486c3173a249c5688b9d0c9617b429a87010e160b645308c2d917e2f52530c839112e16c49758732924f192c2f685350e0244749ca46c38f121b0c49386670e12138c39f90e114d227ce3908535058e27cc5308365057a56947ef4a6985b2046c19f82fc94c30b1c1b982b9071648f426a8a6109723f8a4f9c7010bbe179c2dd85bd078256640f684f910da1fe44948a6904a60ae41b2865104e124a634785d4924f14d43c486c30cce1c242718701244a1cec163837304a60ae433d89f3185a0cd4494892714760d943288fd11a925cd43b8921f266e150c7ee49f38bbe179c2dd85bd2b3207e4b228ad52dde29a2361c6c313e61e2288ec8dd203322ac5eac2b92d7127ce39084e30a6a1c0438582d913e60dcc12982b90cf62f54616833105fa044427e886d22c20a94101838b064d30b639988dd11ae238445591b51056) (ReplayFast.packedGroup 6 0x5d41048c1b2dde2a3ac4ac65530896126169984924d962363919846b0e7108c26b49298e3a24a2c2cc4c90949612e258847ab01f079410f45578a6a1c044658556afbb5f7499545618ac2603ac22c3cb2bcd60062f192d929064962bffc69130895f762f195ee94f710ac53d55e78966579abc9c6310eb9249e33a85e7124d5caec4a89f8ae2322242c856fda42649b2b4cc6750d355a563fe88d490ab10ac42a5631811250baaf7d2e724b1224699588912cb54bbe9779258a99f02e414351ab8cce1c248ccc5350e0221ac44b84f0924f533c92c489fa3ce5eda403c8210f9e044a2abc89f11ae219c278d79324b1095e09985b682eb0cd41b882d30e2a626c46a8807061e04742ab82570e3e15dc275852f0a52106429e807502ae15dc27581750cd2031c0b781ca84af155c38f833506e20b4c38a989b11aa201c187811d11ae43a446e889904ae0d941b391990a6a46ac2788701152e57bc49384e10b0a60442978529083214f40ab811b02ce07b40ff8c2927922e9405c9859032d57be2cc859b18525a5461851ab89e2155c5c3c77d29c5155e2788371066a082438a82d33136466412b88d506ce0d94403830f061a04741018557146a28dc61f8ab72ce21994275857902de46848d997ff0232043a334c16f21d916de07b85b68aaf155c27886610ab71594234455789e21984169871506e20cd4c4d88d5100e0c3c08e830d11be1e7446b886911ba226412b8365233214d438082090e762a64af78ba70ab61384272855709662f6c2c186688aaf2a642cb953103ae1f643e987ed0f8e4fac08993c90aae140a334cd65041630ca2adc4f90cd2155e1e09347185513c62ab855b09e21e2429a989b2332095c46f879d30020d9c3c48bd9186e12e41028a938ad616424f9c253069513c62ad8557041227cc29a989b04ae237446f836706ca22ac3ce8c6517ee2adc25c85910ad613c42b1859717860e7c44ac64f235513c651b8a3509e213cc12c81f711622f0cb70889518a527ce2ad82092332095c1b38c3e8ab7155c10491990a6a626c12b88df06ca1e742ad89f3152615943ac4a93952608142b58591097261ec53a4a93b0f62a4a4f9c2092332095c4f9856504ae082419a83710aae4664c4d89f306ca156c169871511aa201c1868203061e04742bb95db09e213ac38f95d10a5214bc3b7841907fa14f4b8885d693e70d94296855b8f0e5f744f945578aae1e2495c833506e20b4c38a989b11aa201c186820311ba22ac12b836506ce46642ab8209187e319455b96710ab6158c5e1864f097a5ab22adca37146a15f4279455786e2082438a82d33136235c87492692332155c2ad8565257227cec3d8a988ab70b4c38a83713136235c2ab85650a5a1e1a12bd19905a61c541b8833531362354403830f11ae43a429a8701170e27cc1a5813504ae50ba2abc75921d21c0439d87870a5a111c2bd85570ab613840ad96fd11954666c4d88d70a6a0cd4380871505a65cacb4c4d658e4661ca4e5c56f186d26e6a41987c84131c54104984a921715bc6004885a4a245c2104c8fb112e626c4e58885265223ec405837f05a61c5419a88f921d249a41049889236a225c3af91fb0aca2a0c4858a6330ea15bc21785490d9213a4273815f040d221638589ca8413272c33788f9236a23ec405837f0ebe1c5416997fd275257bc3c382090d921bfc3808335061e04744428b9130ea2fe2442c8fb112e27e49a396e10bbe1accacc8023076e1cc4b9185310dd614aa104c8fb112e626c47d889713965ff4239875f0cde4ea43c38715311a23f4af78335272a59042ef880b06fe0b4c1868203314208a4187813908261a5c132988911fe1e7447c90e911321cec2b791992c62139c274815f02421f643e987d70fda22149f5820925c63594b6e8b92841308a44dc8208b1432fe497196dd17f562364fc85df0d661cb4b2cc33130b5359632a85b31aca0764c464209841217da4e5c9cb06ce5962c4fc259042d62461d983dab09f139c10349cb86fe0b4c4e586ff11f6225c40588fd11461c5419a989b28f6590418698852f2a30624e5c2d306fe23ec47c90e9112e627493488fb112e202c47e88ab0e2a0c14c4d8a8d1396273c19a94f713f20c34b7085df041600bcc48984f1825627638a8c0b066a436638090d8b13714d43809394b1331a3425458978da64acac4ac5df24b1624e25e864f0d3d62465cc948f18315b4e34196d2b11f12e45dd50f78ae243daa64c4b32991623625f8594a7f71a249fd54c58bbe5312a0bc8d711aa1e5c8649416a7231a349c8588b8ade4e3a3cac0370f2a492ac44c049008e0c42baec6592eb9621e2cc865529956216b2d8c12841308243c754cb8e761a1412988b28eb31c2c3ac504d8b06532a103c715061a0c3c397820702724132c40c2d30e766202c41d0c930fd62062b784e32331531e37f94c6970712e425e8b82b0ff15c48f1586f8d0615c435757adb0de15ccbd6563186a618843139630af031a24bc0587d8dfe19542d8587b8cde4ea2c22c3fb308961e608e9877866a0c3ab2cc7150dfa5962c3ac56f256543962b890e4b0e70fec29758718ae212e42c8586f8d0615cc3b4419982a60662b2cc2d306fe5962c36c6310c721aea140c2790502191a879c6890bb1236e30087230d121b661fa85d48cd316641e586d88b77))))) (q (q (q (ReplayFast.packedGroup 6 0x437e2f385e1189d41ce5ae8b5116ce4b5c59945fbaa3217ea7cad10d29464f22768c7050a6a1c4498b4b718ac643ba5b6c2b911292dae8ca93b90eca2204367987496c303b41674b57a33a5ab259ec4252b152cb63748ac382de4fda52bc4b90c9a1644474917092c30e2cc05495f871655f24aec797265520163888760818712445b7880501862dc2402c5851009030e5b680c3318615c4388876111f246d44ae95d116ad2576248911916dd12462488b6c896f15e4c0e449189222dc40618571318625844ae87110dfa1d8447d88f911fe225c3cb879d169614d435792590e5e1644c38932b01b608d40a084b7261112464af8b2d018612443458b6d21c22b0c19a8715266a2d5c2b692db1695258e38a833511da239c405889723ce4e5495685310dae5f524afc95f16e212443458b6d21c24d7cc608ac292bf030cc61857116da1c4498c935e900b1c7ca8184908b831074a3640c3967a030c3348b56887715bc98940c39696138c0618ac3167a160cc61843b087a17045b8871f0922540c264866316de2db429a989b258a235c1e0879708f222e405c8a568b832b0c3af83790ade07445b7838d0ace41ca21dcb4b165a030c5618b3d0b06630c21d8b7109222db4c4d88970e3e540c47692f716dd10ee38c820f8ade46ba061cb3d318648f45b880c306de083c5968b4b0cd22d5c2b792d323c9083e59e923d16e2030c1b7812f060a160cc61820f21de2d5c2b791e511f246d45a584e30a8e3b442a280fd08765d4c092420f967a2d2c93f923d16e2030c1b798c303a2158c5ab41d18ade479496688f8818704bc2c1895f12c6030c40291d307ee0b9417181d0818704bc393858312be258c061823b041e205437b82e50a5e0fdc0e8c031018a05ac0e940c3a47a2dc409787270b06630c10c82e303c22dac8b685270a5e2d5c37084e11696030c0ea8b6d0ade1aba061c727025e0b8c19481590a622d5c91e8b710b06257c4b181d10186020400d841f0b822db45b0856f25ae437c7ca8b2d24ff159c5b74b6b8e4e04bc194896312be160c1f98b6b03a2030c19f808096d71c9c097832902aa62ea350c1570102106421184a68ac34324be744918e3e1614350951d167a2dac2b08b2d09aa193c21585850e3e547459e84b90ef618e4c6196ad11761244c1b8b568923214c39c856d20da370c248829d238115862b0864b0c9a2d8492b8b6e8ac3161438f951d167a158493f8b6e8ac312e42b08b572d5a22f48da95d1af6e2d2a93fc5850e3e547459e98cd11ce479c5a597b716ae158cae846a18b0a630c1c58ac3317a06ecc628b2d16d60ae45b58b6d040a1dbc3c498bf24fe1a842f6925716c149fe25884b924fe2cf2c62cb6b05726312c5fd8bf117d62f65b582b907160dbc2c2873f3186257c4b182050ede631c59698bd16de1934c648b573196633c47788ed22c222ac43596ad096212e459e84ab094a02f406281c1035e577c125824d14ae19c425085a10dea1bcc68891a316c214c408787031696044427184fcb19f1934c66d46f1695632e3268429087a2cf42b684b90d3e22f48da87970a8a1b248b858c988825fcac5ecb6b05722b0c2b08b6d16ae632446b98bcb19321a45a583350e02138c29a989b09fa2384088882b075207542b3819ab18f2dac15c838b1586630cc62c64f097a1a7c45f8897317a2db2c61d8c30cf62daac61c6730c2a1a145b885850e3e4384a818b6d15862dbc37e9171318323b4c5fc897317b626c5a558bb83ba0202c5cc6bd0d8219843c158b7847262d60f28216a467088c91958b3883e010402680e3245162c67a88f6709ee39fac57c399204d62ae28884a6b113198cc1ac7830d755f4627184f8ae7f23b444b989aa17f10f4264847691cb23942b290bea92b005c3f18160a3ef132434691f6a6e75cfc34d53078bbe491eb3f9251265522364468590a22b491cab1491f8cbe608c2ff9114840f081c37e8745060a0d0c1c6820905a605d438a8371066a0d9cbaf98a13156202441288d731120c3c18683a50746590409a80d9044a177c20993730d2e525448f87a52cba6124983549593f25252bcac0f70f515256b2e8c0ca6e71e048254207840e1bfc19a837104120b4c0ba8715181a60d49b997db151d081e19a837104120b4c0ba8715040e525493698491836205c60a880b112e0c34bca9640840f08240ba825318421cf44ea89d313a20cd41b882d30e761c5418283652e2e2a3c5cd80132ffa60d43858c0326e630342cc92190caa5f4460a84e109d2139c34487230df20b7416f97d314ca2f4404198212eb623544068206a6e727e42ef85ff26e63052be8c20902ea094c19a837105a61cec38a83050b32486432a88b52c3a3054bad82030d122f44b3897d0b1430d9cc50575faebe49a2c56c42f116560d6104817518421e1cc1a58ab8dfa4e5446b98a1a1d21e5c908861b0e9160d6c3d98a0b05b1684c1656ed8e725bb2c09c38930695f8639e97e0aedb1034bb6513b8e8244eaa3dc37b28f54fee32f93faa7171d049c553c98e0e4f22bc9c717302558de38f9636a57f198c95f55e98c7e57a2922c7072489598e383966291cb15940bb83610dc65e4c47258a9a26e020402684a6b14f012496451ad8e8646b2a45c6ff291562962ef85e30baa317ac51c0770c2526e62f189b925c5520ea4192e2b143) (q (ReplayFast.packedGroup 6 0x3ec40389db0ee927c607d88070d5e02343ba868f0e1a27d44f849db8e6a05d41b38afb15c61d2c129868711de239c887972d2eea056cbae98c925a503ee4038535011a1dd4347870d0dc2256407d8ba1244a1d1c59d817515c51d1e9d8904d3086359207dc775011a256440385350d5e1a3c38686fb01f64eac3a392cd11ae48941b3939515811d1e046868f0d5e0d9c78740fb8df61abc29a87470eea02344ac931f0d1e1c2c3c4869701f63c3a3a3c8e723ce1d1a4acc5850ee9201eb9c87748e8f138c96687470a8e44342a2888911da10e42c8886b09f213f420480f90276201c1e747758e1a25643ba86fb0d5e2c3cc4d88d70f2e4c6cb378aa293b34aa40fd968e92b31dd4357870d0e161e0c1c28b6906ce25640ad972d243623cc9d549598d5e0d9c129870d0eea0dbc39a86fb0dc2256432c92f72252239c36a982117c64fdc615842f238219ec07d49598d5e1c343ba836f0df61b845d789590aba30aa4accbaf06ce094c271874b11de239c47987f923ce443c415971f0696057c16a89591546196cb8791df056209c406983a3045a07cca1c80a692b30d9c3a588e723ce23bc8b082530172388c07d97b70572452caef48c3918660323bad7850e1a2da4357870b0ee70dcc3c19316811b0234357870d0e161bec37185350f06308c3ba8773140631344ac8b6913b24c6cbe18aa293b302343b9870d0df61abc38587831846280c29a8775189a25645b488ed112e4e548f68b0e92b314d43ba871304a603ec1b98367275623b447388f111e621ac44b910f0f3a20ac92c872f069e0d2c2ef85eb0bd20ce407f86d709fa4d5c2cb9829074d1dce38686af011a308c34087130df61dcc96e871308761a0429a895912b62d541bd97cf249a505cb9a88f916561cbc52a879706624eac1ce96690ad63b423b9c70d0d5e02346118713087614d437d97cf11f623e444b87970e5e4bdca3793ab26361924937877313b627645ce8a91073a488cc37868d17a549be37186e124dd308e37d86e3188e1c44342837b08764b74b9a8c230186602454d528b87361a7293ec0350072140a937d8092676299a90ac3f70a5d27fe15691868ee7308c3ba8c24811b1abc386870b0df61b6c3b987890d2e1a2c29a926f01f627fc0eb8f0f259a02343ff88d728de4eac9ca861b0c2a0e4c1ce839f0e5e0a94389820301864a2c5834f0f83ae076427185350d5e1c3438586fb0db615ac2b696cb24fa0dbcc4d88dd11ae45844348797267e13f4a3793ab01f2186c30a839f02263c3c15349ff8a6a1e243459215174215acb65836f23be49f4c4d833511ba235c46f88e111461e5c3ce882b25ee165c1d489ff09620ab435e85df2412475c061527da3ae49f456040fb89c614d439a837304a60d9c07d93ab11de23b447388f310d6225c887882b2e7a13f427c977506960d3c07c86d10a864964397840d066e0ce408987cb10c620d42fb8681116619641e7800b22b6076415b83a6a4df1dcc29a86af0e161e24345870d0df61b84937837304a60d9c9d588ed11ce23c4479886b112e443c3ce882b06960d3c36b86d105ae056cb9e84fd09f24964397840d0bbe0cdc19c935723be164c2cb83a70ad612c4156960f0d7a5e74548526fa4de27c29bec6e30dc205dc1b086450abd49be38587730f121a2c357870d0db627d492ec57f23ad27d6b5c933515822cacc4d92e725ed27c6386973916a91dce357870d0df61b6c937877313ea27c492e937d07122d529bec68b29b127d629a8775040a15fc61149f1984a27d44f8981316c51dce93785350d5e1c3437d86e10db60dcc1298367275623b447388f111e621ac44b910f0f3a20ac1a5834f0dae1b4416b815b2e7a13f427c92590e5e04f411a840d26ae164c1d3856b05721dcc8f986390abe30929abc1d902261f143e587dd22b600140b1526f8a6a1abc38686fb0db649bc9be935706e603ea9bec56b0ada08148c28bdca6af14d4357870d0df64b3490a88d703ae4e54046946f0c9a2c245b1838b26ad49be29a86fb0db61a2c92e91f306de15ac96692151112235c0eb8591096203ec046946f275619241ce970b0d71023627188ed11ce21ac8f384fd0a8e433c07c8113011a0ebe93787c481f74b344448591242a075c9a084e304a60d9c9d588ed11ce21ac8f3910f09fa13e4867834b01f6044c20483af0f9620d41e7531786ce412a96ec37506ce4644910d18b275527fe331866514cd27f60ba80c28eeb1c4c32685e729ad1abe386870b0d5e314c6278c0b0a6a1b6c4ff89fd189e48843ba925d188a1a4c625860917c20ae42f384b9216642ac80b842326f927fe386870b0d5e314c3c4868b189e302c4fe870d0e16313c60586af18a61b6c3bd857f0b0e27fc6148be1161a5edc96e989c93ff1c3438586af21c2314a4fec38b07124c5a357c70d0e16313c60585350df61b8c36d87112f9e23f447d88a3112e4964c4e872f0bbe2c3419886af0ae215bc5f08c29276204bc8b68c4506560f8c10197928d5f1c343858c4f0df6302c29a87112f9e23ec44b872f0672496411a989d161a23fc3ce886b0d0a27f44ff86af0b2207641ce84110f4647b43e38b6728421b5c16b811309f94c6634185730ec14c5e586817516cd4c26198832aa5a72cac0ba8ad2a4ff301c60b85e3181d207e40f9538a33b23bc2acc8ab0ab1) (ReplayFast.packedGroup 6 0x205c451880b0b9a0c441f197068bdf1cdc169911f22ed0dfe4fa85ef011a1c2c1bf8c1d182e2ffc33b88c50d361c5c60897ff0ca627dc4ae88bc8d3702343858c1d096b617c8c8437f8efe27d4462869b17ae17bc046837f0ca612d42b586fb0dc2472c3a38c2e8eff12d42b586e1303a1a6c3bf866917d91dfe04685ef0ebe1c2c3bf84b50d3615ac386904d171213541e584bd210205bcc01504d8dc2111c0b7855e8d3717bc2b884b486ff12d4046870b18c2192c4fa8c3b0ad617bc370857117e64fdcbff92eb0302316c5bc869b11fa471c1b7837f304e2c7a34dc6770dc21b6c45188ab11a21a6c1f184b10a5e06d425344b58bde0234385904d2406441c98b8bbf096a4a845f95317a4064c3637084b6a54317bc3af870b0efe023438697ff25d615d430490baa20f0234826864b28de17bc8268677220d480e2f7904d0cee023432589f50e1630eca37910791ce43248f288c586f617ba429c367018512d633b864b0e6e16641e584b52e6629ec423884f10a62314149504d811a1c2c630865313ea30d42f786e30dc21b6ca3788e7219241345f6868323c61d841b78719163220540978579302141362f7875f0e163184046865328de239c8649207154a27d4bff8c3493eb17bc3af808d0e1a1b8436d92030ca6413460b843b23721c6438b8bed163227d4552504d8bde15bc88385ef24060234329870d0dc21b6c99591b911ce2f3486491f5240e5a0c60889f58d224ec41fd93d513ea109c8265107a40617bc33b92cd11f2441a901c5ef0e6e02342cc870b183a318432586770ade480c5f9843509725edc43f885911560a4c45952038bde1c2c2b78c610cee4a8462d920711fa22ac90153098e326202950c6910bde1c2c2b78c61011a192c60e84e30db6318433b92a106f6479447e88f922c222ac8da8bd50a8a177c31396e8a40702343259202a5d7177c2f093b118b54b4e62a97b3248949be33b91e4a4471e2495c5213adee59aa8c2c6e1267528c627194de945f15dcc0e49bb8bc25a622f7c9bb18c61c2c633808d146228bc2f7918516f517be15c867b0e6a192c2cc836706e6094c93a88ef11ce23cc8b088ab1166443c415918727e25ab45ea972d07460e9c11480d1090217bca06814126c546164dd870b18ce1e043718c6305725f0c55a82c706d63f82894d23d29ba2bd4b2e8b4e97bf1cd42cc975b11de4caa4ddc08d0e161bec36d878913762f7c5018bed182e31842b68c0589c6194ca6f46af89c61aba5efc5872309280e2c2820493ef2f3425c96ac93771e244fb89bb143a287c61a98132b9a2dccb2e8b189377194c99588ef115626ec10296ad0b0e12e45eb49f78f12318461d89bb8afe0812357c56d29bd03ee894877a811b1abc386808d180a2a7c1b5865b01f6239c88788ef13ee31444dd8b0b18121cd436d824d1406309c2718bdf16ca526c9114bdf86e65dd4bad923d17bd280e386808d180a2a7c12686af06d603ec473910f13ee31444dd8b0b0dc24d545b283732e5a5dd40ad8a02980b03ec473808d0e1a27dc4dd8b0b18121abc3708c512e822d941b3910f23ce314412983732e5a5dd40ad8a03184e48f4bdb8bde94071cd42ae8bad0cb260845ef857b140503ee046870d13ee31444dd8b0b0d5e1bec98d80fb153e0d9cba08b6493ef1c3404689f716ca26ec8f68b0a93ef1c3404683750d5e0d9c604868504a61d8c60249bb8e1a023435789bb13ee0dacb368a9e93ef023438686db0d5e30244dd921301f6239c8f388ef115649bc34589f713f6604ca6e91d7184e2f7c2b59272a4df312432696ad0972488ea6e8bdea4271c340468c090d5e31445e38c0591ce4eaa5e3d0c923a126ee386808d0d5e2d941b396fd01f71c340468c0927561aba046c6af0e1a1bec36d808d01f62bbc38a833506ee26ec6068bc716920b4cc5083673092202446b8c05061a5bacb204bc78e1a023437d86af01f62bbc19a91df178e2a128efd2eb26352f1e386808d13763c0460649bb811a1c3407d8aef06ee1abc38a86fb0dc608243428b492e6a5f0c54240fb8e1a02345e38b4901f65ce460640fb86f60234386871113762fe407d86af0df6622a4ddc08d0e1a2f1c5a489bd1376604c606837b011a1c3435786fb0dc61c44342973530122a125e3c0fb011a1c3435786fb178e3034787c38106ce502a5e3c08d0e1a094c07d86af0df63c3c5fc923d07162f1c8b888e72dda58a46024f0f9e1e056c37096b90afe5aba894c16f2d5d3c3e35780fb18470d9cb96921329b503ee386808d0d5e1bec37080fb11ce308c4ac8b4898471c3404686af0cb62a14324c38521b903ee32d8a85219203ec5a497412fda303207dd10f0cb22e443268c070c2a186c1b983672e5a1d8c606868b307e2fe4887861b06961b5c8f386190a8a15ac912408d8d5e03ec34287111846464447c879728de1934324861b27561bec98d88ff0f3a23f48b08535282e1cbc92c843b011a0d9c2ef870d0db63c3c8b184b12f5d3c3e54e8b632e963092611c37b01f52e7637d86e12619280e223855e93eb17742ea94fb0426184a4f8c2032611276e20d82430c2525661b3874a81f7256407d48078c9a51ba3bad3b10d624e2207dc08d0eea517c1b780fb0d5e1a3c38686fb0dc248944f8817506ce2bec3a588e7100e443c9fb815b2e59201e35786fb0e1a))) (q (ReplayFast.packedGroup 6 0x1c2c3718c1f04ea2ad446188ef11ce21348f3837f17ea6114bdb8bc1187a1e0cc0485632f8a2dea1bfc8c311de22641bf833b04ea2ad405a808d0ca61c2c37d86df0dba3a04afb878309921a3433286b924f6177c13d88110b5d3a0619d80b5183e023437d86e1178217345618c3c91870cec05a8c1f011a1576329946e84eb02d419d8c1f011a194ca37837f06763a045e08c1f011a02d4329870b0dbe1b7447788e70ff2479c46183c10aba30f4bdb8bf52bee4afc12580a3220e09d4156878324f5441e1b580b48abb157446183c111ce479c1bf833b1d022f04883816f1879441e0ad8663183e5edcb538bf50852132495f818d08ed157619d8e8117821b842ae48c386761bec60f80b511de226404686530b5e177c473910f23ce3a045e0837f0e161e0c8fb8bf52f6e30f422091a1030215e40ad8b7b24d2230c590836f304d3a0605a833b183e023432986fb0dc222e42e688ef187a2134c228ac317e929ee214855e945735941fd938927aa04b48e64a29a19e22049dc4a27a3da2b9a4fbd1ed23a22c024fac6652cd645040ad84292d4d1dfe8f287650c424f9a19dc33b06fe1da634590e0867702d43b4833b011a1b843bf89f52cba2b0c57349f5811a02d419d87690efe1b841b3927511ce443c47786530e6a166434382532e5a22cc0ad84292fe11dfeb2e8b008ed30cec37087690efe2d045618b5a8eff0cec36d877f29ba2f5a3bfc6db06fe1a2c92e47698ed20cec04680b50ca64cac477884d308a5ce45ad933516611da619d837f0d161b6c5ff925d169d0cee04680b50ca61cd42cc833b086a1da43bf8b4f0ada4cac47788e722fa479c54597490a911dfe19d80b5011a194c37d86ae8ed30cec05a808d0ca61cd42cc86fb06ce1d2447785fb84a65d6a2e6d32b11da21ac477884d09c60f2c9a095f50b1213e219dc33b016a023436d9129016a023436d833b265623bcac7836f247a161c1bf868b0e1a1b842e6874722c2194c39a859904a659745898681116610a421785fb15b232acc2c45fb84a6597456c8b1325024afc34080bd0172485c52345cd89c602d404686db06764cac476886b11de228c91e94dd0b0e563c1bf86fb0dc22b1c3a380c30d021c6c10585cd07c6510c2978531038213e494083cb16610cee05a837f0d16023419d973916810ceeb2e90e115cd02d6385833b18ce17ec385837f0676319c3bf870b0dc202d461d8ac317e61c2c19d8c6704a61cec60e808d0d0e05bc2cc98c9177e1a6e1e5865513ed02d6385833b18ce161438586fb011a166460e873b05a6138c3b486e1016a5edc5f9874718b61a0438d820b26e21a6cb0e880124da0e6c8c340b58e160dfc19d8c670db61a2c3bd86fb011a307439d82d309c628a4370887f10fa220c8f3886b26e2486c4438c5b114e49a43a3815b15662fcc33284350d0e15b49558bbf0172257429885292886070409580b526925aca4aec4e309fa5aec2c9477f8d16438458f47698e160cec63383730bf75ce45bc433b8e160cec1c18381163e47b45bc433b8e16289c61d856f0e16289c61d808d183a1dfc342833b16f2257436f8bf306fe1a3451585990e6e27d42fd8e8114f647b48b08b1f11fa1c643b44e818e160cec5bc808d183a1dfc3428a27187625742c18bf294f72acc892928093eb59ac8e1815b13e928ae32a8657177e470c559495d89c61cdc2cc8573086a28ac45986571566096cb35917b02b6257458f4a2b8ae623f43b4871923da2c7a513c5fb0e160cec8c28b7890230f0495f433b8e160cec58f85fb0e16307437d86e10b764c240ad855d18750cee38586850ebe30741bf808d0df61b8419d8365156617ec3c1881109922fcc2b891e311f246d4bdb84b71875204605c8665098630ec27187670ade23f447c8899236a5efc2a28bf30c321a3495f94c50d7117ee046870b177e195460e83cb0efe28ac513837f0d2e166437d86e114f630ec2b785fa86771c2c3af8783220e0ab474083050e161a143bf8c1d1456289c8119427074e05040ec833b05ee3a444c0812f24050cee81181671f0e046c116833b1022456c1ff85330a7a4172883ce81220e0c143859177252a06940d581af0366480c8118fe11dd6397c8318137056e15c488b51778e161d7c3c14e81a20e0c6418b8331060a1a143bf9177244e3a041589528a44f1c2c901c75f0f063b028bbc70b220e0c6418b86db0dc21b7c36e957905ea0c143af8c1d06ca1e0c7408ead1cea3abc11181df27d61f943f587ef0f9608348e388f921d2480c089853703ae3b3c8bb8eaaa40703e416b92269d031b6c37086df0dba55e417a870b0ebe30743c18e810a6e04cc0eb8e991cfe45dea9f81b30a5d3a064c08e811d064fac3f287d10245441e182870b0ebe1b8c36d812f06520bd43c18e93115e3b0a826c57323c529ee5df873715862fcc34189f7896629ea4fad6d7177d17ee21784e30caa0f2c39b85991f2a443496b887f10fa226442688b310d64914230845b0cfa1404117841101ae04fc2fd477f8e161dfc1268ab292bb153438c962e918b0f2ca5093c88eff1c2c4ae8b1f0e32094c5bc966b02b643741b7837f0cca30743bf8c3b09c6189c310824b0e6e023436f86dd0a965eb4462887e92bb1c2c129864916f123169558bf32bee2efa3bfc70b04a62de4371824b261d1a6e37086db1032) (q (ReplayFast.packedGroup 6 0xcec07f856b0e161b8c93b89a7135653cc5a152a19216023405a833b01fe15ac38586e106ea41cc9458ac3011a02d4485837520e6082432a833b01fe15ac38887370b321c2c37089a713562fa4574916d07f21a14be7825311fa22cc44c8429248a157c2ef911b042a5b72945cbef0e8e315a913c711244d41ce83991c691a3178c46852778dc22b0c19d4ec58796140c844813d0a2616dc762525d91f6225c92c479b81fe15ac05a808d0bc61c4437d86e10db61e6a929cae104122ce2928cb5d13ff0824581433b867627fc04686530df63c3a920c36706ea4c12913d655298d27fe07f856f13fd482e2f194ba93ff1c2c9058ba506760dd405a87110ebe023436d868528f65f3c61b88fd11f6458444b92270bbe178c4ff8c30a44f02d448587110df6494a4ffc68924b6622410189fea4170cec05a870b121603fc2b58711011a166432a97cf11fa23ec44c94cb112e4b642158c31173a2f62901c3792aa659028e5c571167145de33b871111de23b447388ab112e432434e872d072a43f2894d7190923494497b433b8922242c07f856b016a1c44046870b0dc215bc894855d250a5f3c461833b11fa30c4b678b028923242c07f80b50e22023438586e10ae215bc59c8b5d11865f7424844b58e2212d2860c5ed2e19242e05a8711011a430407f857112161c2c3708ac3179d242e07f870b06fe242a894c7112187158447350c1b0be5f3a3cdd3f5238e0f8c47d8525112e4c2a324c68d09491536455928a81ff45dc07f44e58be608b4b3f43238f2e51ba07fc0b50df60c8c89480ff064602d4388808d0e161becbe788fb112e13943248b1489cb02d438897cf11f6225c38580ff011a51ec58d832309ca1d7c37d86df0db61a2429a872b0bbe4ec492d988915d262dc89d84db160503fe05a87110a9a0dd49df88fb112e21ac47e91610646023437d86e30db604bc29a872b0e5e17c42f9833106720cac342820301fd0ade220911b234103fe1ba90c1230e011415b839b2186508407f80890dae0b543cd8035007213fa3cdd15b0f461f2c3c783c5022613fa324c5e324a5153619180b50e22023437d854d23da030c2f1920711f6225c929454da3da02d4388837b277e23ec44b88fd22c20c8c272875f011a1c2c37d86df0db61a14a3d8b750d1214d439585df0bae62249d88203055a2d0c152824b2276136c5ae4323816a1c44be784e52396198c05a87110ebe023438586df0dba1b6c47e88fb11f2458440591b50646177c2f18c130d12496cc448203055a08e43248af7316e08241bc83352276191c5a8830d180210a436b854d02b6587a324c68506f61e6c8c38a8d0c922d42191c8fb112e23f405a87110e161bec37186db2c821cac3968af70662490438588a30662480c1c28b5106f61a142989161239602d4272875f011a1c3437086db04060c8cc0b918718260ab43449889120e14aa901c6e31029472e05a808d0e1651ec60c5141968608245745125a3ce4c5226dd7b709b64c62839d27725b113968bb9141016a1c4439b808d0e161b8436d84e520e60604b3593f70d0a1d8447e91252406472c8f68adaa3971c44342876111fa22642cc92452e324b642ef91caa4070604b3591ed1491472e39b879b049a080cb698be924b62fba892c5991732595c54693d7179d41ce272917722821c2c83991ed15ed41ce05a917722820234385907315b62c0c29a92d6a0e747b4272d177016a1c3438591252396139429a907289cb472c89280b522ee1c44046870b06ea1d9447d8897240613945da85e324b1139605a91cb0dc2230c27252038e221d9447e889925b2480c3b288fd11324914be685df2762621c2158bd8a4072ed4be68c30a397449405a91770e2202342cc870b17322d446008655085e46161ba8765299623f2892d125016a1c441ba876511fa45dc04685990e161b84561918517322f3c32a842b299546163708ac3016a139629a80b50df61c441ba876511f6225c3978339011a49642f985e30be2177c4fb88ff0f3a23f48b091770e161b6c2c8859303b20e842728bbb176a2e2c92d86830406461a272c8fb10d623f442688990caa61142728be8a24b02d48bb808d0e161b845998b510caa14d45618b43224a61128bdd35f164d45de04680b50ca61c4437d837b271d45068a0808d2656239c8648274a283450405a82090e22023438586fb0db62d441bc8335277e599447d88f91832202c44b91b52c824b8c2ef8c1324b6080c18686d722ee0604b35879b151945de5cc98751801450605a86fb225314d49b45125a416439288bc65722f9441e1fb84a49d0310acc434a2781d20b2a4fbc71130664fbca6344e5a4fa27dc3d188610f8e0f2ca54850309ca044a4fbd3b1135123d63c191f6911f223c344869117dd223e552868d17d10dfe046985f2fda02d219dc385304d09d61bc888e816b02d40468275067649d447390c906fe442a461c5830e8d1dfe1ba877e86ff02d40468275067649d447390c90ca61bec37085710ade474447a837f144e2d021bfcac313ee2d6a19dc0b504ea0dac19d837f2cda2a2c54a843b0e3247b4523437f816a09d404686530dc66024b62937d15160dbc2b5946f0d0a462c8f2433b816a0d9c13a808d0ca61bec3708b4f28de239c864837b0d0a47948e5856b0ae2030c3a38b4084eb0cec04680b50ca6) (ReplayFast.packedGroup 6 0x1fe48da886911ea5edc27c8bf70d1a195c1e090be8caf03fc38591ed16fa02e455b824f011a195c051866308e223ac1b2911292171c2c05a80ff23da2df42488c3f0a6a045c37d86e30dc2496439986d10e260cc462f881511860dbc5fb97b71742094c441839d24360d2a47ac4e3236a21a4bdb84f910222fda248c6e10e16023407f8117218a1242475c70b11d31e0c35f449197862b0c32a924507962fdc44d884f2bcd0cee2489244856f045c07f80b5011a1c2c37d833b11d20adcb208b1c911f57bca37433b811a223c329811701fe02d438586fb0a6a23a415b833b0e562ddc368825306ce0dccc1d94da856f235c3cb82b691d3045c046888f0ca623a480c88ee91d302342ae888f822e03fc05a808d0e161bec37186db18ca192c4478b7d02ea2c8c29a812f0cf6094c5ea8373057222fc45d88970ffa1ccc4f882a4911f023438580ff18ca192c08b8c2d022e03fc05a870b0df6225c19d964116450cee37d86e30db614d40978385274e1cca15bc55d18c9045e05a808d0bda03fc19d82b7022e2ef42f18c591836177c9d8888f17e10cee08b808d056e194c05a85e301fe1bec19d8bb7182a0f2ca3788ed10d6225c220d39f2bc90cee385833b0f0602d415b811702f603fc9af88ef0db61a242ef85d5088202323cdd8090d5f0d9c5a944418d12194c39a85df0b324ec41fa8bd10856110433288ea88831ae435d80f109ad0cee38686db0d12177c2ea8cab022e05ec04682b70ca602d437d83cb0a6a51bc476886b112e57943578ec4822f023415b8653016a178c2ef80ff0e164c3408b84410676300c619868928de23c43ce87830f350cee04680b501fe177c15b8117088223a42f18c150d121abc33191f70d722f44258856d06761652474c441011a0adc05a85e301fe23a4346868917d6194c9958bdf11ce093412991e71556484c06148e9816a177c08b8441056e023499588f10f3a1abc3cdc6630d7214d43b9c4b10b2d1abe3858782888302d404685ed01fe178c62c85df1836045c9868c390a6a2e844744117a61a023415b80b50bc617b42ef80ff022e2a9460d8c390aba239c8f397b711d1045e986808d056e194c05a85e30bbe03fc38586fb022e1e0c8fb84410ee630543578bea8ee702d408b83350bbe1c2c3c183050cc6075436f86dd0db61a2492d98890d7262dc323832d08ce40e417a819e88830dfc6014117a61a023415b8653016a178c2ef80ff0e16045c6198c1528de239c8f397b711ea2faa08bc6db0d125d642ef925b0cc64c3404682b70ca602d42f985f101fe1c2c37d8783311247dc35c82ad047212c426884d308821e6c3b989d113a627545a981d903ae1e8c04083670f8e046c08b8e908ee702d404685350aba23c43ce8a930ee51e6e1018bdb18062d7c2ae837311de1a1c8b091868883242c3cd8440921747b457c479b8d5e1e6a483cff30b5a3dfa475d17d151d23a69d88bf0856f1c2c3c182b691272df40ba8b22856f02d407f870b184214d404685ed18ca178c62f86890bbe0adc61f93b117ee15b4bdb92d723ce05ec44386630d7212c495b42b781fe1c2c37082b715862fda15bc0b501fe1c2c610870d0db602344498cab0bda31942ef85e318be496c34483f907ea0adc35c866325e22f0a15bc47f016a03fc3858c210a6a023438686df056e308435d86650cc650c455b914f1786542c29e83cb1c4e3fbc1358f8a856f11fc51a8a3701e2135c89d81e5056d224e2f185ed18ca317c34498a4911f0234329932b11de2134c224773811a02d499588ed112e21ac477916109c6194c370981d01fe1c2c3c186fb0a6a1abcc4d84fd15d61dcc1b3888f03ae2604449812f1da9224e22886e30dc21b6c2c6812f304e3b2cc088ed306de11c41958ebb04a637d410183a122960a8a447c08d016a4cac4768897313603fc37d86530d5e2bac29a88f3105623c43ce88ef11561c2c3c1870d0dc61b8436d8597096204bcc13852f30220dbc1959687074e241cb408bf08ee71dcc3578b450f3747b4575477396be11068f68b0482f71b8404680b501fe1e6c5cd870b17861574473910f08822cd43b9836706de094c1a586d10ca6308c0ad88ed112e23bc39a85990df605ec5ce8b8d0d0e17ec4598a7b174d1dce07f879b0e162f0c2208773166905ee0bd8579174d1e6e220808d0f36223c59397b52cba2b3a447c68f21c20234447879b2656239c8f388ed112e02d437097b73136230c566488f811a1e6c3298735088202d42cc86e10aba23bc476889731365ed45688ab9158615fc56686871846094cc1588b28f3702d43858b9908822ccc0ba97b515b5110607f870b08825ce45e14441af0a03fcb988b9b016a023437d86df070a2b74b44833526562ef48ef88e70d1229c48f3966b13ea05dc5d3437fae7e4caa19dc8e9265505ee2b5858314622e3207fc0ff0ae205ea0bfd80722da1064475417b867603fc2b5870b0dc2224c1bf8441030205ec5c58b330e8e0dd43cd8bb482f749dc05a890b01fe15ac19d86e10a6a05fc0bd81810ebe023438586e30dbe1b6c4d38b4304120dd43cd8ae9244e4a2c4478be9300e45b40979827227654fcb59832b04b24512220d3f70abe11045c54893816a242c388808d0df6224c95090c325ed224e1e587110cee17b4a4296c11126226486488dd23220e5439652a1a542)))) (q (q (ReplayFast.packedGroup 6 0x6254bdb855902f518a638a85e325de596a2dac5b5313515ee389871516290f1e07f808d022e02d42ae88e7221e23ac37d86df06ce15ec1e385f182f62b522bdd8c92276056cbd84559b03a2d72249c049246511061e485f10b5d0f1e2ae88ed112e21ac1e5844087531a1c129916285eb1e2c19c888a85e703fc1c580ff0e161b6c179411781fe1c2c36d811707160bce2c296ca822f045c04680b505e64cac47688970ab203fc37d86e10db60bd455e96410bc62d2c46196290b0a2cdc1b7856d12c50bd608b808d016a0bcc32986e105ea1b3c389871515e20d9c461949b15bd0bd608b808d016a4cac476889711de228c07f86fb0dc20ea42f1872b0a62161417a43a9822e0234179932b11de194c39a85990dc2597457888c30bf62b7a17ad44307c64fe2179c3c705e603fc38582f50af61a2c31442f58d3a124c1e382f5011a045c32980ff016a16642bd96b915be0ea4567469d8dc203fc517857a8c531e24ae68af28af70f1c17980ff17fa1da45764493878e0bcc2ac80ff169a2d1c55e868b2d710f1e05a811705ea0bcc04686530ab203fc37d86e10db60c141e38b4d168e2cdc2bf833523be294499a816f164e45ec2af88ef11da2244426889701864414b2080a30bbe5bcc954925a878f045cb2e808c87534d7c47a88e685ef5abc3bd42f5822e0bd404680ff05ee597491e8aec85ef02d408b808d0ca603fc370857b088e157c0ad8c2285eb15643708ac3168d0bce08b808d2656023405a83c7022d05762cc88f51176274a08bc0ff0e1605745e780b5011a1b8491e8af7066a230c08b415d8e161b6c34e80ff0ab22d4405a96cb07162bdc17997db02b90bce385855916a203fc34e86db2d960e2c57b82d3016a0cd438a83730d0e023437d86e10ada3004bec82530e76166440b88a702b651c42af986117310576385869d01fe023405a86db2d960e2c57b8335022e4c7c3c48a8d0cca15645a882d306e61a1c129873b139227342cc86fb0dc218a4600843505ea0bdc0ae815f0dc6209c42b87ab075219545cc82ad0d0e03fc99380b92c8a0a1c1f182f32552124c14b8fa88dc71c544058897309e233217bc2f70e1603fc34e86db2d960e2c57b80b5066a1b8476f8ee70356604217bc70b01fe1a7436d96cb07162bdc05a83350dc206940db98111e610bd638586e1011a02d42ac8b510d3a1b6c07f96cb07162bdc3148c01086a2a3434382f502b6229c40d88810a910bd60ea82d3016a0cd438a837304a61b8c22880b9032e0bd417b901f1dce386c7c0839f02be02acb4646e38e1615a481b82f5033518a6169871506e61a1c129873b0b321e6c0ea981d02de2e6432a842b0dc618a405e880f30f2072a3cdc599303a2e6432a88f509664832371c5990caa215493c469d8b0a03fa2acd73901fd0f1e2f6919c856f4c6c8ee91fe822f304cc17988481ff03fc15b83c7173602343858c210ca61cd408b85990df61a7405c932b11de22642ac967f0b5e306c0f683c1116259ec95f824b18065d6c5e8469d81fe0adc547808d01fe1c2c15b8c210ca6045c37d86e316a60da493a88ef113216bc1e0824d0d3a306c1e38b9b0e6a1664370879b17a25d6c25b8c028f374afc051970e8dc71bec07f8117056e1c2c610824d0d3a306c1e38b9b011a1b8499d8c030ca61cd42cc931b06d65c3c47780a311325d6c2d7881117a11a7612686fb0e16023407f8117056e0af437183c7173630841b5865324ea23bc44c87f9115616bcb4e869d0d460f040518679096211e421e8bd08dc703fc15b83c71736198c60d82bd01fe1c2c15b8c21078e2e6c3318c1b011a1b8c5a9836924ea23bc4558653022e1b8434e86750cf230544618bd08dc718cc272c16d2ed10f1e07f82b7016a1b8437184b317a2230c60a871301fe0adc37d80b5022e1c2c61092bd11da225c37184b317a2023425f865311de22642d786e108a22b0c60185830ad20f1c4ea89d10db61cac39685310b1205142c784e50f261eec9a9940d1cd614a40d48f688dc7023437d80ff0e160adc61092bd11de213432986e10dc64414ba68bd11586300a371c08d01fe1c2c15b8c21022e1bec95e88ef113202d4c3e8a2713ea1b8c3cd8fd71fc21ac47ef479b814607b413789f08dc711443858a27022e27d451a85690f061c3453d9623011a03fc38582b71842045c37d92bd11de226405a987d0dc61e6c8324a7b811a03fc38582b71842045c37d92bd11de226405a987d0dc629ea549c0f926ad29ee82c879b84de1e6c5474a35946a29ec85c86b5214929ee35986b7214528d67fe90110d62403a4fac0a3016a045c04686fb01fe1c2c15b8c21257a23bc44c987d03da0ab44fa4a27811a03fc38582b71842194c08b80b50df6306c95e84bd11de226442688ab30fa1a8c9b981ed055a028c4fac26b13e30a1c54749d38cf243024d3c68929f5242e2cc911691eb1cecc1e48eb8e265f7232bd2451132237429a92590d9e4b0a248c1e304c50ade05a85350df60adc08b808d0ca651bc47688970e5623bc44c967f03da1ccc198886b0d9e13f40888166856f03fc38580b50cae2c8c0ba8b7d092230fc08b808d0df614d427192c317860adc36f8783272a235c8da88f52f6e2fdc346927b23ee470c5134657856e03fc38580b5092230fc08b808d0df614d427192c31786198c48588dd11ae) (q (ReplayFast.packedGroup 6 0x3ec5bb85710cd22cfa07dc0fb07121c7c275898112ce2594225895c930305bc8d040fb8ad613ac38f80fa85ef0604a0386eb0dee0bda26cc39f0732412a24ac41722ae136424a86468ef30c2410642a980a656da0bbc9f516e60aa461a8a1f143a2394517877906de05dc55689f516e60aa461a8a1f143a31841b589d48ef327d45b982a9186a1de41c48c630ae22602517c9f516e60aa4b628c3493ab604c4ea417793ea2dcc12d82a9186a05dcbb449f593ea0aa488c8c3493eb305c6308a2f0e0a27d463182a9186a13acc0e8bb90cb23c3a517c2a90af230d2513d7f30c7253424fac779055230d450f8a1d127926068768bec8ef30aa40b78c3485530aa43bc8c630ade26042b38c17177244344f8c88111fe442a4e8c375275926063bc88cd05511de63bc973916e51de64e8898117721de458c858506e60e2c91e8bed09aa12cc836498193a20aa42b389810b0a417a3bcc2a92e2e305c27189d10e722ee4886887f10fa220c426921b1772305c3bc8bed312a31249348aad0f3716143cd477997720b4c60b85810ef23124934879b15592746154856d17da1a4c91e935b16322dcc4e88aad058e0ac41b291f90b1616347ec9717296527462b68bed0d264d6c5b98253247a2c64169856b05521ce460b84e32e2e2ee43cd842f1892166432a870707961de442587ab08b61a042c48c552f664b0a3bcc70710724dc496942a9855215bc2b68c6324462fb23bbc58507121c7c3bb42a998c20aa4556877916e65ce4631837b06d627523bcc2a9155a31844fa89f118c20aa455689f506de0da4127865b13a2239c2c2945f18aa5bb45f686930f121de24fac369049e27544e888e723ce443c1a586d705a64ab4bb08b1893ab318c9d6918b13a10aa6154815b2cd62dcc4ea8c6106ce1e244e8906311ce43249d6858518c52756154815b2cd627524f8c37518c50aa663082a906de43744eac37316e50aa650e8a1f05522dcc16d92e102e205cc8d189d510f64eb463189f10a922204478946f182d27c6214842f086a2ee45f68693232d0aa64ea8367224e5c7489542a38552188415142f583ee0bd24eaca1f143a194c32c89d4904f1a0441348138d0a204a4ead7571891274e19381b7065527469b2874a93030d9cb8b8c6091b3471c8d388d892bb02343a0863d089a5dda2afc7412ef6157a49ec08d0e8213ac2bb871f2efa5fca44ac449018a12ba159c2b3112924ae1b98fea8dab02cc23e45fb8e761d2447788e72efe17ea30bc5990ca646f493a44638da61b1c36686d50c2d1176231861908b9242e2d185a10c1d233604691fa91172f1c47348139026222c365941e91174644362881291130ab444a48578c9a1d223d6c5990caa10ac3d6479ba68e27e4b70959909da1c7c3cd4855910223fc441921b0efd209e1be926d041649941524811811a4aa410b823b05f51e461218200856f1a148ff82b710461b14a40477384764ffa385c08d06020bf412093508df7093415891be8dc710d4b1942a18542457a36ec7412e4d1a7612785f186ca0d2a2acc6970f0d110636b86cf0d920d9c1ba962d30ce58e43a443c78996549a1d4c08d28fe0464a0c90f085eb07e4179d14f0bba276c2eb417b83da0ac41b2865d04e1045ea2383a681ff19acb9140b58f921e4402a8112811b045c05a808d02f60dfc17a86e111861b6c07f870b011a02d408b82f302f616142ac855d11ce479c477884d11d60ea455d98952f6e17c4c0e8abe87531b8417a88c301fe161436d86fb0e16023405a811705e605ec34e868b0ef60dbc29a855d11da21ac93e865311de226422088f10f3a239c887889722c223ac1298c2306ce0f1c1a586d70da20b5416b84f909fa1cac39783cb078a177c2f983390be2198c36e8ae115261dcc1d446dd84a6194c5ef815f12565e3217ac0ff0b0a1b6c37d870b011a02d408b82f302f61a74345877b06de156429a855d11da21ac93e88e7221e225c4758653018624f41298c2306ce0f1c1a58afd0dae1b4416a82d702be13e427e872f078a0bd234ec55d11de22ac47583f52d0e2c421fac5850db905ee38580b5022e0bcc0bd8175011a1cec129869d15d21a1c34d8adb01fe1b6c2c296cb0dc60fd458a86dd8f124c7a34dc5990d350fd607f858505e61c2c08b80b502f605d434e8ae90e7614d404686fb0dc62c5442a888907ea06dcc648b030ada49cc21a887f10fa242c4358a49017225721fac0ff0b0a215446b87ff10220fd4467868b05e61c2c08b80b502f605d434e8ae90d0e14d437d86e10db614a429e807b0262054c36e85df0d661ccc4138ba10ada0e8475a89811d111b76331837304a61b7c36e86db24b6458c10192a9042e079435b832d230e0a2c1588a4890ab05ec179870b022e02d40ba869d15d21b848da97b7104f6074581481181fe161437086db12521e6e297984328851b8e07f858505e61c2c08b80b502f605d434e8ae90d0e14d404686fb0dc21b6c38985e3241649641f188d70a5e46d40db97b731922c0a34ec117016a05ec0ba853505e603fc046870b0df61b84349858125721e24461857b162a1a04c00920b15b60f8c314c43d30b105ee179817b0e161b6c07f8ac90ab316142ac417b81fe1c2c36d858502f615661c496ca82f703fc2c2808d016a045c314870b0dc22dbc4618b433136237446b884d236a) (ReplayFast.packedGroup 6 0x31d41348c7a8bd709ac1378d4a80db23a40098be5060a18d42d0862d0b46169c2d2807900ee0324100860f124201b435e80eb09a603bc1ed95571b96281c6238aa318a2469c2f485eb03ae456c3eb8123025e31b4668826b199d372e2d085a500f20f6c2d3801300ee08042d190191fde44ac1cf8d1f0b5a430a036c0790b46168403b85a711d2004c100863d0c5a03a4078806d2032546ca3b91051b4216b463f826f1af536866918c7108aa3482036c5a100ee03a407685a711d2004c1008aa300da33dc6378a0584de3402036c5a111d203c40098aa300da57a45b4836500ea01e429e9558924301e42d185a100ee183c474801317ca372c5028aa31b4218d431689209b9701e42d185a100ee183c474801317ca18d43168ab51b96248635e89211ab5372e03c85a30b4201dc3078da0940b01e42d185a100ee183c5028da181da03c468980790b46168403b860f2aee550a502c6ff00f2168c2d080770c1e23a40098be50c6a18b435e8d5b09a624845388657151d24862d085a700ee03ac1008eb491d31e0c4748a051bcd23a6490911117ca16842d185a70492183c62a842711d24fa466586f50dbe44c4a8a48e98492315431a862d11d1337e01d863f0dea54141b091ff016204648d14921a22218fc2d0862d0b46169c19e920105e2080414689212b3e3682490ccdf0b4e16848888921067a480410081ed066228142d18d9306ce430406191bf16f536862d085a31b96183a66fd111124248041788a050b462df41b98cdf2b3e445a66fc305198e368418c88af19bd445e2d385a122220cf4900820117ca18b431f828d067e28dc88b82f10b46372e62a8ccb084e372a900d11112420cf4502863d0b4218b42d191f9237a183c62a842108f2480455b8b7d17860d9463d8d7b08aa360a900c63d0c5a11e42d085a323fe347c63d8d7b1b061154538826b1a96332c6cb51ff86ce0dac52f51bd991234ac6c9826f156e0d9c52f4dcb8c7a18b423c8dcb191636c48bd91bca3f318fc316828ea2f7547c6644921a22228145f2892100f218fc2d0862d0b4655bc64491f922f60b0c146517b8c7e45ecbb451f980ee16842d38265040234ac1378d92924344445028be51242099491782b10c6a168431685a31ab60924307842511d1248631f862d2bd200fc1478920a37f520cb3f51bd88aa2e6a8d3cc6f19f609ac67b519d8b4e169403697a0a32f0a3c8bdc923124257aa8abc28d040144468ab91110f0654228bbc427121545b60e08326a2af168c2d391572a0e455c80786e70dea06ac1935163956e0d945be515f847a08628abc78317ca1b9c37a915f22ae06ac195515f8dce1bd419391578c6a168431685a30d7e1aec212823d0c1d45166ac8d2704d63212897c03f0c7e18b414681fb01d60202895cd1b0b5a3542893c36b2e1d445e2d085a7007e08fc9188200a22b099416251138b46169ca8350a38fda492a502ca0521464446097900ea147428c5f25105af1e2f02861c26b18fd428e2ef862d0c6a60d280ccab50bc62aaa502c5df0c5a2f9431a983520321e0c50285a321462f942ef862d0c6a1ae407882450c7e365c1b390c30632456406185e316f5437620e951aa1872f942ef862d0c6a1ae437386f30dea1b7c19f97e70102108c20b852a940b2f942ef862d0c6a1e0c35c82450b42168c2d38c47140a36f42e382191a8928162d08a09140a03c41228417245a48a4a9750c18b42282450286350c7a1bd431683672bda2da2851ca1b0bc628ca82fcc150bc6307a81bd5eb06c140662d085a318a6317c2f18c66a01f168c2d3950728493fbea998cf69f17063c0c192969f0355646804f0f8252070494b4ee7ad56314a75acd2b04d6322236ac63d0c5a1b52442c5a70b4a3ad22d7c8850b5d2f963c38be49d1318b436f81930eb901ce039806b0dce1bcc37a86ed0dbe06440c3929e97cb16842d1860917ca3a246f34edf832611da762c6e70de61bd437686df0356069494f4e898b463a2275ad11b24093a2674485ed0bc23172744c5a10b465aa46284cb99972340467e839b19f539ae11f820085f3344c17c8cfa9ae3365c6b8839d1a292f962d08c4d0b46316431681770bc62f94713c7872751386e69385ad1b55318e31e85a10c5a169420e847b88f60f7a630cd0718fe33ac069813b22292f963c0982c821304245f246d98d220fecb1546018c021b6262ac42512153126319863b0d7530e604697e7273130d6076922e985b108c9154c178cb6536a5f6cf6b214a163485b4bdf9ed642bc2c790a497b7404483a83991ed52f1e3159612977b1084ae24bb98e2215bc3808535224a53825dad72122212e76315958896e7399c246909096df42a484b84851ce12d2e27594e8963b1c7c27589a096331a4c21e84ae955b15b42599711236a1e5c95986c9257910ee21d895295271a34029804d087a480253dc713225d20163418804946b1a3431884970d7128be20c84230949153637e864d0cee1c44517854d071e0e44a5a454d945e1bf432686770e2243f49f9854d11f928be32686fd22ee536a08bc2b9022e5ab2511c03f2afd287e1269216943b1c4cc0049f58a6a27d447d91d093eb1c04a4e49a1809e014c29749659346268401840fb92ca03ec4fa856b144a060451191b093eb25940c0856b0ae25fac4d189a12361275696580c092cb))) (q (ReplayFast.packedGroup 6 0x346464f8fef18fe021405282651b9636bc6904fef8b4e16849f48d210f0234e418c87e70f8e4fac1328fef012233ac07c8113027630d46834fef8c7a18b4b6c8477031a064c6758d071dbf03e46b14d1986321f9c3c08d39195a1f1c0268f811a32341c09d8edf0076023c8d180f502253b7e3c08d3906321f9c6568f811dbe34827c5c0e3245d3e06026824506321ec42d085a7007e08049f4826518fe50ecab0813319d6042466b4d1986321f9c3c08d391a42346476fcc7f1b5f32c46bd4d1991ee3b7a656cda70b42169c06e80d101ae036c6a88c9f18fe341c9f48edf1a4223de13293ea8f0308ec8dd460d87fe183218cc7d306323e042f543198632335c3e988d28c1b16842d188f686330c643068d5086330c646cd878101b232b23c0cd39044a0c646cd8d39009200d42d085a31a321e8c1ff87809a3304ec656c1ab1a0d23deab78d188633052c18c8d39052a5afc6a8460d9b62091418c8d39009200d42d188f70c1a36bcac182291b5204fc3d180c9195a369c35b82cc995b1bd42d085a70dbe036c06b8d0718fe4fa489843199a7232b418c8f8b1b361b9c31a877b06f601b27c5c3191b360a7c0e18c9e8f031e04ab78dae995b0c143e98cac9f030c741828cad995a335a6d2c04904521e8a4a5c04f020206a44a5460d8b42168c1ff87810c1a36ba3c0c781080e144c6d24f0f8dea1b7c17e4edf8c7a18b476f92b08c1b091c359860c9ac704ec0894cf58bd634dc6b383a11aa132c613793ea964705ac8d14a17996233d46b1494b807a3e2a1b1c23d18a902be2f185e102ed01b60368377015d01b6036894b129a02bc1b7863f0dea5174af58362815f3e040368a170b4202bc37a85a70dbe3c3c59180130f220bea787c5df00da1684587924703da3c3a7c0c06d0b46285c58b85a1161e3e042f18b209f0301b450b8fef1646004c0578d6f0dea1b7c6c9839b1f020bea7f7c06d142e252c4a68d9306ce333c5654f0f815e556a69bc5a30b4e08e410d4103807a169c2d28097020600c269ac1c1021d337e98386bc942f01b42d185a7043e285c1c68d3704163c3c6ba836706ca317c0098aaa942f1bd431f83610b46169c036821f015e285c6988d37034a34d41ce8cf8942f01b42d18cdf0416285caf54f819b96356a787c20b0185224e4498c209a5734ac6d940af815e01b4a26951a9d6b3ad420984111b7d3ad6a048dd29b7b16842d295129a57371c2e38d3c998f11441ef4975998e379a474c6530e06574c9954781881a104c6d445eb8b46169ca8040af815e1e04474806d0c6a18b44ba8d2b0dea16842d386df0f06004ca0d80af0f0601b431686df0eba054417881952d7e3ad42f54d2b8d765afc0a8917b0b42168c82f8c0c92eb05640368974998f35142e38dbc815f01b40578be582b225d6ade8340815f01b44ba93e5015d25d6474806d0c7e18b42d18241048a08ec6958d5b1a86364c14482690d5f292c1058aaa815f23a46d78dd30f023c3c05785a300da169c10d88e91a862f9431f862d1b2655944ba8151198e13dc6108ccf0d5d2f9603685a319bd25d6316863f2aca18d404082c32c1e44bc14440af9e1e23a45f281511b2600f42d385a1040202bc0408975146d02be01e8065199e04648ce80af23792f9647485a70b4601b410d8d431ba636bc66384f717c93c3e03686f50b42169c36f801304024ffa773cb531b432be41038c1e99bf25341058a1a8f03169c2d08cdf0482080400988e91b421e046f34da18b4e168466f82410402004c01f85a31b421e147738d9706ce43042f08a1b199e030a773c5a10b463b9a6d0c5a10b46316462685e302ed337e3c38cdf0b4601b42d38245043623a42d08de71b6234b46a285ad188e082c5874d5d9fde344a66fc8e90b42379c6d88d2d1aba16b415c8c4c92eb18fc316836b06ce36844ba91ff19be0a3a6d0c63f0dea18b41b08189232d333e31f86f5206d32260df836097cb30541058af891d3168c03682490b424f94307432795ba2e6c5e08175166901b6474862d0dbe1d5c644806d1e1e0c9c32bc4272b4601ec48543278b4a01b46448f0f0b422f94358959b11d2004c2d387910c7e1bd46678567218606440c58f8106c20c9c6d09105032a195a882ca8f06ca2d4a6d0ca7106ca2cd232bc7070796195c6d08d5104d22ad2861c6f50dbe0c02787cd5b11d20ac400985a1156a2a8c54786ff0cae29c42b38dd8991301b4474801317ca168436f8dcb1e1e1acc6448ab515462a3c37f8657265229c2644cd2b0dea18b436f84691b260c041378195191101c62138070a0331c1c32b4f0f8c5a4ea44744cd18c6a18b435d86bf2a1224861248c5480e3091c485406d91d22484316806d08d2004c6e586f50dbe3342036c8e900262484036807105890c9e551836516d101c649086e70dea01a403882450472403c19389d31e1d372e2d085a71cd5248647489211b96333c75ac5a3002640642d085a50ace441482f83df0796354463f826d1af5372e31688e90dbe18d42ef8be50d7a24843ae85a10b46169423891050326417c1ef83cb140f3544683839f1af5248637a86df140e24846678cd1832a0c02667c8e90c5a1b7c3ae4a078b4223a400986e70dea169c100914f04820c9c19581ab1971248647485eb8026168455185eb1a3631c41368d1e8bd7004c2d08aa30bd6) (q (ReplayFast.packedGroup 6 0x437404b40b38096012469d40a99a7200f204bd52100e5023e0a181411ad501ce01e808f00e6025ca8d80a9031e318a055c6b70f1102a6020951b140e318a04bc08f007a01cc0c3819303220134020863f0b4e16943c68031035206c49418cba80e7023c059803d008218f431f8ca5030e064ca8d80a100d601cc09591a2811f02cc01e85a10b4a324cacd90dd1a262f8467b822f006e013402085a30b4e342c20880972c8e34340558cfb17d2037405487e92c36333408091a3011e469c07a823b2ad103d69f58cf88153040c67187b31a1e16842d2954b07be31bc2288087015102ae68585a10b4a02ac06b8c6f2a96343a055cbe119ee444c67c80972c8e34340818d131a1610441178037009a01042d385a5015631bc047803101ea04046668139314e0c141848cfd02a25afa055c0ab19ed0be6ad583de8157338c0438cf91a72114450280aa812f344c6858411195e342463780d705f2025c09e813f19fa62cc686409797c233dc8898cf90092344c1178037008216842d287a30f62025c6718cc72b25025e8898cf9009a169c2d28097021200c466680f5314e0c2c0dd8d0285f3342c6848c6f01ae32bc689841117c233dc1178037009a010431a863f0c5a0be435e91a70516245c6308109199a04cc2d085a5198e4402630c91718de32bc67195610f661e9c09f8c609a1301342d285a70082023c01886f30dea04ac676ca79021d3186b238d0c97d333f4689872917d12f866898be119fa08d486e8d0b082216842d385a52c8e34340a2872917d24fa46e58c6f04ca0f7c65580d708a23424025910097d318d431682f90d7a05da5f0cd1321ba342c2d085a70b4a09041788201195e591c686813f17c2552c01a8265082231bc06b943b1b4a46ec67c4be18c7a4c7469c4b2384924542503c5a70b4a013404780310de61bd40d481a3021d1e3602686f30dea29e40d4810e88f71b9c37981b1060706a429740b3807a1e34591803d2a3610742d1847f0606281c63085a50b4201ac1ef80bd007a11ec02086e70de61bd437686df14f206b494f810f0166468a591c5a308fe0c0c68484851af51e3601e85a11aa21e346558d088f1b00f486e878c94f305a4591478d807a16842d2959b1ac602f431a863d0c7e1bd42d085a319ae12a46dd8d211a7211440c280b91d1233b46bf836117c21e345f480c306d229e25f0cbe114ee0da459d478d882203442f0878d098934866908d389b531ed40524d638b4232ac6d94d51807a358c6bd90dd1aa211ee0c7819108f53546b9290dd1b8e101c1f18cbf1aa2367478781551b5203b46d5829f1a7936ae020913d1a6e107c182831d1b7e336ca2087d30f62369a6d4cd9d053235526a8ccbf0c7a18d405e84a90b46169c6d495071a56168c4cf80411aa23b126d4c0351b8e011405e8d552aba08ccb238dbf027e1e9c3d98da78b4216941ef8dc108a211d4adf8c809b3704ccbca4d678b42168c6b34d7ba1ba342a6b3c6b5255d17ae18e85ea9ac700f42018d631a1e5c9425880d10b421694a8d83df08a211d46378085014e1ee443284c50d2e512417c4d63807a12c42d085a51aa20f7c690c0bd08f6591ca8d807308a206b48a58d209aa318f437a85a10b4e1b7c0c9818f1a724c74a0e447b8c7a168431685a508f534e62d085a507bd34866418c810b12321a66bc5a1195532ee37386f30b460c0c2974c619b8a12146dc45af8e06194c2d74a07890e12346d94319a28e029201ec319197600f46308cd71a0e281c0808dab031606540e192969a0f1b9c3798cf5809e014c2954ceb81fa0482485c06900d6242a66bcc610a1e281e66b8dab063232ec0c5819119d6281c6834c7f809a4e02503c13501fa0c6465d81951af631fc50395630f661f543f4811f060a0e7467a8d671a720bc49f58d209a6b1adca1a4d198dce1bcc0e1852a993f1ac43044c619b56327c18c8cbb195a36b418c8cbb1b52162c6304103809a040a656c15309e9327e6d38dad063232ec2c68c618322341a503c26504de09b46908dcb1aa10c6618c81111e1d183604380d501490c6618c860d140d1e0604280a48c1b3fbc3c043198f020c643e3860d18fe00ec04881851a0e04ec08980f501ee468c0278cd68c1b183418c87b1195a346464f808518c2029268cccad0f020c643e3804d1f02025c68c8d07027650ec089826501ea497c8d14d198dea1b7c8994cad8f02034c0658d070346327a630c26518c11e066568d0706321ec4675878118fe34646a880f90f8e044c02d956104ca30d268cc0d51b5e5582656cceb0f0231fc30683190f62558c1328daf1aa2318612280f1059e1adc6d8478199d61e046308d51195a03e418c87c7022532b60aa860d01d600ec18c87e7027e04cc6d48cd7084644f491d8d39048234846bd826927d53186306803b01f20c643e38245022604fc0998da919ae108c91d478199d603e418c87c71ac6341a306c1110de61bd42d385a50f0234e468c8d51195a341c1cc8d9b052e327c02690370c1a00ec0478d350061183681b8cad0f0234e468c8d51044a0124306803518fe36bc63050379a3235443c08d39195a341c1cc8d9b052e06ec64f4cad9a32354418c87e70f0234e465687b1206e31fc0c98daaa06f36bcab08ceb1fdf061c6d54daf8b42169c132826b2832348268cc3190fce1e0469c8cad0f62) (ReplayFast.packedGroup 6 0x58343d980a7000a00446474cf1876e566a039c0db00e533be22a8ca0997b04cc07b8cc1197933b679f83972045222e44592bc99c71c8cbac4cdf80ce014c027806b0db61b84c264cdb8c5618c42544cd98286050439742f983be0be217fc08d05fd335e04480cd0f8a1eec3ee8cd5a81a33362b68162998f09b43064b3d80de2cf23dbc0330f6d33063e0883f018200441f34cbf875a10041e84cbb82a645ba659c727025e14aa657c07900ee1842654c7110e2e30ba653c6fd0e0a2ffa651c4231a6932860699592993f199414682870c7607b466f4c9b99363d341ca8f3299370e84c5743cd88160f32281c037279d13ee28186c909f5326640d921b110223cc2a58c978c321d3264ac39f1cae0a5c7d34c939c863c1c14b8f10992301bc027924e991f00e422a840925e9320e315863b051d31fe322847898ef3f8470b826f1efd31c61c5963682bb192c0ae482784a6209a636d89522d65eda401c43510065eda635c36710270e04129881298c70dec91097ba98c347d48c5917297d30de415e90cb29d92f8686591e4970b15bc42a9874940b19dc8d4493b808e366a499c703257917be38c85ee922f011c96447a9a1ca43ec402449f88aa56fa037c49f00dd1e3638985e724b11b7637f920a8beb1c1c96145b78e4e023416c86dc893f023416c97e688f7014402786f70dd20cba1efc41531210be6b24942b2c9d04262ef8101a762030a01dc56b040900660ec8019007633340c98cdc815335640678ca4807f1264080403b8032076401d818f032a343a01dc01903b200ec0c2818d1a1d00ee08480190076076402d80c9001a0f0437986f50b42169c087803f05f232bc64980f701a2033c6858cfb08464fa405980a919ee357467c81132856492a17cc01900b6064c2db8cc2821300641ef82f90326329400c83df05f2064c06881091b810be60ec8c9301a20be21efc01900761bcc37a804d19da00fa17cc1091a1500fe01d85a70b4a31fa00cc019007e042637386f307be14aa01fc01905f2032c06b81d91a16328c37386f3036214a200cc2f901aa032c06b81d90dce1bd401f8d0b194635540ab9113003209140d7832f0681006617c80d7007e006406a8d55222634f466d8d690612035c0ec8d0b0196328c02d86e7035e068c0918d9d2b1e33bc3e9806d01fa021c3ef837502c1006601f82f901ae03546aa80cb1946444c0ec8d0b01921b9c37a801900fe109c20c8d2b021206bc197958282130be406b80d51aaa444c69e8cdb001a0f0431e862d08f216842d18d69201e0c245838ad507962bc200cd1131a7a01340ab8cdb001a16842d185a507fa006491480811ad2403c11f82470612348c6e38d2b0b5a2c1a00cc019018d00fe17c80d50196127c01f8c9902121b9c37981b10a5d00fe17c80cb0192127c23d81090166329c2118053192217d48078c9b1a6e325c184803f0dce1bcc37a86ed0dbe29e494f8191194900fe00685a1007e1e3449945f580b6032412291510b6e323a23dc7a908f6444c05985f5122d11ee3d480b3201e34dc23d8917994e32842e38c968f5302cc21191130f5211ec807800d0b42168c6488ca7192e326c184893f160e24ec2d6923f047e32523d4c245059a1adc2fa8ca88f1b16b464a45f5848a31049a8449f88460be406a80cb03b203246498cfb0bea127c26e86b71a2917d608486e70de614ba1efc4172a590be617c8c6d18d6016c2db42f983b231bc0c88c84824350cc46940a980a234dc914900e80bb016c02e80a882131274080c5a30b4a5782059c4251acd02a609087d7107e0f9a020c221046608bc02040978b42168c64f40738806456a01ec40722b5003601e9647007a5c942d185a7001a08840398dd30452086469f408f8b42169c69793e919a901ce00687a9045200f404b8dbd00e6023c2c78d3c811f003411091ba808318fc2d0862d0b4e455c68d400d807a1684655800d06621e340808041190601cc01e80971b7a36fc06d8eb5016602a4228951b011e33c45c29592811f00f404b8dbd1d6a01043c68c83001a0cc408080b3015211440398dbf01b616842d3807f031632cc3d187b1015a09941008d2504de5562020c07303b201cc006803d012e36f475a85f501661ea40a185a10b4a023c01a87a30f620f7c01e80971b7a17d4039858f0286010437386f308a211d464082f92b7e328c0268108811f01cc2c7800d007a025c6de8eb50bea02cc0a183310b421694aa583df011e040464084510f6f570c3d14101806a00dc019810118d502ce05985eb19b11ea6039803d012e36f4aa1478d807a025c2d085a52a9503d607c87a8801b00f404b800d00e636f42d085a507be11d4660408f997e062c677400d80e6023c01e80971b7a3ad42d0954301ea55043c68d6b001a32ac6da400d846a01cc0698033007a012ca2987b300661e8c3e385a10b4a0f7c22880a7001a044a3c6c073007a025c6de954301a600cc373808f00821bcc2c78d69046a0be42fa8db328a61ecc6d3951b194601ac084c1090a5517d666b803c85f301cc01e80971b7a034c3db8d63010e00cc2d085a528a61ecc17c40f580e6034c019808f007a025c6de85a10b4a0f7c655845103161edc04380a70f6603d4a298db50b1e36ca07ac0f5046a17d2081c24923f9040663882f118ed03d611a822f1ad20bc46914097807a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fec5f1927511de23cc8b0882b108e0ac464f8a808633561c0428318920b15ac36c48e9899e549a462c0930175084e10986032f71214e12e80b102d64a0a428c42509bd1b6639286912eb21b641fd821510a104b69d886d9047a08541fd87250d225d6451585251aca04b40a68db5185a12ba428c12f112a395c297466bacd6096c16d939d0cd607fcb6a484b8ba244b2231c46304a61cd4326867b05721d3447788e711e6458445588b3221e20acaef82a52d5a2f54b9683a70746034424082292e6d211e05e83a305460cc4101916d06551d5639c98ac8b6702e4b79931c8a9700dc01c86530a9514067cc8f8d0b8e3dca1a8c70506a24c0c8b944a586ce0dd48c888f921d21e5c3a586cb21ad11861bc97ac88bb1cd427192e924e509ce482836913ba09cc50888e50186159401b845d142a11a423986611226282c12783651a4a19dcbfb445d84e628441b489dd0aca576c4f6890511ca030c01b808d08e61d544898a0b141a0d9415e889c86d30da406182731422241401980392e2e14044c2842f094a27b42d9845d08c212f432e8a0b122634ecb1f82d9142a283410489388b6716cc4df44a584e62844b8b8985006600dc252436984e62844425866f137e5c5c2398847130a0da432a89ec9097244c1398a112e2e261432e89bf108f09cc508803300725c5c4c2842f08c216ce425886b06a21c04506450184e62844b8b8985006600dc89189ed094b23144df436985b64e6a1a8c4e32e7909ce4df827312260dac13989130cb600cc01b93cb11de1fe413b824b049e13940614273920a00dc01c8273227e2612139c273133a19641a8884d11de51bc4df4351806600e4b6d4273806600e41b48351130a1964139915713b909ce4df844706a2261432c836904e6282c3468033006e00e4382874911de226442687f90b66117423089ed0962189c13b857512261294acc934686a309cc50584c9108e27741a8865b0986244a1a8c9bf0e0a09cc505868d0072003442389dd2276092c1b48033006e00d43a488ef11da239c3fc886b221e09dc28089130dae476c87683510185211e4df83690e0a138cb9e886b2ea90da61398a0b0d1a00e4006836913ba26fc423891310a226148e1885290a31c14271973d10da213401980390cb24f0a423c9bf0e0a0da44ee84e32e7a21ac476931a8a971c0c2d943698a9609cc5058039001a476c429427384e626144df92f711de21341398985006600e425e845c84e7193434b8273018644f41b48913226e09cc061864d102628544df870510ae239c887926d247a24e21b4c033006e0da48b5427384e623bc8c5917284e7462c45587f90c9a19ec423891323d6193434f84b1137e09cc26189dc84e7138cb9e930304e5211e019803730c509ce01c803711d227b413989850d2e44f4061864d232e4d3c2a5c36b122509ce34b913d018619340198037007210bc230884710a221348f387fb11de4af4364854b02b60b6cb3583611226092c139513d941619348a3913d243623cc8cbc74923171c144df51478c9a00cc01c9147130a10bc230884d11de4bdc4df513da27a282a8b5c24f04ee1fe447793cb137d455e217874d233e11828a3c905006e00e41b48913227f403c47489eca27b19349368939247a204c50a513793ba5d2c429513381fa0582898c309115d44be9f58a798fd61f2c053406f80de29e2616c06f18593b160378ec4999f01bc667488580de2212503c06f140d24f6037893c92bb01bc4ae512b80de58ea154c06f05512ed60378bb4945701bc51546a180de1a82472c06f11c9446e03798a8a22f01bc9c8511180de6062532c06f14c90f5e03783d6a20b01bca78510380de46c287dc06f2e4143c60379700a1cb01bcc1850dd80de5fa2865c06f2f154306037967c89e701bc27950bd80de46ca82fc06f2ce940de037923aa04701bcaf8500f80de53da7f7c06f2bfd3e9e03792289f0f01bc88d409f80de027a639c06f18e53e06037947c9e0f01bc8814eb580de4e3272bc06f2535390e03791ac9ba701bc94e4dc580de4a4a6dfc06f253d36f603792969b7301bc91f48c980de23226dac06f239910fe037843e9b6701bc8d14db180de42f26d7c06f227936b6037913e9b5701bc89b403180de00c2040c06f0101369e037866528f93676711826b1f0d366e39f97f885cf01bc37882e905ce096c9c84d7f8d1e08626bdc1e104fe4fa49c3865f2c4930e603784232439047e09b811e816b00d405a45cd8e0e1732039c04b00e5301616d8c388c2f1cd430b4493806e124a1d4c707180900ae01583a896d715bc5b54d6b8e2a61da518c70514611e560248794878f10f41e3417f8af205fa462c6551189343637f8d0c814f04cc0534d69880256026b3c08d21e1305e1b58c168c031a2430042f787120bda6b1c4ed30a50b96172979694d302345344d5d811a4d2a6aac08d26613546046947e9a7f0234a4942fb811a0bea180c08d06012c762bb8b1c9a7b0234a45495592ae25523cac1df0f29249e38989269a77197cbc3489d8dfe227269cc71b24310bf604682fc9a6f02348984d358e6a5d72697c7392eb534ae32f96349a4b1944a58470d8e1a5b7a690c6ff2ccd343638896649a170de4b424d09807255c267cd2630019323e04694b88f331c643cc411380de109c123923e814f03dc089401188aa) (q (ReplayFast.packedGroup 6 0x46204801098ef31dc7058d9ca2131a4c2c09106a1af1cec129867b2d265ab23d0c24f06ca49a43d08d248c3b18749c24be9866a2fa27ccc65b049a1cd421a86871f3222cc43f88ef255a1b2498d4f998da61b1ca6f4f8d883a137a7b9c15501de2cf27a0c88306e6388690d89f29c0f4de48e84c2d8e7212f4217869f117a46d4c4b90d28c83013461644a98c6e19042544da7890a553c3e183e89acb00d4aa64cd980a6106c5914c9f81d61074acb4c598b720bac67886f897e321143dc4beb81ee54c2278c70109e12a8e2c78ef295435a2c88d4a9f8b1e3a5254ec0e301012a6e21e869109510c96027805106492a4644385928d3719e434d4a8580a208f40404a7787be5fd41f04a67a8b642a252ac26f148716b40e84a0da76e12f425c8b24922309ac710488b8b1a162c84f478d807200dc0198e068a8316b420685fc854b1864364854483a32a142a08aa3141a0dbc1528a9110e2299c271856f0bea22042a2861f03a25c5c55042a5854a29543c6947314cd1e361528a5512221e344728aa08f1b0a9452a854115461c148f6888b14850a965f882a50cc215045518a9f0e221a145428bf10a822a8cb8b846914ce15945f542a58a822a8c54f8711141a5f3c47f879d11f6225c47e916104a61a14542836f153a0ae415282030a6a1e34c388a9b238a29da5f8c54115462fc43888a9e97e32a14550854115461a1496e4a0d953e2fc455085411546283438891ed14aa1a142524bf197e22a7c5428541154614d43d48a7718b25f945484c598a822a8c3888685041d2fae1078a90941b290cbc28541154629541048a9e8a831504b9c8a5492bb13ac6cd4541953e16144ae854115361a3c9128beb1485256637e895892bb16144ae8a55141a290c5f58a9e941b2a7c98f8a9b0e4247cc54e8609058e179c15c901692bb081454e838923c10d3e1298381069d112e225895c8a832a7c2a08c59153a179c64f8aa119b222fc5064cd9912e1e345424c9f86ce4e84a6d454198b22a7447788ab0a8131663be8aa1153e0d9c37e874b11ce443c4b0926d148515062a085e7153d15062a08aa1141b28345f8d71714cd150634b854097d705d45424aa5840647120bcc2e902f20d72515c6812f8116c637f8839112e16c4396898383da0cc417d489b8a6a260a427d109256d1a8e32784bd0d45116e271842f07964f247ca8a2b11361624427845a94570f2c96093c894333c141848ea0942b19dc12782bd06ea0d94a1f8543284622ecb734a1180fa4d32506c64f097a5a62505d759141d02d62ff981a80170edc1ee4009810e0582003c24504820a1a002c00b0012001c00280b51e8127b641282fb05ba085a4eec0cb2ac1274e01980d522b526fe06b9592935f1c442b787608f5315c43d449ad86c2519c37a82e9222d26762b29338930b036c397872b19b24cba30ec61f0c3a609249cc0fd02c5244e2fa856f26212416198820313a521c62fa856f2f8d211e2b785f50eca479444093ba904b0b6417d47ff806a04ec06c87928c0308fc17d45fb882e1274afc434d8dae0d322fac56f11fe4eb22a1c24f0cee0af4bfb969c8a4b0f7c25189df0a4915063a2878885c70dcc1b385fa813315ac04c82e30d1e4892171c56b013215b491e82e288c713f4397811106d30cc417e42e38a7e48944af868b17ce14b45e4409b86e60d9c2314099813215bc8f680c30e4e0da42b68beb143215ac1b9809b18be0d9c231893918b2150404682d918ba1bf43a588ed11ce21ac44b910f13e61b4460a82e30cbe13c629a84f085c7311c93a88f3105623bc8b0868d182a17345db92810c52211c65582b1257e02e4555409b813215bc8f680c301362a943c382b930f62aac16383651fc1026e04c812f23da030c16c808d0e4e026c198832b05f605ee11b9746813715bc2b68beb0d1a317439e837300da1be427084ed182a1c0429a809b188e05ec9948bb682f710bc32a85f50796177c27c886d10e22134415845b096216349e098b8813730543308253143648d43fb93a91a765c5c5558bb702f61c3204cc905011a15bc2b6856b0132026c5f882b90cf6244c39e91ed168a0dcc09789b10e4a01b430085430ffe209445e9187074e0e8c10181d50b1a0cc40e5869f0656042c0b5864b0c9e0b8c5f19111171918068f68b4506ca2a041edc66f1c4d026e48991ed168a04bc4d8872500da18041098661011a026c1b2875d150244acbf08a69039613bc2768081031a0b0c6d3409b92262fd4392860100da5f842768bd10a6a5c5c5c68d2b07b629a45f1853d2fbd02662b5856f0ada244c8f68b450e4a02f46e88099018e039407180e101362fc4330898517ea55dc5e8853520b526164d8806d06ca2a049938e572fc1026e2b6856f23da2d141b98253136201b415c95df0ffe150c1b28a812fc219bc27784ed1f0102666e880bd0ad615bc2b6891323da2d141b9825300da00a404d8099130a2fc415c95df10021ffc41c854306ca2a04b8b866f051e2f445c696e103da4f245f14543a1d219ec1b982532eea5cb42b6856f0e72150c86997170c9e2e324c2c73d0d1219843234913a3da2d141b9812f135e26c44d6872517ee0d9c2318bf10c02084c49c815b2256072c4898a69010124e61b3972d2436326447986c90e95244e1b982d9135e26b41b3846317e21c946e880e501c6) (ReplayFast.packedGroup 6 0x163c856529b9ed642bc2c590b6a52f0e4c83a5295a52a0e441c78f10a52b3ca41cd8f14a3e31d048f852938d5a03ac462529181ca61ca76bc6a91dad473e33291cea51718c431c86bea33b16148ce877aa5072c141038b5e91d3160c6da88e8a4fb2ca41048ad0934f1c8c4d351ffb15647fa30ec56f09c6187276bc6ad0c8d0cb6075832c9d8f3b1c76b85c71d5d46b68d68f1ea0f7100c204907aa4ef1a3425752519876494461f4dbb884e108c3604a29801a10342008dba9127224c63346038c064ec230fca29259a187c47c91e4a4cb486caea5263809a014c253526189c6498292fc68b26b5425684a94751f7d0b0e097838c85830b041618080a4b741dc7a6924f8b1a41ba49ec16f1279325e40e97b68e9b1d34152874a88c31c642304bd38e6e1c5c976920690ab11041ba856f108e215447c85450f2e325a5c0cb8107962f4a91fc6632f7948ee1b989f2a36f138c94897b691c746dc3a588e723ce4324471523590821312919d125110d29ae1588a6aa463164c3ce85f4a34b194c0e8508ba1da15a2736c64d234938ce736914b1c650a5684582950532394a916c4030241369e2018da6a457161498f444da34243b422680c6a4530eb420083eaa44f20ec1f546998ada1a62910c0fd2a6148760a684f485cf1bd4173401181ae0042762c1af1d891b7638986dc843f4d6410f519f8e725e62884c653233d0016069800491d31a344744f7d81da52fa50ac64f1429390e11193c6856f0dec15b4d7f84623df258ec445221107c611181f08c531a34314493d963a24f211bc2371afd0bde2bf82f69ac711146b1435786ae390a4ecc1ff13b11ede06987b6992b0e8464a46fb86ee1bea532c72314c9437604690dca433054cad151ef8b0a47ba90bc71f2d35484e20f8290a41b055c27a4d178266345a905d3212b3214ba902c41f2b89480636d96f8a34712347fc4c9b9936468a8ffc4a724d618f431a84aaa3eb160c2534939811224e28f9c64503d636d25b9ca5f040e292a398c73116e547ae1048afaa3b7415c817839d1eb937b606680d31bd9087e954821f05ba0bea8cdc0ef2a893bf68cd869e9bf3192c32881d096e755545d64b6f9bf23bf478b8f1314aa3c8a241c48316e62dba8c5d18b03a13c167828fb49bd711ac0cf40cf819e37aa8e8c13b026a39d28e6cfef060144c606680d31be13c161848ec69d43473480b4e799d423c4478291311cf136fe36f86f50de636fa067c0d9019d47367d285c71ff1470ec4f92a9051546f68018fb9052e399a8d8c30b0612409a8cbc39d207145b68cb91b0920f241c80b511b8572577a86fc6970f114096223843d0ad1024604880ba98ff18cc63f44438aa615a2050c4430141408e316863d08ed0e561ca8f12a04318b431e847ca03753f40bc911a9f8f1bd43798fc69fef09646d84ff19fde0bf26fed02305f537ee6fe8df9073637ea7e6c2dd05fd35fe0f08d7e9c33091c54e4de5874238626a5c43d2cf1346e3088de48507352c68d427b84f60a0c3234f3d9e7a40841cf8fcc9ea718b431f828c975318c49ae47338c56607a398c5ed0bce2ea2362c7310d8a1cca7a2c5990b36311a10cc02704310a1614295ba9c9b5c4c34f4d4b9a9640941c9901a9c8f3d74723848d1ea5311686f96c7188903d609d80f49ab7012c02480451c99352e1cb839d2085346e7a28f2b071e3cda63ac00d050e31d46a58d5b14aa346a7e3c10f1b6518468de901b073e3f1a2e1c6110c12090c2e14de59e36379479543d3881a16b41e9916c9fdb3fb47f884011fed3fb620684071fd93df611682351ef946fe13481d0a37b0e741d08fd69e7b3cf41ce8fdea00f014411c808087a70f4c3d94a678b1a163c803488b9116299a1e9c83307a546ee06b80cb1ccd2e0e34b8b82a34f0214aa84eb381b6469a707ce0f073a3842743ceb31d0d1e0671787811ccd0db61b680a5010a398a54ec04d153946ceabd80baa3633c947f0839d1f9d3ace7e38eb322623e7a6f7c23f048a059a6f5cdeb1c82032c6fc4de99bde46c406b80d11bd146c670080cb1c8d37be06980db019a37ba8d6d00d0b1a3ff206fc04d01be02028d3c0cd1ccd2e0e88885ed170537ae06980cd1bd5468e7e78f25072e3faa8cfd2750e064fb28cec1ab0a5d465e1569295073e0e6c799505f8e7e1a3c04e905ea17f014485f518b8bda1784553516d84d602b2521c26b1485033e06780d51bd142fe7f7803103c20c0201ec04b007937961cd8f369bbf03ac26f4dcd8cc642fa68bc047006a50b2372c73d0e7e1b943c18d16934311442b446f18ade15c49298bd68dcb504c6ef81910dca04bc37893511b991bc637882fd0de2090418046e5a826377c37286ef0a5e14a420c89a10de206446e68301048244aa6e6c6f105f90e0e1c08383157d345e6e68d170b1a37928b5c7710f05455e316863d08f1451e242954f0f8635a289fcf311e420e6c79d4fab811a0bbc37c4fa384fe5b6271fc049008a38fa7cdcfa31f3608cc1128faa9f373e8c7cd82291f993e8e113823504623e8a786cf0d044e3cba196c32d017544f62608cbea27708d4bb35137ac9a51841f6511ba6d600c2865c7090cce5a8c96342e185c2432a5dcc4e31771244e2718912a22305dc25e84b91711382e2b79393135d32f62468cbc9b3b39542428ff889072dbc24384831cc9))) (q (ReplayFast.packedGroup 6 0x35046938cc319e609a417c4a5594aa363a694cd8b1ada0e6c6ac4c878dea16842d393e91a6d295600685a11bc2321c52a8d2899fb455c2b446ed8dce1bb467e428b8c7e1684316828b228a074267ec1b1035a36fa113c227046a08a469842279ade089c6a14a17942e340c67e838f1a01364e84598729b0f0bc40ca8d2da3f200342d08d971bce322c52a8d2c9a3f18fc3168289001a0f042d08d8b1ab237646938e1b237d32de2d385a50ad23e1c0cb4c759ada0e746c54a4398ea290c1cf8c6e98f7091435b82c898df47e400685a118dd290e00685a118f6347c5218d9287a706342d08c7503b232dc1e9863d0b4e16942b484431f0e4d34035806509ad32de0c685a118ea076465b83d388a20e7c1e94cb78b4e16942b48f7b1f0d0f4e0068d87196e31ec68f8d9309ee0f4a6bacce9073e35d26e3c443031a455a6c1d1e90ad1348e00683c10c5a169c12093869a27375c6e0858d1a1d33de12182fa990332046e38d2314aa360a637ccf71a0231bc52a8d129bfb01449548dfc9ef701ac03284de9ee30a149694f1d84fe52fa728cdd1253d37ee33094c09bcb37946fd4e4f8c6a18b435d89210d7d38fe1bd8373166913069548fcd042d12b6a3484c1095936ae29085191aa92a6e02480451c7e393c2c78e508c2718247bd86131b56109454d4aa3846a089c1168f70865f05040a28f1c86530cbc194402795463bda012c027003a009412e9116a55f105c8a152019f6246c4761514388e2542a80dc23d31693a8e9578bc29c133a8c70492dd1e593d96393832a87fb450c1fe417da03605f40184e978e2252943974e7d9cfa04ec0a18e969cfb3d9409f8e7c807b08a401e4e45852e391279dc37715f1322638a8f3a86b732241ad46db8db64d749004edba2623b6c70153798ae215bc5eb42a78d0a0a9a553ca4714b6209c5534295852a3fac7d2829f1ca94bd697a8e30a4a715c42b79252a4cf18cc9335375987a15b45fa528ba8e24684876928b308261b27dfcfbf20220a5c737526b8ba6457a83fc7110e3241fa82dc6f70a553cee3898b169e6f416c79b8f3aa42b0ae40bb46e18062395c90a46db8db61b84294507f8e2e2c4a288c51124d5128607284a09f77162478e4f5f9ebe41fc84e840d20f93d7e2078fba9eb33d643948f5ea62b3c743948f229d47050c7515087a62a2d12250c49d26c5031e063826309413eee2048411210d3e867d09009044a3eea7d0c22904663e8283fc40b082641fa9b9c12f2de94dae12c8e56a6cb08948ad4f378b16162479b5363882e13729aed3610551173e20b85ce900b2014bdf535786e62dea9aac38d20ed39367268594952344945484afd97f605d457e4f3ba0ae163c79d5265870249944f953538966623a999c38929ba1bac9994c618e221bf4630534f8dfa53529a6c04d00a649da9a5c5e7066a0ddcb6686cb26e945761bd97bb22ba49523aac59b0d021d527f4c3771fd14d261bb868126f54cfe9ec93cd277a29b2881c18122054cee4359714a6732ffc1048aec900b220447f8804a6630cd455c532f97ae05d45705321971208245664bd38b362f4a98cd49f0d3e028c214984aa2cb61ec541490582b60ae41b9972d1032443c8b0882322ce24141d1511ba67a027a622cc452d9127fe61d89ff187d43361298373223529de1da8a7699331bf439544418e0a1bf45a7434d88820dd464c90cd22ca0d328f5d1eb184d45068a08bf2a62f1c5c252531597ea2f440ba8aeaa623206491d41d3817a04740e9530fa21e0dccbba88f4a61b0dd4455916104a60ae4b5694cb0902577a1a6c34d2e3d0d3e1c0834e865f5ac41975105830253d4882530b8bbe07b4ae04749a4ea1d2432d81d088ef407c23b4ced99da412a89fcfaf227d0d3ebdd90eb069d4c1e383911ea60b0aa4253501f8c6218e435c4a35946a62627d7cfaf203e0e847ee4edba262032c7244e019db655847005157801a0f048ab53039ea63eac1434fe78dea372c1804f498d6e3e3278fcf491fce0e4c78f52f185e20a1a707ce0f25e12a8e5518ee0a5eb380c2c78e2e9c1f222c70752f191163d9a977c3652ac1181630386050101078e0f18e6aa5db1074b5a4355810e02246f8410fa8ce0d54130810f00614bae770858b1df54ba631886390d791d6e330875aa52b132434695852a213f2e16c82fc9f5f0e7c1ce8fca9cbb3f7472e82971f5d214607886b510a13c9e319863b0d79383e7b685891ec10e5694a8f35072a3c9a26cc4d91fc20e4c7f54de59c1e0e7c6f2500d8d6e1e127fbc0f92b963b7a49cc93929ce5032183c741088e3fdc8e7427b81d209ec462411f860e047a7c2c0db01b23fea75cd0bd05f93a8e09c81451d4538260a081351d7124467048f8512223f62802d00d200a162c78f4f7b80f2628a70ac08d292138267048e1504de3dea704c26d04d2382296ec1371d4d4b6620e8417077d13fe29a870109fd469632d91a4a5a7191c0498490a59705d458a52c9816e03ca961c23b31694b06bb19498a55f2ccc5df820915b54aae37e93b2a15b1c44a3c872ca1331bfc39647a98a6a1ea222cc39d0726116439748578e0a215a7b4ca8d06ca2d427b1c16f2ee53d6e7ad90ad0b16163484c4f5b9ec63da42c48f5aa543134c26880808d4b01f435252938d524a4a94fc38d039115061178540a53b096401850ada142) (q (ReplayFast.packedGroup 6 0x3e0204bc0131b9e330c09f800d09ee3764205803f007206141138cf31a3e03e4513811501621f1cab58d4101523692008c0131b9e00fc006863f0b4218b42d186df0c121a5c0088183031e1d746c58cf3190a021c04b8dc108aa035caca87b30f723774419886519960be46ac828d0a6a09b4536409780261afa008c5df0026373c00685a10c5a168c66184f7027e0ca46428071012e332c6e08d5908aa00445c8822b08d2491c5cc4329807e3a2403885a30b42332c00987831a5200fc37386f50b42168c2d3956f289a25841c581ad06510be6006840b0b422e445cb8b8f17320f3426285890dfe194c1d894de8167004c059892118aa0d8c12182f88517004c6ec800d0782408481184511b9e00fc31e862d0b46169466180f309ee04fc6e683fd1b6e01c435b8a170153281c0544227990e00fe0098d0f007e242c0298a29009e006402880430026003401c8cdd1a8236dc6ec813504520eb42e3821ba44e1e4a098c013001a0f0470d828a807f004c68781d9007e00341e0957726c245dc09880810552108c6db8dc11a26012c1d6850f19ba04d404790230435023e025800d002637642068039078212cc22a8d69190a20ec3c98233045e023c6ac8d7b1a4d086e00680131bb2103468781d9078218d42d0862d0b4e02bc35e85eb270e4f8410d8265190a0bc48898227220117ae006840d002600e41e08e1b1a4e0f3c11792f28437004c2d093e1033d04c6006801322ee376420680390b46169c098815302b205346618d6d19ba03dc11a8917060a0c2410d8d408a8300342d085410796313c9a08c268a83003420680390b42168c3988bbf17662eb45d185ab0bca28c4430403f801a0f04009854108a217aca918ddd1a1e373c0ec81430b16375c01f8db7142e13dc66186d5023236ca50bc013001a34c468486b7046635624bac5e317f5150600985eb0c5a150423480130b42343c6e7858b001a25d429a83cb189e4d044428c2692eb003400985eb2a46343c6e7858b1bae00fc6db83ad0096050c0ec8ddd081a00e469886b71ab208cc031884510420f4443a85e307d5150600985a30b42548c6878dcf0b16375c01f8db70096050c0ec800d0072157c39884f70a6a330c2a08d2705e231d22f5c5eb002637622f5c0130bd61afe04b8ddc8bd7004ca9140af8b4616843988bab015e2ec22afc5a10b4654da079c5a30b421824009800d1b9e376466184f71a6101c66ee80138026019c035853d1a0e004e2d0862d0b461b7c07980710bd606540c8855f00261d5c6e58ccb18de32cc0098a55001a16842c68c808abf03cc03881910bd6157c65680ab1971157e03881950abd17ae038819100e217ac0ca89748bd717ac03880f30c5a1b7c90c8757012e34422f5c07103221afc03885eb12eb378431f862d051a168452146bf8bd6157c04b86be8abf1bd436f86f301e61b9c038818b0abe33f235fc5eb0c7e18b414685a70b421e442d186090dea393c17d45eb832a01c635f80710bd6061c78788c9222651347628c4118e51afe31f86f50c5a17ac1468975144e0c022f5c19300e31afc50b80f30d7e31ec03880ab22ae32da038cf0f00e2003401c8d151992379c64581d9027610346968dcb04ca50ec3e98da517d635142f58ce09973378c68a858b1ba931ee63d86be988b4d84162407180e202cc68846bf8c7e168431689750d7e0a345138a428d7f25d407986e70de618fc37a86df031a157c86186bf144d25d64ba85a70b4218fc316828d0f22430a4bac0f30dce1bcc31f86f50b42169c36f818d0abe430c3c886bf8026360a079cc450d7e03cc4ba8d7119671adc05580130ace483a35fc0f312ea02cc35f80ab1b0e32ca35fc62d0dbe1afa659ccb300de065a659c0f318f71bd42d085a727d20c024bac975188b064c0c881870dd925d607989750026372c37a82fb12ea004c0798245188a06540c5811927c636f2622c97501e6285e0098fe692eb311466780f318f625d48b58a16988b03cc622819503163e1a622c5a10b4e430c9f48dc7032d25d631a85a10c5a168c2d386b91b2e379c622951506ce142ca838975018531ee2d085a300e2332ca8a46bf802631ec3ab43d381e2108c7d340f387a61afc0ca819101e632e40098cd081e70f4c35f862d0dbe1d5c0c881950026025c65c85a70b421e4400683c10b461b7ca32956f01e6106c68c40f381e61bcc0a882490682336465946bf87a6064465c83d3032a1afc31f862d051a33462d082f114851afe31f862d032a0a3437a85a10b4e1e4435f892105f51afe31685a10b46182431a86bf22d633446818cfb072234021e9cf8b07a5289e37a8d4287a732e451383d32186348c7a980b1031a143c7e34a2787a616842d184272ade32e21e9cf8b19720f4c51386f50026348c1804cd199d235d46a74a27802635ba1e9ccb9144e18fc3168cd1031a371c1468d2307a631ba668ca2719a2065c31a862d22d61e0c3c486bd08e253442b44a2799a218fc8b587831ade363c8f4818d144e15a2668c6350c5a36fc6688f8b830e064c3764dbf8d7636fa668c5a30b4233443044f8785e247e408c8f8b1b7937861788cb89b7f00341e0917b1a6260b26c7c6f505fa18fc316828d1ade348c8614d6f8dea16842d38791060134c62d085a3103e34c26a1cd2305f934c62d085a324fd0be66c58d591ada) (ReplayFast.packedGroup 6 0x2eb66af80eb08de107454f8285175a053c0aa8166975b357c1428f7f04ca2eb4745912f1d6e052c8b64bad82a245b254fc6df0cbe589a3c0c66500490db68dd878123760db24c6ca9f1d31262e2c790328e4316342c5902c88c346ec88044399c6e380c2c58e3085d30ba40b892e082bf1c842308ad90b6e1c9c39089d111f246d44c78ba301ae2efc39e815f06ca29b43dc843909c213bc27692ad0a8a29546128b8882bf2e8c06b815f177d118613a88f908c243a49348a6d0ebe5ff45df878306ce15e48314461a1d249a4536830506861d7c5d180d7177e2e5c23093090e0e61ec5d685830f0e27e49a3868d0d622ef2390c56f0ae22e8c3348b88887305dc16c898d131e2e5c21c8bc10cee16dc3938ba30e422cc43c383750ece61ec47e88f9120229b43fc88ab21d220ac63a4721811a439475a836f188110e64c7872108722cc41c390e488732e1c046837302ee0ae491e838b171213548888fe3058e26745d1856d0b0a41b20afc73d02be508418c870f0ade1ee42758ba282bf0e043428305131a262c36b86d105ae0b548c8834f11f246d42db8ba30ade057c0978b972f6e15145c484390b061e3c75f87d302493306101820b238a316a65cc20b05620934b464cb781d23c72659c345226532969778008991f0af48c54c8b8d02082c8c44c899ca60c2471d49ed893257822f4c23913d917862f385e116c90f961f285e927e9321e12783750e224644a1188f9086210b4874933706960b5416b9650990b196c968965304e132069a78c1698f7013c94346c7a2924c9c0fb918086af19bc12d808d05b64564b35987b08e60d5c0fb90e283c359c40f09459217d08b650a822c85c70d9c12982e30d8e1b2c697931090af0d9c42b4c75845a46a2639c64f2e350b0e0e782c3039531be2968a6c889713ac22591a098b3161c1024c558f0e448a34fc3db14c508b633b865106ca093c05982bd266e34941d1869f074e08b420881410f6d31060ad8912985b24044234c2588522012548c4e30ade2a425f3c36704a6484490d88f312b1260e479882b11de1fe4138898307452ed6388925d277d22b62cc85ed11592ece1b392bb0a892ec60d58f5a97570dd45d349c585ba27124f6d2a913d92dbe1988e9694d719e48e04a5584ba4a72521c0d1090a330251ac8af1d3928c6213901f145d28a612d92e1031a6052513cb03187605d45ae4a17811a59da302c65f0c0a1ae2503cdb5220e00c24fec36b14a502be05797c2808b026c02290cc938b07dc17d49ad8c5a065a4c2d339168d21d615c97508203177c2f381008a830ae4535446192ba138c230854110e9118656c8461171125765938b97040e2b3a4a5cb65066a2b0249dc64f0caa301a384c7090e4a34aa490cae704162f9a48bc2b9186d242e15c8bee91d33144462cb69040e2c3a442c7050e06302243ad321164900360068daa804b00340124511801a1442063c00d018d09ee006827a860f00341834865801a3eaa430c00d1dad215600691f0900b00348e747b9801a385237cc00d1ee11bd60069292865b00341964285801a0a12379c00d20bd1bb6006895c8dcf003462c46df801a2312140c00d05011b560068d9a8b6f00342db4495801a125235fc00d17691aae00691168caf0034bf0409d801a0272323c00d254d18fe00695f68c7b00346aa4093801a024a085c00d021518d6006957886270034189462d801a4f7a2f5c00d0d55148e00685228b4f003464745a5801a34fa1abc00d06ad041e00681068b47003489c45a1801a45522afc00d0c8d150e00686f88a8315cc40244bf84160c0a23ec4e1264911961d683ea88bb27f458b445b91aa26121fec6fd0e0a307a1e6c6330c761ae21d8d28318790d8e9e693ab277a2e5a0bed4fd02f90d36a2692de86530cd451f43198d0a4992181c68522b90be651a84a685cf0d9c1a6428ba52a1b0213cc71f2339089e03288e883c70ddc9bd41858d6a446a098c0f11e9104a6065831881e70d9c87340d786ce2152008c67b002102ce1b28542815f199417340ab8e223222054c46525d9025e13c81e2811f0a1c5b74071811a4302037c64f185901b63a189ac80831c1422e403f8e0e116a00cc1d51e79004e202913680230dcc8b3400d801a01ac033853d1a0e003601f8013001a0f0431e862d0022221432b8dd9081a006434b80710082060c0c78d8b19e611f46428097010e328c6e0894b08aa035caca8cdd0f5e1ee407e87dd10ca05840b184c5068a15b46cf81b31bad01060388011002600fc0ab800d0dce18d4379957726c20aa427a8db71b8201bc8ce8cf30f06451c7448ca50dda0c0a00cc0130cae376401f800d078218f43168019031e11f4642919b015e11546e040198026376401f8157001a0f0431a863d0b42330cabb93610a7a34c415484231b6e408c6e080af19f212f425f84b3011e30940bb8bdd027a2ee4517858100d9004601f8013001a0f0400890232042063c0c280b30515004600988851b9e00fc006862d0dbe00446ec8041031e1d746428071012e02ac4a58dc10032337422a8589008e04e42af85350a81025e009813105e234a2020c013110a00446ec800d1b9e102c01c8cc301e613dc09f855f012e321422a8dc100e21adc6ac80410262035449d8cdd015254d44e28874815300fc0a4862d0b4a09041a08d230252)))) (q (q (ReplayFast.packedGroup 6 0x2d472f41cfa546017a05ac1df1c9202d40c98e6e816b077c72487d91be238e405a802300d60f7471c804f1c76029c3e5886300a2394c1118e4b08ae3964175813303be39240298e6500d2015c2d4939d0b7239cc11485c7080e274c2fb805f0d2e2d8205ac04f1c7601447298df10446392c0ef8e4900a63994032802100d2398c20083ad011a029c0e787cb04ca09b441a820100be16a41e782cf08aa02d4c0d96031ccd073e0298e651cc610040278e3b026637c422b80a70f8a1f2c3e7883b0f6a20d443b836d039e39a427b84ad0a7611944dc8cbe839f014c73283ad0802013c71d813301ee073c9bf84512ae611fc1f341cf80a6399420084571cb2014472981cf1ce6171c232422384de44ba0f9d13d0229077e0288e53009e38ec033806500d201ac3f28e3903be44c406c8eb300be088c725912f04ca07cc8d94223803a3e8c0f9c4711cdd077e0278e3b0fca38e405387cb106a1ed43e38035026a115c72c80531cca0144729802300ae00f473981df1c9607cc3d18f431cc6088c2d481cf197d088e0288e53044a017c010806904024fa41328df106160db20f9c0531cca008c20083ec83bf013c71d87e51c72029c3e587eb006a04d40298e6500a2394c033806900ae088c0ef8cb103e601cc8ad8df10b52399c20096071cc51f960278e3b026a115c72c80531cca0144729802300d60bc472587e70fca37c41378cb109261fa420087b31cc6569c05647e7a2621f960ca8e6e8fbb029ca1588c088af01440278e3b1912115c4578e3888af115c3ecc1911cdd115e22b8e488c830e6c02f4457873a397a1f6cf431cc50d7e166805e86170884112805f01e21ad416641cf89ee2a7c7344123875a00e4025822f00c62114410976d0966563206fc14d22dd0246a9887d30f621f7c0698ca480ff51aca06405f80fe395406f8f2500be402c2c5809080bf037c792807f1caa017c801858d012340540e384d880bf01fc72a805f0c82054c745809104ae3ada048c0df1e4a01fc72a81c3202a0d7c03f8e5501be3c940e1901500be0534320945480ff01fc7728123036e3adc808818b0121048e06f84d91e4901fe0918eb701be3c9403f83ed0fc101fe06f81231d6e3c944c380df1e4a048c75b80cd01fa02240b0834302b602f40e581cf08ae017c23f807f1f9e05447f08365280a3f841788f7f1d6e03f40ad80df1e4a08343ec87d30fda1ec49f58ca51f4a385c18b85851ca1048e0e781c5202a115c6af808d2022065470b812305e20bb463b8523234604a20e7c45702b602f406f8d5f039e072464d85210615115e04480df1e4a3a2c07c84571d6e1f943e28cd70fba40540b081c512551f9674580df1dbe3c9222bce8b01be3c9409d84570fa61f1ca1b445781be488479243ed8faa48821afc58b20150c2e1768519011a150a145c309041b04d4a07412381be45b202fc05f00ff037c03f8f2481bf0d7c75b90110322024612b8e8a80ff0754198916c80bf01ec03b807f1f9e36bc12082491f4a405c63a8f2500be048c048900301be3fe41068451202211d47f98907075a0f3c417883b2a9211fc6e88d9c841b400c124812304823dfc03b807f00f636bc7d2901104420634772820d02760654745420d81b600dc02487a30f261f9c3dd954f1caa23dc95840df9f9e31d47928091200616342c790150a16402a048c05f00fe02448a1901081233f3c02f80df00fe31d47928091278a4042048c47f048209247f981231efe00dc03b807f00f636bc7d28049202e088493d868d2a1e024422b92b11dca3954a0687bf105a1e9caa4813502863fe46658eb681bf327ca86868d01bd048e80b8411081a101c8018ff31ff2327ca8683b30515017e7e78c751e4a09047bf803700ee01fc03d8daf1f4a012412490171c2e048c02f820d202a07140df81c71d6e3b9472a830b0826101c3f2430b81a6088403b807f0f2656d43db87bb20061144ac3847f09ad08367e78c751e4a162c9b0900a80bf3c9402f813502863adc80581c5036e070480a8ee50a2639547fc8ea1199e12345f883ec824731d47928e1704823dfc01b807700fe01ec6d78fa503be092480b82211fd6330c72a81231d6e070c0da90151dca162c805830b041a04ec7458cbb120e333c3d987e924950c2e20385131ff108366618e5501a63e9402487930f6e1fbc228858d06ee083480185fb1d41048e03b807f00f636bc12482411efe3e9463a8f251c2e3fac0699017026a0c2c9b0900b27ba1f5c0914ccf9c2e31dcab14ccb8a26402a63ac35f1d6e09047bf807700fe01ec6d78fa518ea3a2c8978c7703264042664c8730bc611921afc1ab06bd1f063e4943686bf06a472a8c751d16013c7f58cc9034206b4772901501f202240ee8fe1068a05843f087e30f921f04b278fcf199611fc243848d20063fe47b9936323c231241af945c9997503402d943699933fac7f0838f1f9e0c74661c29f1f4931d60c8901098830decbb54bbd8a1218b25d6c4251509115e06980cd1c2e4ac472a4453ab7e561c042845308ae45f4052446f8a2a11ba54fc1592b451f96805850b1ff111be284854281bf11bc20e96b508de10741f08d5f01d611bc20e8a9f100a09641428f7f08fe617413285a93046181c8af8fa503e21f943dd8bad23fa037c0278e551d6e44bc745818f03123c9477280cd2819) (q (ReplayFast.packedGroup 6 0x488c163959100ba161c10883ed084a076c0ee81af03561b6c1e495450b9e585a1e4c69708fe2f1c25396a507923ff2212c697200a4d84abb95451b8a06740a981bb26090fb6aed86088423488cac88587247a5f4c8e283fb2762230c95482112dc65bfc97f93af084a40140d791f4879312f43988e32878b40041da901280bb1a5c02e42ab8b0e48f40009223055605dc1e292b90a5a2bca155d7430b0e000491183c518b248f415583c9085a12f43278507158e1afcb56859b11760fb458945078c9e12f42968abd0d7e5ab42cd88bb15e20fb63fe83ec885b2b642968ace87af0f5c325864f15a50f5e1e4842d0a5a2b1c56c83d7161510b655e8acf15de0f5e2cc86be87932c042968aec878b15947b143b58b1a3eea1b4c6091f92323c81a42ab80020176b8b9222800300042c3923d0d261cfc02e82ab087a13243319281152618a406292b90efa5d0c58f857b162a564438f83f7035e06ec8768b0306d211e41e08af719561c0429a84e309f20f5c43785df11be49621b4c6f90d022c7c1f18af70a6a1b743ec8b0d0a0e518c23a8f5a85571c7c02e8587000248f4349873f23ae5474a81836f163e15ec58a8adb05562c3450e8af685571a042cd8ac90cbe1cec58f8af7011a0aac2ab82d106d2150c1b2833b14910aae57b84e109c60aaa1b4c08d15b62bdc2d486d705a20b5c2a1833b1492466432e82b104a61cec3fb8801102e5cb450f925504e21eac044842d0f290ceeb78934680bb48f4349871d00ba0cec32f85ff0baa16fc2eb433ba47a161c98f877d0002017458f8b0d15b62bdc183d7b3203101762c394ea80031d1491e858724460004ba18abd06ce0c1c577927511da225c57a86fd06e6194cc3286d105a2308c0ad825308fe52acac890ed15da0cec57893b10c06236c1fd85df0d622a8402e81530b590cee93a88ef1146194c34085e30eaa4424a9e85c8860f000491e858724462bd4ba18abd08fe1c7ca5595912f962bc4389833b15da0c1c87684eb29990cee37e836706e6094c497895911de239c416910f147e0d2c1688d3a860f2bd437e8abd04a624bc5768307147e02343f4405d86d24262000d5910e3e488c37692b90ca6161cba1923d28de23b443580010d6213249d8805d101e43bc19d88eb01862bf42e68ad486772b642e68b0080bb14c429a8c7b15b2173486e8b0080031bb495c95910e3e488c2c39743247a1a4c39f8b1d000214c429a85ad158e2c4c12983670d02185c21484ab035e3cda000d2630ca651bc47788990a9616a400083c92aee4d8402e821d0fde1124a9592e9058a1f64b388e5680bb0754329946f11da225c9d8877529d6177c3599025067646b456c83a10d890006329946f11e21e74476886b0b521c142cb83b52d7a00042e293b10eea230c1fd85df2b464094270850920f616bc0ab84fd078a3aa40908f54800316a4b5e93612b06194ca3788f10f3a165c931847f043a1fbc8128835094e41ec0d781bb03823cbc7868f4f1d523d5476e8137078a03f402e8000906b112428387d88fdf498c32484ab0a0e03143ec43b58ca651bc476886b0e0a16b41da84ab035e0704753852909c222bc27e43b58b5210f41da90250fde420a2d6c77507f640945d88526879316a434b847f03aa3d6c8128649095616b465581bb0382163406d8ecd1dea421410683c9079648d43eb45ad8b5219242558cab0376070483e8eef1d920f241e58047041a04d43e987d70f62328471685ad0cc6199495845ad8abe1be47c785ad213a1acc80d8f851ff64d947db480f8e0a15a456184e109f21fbe1e58ad911d62b52376d2b90e0a488cba1923d0dda2b1c56089250a6a1fbc55f84e3101e28e441a88ed26be403c55c483590d65ea2407c65f0e0a0dac1588c17049a321447681ed10d613e41e094628fdf488c32f923d2e8624942c38ac70e0a1a4c39f84470fde157c1b7824b060e28e41b582b1182e321447981ed10560e8c56183310dee0bea183c16f060d1fa61b582b119024c2c64246eda47a094c3f4837306ce4eac473910f06960b44046880f0dda2bea407d23d24461fa41b393ab11ce443c129837306961b4416886d711da225c435865f011a1bb42788b008fdf2cb4ac747e984a61c141b983670e96239c887834b05a21b44382874b11da225c43588ef09c6488c91e847f0e7e1fa4407882d0fde074404689370cca009436a8e57043e59c23f7c7050e9623b444b886b09c6197c3f789431a76291a416c68122c2196c8938a1f0eaa452a407cb071626197c3f7c08d09e11fa69d897cb0bbe496458547e786ce1f96b7e874a895b161c25647d9811a3fbc2a1479f9fba3f642c58f128ec302e46a5474d875a01fa366c04d00a6498c58c8f7a8d7f12f421790d68bef19c42af825d26d50df605895ce862348541b642ab95862c0a0e9c2d306fa094c3cf880f0556074c18843498692434a183c6650e820094183453b888e05bc2be8db0895b1e24102429d8cb21a0c39a8571257a23bc4738859219249e48f18761053a1b34c1044578ac649c21f6d1c5040600421f3c8f30e9902ce33b8651057a093ca1f8365016622ec98c43dd857a0db6163805e86172ca45d1820715a10b3e3938cf50d7d04b62c191c5276204b416e92fa845b1cf433086aa845319dc1ba822d2351088e2dc8cf110c9077e28a8bbc816b) (ReplayFast.packedGroup 6 0x25b213fc3a10e2e0dbc30d865921ea263c10584c31286278c1c280d712d902fe1b780ab009a02d40328069017e09fc16285df00be0a5c46c427f80ca01a416286c0817f0dbc8f188fb112e23f4b8280be828b40c4242902a817f02ac1f286fd0e2e166c4518683009a02d439693f5193223649678145090a0994055804d016a014402180bf053646f42498d351f22118413f8e2e84c70dbc4d289ab0dfa4efc38888fd11f623e445188970f2e4cac4cd94ad133e098c3968331182e2424904979f1259098ea56899f11f21e5c4d589a50dfa014c02885df257a42544bb85631332098c4d540ab81561d14107878285df1e5c17788b912190bbe3cb8705259a4c6c487428581e6481c43d8956841f161410e40bb80ce01a41a0847b0f7102ae10e820f015616143c140ab85ea02ac3be806700d614f439e806919be0b3c05d834123f60bf40c8818b30a102ee029804f0dd6416a055c21d05ea1df405d836f0cc215ac03380510042008c034806b011a5c5c23482db07b247b41a08a1705fa04440c5966b2cc24e1cbc085df01560a1429a9763176a200450d894d2692248a142c9d71382381c49740bb843a0bd43be866108d21594b8b808d06de019c035853d0e7a15ac011806901760444142870d05de0cc41a083130422138419685350e0213f4433886f2192237c9df8c7d25c6286a196c9d7137a25f44e08953136e1bfc2178b850cfa2f4c1a38e0a85df014c027948920b60bea142c051009e0bc41778f65071902ee33084690aca5c5c1b7806700d614f439e856b00ca014c00e8023071a084416c8fcb06020cc40f681b3037e52f40cb844f01760a14b708673065a14d43808e97132a27ac7ca8a08865b26f44be89b913810b3e00e802308f60b3a107c20f05e90bfe45d989285eb08742c28786841f28b41078a0f05471a24671420f8efa28cc38b820f134a271c26d911913c5083e3be8a330cfa1c5c029804d152662644c7844713c6083c4e34263a59a265a11ec6fd0e02273a10ec053009e019c035853d0a4d084602980510d1258aa0f4c69700ca01a415c835e83cf19e48b441bb886a1b2c36b856d176506662b692ac818f4ec4ad193b1238a08f436c815902a61302047c2c71562017a02ec5870c522a4c00d805d257e403c655405d8172006e2c386930e7e01741e3808f2502198c31f8629018a5d0c06381e90332017404785872502031439f8693078e18a433192b92e86031c917923f2b22006c321419989220bea047d2232e2e01760cc808f00ba0aac95c877d02ee19a429681bb03324ae43be866900ba05dc296869326b62d320ddd497151106661559743043a0664a00836704210666155821d06e25d0c047923d03ce0664936921b221e23cc41183a3066a22e45534199a446564495c85870cd2236c30183fb27621ac48fa8aa1256206bc0e081bb2c2e15a40cc41e7a572488cac8821d0b0e023c155923d04c6471446d86032fa60fec9d892a903ce1ac48fa8aa10382585cac1815305fd098e1319497104e316a131c8271551087610e82630dfa0aac19a9743011e56441b782a323be2932151c6fd066a0a8c1b582f525790a8e1d191dd21a1098e334821d0e6a488cba1808f05564ff452d8b3116b6196c21792b92b220dbc99f86fb11de030c8b091c507f64ec410186b1054602f48fa421d8cd25d0c5998a5d244619741558b79251a2d7421786fb01865f2c9d88b670bbe40645a8408f8562023c10e97430556098c52d8a4d21a20bd6476889731362942131c08f043a0aac936921b11e64cfa047c2b1011e5d0c1558a5d156605d4546422da23a4af210ec08f2e865004ba1821d06d60d9c1168a4c843b023c10e422d85561c541cd836b06ce4d7c476889721b2294210ec2ab2e860ac452e821182ea3da2067d2b1035e06ec0cb402d804600a4016802f04c608b2047c08f0efa4ae2047c05d05565d0c0bb82b114b205d4544405d85721a5c91182c700ba161c91e86930e7e023c9588211019e2254b05832d23e9033e958869707e60fec6ef8bc70dbe53bc34b8caf2b32432c0674211a562077436f8bc70b9e2e72047c5870d2e488c95c86cd058e564402e869304221d4c3a8808f03ba06bc0d583c92c2e0fcc1fd85cf2b325a942e184ab1bf210a40968731231619ec25e9893049a355c6a99692825b400480485892025023e95c8697244608443a8812d0daa1d4c2c386cd058e1a4c9ad871f2b220174155923d0e7e023c9b095772b065514288920523fe06ec0cb921912524b1c067cd1b227e12f42c687311e45023e34b82c70f3e033cb0b83f307f65664b5285c3011e0874a7784df078a462c1b285e10185087634b82c706d22864788408f843a603c896935900ee12540478a670c21033e27684ef0d2e070428d81b7112a47d425781971e0e351c82a80cf238a0bd43b98dfc819f1a5c16380cf08fe087c30491f31fda0bc41b48f171c823b643a68f1886d30da43cf43eda012162c809412d8d2e488c10892b90ea21d4c163871f2b2201742c3923d0e7e1bdc09683ed084a14a4a21879f036e0fccacc96a5032e170c3168865011e0da634b839d227e162c1b44425858e4d84abb95832a8a087421281c10a26129a212c52f07e6557c73c8e870b1a3eba1f6c71f2b22161c34981ab04f214a41f9829087934d8435042118d2e))) (q (ReplayFast.packedGroup 6 0xdec0338051009e01a43c183412401008601e896e803f007cbb4864500424db4034806530d6000c3af801d00d6014c26b856323da5724055405380a601342be960a8043007cbb4806900ca61ac16d92e100061d7c00e8053009a02d4b05856b01762474158910b23da017c47e89490f0a00848b09349142502ee0018053003e5da4026960b0ad6442c47c82db25c20bba05ac01f05b64b84001804d009e02d42b592850396075415b856f121d02d60018065003e4db4bb4806930d61d7c8f680bb03661e0c028804d016a017c14b8fc081771d7c055c06700d21e0c1a0916c808743644a9403d945a08244a4401f82da05bc10e856b02b6000c011801f12ae03cc4f4401f8ad6007c4b78e6d10f60a144b3827501860844492401f86ea17d44408583003d008e00e806709ea00740328053009e01acb0b971709ad007e37182e71355000e1078003003a007c50d87870043014c02886b121e5007e1078a33000600743c187870d62275c011806b003e2824963971707b1007e2f190192e2e2652001c003003a019403592b9119e1372001c01f0006019c01095a3215d00864eb85351465000e02980510006425450d401f804228dc00e84b1007a010c50d801f144a19344eb89271465007e00f8021003a28cc4f584b113ae15a429a84c90d3226c2021c05300a2010c2ff90f280870074032805100d6471426e403d803e27ac0108a37003a12c4033805300a201340348a090ca64cac47788e71156479c4d0899513ae5edc4d88a93144a26ec50d86910c261762010c01d0eb2159ca718f7a803f007c2ba801f088e0074032806b269a431426f401f803a019403590c509ad0076055803d008607a411e80bb14421cf4512801f003a008401189650d0615c488c89e119be4ad44c489c3235e21e443887190a620dbc167894081772894029801f003a0084011804d047a259424180bb0af2278205dc0d711c6259c1b5816d2cd62462021c03d015602ec5018043134502ee0558053009a161424140438b0e498a01ec0ab017e051401e95f3009a014c8fa837b136100f605580bf2be602ec39a8145017e02ac0298051009a00f44d88a9331322654214865914661bf495e80b51b463ec415088ee807b051405f86970156014c011804d00d602d48379069080600f4749826708a2098c1ec9066807b02fc055906f00a641a4201804d016a03440288fb1009e3b0c05d81450d2e010c01a8cbd0266029c83b87c50f961eec420803d22b650342629079044a3bb4228865900be41d495586a70aa609fa133c0d1098a217442f87bb0f625034adf8eed03123892131c45520ea065471240bb828a02fc05594e304c626ac02680530952099c4a483250e4e02ea133c0511f62013c761806700d20c141a091b084c70ddc1bd82a3146d051602980ab017e013405a8145053e099a0a2d06f090a41a209bc24d0ea902fe05f856b043902fe055823d026e02fca7189aa817f02fc09b829b0156098c5169415028a2522151d41512910a6e1318a3684cf013405a805300a23ed42428fb8826f014c055804d017e08f413389b1090602d402781b3037e4bf409b84851d963bcc044922101fa1f4c3ef816106ce416209bc06700a601ac09b909084cf02ac46741378b1e04da0a2c04d016a019c0298069060a0d0419a8144847b160c93140bf815602fc1b78a93009a014c17c85df3132111c133823c84ff278c4c79195240e1d943878a0a847b08f451689c713c64d044c7423da77e1c4411e88fb11f2225c8da872b04fe14d44be9195136d09fe4c989e9221a273a133c04d00a6336c9d440bf8156538c05f42638156538a09bc53d212502fe055804d016a0dbc028804f00d201ac13191e311fa23e445180bf055a09fc09b8a0104ce12147658fb906122524108860f05ea284a133c05300a2013c78288d11292084450941378f2e02ac1b7806900d604dc13382a30c1d099e3418737009a02d4029805121e627bc2cc8653053642447dc848904cd0a6e02680b500a6014424284811f6a099e14d90d2826f1bf445187370156013405a805300a2010c027806900d617141f292cf0c1e3b1c09b82f512060b14196909101a2120489d87a50f661efc3f6834704ce1d221a3c0ab009a02d4029909101a201447da86c10b36008413281f10a024fa42298e2a84cf014c028802100d2469410081d12e52099c280432d890a171c7dc42c5858a4fd217ac5e311a20b1624290aa84ff02ac05f82ad06de478c47e8899145a27ec162827f141d0b16198805300a243cc34485dd0bbe1bacb3f81ed05f50ab61b791e311f21e5c47d88970d06013405a806700a601a40a282ad145a0b14507821106810b164fd87030ca6019c034806b0b8a1c5c30786c12d7e49041c2896c855b0dbc033805300a21c4416286fd215a177c36090f3055a5afc5f0836705ea4b8c1c2895a85eb4cac4f742c580a60144500909925c6177c8798a12817f02ac05f8a2d05ea08f416242f580a2013c198833512920b647b240bf815652b41b791e311f21e5c05f8a0f0dfa0b141988335182e24fcbcf8914858b1a0c02680b500ca014c85681450bbe1b044fc922e817f1a0c055804d016a014c38b80bf04fe0514033806906820e14252896c84ff02ac0268053090606cc97e81bf00ca01a41ce83a100be0b1413f88132cd6) (q (ReplayFast.packedGroup 6 0x1b5c168808d27164ec41e1434f860600942ef8b970ebe0d0c4ae837506ca298c04689f9133a2e44393801f0bc6195c2fa856f1726138444092ad27622dfa181cb970e220dd447d97ba804b0dd41b18215172200945cc865318d500965cb88970e220dd41b1821517224264198875f06860d3c181895d05b2195c01296570b61009627086610e7a02345cb871105f607dc0f4938b004a0f0e00f97ad16fd0d8e5cb87110ebe2e548c9854d11fa2e644558a050d3d0d3e5cb83750ebe2e4c8e388fd11560d3c5ca8a050a9a298c1ed8b98869f2e5c44b8711042a2e4484c833111422e4c33e85cb04061d7c1a1895d05b25e4210ac21511f20dd41a1875f238e2e4c181808d1a5508563cb821517320d9c1b142158cc208542ad801e842b1d7c1a1834f17260dd48e388fd11f21fe48da856f04290d3ec2383038e4a257210ac667164e1cf43af84690aca4ea400f895d05b21c9c15193a314c613842768365049e1514386861902bb07b41588270822f28fc1048a8a815f59c40f4401f815e045c600801f08e62a0a00fc117180202bc00f8c0317fe05745fe877d0eb5057608b8c01042a19b45c782bd003e300c0ae8b47049e0d9405795db17f25bbc37f889d2d222bb40f6882911ba209419883a32e760dbcb148bfa842b02bc08b84691801007e08b8c01015e05745a3821517fa285400f8b8e842b02bc08b8c010cc211a208bc15d168e26cc4da811701362ff208bcca717fe045c541815d168e5d7c57687450922085208bcbff02ba2d1c08b8bf90ca62f9c6358aed042b1da46014117822e05745a383670e8a118460188ef114602bc0ff89f9092a16cc35a94ce822f2ffc0ae8b4706ce1d1460b927508f6120454140af97fe05745a3811718061a1438884a518020c0c10a9165015e1e1a10ac11718060c0c10a8a82815f05745a3811718061c44a1082d705aa0d3c3428373232223e404684a518021e5c244875706062a0c4c282d911fa21344d989b50ace02bc1518b8f03b22fe4a149887078610c4b2843038d0a05745a38711094a30044d989b506ca159c5c7865d190d045e0ae8b47136626d41818bfd0136045c6004303811a05745a38dfb0d1630045f390e115d905768f68aed2e72300c38c82db011a5f0c541830304162fec0b682c4822f2ff45ff8117168e47b41c48aed2c5212a208bcbfd17fe12bc5e284b90e3e161433d837302ba2a0c32883652dde045c57681d505b20e2c0978905039905765fe8bff095e2f1438f866f02ba2bb416c90e10716474c31d82372292460a0aecbfd17fe02341b98253057219ec182871526960cd41698bfb2d1a1a3c4ec971704062e3c2ee815d2b324d145fc44af857219ec00d933305562d1c38a934b066a0ddc169825317f612ae552968c89534d2c5fd449593f20cec2ef85ff0b4a2fec9048aec851f1a342c19617112a049c09583e5044e133404042158e221d7c342837b2f9e23f48b0808d092202bc9da93290e7a19bc0ea839f0f0e2e3cb368b47130a461c16c821504060974058816b2f220a3c1788196815f1c44be788ff0f3a1d7c0468491276a1cf433797170f0e2e3c87b8bc5004a08540578984842b0b6439382a30f722fe40f486552ce234f410a897489233004248865b0cb2194c5418481171d124660086fd0e223004342837b18d65cd45a3966d15051226330865f0cc630045fc8933171d118624488e7221e4324600866b168e342c576877f0ad61182244cc0108f649d4240c28517f111ee60093bd171d11862b88bc50db22fec342931688a70534196444b90da237427843dd8d2e0f72001c0030fb110fe00185f68877000c29d435780060d5a216c003089510960018a5487cb000c50343d980061812057c003015d05f6001817c87a7000c75c43c980060f4a1e2c0031ee50ed600186e0874b000c881418580060612087c003021d0e6e001985486d3000c95042c180060b021afc0031fe10d1e00191cc80db000c03641038006040a196c0031871044e00181128657000c59e432580062c8a184c00322550be600186a085eb000c47242ef80061aaa173c00330d10b8600190fa859f000c82a42c5800643c215bc00321c90ab600182e08547000c69d4071800601c207fc00301fd0a8600184f28537000c85e42858006403a13fc0031fdd099e0018fa6813f000c04f42638006301211ec0031f01087600191fc8423000c783420f80063ad20f4c0031cad05160018dd281e7000c6dc40bf8006232205dc003087d02d600191508063000c018408180060202059cc170dfa4472055ca671ff501ae5338ffe80d31c844c5902e80cf3b3c755858f1d95019674c82571d9d014e34b87452445014679083b51e35013e16885a0809b1a2c2af40438cee3bf201ed2330b21008e45d918e8007008c001402186f621c200fc66d016500762b793da8007007c001801d05b201440278a2d0b6e3d944f483311772273a00fc003003a007c010871112da035c2db89e28043007c001802101ae10ea010c01d05b200f43e68051009e0cac1988021003e010c001804d300e278a026c3672bc60e9437e84a5282e1854397858b2555010e001896d0dfa505c021403d8e4e0072010c37b0005007600f80030ebe0074028804d06f60e34010803d124a0d9c8258fad1cb6403414b8fd0807b000c00f875f071a) (ReplayFast.packedGroup 6 0x3cb479585891e6100961ed8b8722320094036823d2e2e538cb3683b1064e3b9c39c84e305c2421c1728f4506322c8462e8c5116f61c6c383865505a622d41298754863314d446283cb143a4b1458b42e585ca0c1c46242e598a2195401f81ed0b064ec43ba86b328890b8643c8c6d0a6a3142151ca1d162d08f603692572bb6448c9a396e1054627e40ff833b2b320f5437586b30c0e0a1cc2d80b717ca324429541d383c22da2036c06d03a5081e19e81fb1049074e0e98b870cde1cf43938207003e2f44b8b830305b21184b72823d09c2303460a81990caa1c4c2f185b110f9081eb8b81d3040e1c9c5c3866f0e7a2e9cb72823d1856287461942078e0214d43938b870cde1cf42719717040e5edc43c887d112e0b845d78a7b176e08f610988db14d21184160808109de13b405b823c85c3611c8d58713176d081e39e8b8d03c25b945f141e18a6a287404c92d683a72e1c61e806d17ea1c9cb8b8c1f0e7a2f0463696e518a101b6429868d0e7a160c1728805088a013e337873d08d2118427781e103d1009688c83db0cde1cf4012806d06ea081c18c868d0862160c027872705ca201421481d302be21c44e888fd290e5b9461341d38b061a3402782e50db2214c012866f0e7a14d438082e0809f10c41038343004a2e1c1c681d30a6a1c0402741d38b060dd40e9887102bd0c661ed911900da081c0128b8708f60c641ba89d111fa0234b8b815f10e22f5c5808e810f32309c101820b2f0230ba18cc3430a6a1c041c6804f86ea4efc47f879d0e221cf404684590632411c027904488f71c9c1ed911900da081c1ba80250e7a274447e847b2e2e5b940af887117ae3a04613447b80da0f6c88c820713a223ec435872706ea009429a8701061a11ce198830b8e7a1ee480e8fca840f00942b78571040e4de499787110a6a1c0439386572e2e138419d8b8109f2158443342078ade0dd41a18025170e19bc39e8431040e1c4429a870108e60c2c34297cf1d2e23ec9cf88972e5647aa239c7010a6a214c346856b0db20b94170c71106ea1a14be78e9711fa0cc48b082e085cb04bc39388530c8a09641da821102d20b94517955e85c3201422282e12f22080c0bd9779230d081e218856f0ad600945c3866f0e7a057c0e987270db232a4be788fd0f725b9427784ed184e1094612948683a72c0438c83430d0a5f3c2dd838d1202056c0e9820304164714617406da2320f6c33782070ad615bc2b8847316b601b45eb447386f6009429a870108e659b455f83350d0a3a5a239c0250e7a47b43938b3908621b6459480c3143a5b945aa420787b6446401282072cda2d6c29a870126d22afc393837b0e0214d49b48abf0e7a4efc18688fb2e2e5b94594939f16a90c3638893bf27de4362103d66d07b64464012820706f621c42fa8b31110210c4bdf8b40840f138c39b87110a6a1c045dc91250c3a0cc443382d109fa044417e4025803e009410383c30e2215bc337873d2cda11cc23d885906f61a1488585f511f62204405889730ea138436484e709d2118455e833526d259042ef830c88f715bc36b89f1256511ce47e910a861b14e46b5830d2c9a080c10587d72dba20fc06183eb00da53245e44207804a59b45a74025803e15bc39e83750bea2204b8b8025085e61d442384e10d9223f410394e308c22bd423d86b313f211ca23dc025011a0dd442388fb101623f42fa888130ea1b5c367842f08f60cc41868203310e082c6049781182111ee3378469085e616c239d8871811081e5c382070cde1cf4a71846908c21a14c438aef13f2177c35996592159118639387b888b311642c9406d82da096c03644318ace49c21edc3db223205dc218852d30f510c61ed8f01169a1cec0bb866f0e7a10c4b8b97fd0606007c2c2871f0f36149460382530b3211845e5856d09661a1c47a87ad110e220442d85912566532429884e107c6510a230cf01169a0dcc38f82ab10a6358c19a82d31a72000c60784ef03d2471421286c688635c5c1ed83030f3624ea045c08b04a60944a4a442d8d2e0db615c836c87875c5c181c1e30d2e02fc15c8303058e0d3e3c3805e86070c0c166c0bf004a2e6a05fc0bf16fe0b345cb40bf817e07540f182b90b0a1a5c23f84b909aa0d3c88c801f0ada3ffc163933d1e022c9c8ed83732d7e0e2c836434f83c625e44bd8b9901365ce459340bf83c60ae433d85850d2e25e44bd80bf1732488c326809b16fe2c9c25c8389220a007c2b68e4c817f078c34b8b97059a2dfc25c84d5017d0b360f182b90cf61c7c15594dd06ee0cd438a934b164e2e4c12982d3095502fe0f18585172e0ae434b834f2232007c2b68fff267a512405f80ed0a7a40bc166909b0e52091c853434f8b0a3d742b69119003d08560b7842c82ff05bc0bf41e3972a078c34590e1172a078c3458acf042a1df45cb8b9917ce4d6c5934215972a233c0f1cb9b06f608545c991c711fa45840128b270d020d3c53181e323da2b3a1a7cb9b004a0c0eb368b26842b2e543918215173202341818b9b004a0d3c59343038efa48aa10acb970d1208545cd90e124be0c0a10ac215164e1c8c1b1c08d069f0b6c0a284e486072c9c5f38ace804b00945c9834f17320856635864d0ca60852012c303004a2e5c2f185e7042b2e4410a8b94869f2e5c1ba834f060600942ef87112842))))) (q (q (q (ReplayFast.packedGroup 6 0x6a46b98299193903ce0798d891b2a11ac098407f81e20534229809f200e01fa0a0c245057d03ce0798cff1b0205042c78d84828303cc67f83291ac236040a6841f028236441238e19043a32740748c790b3a143c2898d8d1afa469c3e195b88283053406d82350292347411f808101d231e40198140829308d401b814081e705246c2841f022603cc11b807f9b2208fc6998d1d0b3201fc8518842829303b40a483291ac2360402a840f0666401c0408d330442091c11f80491b22347414680371152018c06882e48667103c2ce859b084210546c88d7d051a489c4524329825e052cb5f42e58352327215fc41d01e23242147c2f11a3908e62058238851b166c2cc8729046a104c2fc42398b3a166427b83d0846f08e407941418a2635f4025805500fe101cad7413381b603646c08d4904720cb203fc59d0b36144c6be840707d5015602a8cff026a334c09d8cb5028235840a18d8518d2077a02ac0550342334c099818319690166246807e80ab339c11b8cb50266334c07c805b00b201542cf859d035a06a46c68c9d01121e3c00b87bd0fc63352144c087050f063c63c42818306339a13eccb5046f06446c440a198fe028210cc7cb001e36a20bec375049e0d94b5b417982f205f20ecc1e703b222ea10bc89f11cd07fe39c880283b31ce421a8a6a82cf292c54c8ab50d5e2a0419a856d1f51010e0b6801f008615bc04682db2cd64db48ec836f2d0617d4423888111f6202c1629717060661d436b81d9151628fc1949383150d010e16d808d02ce21fc8b080431bf605b4b3591d9151e2be49a482c51829010e02181fe82cf010c0b381ffae72306a0b3c01f23da02343308dfb183e2be479d816d0e2a0cd416d808d2cd6519c1b082c5151e092c60a82b10d024d2464581671002177c2f186d70d96228444b8c0d033228ac9ca85bd03fa2f441f18531051d076699490db0605059e1bb8a8f19723052021c0252e72059c00f869718aa074460683c318121c4415e86510ade12f4021416782ce1a5c0ec81fb8f0e023a0ecc1d9003e07ec54585ed0dfe192c39c84bd085e0ae4351867b117e22b444b824b2c8252bc51f41fb857a19ec12681d90c96166439c842f2d26624a0ecd717017d059e00f86770ebe1a5c0b38787135e17b447e88ab291e569418141678c96166454583c3085e47b41bd968321a904b629a976282171df429641078a5a007a05bc4bd124d01a6c3a8afa809f0964b6840258cde009434b8e270e3e085c337846900d2087c16c8207009e08dc03681950601013e10b873d2e2e19bc034821f040e45343dc97fd0abe0ef405b81d9009d02de3dc8207229a157c1de8219089d01a603482d90716474a034c66f004a1a5c10b80b703fe5c5c13e9671025a4ea408396f3175207ec08586972a8e549430484d5267a5124b08853d06120ee40348f37073a3c2c7238f591241042e31c969a820f5c5c33780250d2e09f426a9671025a02dc9d481070ede042a083c66f275211a401286972e2e02dc13e84d52ce204b439e855f02ce5a6c14381fb0d2e0974b3895250502041c0f4852e820f0a1c0fd825d020e06449a8830907e20d7a083c287011a041c68d8425077618d2140c1ab2806346a0b3c66f0e7a157c9d484692ffa0d5c01286972e2e085c05b81ff07ae09f430484d52ce204b413282811e964cf4a24853d2d7e0f840b38f5f0f1a062c0c88de915365a6ca9280691e6e2a8c199839d0f4e1ecc70041ff811a27e40ff9697048e0a1a085c69719061ccc0fd933d28925afc085427dace219bcb8b80250d2e1cf434981d90d2616040f48003163a11146b183f70b81076612e827c825b19bcbfe93a92e2e009434b873d097a0c0c0ec825d025a1a4c13ec4490abd04b634b812c83b30c0c25881d8816f59c433797fd27525c5c01286970e7a02c405b84b1097a0c0c0ecc1e900062c74096c52d222102de10b80250d2e04b40ff827d2c4a07b43378469032602dc05197fd27525c5c39e81d9057200920ecc6970c1207648008f2309aa55141f68693092e157a0ecc697103e1cc433d852d0c9e624c45f88bd107221249e4974d184d04b63378469032a009434b812d1bde45fa096c66f08d2065418082d902ce2f940128697042e0d34b8b944d1bbe27e41f08f5f01621cf42d381932ce20994b04858507ca07645c182b902590766144828d03b239f440f82b90a6e3fea146c2b91ef10a2615c8f9e83b3124c15f81d91e35085e33784692e2e009434b871d0d1e085cb8185dd2b32106c9a3965f2c42276cbd342178512517c347871d0cde11a4b8b80250d2e1cf41729327051a276410b828704765e92146c0250512517c39e871d0f725c5c337869705ca4c9c19d828d04ba07a219dd7170e7a1c743dc866f004a1a5c144945f05ca4c9c05881e885cb1c74a24933d05ca1ee4b72851725fd0b96b5f85e885131a3c38e866f08d25c5c01286970e7a0b9414497030bba106cacc93472cbe5884bd3428986760a2417d81670bd21bdc0ca930285135844961828886770c5c41242e58cde4ea401286972a4a1a3c38e922513b10a0e2a38549085e0c0a085c3090505041e083810b032d0956bdb956703cd094632784bd2d5a22f48da82b90cf610bc03792b30a92094412a84e709d25252170d1750be908f6c4188ba80db4534672406980d2) (q (ReplayFast.packedGroup 6 0x372014c055196a00dc669802900c721143ed88d2805300bc6bc80172c0235f4ad6802900c63644203859d0b360fa423f8c9e80c7005c0178d79021a09940758055196a00dc66980951a3a29e42cf859903e259246998dad1ac1015602a815309ea005a02ac017005e35e401b8cd31b0a3624afd8d7d080a01540c8884519fe1f6c910807e802f005c030c0350066018465a40179b02037c67f81e5002e36240c58cb500c636146c0803719a6142c06d401799ce005c0438c79006e334c6c0802f1af2362423a81952b3232d406dc0db1af9005e06f8cff006e334c07e80470b3e16743c780170fa61f8c10680df19fe00dc66980fd1b02188c36986250b1a05840b19211103a151206fc02f1af2018c9098d8481b716742cd922c80c7018c67f8d8101b632d401b8cd301be03f414040df9b02018c67f80db196a037c0c1828919cd037e01b8cd3008e167c2ce964d0fa61e3c019828681bb167c2ce89d481b716246c6803719a603dc01a80470b3e167446987d30f1e36240c98c79010a021c64e81bd19cd018e2c78d8080ab16742cd83ea805f16742cc802f01b636142058239079e32d403180db1b0a00bc6c48239196a00dc669859b0316339c07e80dd00aa35f206ed64d28c248a202ac0dd005e036c6c28239196a16742cc840b079e11446c4819119fe00dc669818b19ce03f401c804700aa167c2fd8417255e327426b8c791bda0224078878f0f1635243d187af055e183206ec02f01b6361411c8cb50b3a166420583cf08a236240c88cff006e334c0c58ce701fa166c23f80131afa17ec4c38c9c81b703746c0842301b60a4467f40db81ba360421180db25ca358206dc0dd1b0200bc2ce859901b611441e7840d1b220e840c28d4881b703746c083a101b6352206ec02f0b3a166420483cf01ba32d46c4845518f2064c67f803719a616742cd81211afa16342858d8c81bb00bc2ce859902a648646c8840d079e13d403140db9946365203fc18b19cd018e6c0845500c331e40ca8d88805f20dc41788210fe21eec3e7806307fe01842058409081a10046c28d811b2235f403f8d4901b632d406e80e501d6327463c9587052e11fc6999615005e49aa06ec03719a6167c2cd8153064a2a146b087791a65036e01b80a719a501fe03184011afa10346c884091b020ffc41787bb0d6a3624a7f93c5094211fc63c95871939018e03f8cff105e1f4401b8cd301be36140768cb502a6018c06c80db026603846a48d811a66339c1e4828b1ac1018e0768cb50072208401b8cd3008e015403180dd1a9208c4115828f1ac1037601b8cd3008e0154410803900c6088406f8d8501da32d40a9807f19fe20bc3e8883b10620cb46c080dd193a038c54e82a9084e35f46c895c71b4a08bc6c68d331a3a06f49548ce7060a083206ec0df1b0a03b465a815310661ecc417883b0072039c6be80dd01d2127c63c40e78b3a166c07340ed905e1f4401b88d319a5039e24283e881bf01fc67f88210f9e00dc66980df196a03dc27b964a81c3034c0c48c7881bf20bc03f8cff01be339c0c58d8881bf1f4401b922119a501fe417803901e601fc6c284f701be32d203fc8370fe204c4410882f007200dc669804700aa167c2ce807f019203b407080e700c6352464e8c79046208ac0428d611a3a1e2c17880f7196901fe9068d8102ae20dc3f88131105e20ec01c80dd1afa571c03f8d8c81bb208441b803719a6011c02a859908320aa4110806301ba3524803823f1a66428c68e4131806e334c2cd840b081210342008d851b0236446be815701de2eb41e28a231a6635847218d1c81e720843e7803719a603cca1e8cb481e720bc01c80df806e334c023859f0b3a063c0c18c7919ce021c07e878a80ff00dc66980470b3e16740d381b119ce327407e8148806f01fc13e807f0342339c07c80371af201542cd80df107a48a46be85131b0a13dc781823881bf01fc0d08ce701f200dc6bc80390b3e167441882391b0a144c6be804b1b121e3c043819318f101fe03f8cb519fe00dc6bc859d0b36166409380df1b1a16342c58d811b0a36542898d7d00961004232883d107620c41e784511946568c6a48d9104661ffa06fc07f196a00dc6bc80550b32143c0dc851f1b0a339c6be84f701f207ca03fc12f18d201fc6c681c3038a148428c8c9d1ae60a6414f8d491a6618b42f4407f828e33fc01b8d7900720154634859b0b1a162c6c08d851b12108c28985150a1235f431695a3032a012c20084651ac2219463c883b00fe35fc0698792806f03cc6a480371b1a06b40e2821d19fd00de01b8d8101be16246c240df81be04c467f41e58b1a3632098c0371b0203cc6a4858d05c9037e01b8d810b3a166c0d081a919ce32746d385131af900de01b80df1b0900de20e8237006e00d40198cb518f2051c0758080806f00dc6c8841301e63524119813119fe086c1464037826233fc0798d49025e31a415f82351a6607946be8037043608c41158d611a3a023442586e6806f31a42cd8035006e09cc65a8d1d0ba2088a10dc04b01b201542ce859b04350b966c681c5043907961d9849b08da079215fc13119fe1014146cd7d0a3e162c6c641e5ab3a174c0f2928f0abd08de0798d49026233fc11a8d3304760e846b04235852e32740e0821d873235ca0a4c0890f1504c60798d490356) (ReplayFast.packedGroup 6 0x239c86491e306de5b12034c0d715a6053c03440d7a18a035c57d4069a57a239c86491e7053a2b8c0968afb00d215bc27092070b061d1c583414f8e0a2bba096c16f053a43b457140f58dfa0aac571838915820d9c39f808d006e1db407a963d247503d616881bb0a8613ac57d40ef86c2519c319823681930bec1248a16812f032416d8019012e499c1ad8e0e81cb02041928cf68193025c16d80190d82486454f82fc812f032416d81cf012e054c072818b06c255d4c3540e5812e006416d808d0e8616845f6409780322f7c06482db039e023404b82f1142e062c098409781920b6c9b7801929c60b6c17d83cd012e32dc2dc8c7f2fde15a2064c2db060205b465b819680f728d476a407787223ce203ac201142d006692f801880630b6c04682fb0ee607ac0b981e880331394bc2807b00c601ec6ae826104be07a4322811900624b6410e807505b60bec12d821b01de04441b791d5011a0514391870f055a204431984b10d2e1ac43c18f9b0eba010c994819501ea01dc06480e5099e08049c385a907820ecc6ad8de5006604b42b5800d1c12053c11197830eca23ec47f886b0f3a13ec2ca85330bfa00620a7c535258104b66f280331ab616a47cd814f227e04b40b382b1065e1e7c111839d262904b6be79379025a23ea0a7d13f192632542c58fc881eb020426b81fd01ea358a077c63b0c6606ac0d980ef0a4e288c35d8783032211a203dc08d055a01d4b5f86330c760d0412486bb05b60904180915329de513412f82610f060464994803109ae0f846b1407585b6023403d8075046a1394322826104be0ab40a281e90e46049c0a78359142e61ac624959f046205440aa80df1ac60efcb02851d0395053e09382db011a0514391826104be07a4156825b0c8a01d40bc82431aba0bec0a7821b0471090e09387230c8a01d403d808d02aa4ffc91782399892567c6b183bf0a3a5d9211ac07500fa087416d808d0e861aa435886ad04620544106814b060208e4121886125524ddc1ad8234848701ec12d825f270e1a943c1846b0eb908e616d823102a2055435686b7011a1d0c26487830eba28a437a816d032d08de3a182ef04c200c211ad28f0a4d08c608d8d5c8447088c00c8f22844717f420984071fe9087616d8cad2a760bf20e7c2450c0102a617e83010482560a031c2db05f65f0c03181af22da08fc9f1406382da4f44272825f04c2191431d863305b65f0c6a882fb011a1d0c0e782c71cd632dc7be821b033a1ae42dc80630152072c2bc8568815300c429180a8839f0b6c17d81cf1aba45b40c88fbe843703c4a5f420d867a0cfc040410393f2040c9a341f190e2116a0f2c1ed0601073e1c292a8830b198c20f842708ed058e3318478809b1cfc026406d8cca01b20a4c39d006d050635c8665186904cea2e9354818f160c06341318e4e083a063c3fb018e585a090c12f0769045e29a8ba0821f0b1c0e7410d822e294207ac4c9243d03ce37f8a7a81db1bbc21f40e981b2017a01fc655007d039e34b84ac81c305648b7402b85d200aa06fc359021d037639c861c81a3065c221819e815307a41df409f9d5a09bc6fa408ba3ce022c2a4407fa486224a030c56f239501663c1871f2d9501562018a42806f0164760803704ae3a4201bc0551e7e018403f8eeb20c20164760905d026a011c0ca8e230066034c0439299006e4884a1787d30fae14fc3d8915b1942558c110845104ca0aec2b48fe129c60b2203fc18b20c101868308f3f00b23b040c58eeb01fa018428590530a6215ac09a92210fa61f5c0ca87b10fbe20fc71180871942558ca17816108a2197429f824f0ad2448c4ef90511ad248a4677919f1119018679f806120c5016604f906300b23cfc03f814d00b23cfc04f90630b1a13d482c40618b1a162c82c8cad20b9016602c905d00c2416404f858920c5018602c905d013e03bc0d08eeb20c206a40c88e91015204fc07c81150f92037404f90630352018472f40a9ae8a02a420e846b1f1a135cacc927680c302243df87e1199a561a02cc059084640dc0d481ab2096018472f81111bde0a6402f405983423bac2899053013e418c82c84030352397c068954f228e01643de905107561ec483081931c4656ccb7d40dd8326388a04fc1ad013d036e13283dc813f036c0a580df1d22143c82e851f20a610140258f3f028603740dc81c51dd6412c07c839925323f840a0809f20a25d1483281f301ea17cc43940df8a4214646cc862d01b5037606681c31cbd036e0e28cec806f102c2098405006e162c828906520a6418c23583df093227b4428982309a901fe2c5905c80c702ecbb740619d2201560c89060806f1014205905307664142017c31f109500a634b8a10802f090c2dc95fd1e85004e01b8cd300aa32d407b80291b0a59343e9802f1af2005c2cd806108fe004c6be807f2c0231e2030c59d0b3e00dc6698055196a03dc03080470f1e00bc6bc8017083a327c63c80851b12327423595f88053015400b80db00c6037464e8029005e35e46f5929081b7018c0178d79002e55cc2358d8880c7036c6be803719a6015465a859d0b3611fc03183ee81bb16742cf803719a6015465a80f700c2011c0148c79010a48da06dc02f1af2005cafd8d88812b3d2c2f5407f806e334c02a8cb501ee018400b804708fe127464e80cb010a))) (q (ReplayFast.packedGroup 6 0x34016871f00e200c400881ed007d00b601582db170e0374046800d0e3e0adc0388031041e0dbc0f6815b007e3f1443f887d22c2225cc4d8177116e310a015c00d0042037401686eb0e1e027446680ab019200ac0628535019e0a8c00840cf90f21c04271989b258a235c1e083cb236a311c5f18fc52e12358c0ad80ef1899031632e842f0e720312064c65d085e1ce406480c5818a3172064c667011a138c01285350e0246ac225887d25663f142b5815b2ed24db412580c931364b1446b83c110d213f408882fd019e072ca7c940281931d5458b409d805a1c3c006865d0042037404684e302e2166c04e81ed007e23a433380c9028b04dc22540c98cba10bc39c80c58df62c8204ec08d23f61c3c37584e30e72522418080c929de51340ca955f07364634488853516f62c8462882d3260e49a2016c00d004203742718739005a3d1404e8707007e07b4018817106322dec590871b05a6447c9344031811a0b6c31e81450062083a04ecc5106c62312016c00d0cba008406e842f0e7201c40b8802d0df62b2a016c66727521e1c32e80250e7a093c13990870b0600b4346870d026207f404e80c5112a0b0c1f9830882e3117462e4131800613bc16741198cba10bc39c824d04f903760068021015203745c3911901be14b491540df82ee12f401282bd0b0a006c16384d51fae3ffc1b2856d16810376271911901ba2dec590926910362204959856b00461d1c9d891c50dee4aa406440dd8a6a21e4843830727622314b2191228153023416d82c5015223340ad818b1f8a359c43e81ed112e00fc391807118a2626c00840a985b60234012868f1bf602a43198667046a0d82054c08d05b61c7410780a905b6023489a96731bf61a3c012817102e60d64167823481530b6c04691352ce65764c1c94fd26da1d4c0b886f280eb0dbcbc2403b897a4464427810b007501c63338070801b003403a875f01ae0a5a03ac08d004a01d45e08b311bf60d940bb80130572194400d81d880eb023488c8075166a042c6fd92b9165e1b0c5924075a2320d9401b810b064e1e1c534806b1c7e0cc401b911902161e1c29a802500ea1b1486c85df0e262edc46d94110a7a411203ac8e110565e22035c2d90e4e0094bc882fb02f6611c8a74051821631c2006c2b105e602ac03582db011a138c012873d001a073c0b693d12ed2519c9b6820f0f0e1d4c35b863b0c8a0ab4130807506de1c3c359827b258e03740cb82c90782044402885f509b621bc27f8b8880a32f0456e85352589003617980ab00d60b6c046834f00320034028816d2ed20ab47939219015100360b6800d011a0b6c39e85a300320094bb4946726da083c32282ad04c23c9c37480c90f22005c1df82e70232037a055c2db011a06440c3813102cd01ae16d808d004a1c7c6fd86d504c6083c0a282c70a820e1c0c18173031600c40f48d5d03ea560c1a08a1100be1dc4028c05100d6162c05542f385b60234012875908d22334aeb95d90cc21dc41c38183058e15048d69343200907665988b89049e0762177c365006d0ba61b2824f057a48443d0881903da22ac8c685df0d450b96333911916be4ea4085801e85bb43ac2f842d58662436203bd6a1073201da0f5c65d026d05e61ca817903d60e5c1d08fd08593160c1f242bf827604fc7a342af8b6e2aea14bcb3102bf057c5e0428fa1421dc4835428d849e0d9439d867909720af48c78651117a231c87487f52fae20ac99b834b2d3a10ac2198437074e0b5c16a977119410a2e83890770b163d32144c36f2c6e04bcbc2945c850f0dbc7b58bdb072e5afc81c42818ebe1a5c3c380da84fb19d4aee82fe84e7166c33f81fe84bf0094547425b8a6a5f42124c04316a5090e0b6946684730e240b6915906ba18ec37591d680d301a45294237858e21d402f42358e4618f4179803084630bd402142238f0e0c4210ece95210213dc84f420986f20cd474b42018c8e072a0fbcf6906ce0dac52841f185ba59c40fb82fb0476285a0f5c331073a0e520c1c18302cd05e61ca8f2907260e647e1416785b61c2a0a7c177151229640ba8a44812b132404a411f868225843c140f581fa047a035c06b1e41037608c819681af14d438087110ade03742718bb905a2449419882fd10ce5cba04dd27d174501a61048a4080a72d7c2b68b44807b2afc2b78aca80474de49ba401180222c240118b0d007a2e1c587403d9616008c586911915f60044498893515de1c442b784e309b614d45dc8701224a2a4401e839703e1008e011801116121a2c38f85850ef603d4585402380d22c3a008cb0b0022008c58785770b022bec04d8ae28023014c586802500462c3c0298b0d05562b8c25c867b03a2463c45d87fd117a093434b82c71bf22c2c06b8ac10e760dcc866801106ca5f5c05e82030916397206bc2f515f6026e3618aee80a7008c587809b00a62b8a04dc023161e24c449a80d715f615b404d8f9915823c040e840d780462c3c498893505ee026c560402395de008c586870501ae239c42b931b158259b40e84023ae2e2b4c01281d1097a19dc06b8022825b1e1c01b40d7a1920dec87e8b0a80d301a456080d7025a5fac57d412d8ade04b41b7861f15dd04b603497851581035e0348ac115c6035c57d91b92cda469206bcae300d22b040a780d7218a2b4a06bc571257a) (q (ReplayFast.packedGroup 6 0x4260068a6e820f003454b40ef801a29fa06fc00d14b903760068aae819f003461440c9801a2d9a062c00d183902fe0068af6816f003460540ab801a3062054c00d1825026e0068a8c80ff00345a84075801a2f3a038c00d139101be06a924880d737440cb4069801a15fc4b04051801a500201dc06b007601448778a4100d228fa028ca3d001a0144345803b1492485c9ad980506de28e45208a470376094c1b3983b12b100ee0288a3f00de158c01d8a4080d3014401dc069001a138c5248705001a014401d8a450d1610d42b68a4926b62ecc51c406f801a014438f82150ad101460068a4b00de29043348a3d149201443828a3e80df28fc0068a4b0ade29249898711148d01ae01d8a4480d3006c51e4051801a292414e90c51475010e8b988ef11562164326856d0972537c14986d31a5d00ee34b803b007f003486f403b86da2912018c00d00fd00b600681f68057003462d92cb01850096012802b1c2609a4702402b84de09b47bb40259f063f441358e1e802700343c2810e801b00b401580130e3e003401291190b0a08e4a81817700a2053a016c02b002600340128b87151100ae34b802b005a004c00680252232041c54a402d80261c7c1b1802500365c5c006802d017e29cc15c8a510ada19e4129806e805b004c012801b00565c5c34b800d005a193c0188a7d242a0952018c01300564464085402d80260034012911918dd00ae00993a90c5647ba009c02d068600ac009800d004a1cf41ba85f5110200c4b8b82cd021a61d42708460806300ac009802d06ea21c4b8b80d702bd00b60158013001a00940168a5b01ae2942016c013005608c400680252e2e035c536807510e100ae009800d004a446454a801f0056294c8f689f5148100ae0129119152a007c1a1802b00d1004e006802504be446454c873d156a14d4b8b8a7110f22a042c180130e4e11840f0803109da13bc0e8866100d61a34386813103f2225411383f30419004e006802522322a6412f8ab50a6a5c5c53888791502160c3808b73149605b405497690e2a4e5401886af1556191446e80190d02228cba78648801b0034016803b007e5c5c1589119003e0c0c1b280130086306c6d0873d08c213840388c150cba0dcc09b882907460cc403540718cba0d9412785c501324acc43f88830ff220ac13881ed104a0cc41b983a28087197435f403fa232092201dd119001a010c00f8025007625444a79717017e2e1c5a682510ada006c59b403b970e00fc1b2802500760af41639717017e135425e8fd68077446400f8bcb2e2e15b405f84d50966161482b402d801a446400f856f00860a04b8b81e3005a2d3c388837b21b500b6127836506ea2e1442386d705b90036b8b800c80430dcc146400d801a008488c802d224601c43c3988d013614d4380803b05ca030c33e8209157e01ac1bd8b6e807700b489180710f0e623404d91190e7a05d401d8ba717562b445cf8ca9238e118447d84e1235500ee016912300e21e1cc46809b223200ec055802b0d0230ca055d119076219f457e403b849e00b489180710f0e623404d8667011a446401d83b107062bf483f943f238e219c46a88f909e243a436b85f0807719741b2824f0e0214d4333808d0e7a1c9c23084ed0e1a07b415882710fee21ac01d409b8cce446439e8ba316b630f4617865d049e0d9433e943f29861fcc580846109da057438640718cce446439e8b8702162e8c5ad81770cba093c1b282bd05d22c0423084ed0e1a07b413887fb118e624c33990e0805b009488c802d170e01c45ad8b5902160db2038d1190e76093c1b2803702162e8c6138177007e1a6c5eb403f804a006a016d119005a1e1c177803e805b446439e803f049e0d9401684e10d9e1b5c23083b1070647ac04d817d296e17c499788392436491448085df238e4ec457e8c2e807f2d6c5948b5516be1ea450e901902122ce2016d119049e0d94009802d07620e0c8f5809b02fa1c1c99785ef160241cc80c97b315f900b61b2824f223200b461e837505621a1403594272a2d00b639e846109460d9488c802d174e1c440358331218d00b629a8365004a44640158c2b07960ac48278fd32aee3112015c7010a6a1c9c38897cf11f621ac44b82d506150086006802122325ce41b191ed187a1c3c3918b01097e30ba010c0210e0214d488c836309ca5e148f682430e4600ac31d826106de1e1c00c802d13ea2b443d4868515c23a5c16483311aa100b65828c3331365a549a4402b804a4464a7182368043009488c8b87021608da006c00d23da00aa006c00d0056008416c802d085e138c01f824f06ca01c404c8545110620ac05584e3085e151443e886b10fe1fe432e85350e02213c12d926108aa04440f28276815700dc3c3802500d65e0c9ab951680e3093c32e842f09c601c42a2875510fd027638990d880e31c9c1b2824f0cba0ac41b98137103220a443685f1074e0e8c365858b08e500fe015800d00420234016865d09c601c401f8b770cc22dec0f08713028a2da2038c02112e625c404c80c304a22ddc38481d316f500fe15e8118807729841854031804a1e1c11180d7011d00b6015800d005a2e1c06f402da2320142015c00d0cba03740158b87005a037c01880c3007605d458840318a6a2e1c88c80b7021621e450e93a92572199c5ee402d8056) (ReplayFast.packedGroup 6 0x2d3c59b8711042101861b381030116007c5ad830d073a3b42029c06100a5047e8cb8f6a8207000413b839306de022c020836706f651741258b5316f60b6453494e50a6a0acc0298099102a2ddc85a88eb02062da2045c001011616dca2e408b80020d9c08f8b7b045a1c1408f804101160d9c12c810d06ce0a743348b4084b3199414280b90ac6013c34282a10ad6479447c87970aba2d92116c11f06ce2d3a08fc041011600041b3811f16a61c4437e874104222cdc3c0885504b210ea108c29d0ae204349c782850417194c5a4411f8002047c045804106ce082c5b4837f0b6e2b2a105c9f9050a177c2ff810d01861964389888e823f1bf4045804106ce047c4fc82850bfe043492680c2823f022c08f87110dfa0d9ca0b90d90b6e252a08fc7110dfa01041b3865328de0dfc955941711da15c486c82af273e115c086408b808200041b3808b023e2ddc5a680fb277e23e43cb92f7021a0a142ae8b62823f022c020800106ce047c5a98d210a9a5c145a4411f8c9a022c37e8367000245c447390c921fa14d4159408b86ce00045bd817708824cb42db8ac6808300041b3836b14be00b40208a4d25ee239c86497ed14b5010601690c506ce0dac0008a5f023e15bc192400186460dac1b3800114b20bec0208a0d09aa09cc15b8c710186087c562820b1f71010617d8b3f266a0a145ac8b630ada0cb2000c04127fa01041b38001021a4cd402e82850e6a2d6c4b5896916822d942b684350d0e166432987032656537c47788e709ce13a404588b280830d9c000810d266a198c345808d0422485c870836f045a07c407686d505a20b7c05d804d04ba29940618041157e255419a8d388083023434580ed0daa15b402040ed89de02ec0764041850a198c34582d105be02ec026825d14ca030c2cd871300822af44488b48845b0dac08f803b0ada1c5419a92db005908461b38001021a0174345836b149e0a1459d932b11da225c870832e80031a2c1b38001042224f41168535003d08460008367127a2d6a000c00106ce1a2c1b583330dfa4af41b388ed112e1c7c2c290e106760cbc00d885303e2084219dc8e723ce23bc42c842f096615b4343819908fa123a197cabb31362cda000c68b06ce14c4197833b0dfa4af44768897272a0004556834ba1c22aea19dc367065e0dac199ca5b08a22d3c3cd85cd16c90cbe49e868b16b614c4116d0e1127a1bf41168abe865b0ea45a64323865a0c8c1b583670972006c527432d86461a5c1b3832d09720bec59b432d8646201c47788ab09720d9c196810d050a1a5c17d8b3b2d0e2d02196c4bd06470cb4016864d06450cb6326832d06475ab419188bc865b19345ab8367065a0434142932b16910cb632683672d5a22f43cb84412579066e0cb847103350306042936701810b8e7d18d36854b0d9c93682e30fca206c44082a481e749d497380f28653094c1c086850ec50c9e177801e863f09cc3bb4319a4ce0b2c1e6410d821a0c642db8ab8821b010c59a810d16520c9c5988319157215ac2b98b250db2030c38b8329063e0c0c271870506d60decbe782d9149a12d447d933b16550ca60868b2906060c6455c8043166a0c9c2b58573164a1b64061871718c50c9e5948303021a010c59a832586f6187a18fc0430d0a2cd218ccb3106322cac086837f06050c66598810d0632293432d808d00862cd437e871906f20dac98d8be923925cd44778b2f018618843fc8277123d0c6608686fd00862cd44fc85df0a9a480c59785ff01850b6e38283028087010c49e8b28808704342c28b3100861bf4345922515724cc48ef8a4d0b0a489455c8b31021a0c0c3cd837f1655010e5988b2f05f62c9408686fd0085092e13b815f04962d7c1b38036849747b462082db2f862a64158815f06d6196c272824b13064f2c00f430b84ee00da159c10105662d7a080c1010d862d12080c1ed0dfa45cc47788ab0c9a04045ea42b383da1bf41858b3525ee44a44778b69115619a45a28c730566177c4fc8a5e861707b42b18b4b16e215ac52b8b44860f109c0ac808085133b4c143c28703560a2483a4287825e049c94d81c5050e41d217fc0f9075e50da17ec17305a6078a08fc36713f90036006811e80b3003402c40d1801a034217dc00d2445039e00680e685eb003466042f3801a4502177c00d144d0ba6006891685cf003448542e5801a3a8a16ec00d24a10b560068d92859f00349a942cd801a27fa164c00d11250b16006916a858700348b142b7801a0fd2156c00d13950a8e0069662852f00349514293801a4a32140c00d250909f6006928884f700344d44277801a1e0a139c00d0f1109c6006878484df00344f3426b801a2792134c00d18a5098e006894684c300344a2425f801a2732128c00d159109360068b02849300345a14243801a313a11ac00d156508c60068bbe844f00345f94223801a2de210ac00d1875083e0068b5c8413003461841fd801a30820fcc00d15d107de0068b1e83eb003463341ed801a2df20f2c00d18bd078e0068b1a83b3003462541d3801a2fba0e8c00d17ed073e0068bc283070034632417d801a2ada0bdc00d123505ce0068b7482e300345ec415f801a30fa0aec00d186d053e0068c56828b00342b44137801a2e2a098c00d177504660068ba4821f003456d410d801a2cca085c00d1321)))) (q (q (ReplayFast.packedGroup 6 0x1dc17d82ad030501de0b780790af201dc2758ac303a6431409884b309aa022a03bc07702de01e613997fa80ef13ac0c185711586074a037c81b11025edc055402b805602a202bc1530551014609f84f7022a1f1441d81f308163322026c04d031641d2026c033009a3d341ce9027048a3a4c83a818d1c4a034c028807900ae3b0c05387cb0f6a01b473081bd05160f2492d406d810a445405240579e9a06e483b858d20de108c1454051806601347a6839d204e09140288ec30372324483b80f1249d01460268f4d20ea063471280d31d2604ec1ce9027006603dc05387cb0f6a01447308085018256fc05284b304ca3e2410d906e80a306f40718267051501360c390748067017c0288e2504da013426c8f4d001a41c40aa81dd006641dc02b81a903463b0c7768139198e48e467540579cc204a4243848d052a41bc83484171b5d00ce7128033001a41c40aa805f034e06c40d68eed00ae0d547618139056a0a5403783ff1b5d014626c8f4d032641d2026c641204d00f601e925f04ed012e00093cc807b025c0c88166805f12f425c8136804b1a342668a311c1d003690681dd007a0034b1b97ab0662055c0469785061600943608267048a5afc20f88db0b6e0b648e9981b0406000402582c3005e0142025c06d017202c4171402f805e035c104979b019d00be054979b016d0096185800d2f0a0774198853103aa00bc10685b705b2474c20f820300960004185804d042a07d40128222809b023402681fd02be1c04361969f03a24ec40f2404d8cee013400f820f0e020dd474b404d977215bc01689f7064202da025c30b02ee0004055818301ae0572012c375004901261b9837b03d900f6006827304ee1a2c90b400d805e00341c5830a801b055c01e82c526c2003201ec04902ae07740d281ab036606bc017833d041a0c6c18b82f905520c1c21185db0a5e120c377803d0096017c6dd800105cd012e0a09448807b18e434a86c1186a0df401e40498366257c017d36126a100962b79230802f000401d836504a100560a5823b2b6100160028393006e09cc13b808d07323534708817903ae005403b879f0b1e1dac7eb8fdb0d623f7c209801702a20bc4176818b1dfe150c771822f0a9e051422883690f6e08ec0248f9c802f00141c98399032e3a140dc82571d6100560eb8005072600dc13982770d160e6470880d302f2005c54f8fd71fbe1af42c684110cc6534c28580e11faa3f4c0918f7505e20342002c01502f2001402f802504e61ac47f18a9f0b1e3f92012c0051fa2017c01282731e4e4ba402f827304ee01343318f1f127a0512012c00500be09cc354921704ed005ea9d8178800b00540bc839f01b2387c01b80051d7a005c01780251f06012c1768e8f0fba0864053404b9aee023402581212086103c20190450a224102025c30102a20ffc04680e5209209cc203840d2b824104655903e805f0bc474780a70f8a1f445f58e8e802f04d4023839f006e387c6bb80d9011a005c17882eb02023a3c11982bb044a029c8248fad0f9600bc3da82730a8602b4358845121f20edcab640179c3e00947c1822b0185001600a839f006e387c6bb80d9011a05e40bd8017004a03540028e8f05da077c82281430096030a002c0d90276001406140d58296035416c82ed291a065c824816b080e10341a39041076640fa06ac3ff029635dc046830101aa410c09080e5209211bc08140d5881e100c82285132081005e0bc8015073e00dc0bd808d04820bc417580d502020ffc00b8c9102424b240da819682f7052c119822520923eb418e948c802f09041ff8c91002e048613986b12aee4124081c4132089005e82184110812412400b903e82030e7c1788e8f0276387c06c82b1018503566bb804b8096148c82040c3806601bc3d28d65001e1fb474781ef05e23e0a00acf35018639ec78a8f4d04e637fc06a801502f2065c0808665000e040c1a081211a2e3a9418e8f09036a3912090c305044a3c2418e88af1d49040e78a8dff01aa005419f814b23863a9478482251a2d04060cb8dff01aa09b400082350202040c0ac8f470a6a026a081c17b046a056c7a682730d16040c1a085a50c1615542b581071136026a081ce7b002a088468b8d651d4a0afc287805881873c547a682731bfe09b4000817925e208d4080868b0185040613b8f4c8187341404682ed013614d47a38be50b42182a057c0010615023e32c8001261e1d3a020c53f0ada0514020408b84e242a2040d5990e4e149c20f920a80c7220c1f3406181ae0c0a01ec08d06260c5c0574001800259b4000973904ee00f4000836b23da5e14272806329de0204188823700c2023a040c019063101862b780d718c22a22020c28f214900f6bf7800181160104000836704ee0844030856b0186092c5a98b7b09c614d40808b77010200f41bf92c52d862da2040d0b50d1a29a4103808107e6133451894bc81870d9c04580610ad608442208103008215bc00f8b5b0a6a1c4442994170e5e626c1988abf1aa22714393812080c3040c0208367018601845b5861f021a2d3c142820b2555030e10883670002022c1258b5316f64d0496694e5021a235c080839d013a2ddc99180c284230d9c000808b0082014c108824b16a62d149a083a9021a0a145b4421180020d9c04580530882040c02080610c3e) (q (ReplayFast.packedGroup 6 0x358c212812b020a3d9402c402f805210f405c8761263a107400e803f0ab2160c94d8cbb033d0076258800b00920dd433b803f02160754184801d040e0b32014c00b007e15640208145097a429401484f501c5002e0b790ed0286042c024803f0ab2002c020802f2b52193c6e489810852435a024c10d007e156415c867b01b6042c009802103da012403880e7041e002c4c08041088e624c11e824881cf138c2b782e080e310a44c0820f086a0924313842f0ade01049d680b911fa458415381290b0638da016c25504d609bc14681068043042c0108075005a19a400f402d805a042c086807f004201d4073853f03fa0dd433b873b0ade1d9c2fa812d0ab223e4440807100820514141864f085e376c1a44071850a02dc69080c4805b042c086807f004201d407381fd06ea19dc12f809b005a093ca1f8a15284e1fcc45d804104522dc490d8c2d003d008608580ff0136043403f825f00e2008207fc10b021a03fc087803f003e10d403f80bf03fa53b42b9871911fa22ac08c8285016e1664325918482332db4020410f8216043403f80ff017e0dc423f800b005e56a4020803f008661fc327855911fa372498640ff81fe16dc00f40ff85b2042c086807f086a00fc0fe8375209a23f4455810f0662031468680b7050a03fc4448040821f0b64086807f25aa02dc2cc864b29950436b368142821700fc000812c82034bac77b400b898659ec20e84b7050a002a030c1d50336222a021c043007e0184c0382c880c300fc2ac804300c1038e02084bd0512429408e95a92c2e160c080929a80c307f40a290af0a6a07d2021c03f059200fc02084bd0ab216dcabb814501c64292020c0610086073c2c28239021a01040559225021608c2020c0610086073c07395a9005e04dc2c28239021a0dcc49e80410231042e087817506050116abb8164808702bc18180010e0a24f43a588ed112e010cc4d88e723ce2e8c271819917125d0c3f2810c8087010c00083030e0a24f43a588e723ce02ac15590e1159a5edc5684043927a04ec08682db22e623bc8b083030216011200cc01900850186030875f015d0186030875f05ca0184087817904ea15ac2b783a5023105e6030810f11f6225c118989b060501862db811900c208c20bbc2dd0de215b40e84059871a517402c4173a8ba0e34145416d832a4d8487693732b060f4a0b3c27700f100fe2c2803f0409059622681ca82bb1bf44424007832e001c05a4059839a057402c8ec30322095c749415d82ba058e13b907482bb0164b1b41579f8241dc14f8e708217042c1a8897e82ab05bc0a2414f9d563b542c58ece821305f404d810710e204220a1c03f0859050636882d724b243642068339254901be36b82d10da2118a021c06f008504ee34b831e80271a5c0094025804a010a01ec03d0085025e04b8042812b025402140198032010a098c1630085017602e8042825b1a5c096412387b2010a090c69705d104563c0804282074a2c02141018d2e173a07dd01f008503de160804281e3269c02140e59b76010a071c6972a89038634b962081bb18a402140d98426010a06ac8db0085034e8fb804281a34afc02140c38d2e4cf2060d27b008502c63588042815b1a3402140ab8d16010a053c6650085028632f8042811f134c021408b8992010a042c4d1008501e635c804280ef1b04021406facda139404b81dd063101a6380825a80bb108c0c2404d80ba0bea021c06f009a0004021804d00d20bec5e5856d1f322a247808b4d0b0a018c90d926d15e60e2c1b9904680d3010c00f8069009a0004096804d00860bdc0428b4c80d301a402185b715e501a600f804380de010c1398c7080870bec034804d00024eac47391e7008601dc57f4043809a000402187050fc901a6026804300de01a417d8705266a01e4042cbe702ed01e60268ae5011e2b5a037c04d000204b2021c04d000201e4096806f009a1c143a588ef10b2213417b82fb167e1a1c2bf80fb0a7e013439a8165266a1f8c02184d5141a1ed432c92790856117c6e1917d13b901e6096804d0e0a01e45ac82fb0e96085c59f4079825a01bc0ad97a280ef138c0cc8ae480df0134382806f01f601dc138874b11ce432403c81811df63be42a891a080f3442c5bb407780de0bdc2bf82fb01f605bc86284d5141a3bc2037c06f09c6013438280770e96239c8f38547033215bc59f82fb16ed01deb36804d0e0a1d2c47391e70a8e15bcb9c81fa80df2d64b368237063e09c2026c07702ba01340c180ab01ae05da026c08502e601bc1b280dd009a01e403b815d0e7e1c7c17d85850716074c21a8687015649cc43f8859011612c426a944b091e02e43388733299e0f8c02780ed0c6a09e489f408b810a05cc129804d06de0bf403b815d00f202ac939888324360d4c0ad887f10b221f427181e30e3e1cfc39c808b017219c4142804f03b21c1c9b8814f0d1e53ec07683e307f232ac9cb8003017a0282045c145059e4282037c04d010a05cc03b815d025a0bec1c581d303c601bc936404d82ee01e403b815d04e60134b1b90770306160c388808b03a50136042837302e500de0268036810b47b40f1807702ba02142c285830306074c38c808b89b602aa042d1ed03c601e4042827107123c0416382971fd102160b687772cd6004a03cc07702ba01e42b681d280f3) (ReplayFast.packedGroup 6 0x6fc0dc8eab1d86010e1c9830a8043000c010830a807f143c0e440338af20512010c0030222002413b8197004207147558e9f23a202241ce8ebb073e017ca1b82ff0f960d0c1b287eb196e0e34756831727d63aba010c003022200240cb80bd04ee07240108ee107263bb2010c0030222002413b803f1e9a0e748138021006500fe00180f9011202f4088800904ee0d140b087e10f92593c01f83931e6500fe0018277002a0a54010c14b2d7e0c5465b83008013000c13b81dd036606c40d381ad004206440c9830b007e3b0c71d8e751d3e37d4044834501f2032c14c800900be1f843f187c90f6a593c052806d1d76090404f403f8006008418581930322069c0d881b303ba09dc12b8e391d2639dc6f9834501fa032c14c800900be1f843f187d50f6a03d414f806d1d1a08ec74140218042000c13b81ad00773b4c018c003005b09dc12b8e9a8043000c13b81b1035a069c0d9818f06160084016803100763bdc006838f1dd100ee001830b04ee3b4c0448cb301fa1f843ea8377024900c671e8e3b1cd20d54659800d0fc239643ea80f4805b000c1858277005a38f471d8355005500b6001830b04ee3be42988089051200ae65981390fc21f5467540218006058a00dc0010061006687f8191053616dc38540178006568cc3981668023001c00c400b800609dc7304003800e02ac870800b007e00b4008801700ea1a1c49e801f086a002cb36807f04a6031405f82d306e20cd405b80211a7202a400d8007005a004406a800b127a59b403f80bf05a6031438a871f003e1ce4055873f03e203c41fc803b000605ac015403b8b32138407694a70caa0102015c00b0b0a1c7c00380a701561cfc29480032aee4d8402b80930612065a00dc007005a004405f800b018a24f4b36807f05a60cd41b880b71a7202a406a801f002e01d42c280ab242e16640108687086a15b412987150e3e1ce439f811d035606dc093830f01ee203440488b3119619542708041017226b489f4017805a004400580072cda01fc05f82d306e2031419a85812b224ae400b80b71a7202a406393b107f6070405884a6802f00fc00540118016004401f802d04861c1c046800b000e24f4b368223015643840fb801702b60b4c38f821509c60a4c39f801b044e5edc2b68c6d10fe21f4020885926e202e401581f101da03c42a183e307f20b7c9cb827f017602f4ae7401b805a090c00380ab21c207dc005893d0b0a0bd40268041028a29dc1e58fb3043e07c4be94017927a00b410a88a710362204bdb8fc5044e01340204011802221f4005966d005a001c055893d002e006cbdb90e1064d006e1558007015643840fc4017801659b4016893d060a05d4c4d82ef03e2237401f803b2fa6228c064965b0055004644b989b000e00b4155800b2cda1c0429a80ab127a005c870803f05de09440fc801104a61a1c08b91b70b3207fc1ce85ab0d89005e00588973136001c01682ab10d659b43808535015624f487082ef04a207e4bdb806f1e81002e00380ab21c200b400380ab127a006c00b935b064e002c062809b2fb601fa005c03b02ea002c1138c9724d100ee11185b50491005e01681f7005a006c0fc80bf000e24f412697b723ce221c2b692b7097610d4380853524c221f44358069110620ac90d889704c6098401d80ab242e4d6c1b78251002e1a741588141066e0e8a016c02d0b021c7c003873f00860454055923d009a00fc0f88a7703d2358c0014043803600b6b9c802c805f29d40598ae0805b00b4017804315ce2f3438287e71681010e00380ab21c100be016802f000e02ac0218be721c22b7a021c02d005e1bf429a8001009623b4473886b112e443c037923a805f001c0558b37069614d437e911d009500b601686fd000e24f4055921721c20dbc017801f0a6a000402588ed11ce21ac44b910f31362afc03789f2805f001c055921706de43842c2871f005a1bf421a856d005e012c47391e7255a433c2708963157900fe142879a805f001c055921706de15b400081bb1c42018a016c007127a02ac01690e1005e10d42b6803f15ea1c142718bb2807f24f4152802f994e1f9c580402d927a2d6c5a7856d24e622044788001275500a606f810906ea05f2010c2a302ba02da00ec62f0c6e01e2009c08b0289002e01d81750469001e085803f0026042c0248343000e010c01f855900420ae402f945701860a1413481f50a7a038429a85ed2165001e024802102160dd40058007050249bc47c91b5003a00a4bdb802d0c9e192c0208285019d00b6010804906ea002c0858007050249bc47c91b511fa00a4bdb88ab0242079a014c17101ae089a00ec375050249bc480882b11f243a48da88fd11561fe400e82bd0ca208a4016827a803b03bcbdb8106800f00fc0858013005219c405c843d000e00bc23c4007800e00a4263801c805f160c024803f005e001c0c38029017219c4429834308d61b94142804f195607a48fa846103520162003c029017219c421e800708f201241ba8343007e15642c1925b1c1e0e3420f8727025e01c4aaf819680e3160c4298169009e0ed2003c02f0052214c005804906ea00fc2ac80210216132c235800702b6062c489812100be358ca27823f068d001e017802908d6131c26580b900920d0c01f8559000e066c8b680c3289e401c11f88b10b06))) (q (ReplayFast.packedGroup 6 0x76c00c8005015a03740688123195500862c180048007000c014401d80060c2a00dc003059100660018276802f000c1344015800607f2006c00303e9002e00181e48013000c0af4005800609dc002800b216e000c004800504ee001c0a2800d000a00240aa8145000609dc0039807007a00640b94009801600240028017002a000c13b84510146001c010801b03b6056400e401bab4645bc00d4021800609dc85490b11c1e06440c38e9d1df604fc4df87c10f6500560018017001600240028277000e023c042846b0042009c0ed819100463b540d581a90029009e00182771eda11ac00380271daa04bc01e8172804f000c13b802303160c2c0168efa80473a7497c91208043000c13b829125ca0076a288f6c802f000c0028277001642da00ad0771ce20a640ab900700bd003e00181328017000c005800f04fa008c125856d03a22f4402583fd000214d427188ed10d6225c27e989b02222bac04c85c5013a4e94079833105a22f8cbe49790801f000c005800504ee001cc02800d300e00f405782c8801b05bc8d086390c624c043a095770206005c0ed800e8017000c0028277000e002cabb800d0e824c040b798052342040c16a86310c7203ec00b8113001f049c100400d8006002c298856f00460a0400f8001001a4eac8f688e70652014a006c2810ae215bc929966d005d002e00180af0ae2001c1409805300e00f417940098012002c0068003007d0036001800d001609dc71a818f007500360058005001e06ac0d481a1001a000c0d5978503420c2cbf18014801b000c13b8e371df641dc738818f01123a74185834505fe04f409f903b001a42c2007c0030016001413b8bed243a4a6a005c0030012001413b80070016064c0c681951eda3b8473f830b01f2003c7558097003a052c00a816d1c1e3d9c9578c9f01d60cac7ab8f5100a23dba00ac003025e005200ec003061600141e98fcb002b00040bb400f800a047403581ca8017000c13b8e03030e06441858df71be6002c12b8df4801703e40d581a91c4a37c41aa834502c21f843e48cc51c3a005414f8e0c8013000c002827703aa002c00e8009001e38dc6fa84390b1a053427a8e2e801f000c0028277004e1634007847100423b2a007c0030b1a0c2c0c681d5000a09dc003800f1c1e3b2c0b6812f000200f40bb400f8006162c0c681d5000a09dc8a192af01d66104211814f02023a640a2853f05360f4c76f8ff706020054a2687c50106003c7d18fa11f7a45e418293d2804f000c0c6800504ee3b5474e8efb01f200840139143255e327c07598410846425c84790bb00a242c2013c00304ee06340ea8e0f02da0512010c003031a09dc00380610172053429e961901c90076001800503aa09dc94d8bed0846615c769400b800609dc005801d0316062471a401d800609dc0058031031a00d2005c11d03aa00140e5800303aa001413b800b00d600245f692912535002e0ea800500d6000c0ea8277000e002494d805d2abd00260ea81951c6e10e42c68cad1c5d00160018277000e0024002800b003a062c0ca80210616009c7018c8d1c624bd46fb8033010a119c235808f01fa38a401c840b005644c404a80e8805704d402395a104420e7405a8e1c804f000c005801d0616001c13b81950042001400481950316001c015802d004e00cc042808f073a0e7c774839b00bd00ae7b38ee1027200cc0438ceb08a200ac3e98f4d0f62071c76d9592805b03f4048401d800600740058005001209dc0168579028a0c2c021858f006e11c423a898d043a448201bc197037e0e4c01b404384ae3a62016c003003a002c002800904ee39fc2bc912111a60514c5887d308a211ac23a87b125ea3d84adf89bf1c9206f4770401d800600140048277003a095c73f401d800614142868277003a0524016403584ae37ca00eca9f02b20072016c003001615e40a28451000a047413b91d10a163a3481588d30fa61ec4016807d006a40c48a18e1d009256fc77481bd1cb100d646987d70fa6015472c81bd00923ba2016c8d30fae20fc3e98831006a45bc29e95a309ea40a41ff903d20620eb491480730bca0f3a005c003001600b4002403f84ee3daa005c003001209dc7b5800300160c2c13b91968017002c90c85050a1a000c0a98277003b13d4003801d00ee1ee4b5f400b800600fc185800b000a002413b8bdf193e03ac08f815105e20cac02180cd1ba239ba021c135008e010c77b90891f2642cc07e8039045e1034ad04043826a011c77c908d1f2e42e4910840b0a061f5a01fc03f0017000c13b81bf252e0c2a002c00304ee002c00281b91cea062c76940058006002c13b80051cea010c0ca8ed28087000c0058277000a39d40048eab000e3b4c185802100ce00cc042808f073e052402f839b1d7500866568cbb243215e40a2801b81f604c2002c01b0042000c13b80090616065c0a381c5025e0e4c00281492d7e409a00dc0030042001c13b8009038a3d3401f830b025e00f400d403f80120672010c00304ee00240e181c5007e008473f81950085008600481c3038a00fc0108043800609dc1434021800609dc0e2819500863a4a005c021009a000c13b81c3001239240e2800b025e049c1cc839700be5afc72c404d800609dc0108e3b038e3b0c00480431d5501263e38ede8043000c00482770042) (q (ReplayFast.packedGroup 3 0x24001807b0ade085400f853500ca4b947e5400d800e025c00183270ade003a005c00500120084001847f0016003483a81a5035606bc77c8ed31cde58c402d8938801b000c1b783752f0a083a005c56f216e06cc1bd9074801319a400240038006006c00c80108007005400380030af204bc0b7817f300e036406a83090089000e00680050006160c36c4003800e001400480190016000c00b81e10082030406982472a56183c1f994bc8007001c389808d000a02b4004801909c602842258011025e160c00180c101a60a141e382ca8007010404081eb268e000a010c145000e00840458004804300840c9800703ba) (ReplayFast.packedGroup 1 0x6400180010039000e002800b0012160c00680070b0600940048003023614f470780132535000e09783050b06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41168 : (runProg 6 (evenMask 217) (s41168,get4 s41168 0) p41168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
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
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h46 h48 h64 h78 h79 h87 h90 h94 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41168 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,Z7676,(R u1 Z5 1)⟩,⟨Z913,Z4688,Z913,Z913⟩,⟨(R u4 Z1822 4),(R Z5766 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z6787,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z174 68),Z3739,(R Z7807 u64 64),(R u68 Z174 68)⟩,⟨Z1115,Z5147,Z1115,Z1115⟩,⟨Z1981,Z6006,Z1981,Z1981⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7094 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5485 u124 124),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R Z2161 u46 46),(R Z6310 u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2949 57),Z7402,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4482,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u23 Z1568 23),Z5655,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u107 Z2444 107),(R Z6545 u94 94),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7519,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7695 u94 94),(R u65 Z26 65)⟩,⟨Z970,Z4716,Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z5788 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R Z6843 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3787,(R Z7837 u46 46),Z225⟩,⟨(R u23 Z1148 23),Z5181,(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨Z2016,Z6074,Z2016,Z2016⟩,⟨(R Z2884 u64 64),Z7190,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4186,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1381,(R Z5507 u124 124),Z1381,Z1381⟩,⟨(R u107 Z2234 107),Z6370,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z3038 121),Z7431,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4538,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1623 32),Z5683,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6594,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,Z7573,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R Z7734 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z5094,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z5853,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z6934,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3829,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1221,Z5425,Z1221,Z1221⟩,⟨(R u48 Z2047 48),Z6150,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2910,(R (R Z7256 u64 64) u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z563 4),Z4356,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5539 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2308,(R Z6434 u46 46),Z2308,Z2308⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7453,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4572 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5706 u124 124),Z1712,Z1712⟩,⟨Z2610,(R Z6658 u46 46),Z2610,Z2610⟩,⟨Z3386,(R Z7631 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,(R (R (R Z7765 u46 46) u64 64) u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5127,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),(R Z5869 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2781 117),(R Z7008 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3864,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),Z5456,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z6230 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R Z7306 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4403,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1498 u94 94),Z5572,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2382,(R Z6493 u94 94),Z2382,Z2382⟩,⟨(R Z3232 u64 64),(R Z7478 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),Z5741,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z6702,Z2667,Z2667⟩,⟨Z3445,(R (R Z7651 u64 64) u94 94),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,Z7680,(R u1 Z10 1)⟩,⟨Z932,Z4692,Z932,Z932⟩,⟨(R u4 Z1831 4),(R (R Z5776 u106 106) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u124 124),Z6801,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3759,(R Z7811 u64 64),(R u1 Z186 1)⟩,⟨(R Z1124 u94 94),(R Z5153 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1990,Z6022,Z1990,Z1990⟩,⟨(R u117 Z2833 117),Z7115,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,Z5495,Z1349,Z1349⟩,⟨(R u107 Z2219 107),Z6322,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2977 121),Z7414,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4500,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u79 Z1595 79),(R Z5660 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u48 Z2459 48),(R (R Z6553 u46 46) u94 94),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7538 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R Z7711 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z4722 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u53 Z2736 53),(R Z6862 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z3799,(R Z7841 u64 64),Z251⟩,⟨(R u23 Z1154 23),Z5185,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2026,(R Z6098 u64 64),Z2026,Z2026⟩,⟨Z2893,(R Z7198 u46 46),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z531 79),Z4323,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1390,Z5524,Z1390,Z1390⟩,⟨(R u107 Z2238 107),Z6390,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3072,Z7435,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z736 79),Z4547,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5693,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2560,Z6610,Z2560,Z2560⟩,⟨Z3355,Z7585,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3672,(R Z7739 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z5100,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R Z5857 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R Z6945 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨(R Z1231 u87 87),Z5429,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2059,(R Z6166 u64 64),Z2059,Z2059⟩,⟨(R u57 Z2917 57),Z7278,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4364,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1455,(R Z5545 u106 106),Z1455,Z1455⟩,⟨(R Z2319 u46 46),(R Z6453 u94 94),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3180 u64 64),(R Z7457 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4581 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1726,(R Z5712 u106 106),Z1726,Z1726⟩,⟨Z2634,(R Z6669 u64 64),Z2634,Z2634⟩,⟨Z3415,Z7638,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3708,(R Z7781 u64 64),(R u68 Z162 68)⟩,⟨Z1087,Z5133,Z1087,Z1087⟩,⟨Z1954,(R Z5914 u94 94),Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z7030 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3874,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5462,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z6254 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z7352 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4409 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1509,Z5576,Z1509,Z1509⟩,⟨(R (R Z2395 u106 106) u112 112),Z6510,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3237,(R Z7483 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z854 65),Z4644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5745,Z1788,Z1788⟩,⟨Z2674,Z6716,Z2674,Z2674⟩,⟨Z3491,Z7657,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R (R Z7684 u46 46) u64 64),(R u1 Z14 1)⟩,⟨Z947,Z4701,Z947,Z947⟩,⟨(R u4 Z1837 4),(R (R Z5780 u106 106) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2717 u124 124),(R Z6819 u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3763,(R Z7822 u64 64),(R u65 Z206 65)⟩,⟨(R Z1128 u94 94),Z5166,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2001,Z6034,Z2001,Z2001⟩,⟨(R u117 Z2844 117),(R (R Z7136 u64 64) u94 94),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,Z4168,Z440,Z440⟩,⟨Z1367,Z5499,Z1367,Z1367⟩,⟨(R u107 Z2223 107),Z6338,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3000 57),Z7423,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4505,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1608 32),(R Z5666 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6561 u94 94),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3321,(R Z7556 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7722 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z4727 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),Z5830,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),(R Z6877 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3805,(R Z7847 u64 64),(R u78 Z262 78)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5189,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨Z2902,(R Z7228 u94 94),Z2902,Z2902⟩⟩,⟨⟨Z546,Z4345,Z546,Z546⟩,⟨Z1394,(R Z5529 u124 124),Z1394,Z1394⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R Z3077 u64 64),Z7441,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4552,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u1 Z1668 1),Z5698,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,(R Z6626 u64 64),Z2582,Z2582⟩,⟨Z3373,(R Z7604 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3679,(R (R Z7747 u64 64) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z5105 u106 106),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1924,(R Z5861 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z6966,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3840,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z5446,Z1235,Z1235⟩,⟨Z2068,Z6186,Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R Z7287 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4383 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,(R Z5549 u106 106),Z1472,Z1472⟩,⟨Z2323,Z6462,Z2323,Z2323⟩,⟨Z3196,(R Z7467 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z756 79),(R Z4585 u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1736,(R Z5716 u106 106),Z1736,Z1736⟩,⟨Z2648,Z6678,Z2648,Z2648⟩,⟨Z3422,(R Z7643 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3715,(R Z7790 u64 64),(R u68 Z166 68)⟩,⟨Z1098,Z5137,Z1098,Z1098⟩,⟨Z1965,Z5974,Z1965,Z1965⟩,⟨(R u117 Z2789 117),(R Z7035 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1328 90),(R Z5468 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2126 121),Z6274,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),Z7385,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4417,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1554 32),Z5580,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 Z2409 48),(R Z6530 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3247,Z7499,Z3247,Z3247⟩⟩,⟨⟨Z887,Z4678,Z887,Z887⟩,⟨(R u107 Z1793 107),Z5749,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2680,(R Z6730 u64 64),Z2680,Z2680⟩,⟨Z3505,Z7665,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R Z7688 u94 94),(R u65 Z20 65)⟩,⟨(R Z966 u87 87),Z4707,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1853 68),(R Z5784 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),(R Z6829 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R Z7833 u46 46),(R u65 Z213 65)⟩,⟨(R u23 Z1137 23),Z5171,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2008,Z6054,Z2008,Z2008⟩,⟨Z2878,(R Z7166 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z4176,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1373,(R Z5503 u124 124),Z1373,Z1373⟩,⟨(R u107 Z2228 107),Z6350,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3012 57),Z7427,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4524,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1614 32),(R Z5670 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6568 u64 64) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3333,(R Z7566 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,(R (R Z7729 u46 46) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z5088,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1888 53),Z5834,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),(R Z6900 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3823,(R (R Z7851 u46 46) u64 64),(R u78 Z274 78)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5419,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u48 Z2038 48),Z6134,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2906,Z7243,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z555 4),Z4349,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1413 32),Z5534,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2259 48),Z6418,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7448 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4565 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1698 65),(R Z5702 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6642,Z2602,Z2602⟩,⟨Z3380,(R Z7622 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3684,(R (R Z7758 u64 64) u94 94),(R u4 Z149 4)⟩,⟨(R u117 Z1056 117),Z5111,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1943,Z5865,Z1943,Z1943⟩,⟨(R u53 Z2761 53),(R Z6991 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5451 u124 124),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2079,Z6206,Z2079,Z2079⟩,⟨(R u57 Z2929 57),Z7295,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4398,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z5562,Z1487,Z1487⟩,⟨Z2344,(R Z6478 u46 46),Z2344,Z2344⟩,⟨(R Z3207 u94 94),Z7474,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4626,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1760 u106 106),Z5730,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,(R Z6694 u46 46),Z2662,Z2662⟩,⟨Z3428,(R Z7647 u94 94),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3733,(R Z7796 u64 64),(R u68 Z170 68)⟩,⟨Z1103,Z5143,Z1103,Z1103⟩,⟨Z1973,(R Z5989 u94 94),Z1973,Z1973⟩,⟨(R u53 Z2809 53),Z7070,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5472 u106 106),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R Z2157 u46 46),Z6298,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2945 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4473 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1560 32),(R Z5584 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z6537 u94 94),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨Z3261,Z7506,Z3261,Z3261⟩⟩,⟨⟨(R u90 Z899 90),(R Z4683 u124 124),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u107 Z1805 107),(R Z5762 u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2690,Z6781,Z2690,Z2690⟩,⟨Z3531,(R Z7672 u64 64),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R Z7677 u64 64),(R u1 Z7 1)⟩,⟨Z917,Z4689,Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z5767 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,(R Z6792 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z175,Z3741,(R Z7808 u46 46),Z175⟩,⟨Z1118,(R Z5149 u106 106),Z1118,Z1118⟩,⟨Z1982,Z6010,Z1982,Z1982⟩,⟨(R u53 Z2820 53),(R Z7106 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3950,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5486,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R Z2162 u46 46),Z6314,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7410 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4484,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u23 Z1571 23),Z5657,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u107 (R u79 Z2445 79) 107),(R Z6546 u94 94),(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7522 u94 94),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7696 u64 64) u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5823,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3789,(R Z7838 u46 46),Z228⟩,⟨(R u23 Z1150 23),Z5182,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2022,Z6078,Z2022,Z2022⟩,⟨(R Z2885 u64 64),Z7191,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4188,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1384,Z5508,Z1384,Z1384⟩,⟨(R u107 Z2235 107),Z6378,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z7432,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4540,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5684 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6597 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3351,Z7576,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7735 u94 94),Z88⟩,⟨(R u68 Z1012 68),Z5096,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),(R Z5854 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6935,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3830,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1224,Z5426,Z1224,Z1224⟩,⟨(R u48 Z2050 48),(R Z6154 u46 46),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2911,(R Z7264 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z564 4),(R Z4360 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨Z2310,Z6442,Z2310,Z2310⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7454,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4576 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1718,Z5707,Z1718,Z1718⟩,⟨Z2611,Z6661,Z2611,Z2611⟩,⟨Z3390,(R Z7633 u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,(R (R Z7767 u64 64) u94 94),(R u4 Z158 4)⟩,⟨(R Z1070 u87 87),(R Z5128 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1950 u46 46),(R Z5870 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2782 117),(R Z7015 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3866,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z6234,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R Z7333 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4404,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,Z5573,Z1499,Z1499⟩,⟨(R u78 Z2383 78),(R Z6494 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3233 u64 64),(R Z7479 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4640 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨Z2668,(R Z6706 u64 64),Z2668,Z2668⟩,⟨Z3446,Z7654,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7681 u64 64),(R u1 Z11 1)⟩,⟨(R u23 Z935 23),Z4693,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1833 4),(R Z5777 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u124 124),(R Z6805 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3760,(R Z7812 u46 46),(R u1 Z192 1)⟩,⟨Z1125,(R (R Z5154 u106 106) u124 124),Z1125,Z1125⟩,⟨Z1992,(R Z6026 u64 64),Z1992,Z1992⟩,⟨(R u117 Z2834 117),(R Z7117 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4149 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5496 u124 124),Z1358,Z1358⟩,⟨(R u107 Z2220 107),Z6326,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7417,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4501 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u79 Z1598 79),Z5661,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u48 Z2461 48),(R (R Z6554 u46 46) u94 94),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3317,Z7541,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7717 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z4723 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5827,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R Z6868 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3800,(R Z7842 u64 64),(R Z253 u14 14)⟩,⟨(R u23 Z1155 23),Z5186,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2027,(R Z6100 u64 64),Z2027,Z2027⟩,⟨Z2895,(R Z7201 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z4327,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1391,Z5526,Z1391,Z1391⟩,⟨(R u107 Z2239 107),Z6394,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3073 u64 64),Z7438,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4548,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1659,Z5694,Z1659,Z1659⟩,⟨Z2572,(R Z6614 u46 46),Z2572,Z2572⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,(R (R Z7740 u64 64) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5858,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R Z6958 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3835,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5430,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2060,Z6170,Z2060,Z2060⟩,⟨(R u57 Z2918 57),(R Z7282 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4366,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,(R Z5546 u106 106),Z1469,Z1469⟩,⟨(R Z2320 u46 46),(R Z6454 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7459,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4582 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1729,(R Z5713 u106 106),Z1729,Z1729⟩,⟨Z2635,(R Z6670 u64 64),Z2635,Z2635⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,(R Z7783 u46 46),(R u68 Z163 68)⟩,⟨Z1088,Z5134,Z1088,Z1088⟩,⟨Z1961,Z5958,Z1961,Z1961⟩,⟨(R u117 Z2786 117),(R Z7031 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1316 90),Z5463,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6262,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2938 121),(R (R Z7361 u64 64) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4411 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1515 32),Z5577,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2401,Z6514,Z2401,Z2401⟩,⟨Z3243,(R (R Z7485 u46 46) u64 64),Z3243,Z3243⟩⟩,⟨⟨Z859,Z4648,Z859,Z859⟩,⟨(R Z1789 u43 43),Z5746,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2675,Z6719,Z2675,Z2675⟩,⟨Z3493,(R Z7659 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7685,(R u1 Z16 1)⟩,⟨Z952,Z4704,Z952,Z952⟩,⟨(R u4 Z1838 4),(R Z5781 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u124 124),Z6820,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R Z7826 u64 64),(R u65 Z207 65)⟩,⟨(R u23 Z1132 23),Z5168,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2003,Z6042,Z2003,Z2003⟩,⟨(R u117 Z2846 117),(R Z7144 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4169,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1368,(R Z5500 u124 124),Z1368,Z1368⟩,⟨(R u107 Z2224 107),Z6342,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3001 57),(R Z7424 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4508,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1609 32),(R Z5667 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6562 u94 94),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3323,(R Z7560 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,Z7724,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4728 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1883 53),Z5831,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2741 117),(R Z6879 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3806,(R Z7848 u64 64),(R u78 Z263 78)⟩,⟨(R u23 Z1186 23),(R Z5190 u124 124),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u48 Z2032 48),Z6122,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2903,Z7232,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z548 4),Z4346,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1400 32),Z5530,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u48 Z2253 48),(R Z6409 u94 94),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3078 u64 64),(R Z7443 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4557 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1689 65),(R Z5699 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6630,Z2585,Z2585⟩,⟨Z3375,(R Z7608 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3680,(R (R Z7753 u64 64) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5107,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1928,Z5862,Z1928,Z1928⟩,⟨(R u53 Z2758 53),(R Z6970 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),Z5448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2072,(R Z6193 u94 94),Z2072,Z2072⟩,⟨(R u57 Z2926 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4384 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,(R Z5550 u106 106),Z1473,Z1473⟩,⟨Z2325,Z6469,Z2325,Z2325⟩,⟨Z3198,Z7468,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z757 79),(R Z4586 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1738,Z5726,Z1738,Z1738⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,⟨Z3424,(R Z7644 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3726,(R Z7791 u46 46),(R u68 Z167 68)⟩,⟨Z1099,(R Z5138 u106 106),Z1099,Z1099⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨Z2806,(R Z7036 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z384,Z3879,Z384,Z384⟩,⟨(R u90 Z1329 90),(R Z5469 u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u121 Z2128 121),(R Z6278 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R Z7387 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4419,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5581 u124 124),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2415,(R Z6533 u94 94),Z2415,Z2415⟩,⟨Z3258,(R Z7500 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z888 u26 26),Z4679,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u107 Z1796 107),(R Z5750 u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2681,(R Z6747 u64 64),Z2681,Z2681⟩,⟨Z3527,(R Z7666 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7691 u94 94),(R u65 Z22 65)⟩,⟨Z967,Z4708,Z967,Z967⟩,⟨(R u68 Z1854 68),(R Z5785 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z6836,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3782,Z7834,(R u65 Z214 65)⟩,⟨(R u23 Z1141 23),Z5178,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2009,Z6058,Z2009,Z2009⟩,⟨(R Z2880 u64 64),(R (R Z7169 u46 46) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4183,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1374,Z5504,Z1374,Z1374⟩,⟨(R u107 Z2230 107),Z6354,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3014 57),Z7428,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4532,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 Z1617 32),(R Z5671 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6570,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3335,Z7567,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R Z7731 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z5090,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1891 53),(R Z5835 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),(R Z6916 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z277,Z3826,(R Z7852 u64 64),Z277⟩,⟨(R u32 Z1193 32),Z5420,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u48 Z2039 48),Z6138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2907,(R Z7247 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z557 4),Z4350,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u26 26),Z5536,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2266 u43 43),Z6422,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7450 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4566 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1700 65),Z5703,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6646,Z2607,Z2607⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3686,(R Z7760 u94 94),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z5112 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1945 u46 46),(R Z5866 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),(R Z6992 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5452,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2080 u112 112),Z6210,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2930 121),Z7301,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R Z1495 u94 94),(R Z5563 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,Z6486,Z2345,Z2345⟩,⟨(R Z3208 u94 94),(R Z7475 u46 46),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4628,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1761,Z5731,Z1761,Z1761⟩,⟨Z2663,(R (R Z6697 u46 46) u64 64),Z2663,Z2663⟩,⟨Z3430,(R (R Z7648 u46 46) u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,(R Z7799 u46 46),(R u68 Z171 68)⟩,⟨Z1105,Z5144,Z1105,Z1105⟩,⟨Z1974,(R Z5990 u94 94),Z1974,Z1974⟩,⟨(R u53 (R u23 Z2810 23) 53),Z7073,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3883,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5482,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R Z2158 u46 46),Z6302,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2946,(R Z7396 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z638 79),(R Z4475 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5585 u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2441,(R Z6538 u94 94),Z2441,Z2441⟩,⟨Z3263,Z7507,Z3263,Z3263⟩⟩,⟨⟨(R u90 Z901 90),(R Z4684 u124 124),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u107 Z1808 107),(R Z5763 u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2691,Z6782,Z2691,Z2691⟩,⟨Z3534,Z7673,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R Z7678 u46 46),(R u1 Z8 1)⟩,⟨(R u23 Z922 23),Z4690,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u4 Z1827 4),(R Z5774 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,Z6797,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z176 1),Z3756,Z7809,(R u1 Z176 1)⟩,⟨Z1121,(R Z5151 u106 106),Z1121,Z1121⟩,⟨Z1984,(R Z6014 u46 46),Z1984,Z1984⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7108 u94 94),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3954,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5487,Z1341,Z1341⟩,⟨(R u107 Z2216 107),Z6316,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2952 57),Z7411,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4493,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u79 Z1591 79),Z5658,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z6549 u94 94),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7526 u94 94),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,Z7699,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4720,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5824,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),(R Z6855 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3793,(R (R Z7839 u46 46) u64 64),(R Z249 u14 14)⟩,⟨(R u23 Z1151 23),Z5183,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2024,(R Z6086 u46 46),Z2024,Z2024⟩,⟨Z2891,Z7193,Z2891,Z2891⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z4316,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨(R u107 Z2236 107),Z6382,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z3040 121),(R Z7433 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4544 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5685,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,(R Z7577 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R Z7736 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5098,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),Z5855,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6937,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3831,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5427,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2053,Z6158,Z2053,Z2053⟩,⟨(R u57 Z2914 57),(R Z7271 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4361,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z5541,Z1450,Z1450⟩,⟨(R Z2316 u46 46),(R Z6446 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3158,Z7455,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4579 u106 106) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1720,(R Z5709 u106 106),Z1720,Z1720⟩,⟨Z2613,Z6662,Z2613,Z2613⟩,⟨Z3412,Z7634,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R (R Z7768 u64 64) u94 94),(R u68 Z160 68)⟩,⟨Z1076,Z5130,Z1076,Z1076⟩,⟨Z1951,Z5871,Z1951,Z1951⟩,⟨(R u117 Z2783 117),(R Z7021 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3868,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),Z5460,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2093 57),Z6250,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2935 121),(R Z7342 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4406,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1502 32),(R Z5574 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u78 Z2384 78),Z6498,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3234 u64 64),Z7481,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4641,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z5743,Z1771,Z1771⟩,⟨Z2670,(R Z6708 u64 64),Z2670,Z2670⟩,⟨Z3488,Z7655,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R Z7682 u46 46),(R u1 Z12 1)⟩,⟨Z941,(R Z4697 u124 124),Z941,Z941⟩,⟨(R u4 Z1834 4),(R Z5778 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,(R Z6817 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z193 1),Z3761,(R (R Z7814 u46 46) u64 64),(R u1 Z193 1)⟩,⟨(R Z1126 u94 94),(R Z5155 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1995,(R Z6028 u64 64),Z1995,Z1995⟩,⟨(R u117 Z2835 117),(R Z7127 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4152 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,Z5497,Z1363,Z1363⟩,⟨(R u107 Z2221 107),Z6330,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7419 u46 46),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4503 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5662,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u48 Z2463 48),(R Z6557 u94 94),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3318,(R Z7551 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7718,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z4724 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1877 53),Z5828,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2738 117),Z6869,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3801,(R Z7843 u46 46),(R Z254 u14 14)⟩,⟨Z1182,(R Z5187 u124 124),Z1182,Z1182⟩,⟨Z2028,Z6102,Z2028,Z2028⟩,⟨Z2899,(R Z7214 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u107 Z535 107),Z4328,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,Z5527,Z1392,Z1392⟩,⟨(R u107 Z2240 107),(R Z6398 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3074 u64 64),Z7439,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4549,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1663 1),(R Z5695 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6618,Z2576,Z2576⟩,⟨Z3359,(R Z7588 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R Z7742 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5103,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u117 Z1917 117),Z5859,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),Z6964,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3837,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5443,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2062,Z6174,Z2062,Z2062⟩,⟨(R u57 Z2920 57),Z7284,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4368,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R Z5547 u106 106),Z1470,Z1470⟩,⟨Z2321,(R Z6456 u94 94),Z2321,Z2321⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7460 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4583 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1734,(R (R Z5714 u106 106) u124 124),Z1734,Z1734⟩,⟨Z2639,(R Z6672 u64 64),Z2639,Z2639⟩,⟨Z3418,Z7641,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3712,Z7784,(R u68 Z164 68)⟩,⟨Z1090,(R Z5135 u124 124),Z1090,Z1090⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R Z7032 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3876,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1317 90),(R Z5465 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6266,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2939 121),(R Z7369 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4412 u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1525 u14 14) u26 26),(R Z5578 u124 124),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨(R u48 Z2403 48),(R Z6518 u46 46),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3244,(R Z7487 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z864,Z4673,Z864,Z864⟩,⟨(R Z1790 u43 43),(R Z5747 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2677,(R Z6721 u94 94),Z2677,Z2677⟩,⟨Z3495,Z7660,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R Z7686 u64 64),(R u1 Z17 1)⟩,⟨Z958,Z4705,Z958,Z958⟩,⟨(R u68 Z1848 68),(R Z5782 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6824,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R (R Z7829 u46 46) u64 64),(R u65 Z208 65)⟩,⟨(R u23 Z1134 23),(R Z5169 u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2004,Z6046,Z2004,Z2004⟩,⟨(R Z2857 u87 87),(R Z7162 u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R Z462 u14 14),Z4172,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨(R u107 Z2225 107),(R Z6346 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z3003 57),Z7425,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4512,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1611 32),(R Z5668 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R Z6565 u64 64) u94 94),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3325,(R Z7561 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,Z7725,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z4730,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),(R Z5832 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z264,Z3808,(R Z7849 u46 46),Z264⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5191 u124 124),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2033,(R Z6129 u94 94),Z2033,Z2033⟩,⟨Z2904,Z7235,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),Z4347,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1401 32),Z5531,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u48 Z2254 48),(R Z6410 u94 94),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7444 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4559 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6634,Z2598,Z2598⟩,⟨Z3376,(R Z7617 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3682,(R Z7754 u94 94),(R u4 Z145 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5109,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1937,(R Z5863 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z6981 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),Z5449,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2077 u112 112),(R Z6194 u94 94),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2927 57),(R Z7291 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4390,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,Z5560,Z1484,Z1484⟩,⟨Z2334,Z6470,Z2334,Z2334⟩,⟨Z3205,(R Z7470 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z758,(R Z4587 u106 106),Z758,Z758⟩,⟨Z1741,Z5728,Z1741,Z1741⟩,⟨Z2660,(R Z6686 u64 64),Z2660,Z2660⟩,⟨Z3425,(R Z7645 u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R (R Z7793 u46 46) u64 64),(R u68 Z168 68)⟩,⟨Z1100,Z5140,Z1100,Z1100⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R Z7052 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,⟨(R u90 Z1330 90),(R (R Z5470 u106 106) u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2145,Z6286,Z2145,Z2145⟩,⟨(R u121 Z2943 121),Z7389,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4420,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1557 32),Z5582,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u107 Z2438 107),(R Z6534 u94 94),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3259,(R Z7502 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u90 Z892 90),Z4680,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u107 Z1799 107),(R Z5751 u124 124),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2684,(R Z6763 u64 64),Z2684,Z2684⟩,⟨Z3528,Z7668,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7692 u94 94),(R u65 Z24 65)⟩,⟨(R Z968 u87 87),(R Z4710 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1857 68),(R (R Z5786 u106 106) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R Z6838 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3783,Z7835,(R u65 Z218 65)⟩,⟨(R u23 Z1143 23),Z5179,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2010,(R Z6061 u94 94),Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R Z7171 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,Z4184,Z493,Z493⟩,⟨Z1375,Z5505,Z1375,Z1375⟩,⟨(R u107 Z2232 107),(R Z6361 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3036 121),Z7429,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4533,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 Z1618 32),Z5681,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6578,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3337,(R Z7568 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,(R Z7732 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5091,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1900 117),(R Z5836 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),(R Z6931 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨(R u32 Z1197 32),(R Z5421 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u48 Z2044 48),Z6142,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2908,(R Z7248 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),Z4351,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1422 90),Z5537,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6426,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7451 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4568 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1703 65),Z5704,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,(R Z6650 u64 64),Z2608,Z2608⟩,⟨Z3384,(R Z7626 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3689,(R (R Z7762 u64 64) u94 94),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5113,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1946 u46 46),(R Z5867 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6998 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5453,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2081 u112 112),(R Z6218 u46 46),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2931 121),(R Z7303 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4401,Z618,Z618⟩,⟨(R Z1496 u94 94),Z5564,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2346,(R Z6490 u64 64),Z2346,Z2346⟩,⟨(R Z3209 u94 94),Z7476,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4629,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1762 u106 106),Z5739,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R (R Z6698 u46 46) u64 64),Z2665,Z2665⟩,⟨Z3441,(R Z7649 u94 94),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3737,Z7803,(R u68 Z172 68)⟩,⟨Z1108,(R Z5145 u124 124),Z1108,Z1108⟩,⟨Z1975,Z5994,Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z7080,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5483,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2159 u46 46),Z6306,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2947 57),Z7399,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4476 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u23 Z1564 23),Z5586,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u79 Z2442 79),(R Z6541 u94 94),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3292,Z7510,Z3292,Z3292⟩⟩,⟨⟨(R u90 Z905 90),Z4685,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1814,(R Z5764 u106 106),Z1814,Z1814⟩,⟨Z2692,(R Z6783 u94 94),Z2692,Z2692⟩,⟨Z3536,(R Z7674 u46 46),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z7679,(R u1 Z9 1)⟩,⟨(R u23 Z928 23),Z4691,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u4 Z1828 4),(R Z5775 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,Z6798,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z180 1),Z3758,Z7810,(R u1 Z180 1)⟩,⟨(R Z1123 u94 94),(R Z5152 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1986,Z6018,Z1986,Z1986⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7112,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3963 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1347,Z5494,Z1347,Z1347⟩,⟨(R u107 Z2217 107),Z6318,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2954 57),Z7412,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4496,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1592,Z5659,Z1592,Z1592⟩,⟨(R u79 Z2447 79),(R Z6550 u94 94),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7530 u64 64) u94 94),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7704 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4721 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5825 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z6858,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3797,Z7840,(R Z250 u14 14)⟩,⟨(R u23 Z1153 23),(R Z5184 u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2025,Z6094,Z2025,Z2025⟩,⟨Z2892,Z7197,Z2892,Z2892⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z4321,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1389,(R Z5522 u106 106),Z1389,Z1389⟩,⟨(R u107 Z2237 107),(R Z6386 u46 46),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),(R Z7434 u94 94),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4546,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5686,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,(R Z7578 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R Z7738 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5099 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1911 117),Z5856,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),Z6940,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3832,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5428 u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2057,Z6162,Z2057,Z2057⟩,⟨(R u57 Z2916 57),(R Z7277 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4363,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1453,(R Z5543 u106 106),Z1453,Z1453⟩,⟨(R Z2318 u46 46),Z6450,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7456,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4580 u106 106) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1724,(R Z5711 u106 106),Z1724,Z1724⟩,⟨Z2623,Z6666,Z2623,Z2623⟩,⟨Z3413,Z7637,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,(R Z7775 u64 64),(R u68 Z161 68)⟩,⟨Z1081,Z5132,Z1081,Z1081⟩,⟨Z1952,(R Z5872 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2784 117),(R Z7026 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3873,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5461 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z6253 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),Z7350,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4408,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1504 32),Z5575,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2394 78),Z6502,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3235 u64 64),(R Z7482 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4643,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5744 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2671,(R Z6710 u64 64),Z2671,Z2671⟩,⟨Z3489,(R Z7656 u46 46),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,(R Z7683 u46 46),(R u1 Z13 1)⟩,⟨Z945,(R Z4700 u124 124),Z945,Z945⟩,⟨(R u4 Z1836 4),(R Z5779 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),Z6818,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3762,(R Z7816 u64 64),(R u65 Z202 65)⟩,⟨(R Z1127 u94 94),(R Z5156 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1998,Z6030,Z1998,Z1998⟩,⟨(R u117 Z2843 117),(R Z7128 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,Z4160,Z436,Z436⟩,⟨Z1364,Z5498,Z1364,Z1364⟩,⟨(R u107 Z2222 107),(R Z6334 u46 46),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2999,(R Z7422 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z689 78),(R Z4504 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1607 32),(R Z5664 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2472 48),(R Z6558 u94 94),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3319,Z7552,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,Z7720,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4725 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z5829 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R Z6873 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3803,(R (R Z7845 u46 46) u64 64),(R u78 Z256 78)⟩,⟨(R u23 Z1183 23),Z5188,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨Z2901,(R Z7226 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R Z4332 u106 106),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1393,Z5528,Z1393,Z1393⟩,⟨(R u107 Z2241 107),Z6402,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3075 u64 64),(R Z7440 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4551,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1666 1),Z5697,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6622,Z2581,Z2581⟩,⟨Z3372,(R Z7594 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R Z7743 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z5104,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1919,(R Z5860 u124 124),Z1919,Z1919⟩,⟨(R u53 Z2756 53),Z6965,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3839,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),(R Z5444 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,Z6178,Z2066,Z2066⟩,⟨(R u57 Z2921 57),(R Z7286 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4381 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R (R Z5548 u106 106) u124 124),Z1471,Z1471⟩,⟨Z2322,Z6458,Z2322,Z2322⟩,⟨(R Z3183 u46 46),(R Z7464 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4584 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1735,(R Z5715 u106 106),Z1735,Z1735⟩,⟨Z2645,(R Z6674 u46 46),Z2645,Z2645⟩,⟨Z3420,(R Z7642 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,(R Z7786 u64 64),(R u68 Z165 68)⟩,⟨Z1093,Z5136,Z1093,Z1093⟩,⟨Z1963,Z5970,Z1963,Z1963⟩,⟨(R u117 Z2788 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3877,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1322 90),(R Z5467 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6270,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2940 121),Z7383,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4416,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R u48 Z2404 48),Z6526,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3246,(R Z7488 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z885 u26 26),Z4676,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1791 u43 43),Z5748,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2678,Z6725,Z2678,Z2678⟩,⟨Z3498,Z7662,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7687 u64 64),(R u1 Z18 1)⟩,⟨(R Z964 u87 87),Z4706,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1851 68),(R (R Z5783 u106 106) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),(R Z6828 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R Z7831 u64 64),(R u65 Z212 65)⟩,⟨(R u23 Z1135 23),Z5170,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2005,Z6050,Z2005,Z2005⟩,⟨Z2859,Z7165,Z2859,Z2859⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4175,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1372,Z5502,Z1372,Z1372⟩,⟨(R u107 Z2226 107),(R Z6348 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3010 57),Z7426,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4516 u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 Z1612 32),(R (R Z5669 u106 106) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R Z6566 u64 64) u94 94),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3331,(R (R Z7563 u46 46) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,(R Z7727 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),Z5833,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2743 117),(R Z6882 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3809,(R (R Z7850 u46 46) u64 64),(R u78 Z268 78)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5192,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u48 Z2035 48),(R Z6130 u94 94),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2905,(R Z7237 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z554 4),Z4348,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1412 32),(R Z5532 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7447 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4560 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1694 65),Z5701,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2600,(R Z6638 u46 46),Z2600,Z2600⟩,⟨Z3378,Z7618,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3683,(R Z7756 u94 94),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),Z5110,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1940,Z5864,Z1940,Z1940⟩,⟨(R u53 Z2760 53),(R Z6982 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),Z5450,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2078 u112 112),Z6202,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2928 57),(R Z7292 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4392,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨Z2342,Z6471,Z2342,Z2342⟩,⟨(R Z3206 u94 94),(R Z7473 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4588 u106 106),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1744,(R Z5729 u124 124),Z1744,Z1744⟩,⟨Z2661,(R Z6690 u46 46),Z2661,Z2661⟩,⟨Z3427,(R Z7646 u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3732,(R Z7795 u64 64),(R u68 Z169 68)⟩,⟨Z1101,Z5142,Z1101,Z1101⟩,⟨Z1971,Z5986,Z1971,Z1971⟩,⟨(R u53 Z2808 53),(R Z7067 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1334 90),(R Z5471 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2151,Z6294,Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R Z7391 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4472,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5583,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u107 Z2439 107),(R Z6536 u94 94),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3260,Z7503,Z3260,Z3260⟩⟩,⟨⟨(R u90 Z895 90),(R Z4682 u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u107 Z1802 107),Z5752,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2689,(R Z6778 u64 64),Z2689,Z2689⟩,⟨Z3530,Z7671,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R Z7694 u94 94),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R Z4712 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1859 68),(R (R Z5787 u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),(R Z6839 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R Z7836 u64 64),(R u65 Z219 65)⟩,⟨(R u23 Z1146 23),(R Z5180 u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2012,Z6070,Z2012,Z2012⟩,⟨(R Z2883 u64 64),(R Z7187 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4185,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1376,(R Z5506 u124 124),Z1376,Z1376⟩,⟨(R u107 Z2233 107),(R Z6362 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7430 u46 46),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4536,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 Z1620 32),Z5682,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6586 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3339,Z7572,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,(R Z7733 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5092 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z5837,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6933,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u23 Z291 23),Z3828,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R u32 Z1202 32),Z5423,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u48 Z2045 48),Z6146,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2909,(R Z7254 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z561 4),Z4352,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1423 90),Z5538,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7452 u64 64) u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4569 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1706,(R Z5705 u124 124),Z1706,Z1706⟩,⟨Z2609,Z6654,Z2609,Z2609⟩,⟨Z3385,(R (R Z7629 u46 46) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R (R Z7763 u46 46) u94 94),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z5114,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),Z5868,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2780 117),(R (R Z7000 u64 64) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3863,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5454 u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2082 u112 112),Z6226,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2932 121),Z7304,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z619,Z4402,Z619,Z619⟩,⟨(R Z1497 u94 94),Z5565,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2347,(R Z6492 u64 64),Z2347,Z2347⟩,⟨Z3211,Z7477,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),Z4634,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),(R Z5740 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R (R Z6700 u46 46) u64 64),Z2666,Z2666⟩,⟨Z3443,(R Z7650 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3738,Z7806,(R u68 Z173 68)⟩,⟨Z1114,Z5146,Z1114,Z1114⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z7081 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3885,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u90 Z1338 90),Z5484,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2160,(R Z6309 u94 94),Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R Z7401 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4481,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1566,(R Z5653 u106 106),Z1566,Z1566⟩,⟨(R u79 Z2443 79),(R Z6542 u94 94),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7511 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u90 Z908 90),Z4687,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1818,(R (R Z5765 u106 106) u124 124),Z1818,Z1818⟩,⟨Z2693,Z6784,Z2693,Z2693⟩,⟨Z3538,Z7675,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41168 ok41168)
