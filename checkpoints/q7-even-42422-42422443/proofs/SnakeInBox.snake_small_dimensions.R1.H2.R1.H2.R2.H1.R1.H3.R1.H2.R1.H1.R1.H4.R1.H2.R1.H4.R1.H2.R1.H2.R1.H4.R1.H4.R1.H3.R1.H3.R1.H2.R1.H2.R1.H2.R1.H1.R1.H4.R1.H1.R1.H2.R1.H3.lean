import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29291 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1026920779524898870) (lf 155655) (lf 155655)) (node (lf 11611234443) (lf 138553498271822) (lf 11611234443) (lf 11611234443)) (node (lf 6241804357) (lf 999881590177972238) (lf 6241804357) (lf 6241804357)) (node (lf 2056419) (lf 1153030368606601272) (lf 2056419) (lf 2056419))) (node (node (lf 10403029131) (lf 125352379449351) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 1022399588314824718) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 7305631310497920057364) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304291885296) (lf 140751447752784) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12147957909) (lf 1008926174841929818) (lf 12147957909) (lf 12147957909)) (node (lf 6778593349) (lf 124805307924512) (lf 6778593349) (lf 6778593349)) (node (lf 135805324288167) (lf 891795195766030358) (lf 135805324288167) (lf 135805324288167)) (lf 3227973)) (node (node (lf 15100813465) (lf 138553498959968) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 124809469624400) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 7674728328156437577760) (lf 16175177901) (lf 16175177901)) (lf 3506545))) (node (node (node (lf 1335443) (lf 138552155930629) (lf 1335443) (lf 1335443)) (node (lf 11879669903) (lf 1144031961552978006) (lf 11879669903) (lf 11879669903)) (node (lf 119311441748119) (lf 1153009475066789902) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 1044942878441013316) (lf 8121147479) (lf 8121147479))) (node (node (lf 13758505101) (lf 16912416775) (lf 13758505101) (lf 13758505101)) (node (lf 135802102669479) (lf 140754333843470) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 882786896999645204) (lf 53332555800609) (lf 53332555800609)) (lf 3260681)) (node (node (lf 1677910037) (lf 1080990365949755494) (lf 1677910037) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 1022424878693253158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 6789122479731647971354) (lf 62129454227497) (lf 62129454227497)) (lf 3244369)) (node (node (lf 99517413499043) (lf 1135019268497834038) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707800064226900869260) (lf 17181925598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974511) (lf 140748226527264) (lf 1974511) (lf 1974511)) (lf 3359103))) (node (node (node (lf 581639) (lf 139647037456462) (lf 581639) (lf 581639)) (node (lf 1071961176731369614) (lf 1135032465456136288) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9076770979996205891734) (lf 1153022669206519822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 17181687998) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473613) (lf 16912908460) (lf 3288473613) (lf 3288473613)) (node (lf 8120639529) (lf 1022418280549646358) (lf 8120639529) (lf 8120639529)) (node (lf 141302345441441) (lf 693636812161368086) (lf 141302345441441) (lf 141302345441441)) (lf 3326229)) (node (node (lf 14563877013) (lf 1144014372990861366) (lf 14563877013) (lf 14563877013)) (node (lf 5973286981) (lf 124807321944120) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 882790195534528538) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440987)) (node (node (lf 11342766243) (lf 1135039059707428918) (lf 11342766243) (lf 11342766243)) (node (lf 62127843418129) (lf 999887087601975308) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363537) (lf 999917875672842278) (lf 141303419363537) (lf 141303419363537)) (lf 125355869380708))) (node (node (node (lf 1253509) (lf 119855693889626) (lf 1253509) (lf 1253509)) (node (lf 417827) (lf 1144052859253276774) (lf 417827) (lf 417827)) (node (lf 119311374549144) (lf 972855591012335630) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953183) (lf 140750642446404) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1204243) (lf 112161729740876) (lf 1204243) (lf 1204243)) (node (lf 466993) (lf 1022431474957811738) (lf 466993) (lf 466993)) (node (lf 107598678076773038304280612) (lf 1153012774138593302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)) (node (node (lf 10738679956) (lf 12080578638) (lf 10738679956) (lf 10738679956)) (node (lf 1663051) (lf 17181925566) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 7969786161343779700768) (lf 2056431) (lf 2056431)) (lf 3359079)) (node (node (lf 7046832169) (lf 8855464088253328293964) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898621072) (lf 1153040261258608652) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107209818288) (lf 936845485690978352) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 126455917625349)))) (node (node (node (node (lf 286739) (lf 138550679355397) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 138553900974158) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973254165) (lf 855768601125404686) (lf 5973254165) (lf 5973254165)) (node (lf 1728691) (lf 1153035866164822072) (lf 1728691) (lf 1728691))) (node (node (lf 11476787339) (lf 1144039658738401380) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1130494775464869902) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869901) (lf 7231862348601457147924) (lf 6241869901) (lf 6241869901)) (node (lf 141304157569248) (lf 122060286951512) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 5838675991) (lf 138553096241242) (lf 5838675991) (lf 5838675991)) (node (lf 125907840311491) (lf 140752723378208) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 999913476552523798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663)) (node (node (lf 2617548835) (lf 125356406145124) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 124809066020952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 7969885240535582031904) (lf 16980484301) (lf 16980484301)) (lf 3506547))) (node (node (node (lf 106501) (lf 117656670355534) (lf 106501) (lf 106501)) (node (lf 12819243151) (lf 1135030266030194778) (lf 12819243151) (lf 12819243151)) (node (lf 119311441649815) (lf 7231871352502177021966) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 140750777466950) (lf 8523800631) (lf 8523800631))) (node (node (lf 1171471) (lf 139654889250942) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 1022407285298987028) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401323098144) (lf 936830092528189460) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195149)) (node (node (lf 2214797333) (lf 138554572636272) (lf 2214797333) (lf 2214797333)) (node (lf 127008023044291) (lf 140752723427366) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205487591464) (lf 999887088541499418) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473749)) (node (node (lf 125906229469349) (lf 8265123229802647207990) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523139599) (lf 7674485122781442850828) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974385) (lf 855780697229885476) (lf 1974385) (lf 1974385)) (lf 3473791))) (node (node (node (lf 1630343) (lf 1035945570965700694) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 1135039062526001248) (lf 7583703081) (lf 7583703081)) (node (lf 6510288983) (lf 122058542530574) (lf 6510288983) (lf 6510288983)) (node (lf 2056411) (lf 8560181070686570725444) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 1008906383632629814) (lf 5436219409) (lf 5436219409)) (node (lf 101717107974297) (lf 1022431474689376278) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564909216) (lf 6493974572352735019030) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3277079)) (node (node (lf 7969822190145161576596) (lf 1008918478797406284) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7047159881) (lf 124806918537272) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 972862188082102298) (lf 909387) (lf 909387)) (lf 3318163)) (node (node (lf 127005875298467) (lf 8412679180088710447180) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901350691461164236816) (lf 7231952416195958210572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856721) (lf 7674674293757002055728) (lf 132507057856721) (lf 132507057856721)) (lf 16912842757))) (node (node (node (lf 1384593) (lf 1026943869403299936) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 1022395190134030348) (lf 12148170899) (lf 12148170899)) (node (lf 1558296054712647754) (lf 1044913185855602702) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 141304358756543) (lf 1153035867104346182) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10134659219) (lf 119858310889550) (lf 10134659219) (lf 10134659219)) (node (lf 175925618933792) (lf 1044959918455324698) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705812644005) (lf 999900282412793878) (lf 134705812644005) (lf 134705812644005)) (lf 3408183)) (node (node (lf 2214813719) (lf 1080981570393604182) (lf 2214813719) (lf 2214813719)) (node (lf 6107521091) (lf 124807723843652) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 855785095008026656) (lf 1859755) (lf 1859755)) (lf 3506535)) (node (node (lf 12416524455) (lf 8855473095452583051340) (lf 12416524455) (lf 12416524455)) (node (lf 745555) (lf 855765302590472206) (lf 745555) (lf 745555)) (node (lf 974931) (lf 1153040263674527792) (lf 974931) (lf 974931)) (lf 131953476034672)))) (node (node (node (node (lf 1597573) (lf 112159246368844) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 1135026967226826838) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063285182484) (lf 1153006176531857422) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 991349) (lf 122058139467832) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 138553900974085) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 1022424877082640398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862871) (lf 7969822183543728963604) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 1153049062452035672) (lf 3260675) (lf 3260675))) (node (node (lf 100615582834835) (lf 123156846018656) (lf 100615582834835) (lf 100615582834835)) (node (lf 1026932878448541828) (lf 1022424878559035428) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 999917874599100438) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 12013854883) (lf 126455917772902) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 140751984681048) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 936836689597956128) (lf 7584211047) (lf 7584211047)) (lf 3424633))) (node (node (node (lf 1155205) (lf 125353386082382) (lf 1155205) (lf 1155205)) (node (lf 11476983951) (lf 1135032465053483098) (lf 11476983951) (lf 11476983951)) (node (lf 118211661586583) (lf 747675609643401230) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 140751448555600) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956875) (lf 12081004622) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 1022425976996937748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 122055723548692) (lf 123710025179345) (lf 123710025179345)) (lf 3326221)) (node (node (lf 5972959257) (lf 139654889570430) (lf 5972959257) (lf 5972959257)) (node (lf 1035945575462789254) (lf 138001461411888) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404841) (lf 999900282681229338) (lf 132506789404841) (lf 132506789404841)) (lf 3473751)) (node (node (lf 8412526037914533249156) (lf 8412724203990356328502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920481182758518798) (lf 7969660049559096819724) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992464) (lf 855780697364103206) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 16912539653))) (node (node (node (lf 598041) (lf 117656670634070) (lf 598041) (lf 598041)) (node (lf 11879686289) (lf 1035953266674679908) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 999906878945787918) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754468946156) (lf 999913479639531588) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14026940559) (lf 1144014372453990454) (lf 14026940559) (lf 14026940559)) (node (lf 101717040758936) (lf 1044959918186889238) (lf 101717040758936) (lf 101717040758936)) (node (lf 843875) (lf 7305631311597431685142) (lf 843875) (lf 843875)) (lf 3522847)) (node (node (lf 14698111123) (lf 112162266611788) (lf 14698111123) (lf 14698111123)) (node (lf 15638012103) (lf 114361960783952) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 140747823874074) (lf 614443) (lf 614443)) (lf 3473761)) (node (node (lf 2751782949) (lf 1135024767532449868) (lf 2751782949) (lf 2751782949)) (node (lf 123709085556881) (lf 140750240186380) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 972881984928546864) (lf 132507057660081) (lf 132507057660081)) (lf 139649520558206))) (node (node (node (lf 1646761) (lf 138553498574944) (lf 1646761) (lf 1646761)) (node (lf 101716973740181) (lf 1022407284762116108) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 1153049057485979662) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9445881521099734106302) (lf 140750776664134) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013723795) (lf 11543707726) (lf 12013723795) (lf 12013723795)) (node (lf 13624713411) (lf 1022413883174158368) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 104463671722006) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277113)) (node (node (lf 157232310468630) (lf 1026940573888315482) (lf 157232310468630) (lf 157232310468630)) (node (lf 13758980235) (lf 1022431477910601798) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 1153022670414479392) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391851)) (node (node (lf 15637749925) (lf 1135039061183823948) (lf 15637749925) (lf 15637749925)) (node (lf 14430134467) (lf 5903633721598635327502) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 882809992917844024) (lf 2023669) (lf 2023669)) (lf 16912908423)))) (node (node (node (node (lf 1597575) (lf 1026932874287022156) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 1135032464785047638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104419557713788998) (lf 7674566188674247294990) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16443547829) (lf 1153049060304551992) (lf 16443547829) (lf 16443547829))) (node (node (lf 1207006482650996740) (lf 138554572316784) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015777091751) (lf 124804099964942) (lf 105015777091751) (lf 105015777091751)) (node (lf 139653010940118) (lf 122058542579732) (lf 139653010940118) (lf 139653010940118)) (node (lf 3383707) (lf 140753059430504) (lf 3383707) (lf 3383707))) (node (node (lf 7896026202252887867526) (lf 1080989266438127716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 56630687899719) (lf 124809469263908) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 1044957169407819798) (lf 66528037642343) (lf 66528037642343)) (lf 3457359)) (node (node (lf 10773348921001831055364) (lf 1144046258828066928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323533) (lf 17181728860) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 999917875270189088) (lf 7449927759) (lf 7449927759)) (lf 3539321))) (node (node (node (lf 1105927) (lf 8926462030) (lf 1105927) (lf 1105927)) (node (lf 16040583311) (lf 138553095815258) (lf 16040583311) (lf 16040583311)) (node (lf 135804116066455) (lf 1153018271159943182) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 140751985426520) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731791) (lf 125356406571108) (lf 2214731791) (lf 2214731791)) (node (lf 9076653869361651826838) (lf 1044959918052671508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025113761) (lf 6493947550754970746902) (lf 123710025113761) (lf 123710025113761)) (lf 3178773)) (node (node (lf 12416393367) (lf 1008906384169500726) (lf 12416393367) (lf 12416393367)) (node (lf 5436416071) (lf 124806381666352) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 972881983452151834) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277145)) (node (node (lf 56628540153895) (lf 1026920778652483638) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434573) (lf 1153003977374351372) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 999907980068044838) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 100067101941814))) (node (node (node (lf 1253511) (lf 1144031962157006934) (lf 1253511) (lf 1253511)) (node (lf 132503030833321) (lf 138553766903908) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509721) (lf 936826793993306126) (lf 123709622509721) (lf 123709622509721)) (node (lf 210015244697710) (lf 999917877686108228) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11879587985) (lf 1008918478260535372) (lf 11879587985) (lf 11879587985)) (node (lf 352283) (lf 1022413882771505178) (lf 352283) (lf 352283)) (node (lf 1859747) (lf 8560009908611962896406) (lf 1859747) (lf 1859747)) (lf 3260709)) (node (node (lf 10805797005) (lf 123157382692942) (lf 10805797005) (lf 10805797005)) (node (lf 14564335817) (lf 12751495260) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 7969741125347505913888) (lf 2056429) (lf 2056429)) (lf 3391845)) (node (node (lf 3288670245) (lf 1135026966555738188) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898653896) (lf 999907978323214348) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419117745) (lf 1153029268558086192) (lf 141303419117745) (lf 141303419117745)) (lf 117659824873558))) (node (node (node (lf 1812045835) (lf 1035953267681312868) (lf 1812045835) (lf 1812045835)) (node (lf 134702322458773) (lf 1022435872064864268) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410684874907) (lf 999881590580625428) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304359002353) (lf 972891874896052304) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7748434236364146507923) (lf 1026938374328189014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8338874188302428700867) (lf 1022424878290599968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 882787996511272982) (lf 57731273252903) (lf 57731273252903)) (lf 3522875)) (node (node (lf 1318945) (lf 1026943872423198816) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 1044959921408114758) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 104464342810656) (lf 7315693645) (lf 7315693645)) (lf 3408241)) (node (node (lf 1400875) (lf 138552827101262) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 855766402102116366) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 7674728341350577111096) (lf 2007219) (lf 2007219)) (lf 918834388602028086))))) (node (node (node (node (node (lf 155659) (lf 1080963975053443126) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 1080989262411497550) (lf 1400995) (lf 1400995)) (node (lf 6241853509) (lf 1153003977508569102) (lf 6241853509) (lf 6241853509)) (node (lf 2056403) (lf 7969930289725995352120) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 125353386246244) (lf 11476770955) (lf 11476770955)) (node (lf 1098977826827436180) (lf 1022405085873045518) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 7674566191972782178324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304291885280) (lf 1044957173300133968) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 810731505810817156) (lf 1026940573351444570) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6778626117) (lf 124809469231136) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 999907978994302998) (lf 128108608413863) (lf 128108608413863)) (lf 3342661)) (node (node (lf 15100813457) (lf 1144037462735044704) (lf 15100813457) (lf 15100813457)) (node (lf 59929625501773) (lf 1044959922079203408) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484325) (lf 882793494069411872) (lf 16980484325) (lf 16980484325)) (lf 3359091))) (node (node (node (lf 1597587) (lf 138552156397644) (lf 1597587) (lf 1597587)) (node (lf 12819243175) (lf 1144052858179534934) (lf 12819243175) (lf 12819243175)) (node (lf 122610110881991) (lf 1153011674090078222) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 140750643249220) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552868493) (lf 16912539768) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 1022399588717477908) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555735073) (lf 999906879348441108) (lf 53332555735073) (lf 53332555735073)) (lf 3293449)) (node (node (lf 2214797335) (lf 126455380901990) (lf 2214797335) (lf 2214797335)) (node (lf 98531217821732469624815622) (lf 1022435873809694758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 855771900465643546) (lf 66527500738633) (lf 66527500738633)) (lf 3342673)) (node (node (lf 125905692565667) (lf 138550679552054) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697804) (lf 140753059471464) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718439) (lf 1044957170078908448) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 1171591) (lf 1026938371710943318) (lf 1171591) (lf 1171591)) (node (lf 1071961176731336846) (lf 9371972933313251541088) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9076798002144061472918) (lf 936853185627815950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496542763149099064) (lf 140753059168360) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5435957261) (lf 139650057732222) (lf 5435957261) (lf 5435957261)) (node (lf 8120639513) (lf 104463671779350) (lf 8120639513) (lf 8120639513)) (node (lf 141302345375905) (lf 999883789738131478) (lf 141302345375905) (lf 141302345375905)) (lf 3162391)) (node (node (lf 12416458905) (lf 112162266267724) (lf 12416458905) (lf 12416458905)) (node (lf 7047028805) (lf 1022424879901212728) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1153030366593335322) (lf 909421) (lf 909421)) (lf 3473755)) (node (node (lf 12282306727) (lf 138550679896118) (lf 12282306727) (lf 12282306727)) (node (lf 101553310987325458780586000) (lf 1153009474932572172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363505) (lf 1153040263003439142) (lf 141303419363505) (lf 141303419363505)) (lf 126455380754437))) (node (node (node (lf 1384581) (lf 138553095921754) (lf 1384581) (lf 1384581)) (node (lf 417811) (lf 138554572210288) (lf 417811) (lf 417811)) (node (lf 1008925627905540248) (lf 999917874062229518) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358953151) (lf 140752388128836) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1543675923) (lf 138552156717132) (lf 1543675923) (lf 1543675923)) (node (lf 466977) (lf 1022435873004388378) (lf 466977) (lf 466977)) (node (lf 107598678076771388835266596) (lf 999895884366217238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244337)) (node (node (lf 10738679948) (lf 16912908366) (lf 10738679948) (lf 10738679948)) (node (lf 5302231115) (lf 1022425980218163268) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 792721501521838112) (lf 1958091) (lf 1958091)) (lf 3408231)) (node (node (lf 7046897705) (lf 1026932873280389196) (lf 7046897705) (lf 7046897705)) (node (lf 8855446076609772716176) (lf 140746884349964) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464106941382832) (lf 999913478297354288) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 126455917879398)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138550680002614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 138554572144718) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241689621) (lf 7674539167076483022862) (lf 6241689621) (lf 6241689621)) (node (lf 9224480056518695862450) (lf 972878680756518968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13624270987) (lf 1080990363332509798) (lf 13624270987) (lf 13624270987)) (node (lf 11437512781245968695334) (lf 1022413881966198798) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510321741) (lf 855780696156143636) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 1044953867785830488) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 1144034163663290458) (lf 3691175955) (lf 3691175955)) (node (lf 918844288368394372) (lf 140754333990944) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 8560226081394077073430) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375437)) (node (node (lf 2886000675) (lf 138553767395428) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947084) (lf 122060287008856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 891800693324169248) (lf 16980484269) (lf 16980484269)) (lf 3252619))) (node (node (node (lf 172037) (lf 117656804573262) (lf 172037) (lf 172037)) (node (lf 16040583345) (lf 9371954915616207143002) (lf 16040583345) (lf 16040583345)) (node (lf 135804250415255) (lf 7305658328797149446158) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 972891881472720976) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301739535) (lf 139654889267326) (lf 5301739535) (lf 5301739535)) (node (lf 135802505322663) (lf 1022408384810631188) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401323032608) (lf 1153035863748902932) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244301)) (node (node (lf 3825410069) (lf 1144046258291196016) (lf 3825410069) (lf 3825410069)) (node (lf 963880284776317062) (lf 140754334040102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751488355205353373736) (lf 1153009475872096282) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490133)) (node (node (lf 125906229502117) (lf 8412697182392592056374) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523106831) (lf 999877191997177868) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 1153018272636338212) (lf 62129856913489) (lf 62129856913489)) (lf 3506559))) (node (node (node (lf 598023) (lf 1035945571099918422) (lf 598023) (lf 598023)) (node (lf 7583703057) (lf 138553498468448) (lf 7583703057) (lf 7583703057)) (node (lf 5973401673) (lf 140750240202766) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975724) (lf 1153030369411907652) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9731956877) (lf 1026920782142144566) (lf 9731956877) (lf 9731956877)) (node (lf 101717040857256) (lf 1022435872735952918) (lf 101717040857256) (lf 101717040857256)) (node (lf 1153045214564843680) (lf 6789122477532624715798) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359007)) (node (node (lf 1269787) (lf 1026932877306921036) (lf 1269787) (lf 1269787)) (node (lf 13490512069) (lf 140749837197368) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 999917874867535898) (lf 909355) (lf 909355)) (lf 3375457)) (node (node (lf 15503646887) (lf 8486466156383682871372) (lf 15503646887) (lf 15503646887)) (node (lf 123709085556937) (lf 7674674273965792755724) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 1153022671488221232) (lf 132507057856689) (lf 132507057856689)) (lf 16912842885))) (node (node (node (lf 1646737) (lf 1035951068658057312) (lf 1646737) (lf 1646737)) (node (lf 12282388643) (lf 1022398488668962828) (lf 12282388643) (lf 12282388643)) (node (lf 1558296054712647706) (lf 140747018567694) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 140204310257855) (lf 999917877820325958) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 123156845822030) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 140752723329050) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1153022669743390742) (lf 128108474179749) (lf 128108474179749)) (lf 3424567)) (node (node (lf 2214813711) (lf 117659824750678) (lf 2214813711) (lf 2214813711)) (node (lf 6107521035) (lf 124809469526084) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 7305739403486046912544) (lf 2056395) (lf 2056395)) (lf 3260777)) (node (node (lf 15637749927) (lf 1035940072535146572) (lf 15637749927) (lf 15637749927)) (node (lf 6107619411) (lf 7674512145478718750734) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 140749300269104) (lf 974899) (lf 974899)) (lf 12080685176)))) (node (node (node (node (lf 1138823) (lf 963882479503720524) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907620) (lf 1135030265761759318) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262308438036) (lf 6493974567954688507918) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 958565) (lf 1044936275599786040) (lf 958565) (lf 958565))) (node (node (lf 1206973497100812292) (lf 138553901228134) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015777091763) (lf 1022425976594284558) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202699612375) (lf 828743701471100948) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 127558247841884) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145171) (lf 138553498894432) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026932878649892996) (lf 1022425978070679588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 1153040261929697302) (lf 62129454243941) (lf 62129454243941)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 138553901613158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 140752723837016) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 999913477223612448) (lf 8523751535) (lf 8523751535)) (lf 3449251))) (node (node (node (lf 1220741) (lf 126452897726542) (lf 1220741) (lf 1220741)) (node (lf 12819193999) (lf 8855473103149164445786) (lf 12819193999) (lf 12819193999)) (node (lf 135804653068487) (lf 1153012773601722382) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 118760007237720) (lf 17114783927) (lf 17114783927))) (node (node (lf 79174434898054) (lf 117659825176662) (lf 79174434898054) (lf 79174434898054)) (node (lf 9076653869361651925158) (lf 1022431474555158548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490649) (lf 140747421220884) (lf 141302345490649) (lf 141302345490649)) (lf 3162383)) (node (node (lf 5973155865) (lf 918834391621926966) (lf 5973155865) (lf 5973155865)) (node (lf 1035945575395639430) (lf 1022424879364341808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388489) (lf 1153022670011826202) (lf 132506789388489) (lf 132506789388489)) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 1135030263614275638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12322920480632667160590) (lf 666609716838957068) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992432) (lf 1153018272770555942) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 12081004549))) (node (node (node (lf 598057) (lf 117656804851798) (lf 598057) (lf 598057)) (node (lf 16174686381) (lf 1135033565236215908) (lf 16174686381) (lf 16174686381)) (node (lf 8120967257) (lf 1153029266276384782) (lf 8120967257) (lf 8120967257)) (node (lf 139105000128748) (lf 8560226106682844512324) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10805715085) (lf 112161729396812) (lf 10805715085) (lf 10805715085)) (node (lf 101716906541208) (lf 140752723296278) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 7674566193072293806102) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 14698111115) (lf 138552156782668) (lf 14698111115) (lf 14698111115)) (node (lf 14027399365) (lf 124808529952848) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164704931299370) (lf 140752387784730) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3490145)) (node (node (lf 3288670247) (lf 8412697194487219961932) (lf 3288670247) (lf 3288670247)) (node (lf 132505178579089) (lf 7969876222341210996748) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 104465416552496) (lf 141303419314385) (lf 141303419314385)) (lf 112162266718284))) (node (node (node (lf 7379454317793767374980) (lf 138553498591328) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973625493) (lf 1022413881831981068) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 855766402504769556) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099733975230) (lf 1044957172629045318) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14161207443) (lf 16912842830) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 1022418281220735008) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 122058542596118) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 157232310468622) (lf 1080983769416859738) (lf 157232310468622) (lf 157232310468622)) (node (lf 14698504387) (lf 1022435875957178438) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 891817190561988640) (lf 1941613) (lf 1941613)) (lf 3457387)) (node (node (lf 12416589993) (lf 9372026965513663807564) (lf 12416589993) (lf 12416589993)) (node (lf 14430134419) (lf 6124994650483552600078) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 972881985465417784) (lf 2056437) (lf 2056437)) (lf 139650057355269)))) (node (node (node (node (lf 1204363) (lf 1035940073541779532) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 1135033564296691798) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104419557713788950) (lf 7969714093854136991758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 138554908639412) (lf 936856487383924804) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11610988683) (lf 138554572333168) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 124809469083662) (lf 105015777091735) (lf 105015777091735)) (node (lf 139652943790294) (lf 140750240251924) (lf 139652943790294) (lf 139652943790294)) (lf 3178761)) (node (node (lf 963870386017198214) (lf 125355869274212) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 56630151012419) (lf 1044959919126413348) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755017) (lf 140752387751958) (lf 66527500755017) (lf 66527500755017)) (lf 3490127)) (node (node (lf 1315106069458231300) (lf 16912908408) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 130305886822541) (lf 127558584352872) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 8560262115688654241824) (lf 8523735119) (lf 8523735119)) (lf 3187075))) (node (node (node (lf 122887) (lf 9060679758) (lf 122887) (lf 122887)) (node (lf 855780697633505422) (lf 1144052858447970394) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9076798002144061571270) (lf 7305739393590442262542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 14899724380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473615) (lf 126455918198886) (lf 3288473615) (lf 3288473615)) (node (lf 9076653868811560468630) (lf 1022401787874983958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490593) (lf 6789095455934860443670) (lf 141302345490593) (lf 141302345490593)) (lf 3195157)) (node (node (lf 14563877015) (lf 1026920782679015478) (lf 14563877015) (lf 14563877015)) (node (lf 5973286983) (lf 1044959919931719728) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 104463940157466) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342681)) (node (node (lf 56628540137507) (lf 1135032462637563958) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535523155985) (lf 7231844329804901122060) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363561) (lf 1153030367398641702) (lf 141303419363561) (lf 141303419363561)) (lf 112161729380359))) (node (node (node (lf 1384583) (lf 1008926172358901850) (lf 1384583) (lf 1384583)) (node (lf 132503030833297) (lf 1144052859119059044) (lf 132503030833297) (lf 132503030833297)) (node (lf 123159866687688) (lf 999913476015652878) (lf 123159866687688) (lf 123159866687688)) (node (lf 25636626550) (lf 8560262135479863541828) (lf 25636626550) (lf 25636626550))) (node (node (lf 14027071633) (lf 1026932876770050124) (lf 14027071633) (lf 14027071633)) (node (lf 172626681348122) (lf 1022418280818081818) (lf 172626681348122) (lf 172626681348122)) (node (lf 1876069) (lf 1153009475603660822) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 10403094669) (lf 125356405981262) (lf 10403094669) (lf 10403094669)) (node (lf 15638077641) (lf 15235268700) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1153012774809681952) (lf 1941707) (lf 1941707)) (lf 3424613)) (node (node (lf 3825541157) (lf 1135030265090670668) (lf 3825541157) (lf 3825541157)) (node (lf 1008921229187940496) (lf 1153030365653811212) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445818464107210014928) (lf 999907980739133488) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 119858848112730))) (node (node (node (lf 1812062219) (lf 1080989263820882020) (lf 1812062219) (lf 1812062219)) (node (lf 828761849185206420) (lf 124803965747212) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126021967331868874) (lf 1153003977911222292) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304359002337) (lf 999917878491414608) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1220629) (lf 1080981569856733270) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1022425977802244128) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 999906879482658838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 270361) (lf 1035951071677956192) (lf 270361) (lf 270361)) (node (lf 44535388921925) (lf 140754334302278) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 122058542678048) (lf 16175177957) (lf 16175177957)) (lf 3441009)) (node (node (lf 352291) (lf 1008926169741606990) (lf 352291) (lf 352291)) (node (lf 6241853523) (lf 7305586271203111387150) (lf 6241853523) (lf 6241853523)) (node (lf 2023651) (lf 7969876246530466807864) (lf 2023651) (lf 2023651)) (lf 100064618463286))))) (node (node (node (node (node (lf 286731) (lf 1080963975187660854) (lf 286731) (lf 286731)) (node (lf 1400971) (lf 138553766740046) (lf 1400971) (lf 1400971)) (node (lf 7852499033) (lf 6493947546356924235790) (lf 7852499033) (lf 7852499033)) (node (lf 1859795) (lf 936849883737489464) (lf 1859795) (lf 1859795))) (node (node (lf 13624254603) (lf 138553767010404) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296204436) (lf 1022407284896333838) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321755) (lf 999887088138846228) (lf 6510321755) (lf 6510321755)) (node (lf 1157564759124345056) (lf 140752388227152) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1237015) (lf 1080983768879988826) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 138003608764448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 1153030366324899862) (lf 135805189808295) (lf 135805189808295)) (lf 3162439)) (node (node (lf 123156108083344) (lf 1035953270701211748) (lf 123156108083344) (lf 123156108083344)) (node (lf 51132727140365) (lf 140752723771472) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 999906880153747488) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 1597603) (lf 138552156414028) (lf 1597603) (lf 1597603)) (node (lf 11879637135) (lf 8412724223781565628506) (lf 11879637135) (lf 11879637135)) (node (lf 135804653084887) (lf 6789149494732342476814) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 972886383914582086) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758734477) (lf 139646903238776) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841239) (lf 1022401787740766228) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 1153029266679037972) (lf 53332287299617) (lf 53332287299617)) (lf 3326217)) (node (node (lf 3825410071) (lf 138553901547622) (lf 3825410071) (lf 3825410071)) (node (lf 118210990497987) (lf 124805710577702) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642281) (lf 7674566195271317061658) (lf 66528037642281) (lf 66528037642281)) (lf 3375445)) (node (node (lf 125906229436579) (lf 963870383869182006) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062962225558880396) (lf 140754334580840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958119) (lf 140752387833888) (lf 1958119) (lf 1958119)) (lf 3408255))) (node (node (node (lf 1237127) (lf 1026938369496236039) (lf 1237127) (lf 1237127)) (node (lf 1071961176328683662) (lf 8855473106447699329120) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9076798001593970114710) (lf 972881982646845454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 7674737355146901635140) (lf 2072827) (lf 2072827))) (node (node (lf 3288604689) (lf 918834391085056054) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289750265880) (lf 1022424877619511318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1153045214564909264) (lf 1153006177068728342) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211543)) (node (node (lf 14563942553) (lf 963882482523619404) (lf 14563942553) (lf 14563942553)) (node (lf 5973352521) (lf 972878681226281016) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 8560226083593100328986) (lf 893003) (lf 893003)) (lf 3490139)) (node (node (lf 12282290339) (lf 1144052856032051254) (lf 12282290339) (lf 12282290339)) (node (lf 101553901283135817486237712) (lf 855780695619272716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 140752387883046) (lf 132507191877809) (lf 132507191877809)) (lf 11543814264))) (node (node (node (lf 1646725) (lf 138553095938138) (lf 1646725) (lf 1646725)) (node (lf 12282405043) (lf 1144052859924365424) (lf 12282405043) (lf 12282405043)) (node (lf 123159866572952) (lf 1153040261392826382) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358887647) (lf 1153049061109858372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1812111379) (lf 1144026467081896012) (lf 1812111379) (lf 1812111379)) (node (lf 401441) (lf 124804905271322) (lf 401441) (lf 401441)) (node (lf 130307766132901) (lf 1153018271696814102) (lf 130307766132901) (lf 130307766132901)) (lf 3309873)) (node (node (lf 10335977612) (lf 139650057355342) (lf 10335977612) (lf 10335977612)) (node (lf 6107537483) (lf 1022431477776384068) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 999895885037305888) (lf 1958059) (lf 1958059)) (lf 3424615)) (node (node (lf 11342766245) (lf 1135032464113958988) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 140752387670028) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 1153035865627951152) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 126455917895782)))) (node (node (node (node (lf 1138821) (lf 138550680018998) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 16912416846) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262711205956) (lf 693632414114856974) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2007157) (lf 999917876880801848) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 1080990363466727526) (lf 11476885643) (lf 11476885643)) (node (lf 11437512781245968695318) (lf 1022418280012775438) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123710025195735) (lf 1153018271562596372) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195139) (lf 140751984623704) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 1026943871886327904) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 1022408385884373028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 1153035863883120662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391821)) (node (node (lf 11208532131) (lf 1144039661758300260) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 124809469689944) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 999907979665391648) (lf 15906480301) (lf 15906480301)) (lf 3375481))) (node (node (node (lf 303109) (lf 119855827861582) (lf 303109) (lf 303109)) (node (lf 16040468623) (lf 8486529214475047567450) (lf 16040468623) (lf 16040468623)) (node (lf 122609976631495) (lf 7674593210272011567118) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 114361960726608) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 100067639132214) (lf 5301723147) (lf 5301723147)) (node (lf 135802505322647) (lf 1022418280415428628) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401054597152) (lf 8560262109091584475156) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260685)) (node (node (lf 5972893717) (lf 16912842872) (lf 5972893717) (lf 5972893717)) (node (lf 1035937878814244998) (lf 828759095103651888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404901) (lf 855780696558796826) (lf 132506789404901) (lf 132506789404901)) (lf 3359063)) (node (node (lf 6641602578041397330052) (lf 8855419040162426601526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12322920481182758551622) (lf 1152999579327774732) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856913457) (lf 140750240383012) (lf 62129856913457) (lf 62129856913457)) (lf 3539327))) (node (node (node (lf 204817) (lf 1080981567239487574) (lf 204817) (lf 204817)) (node (lf 1369155862660448272) (lf 1144037459111116896) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8120901719) (lf 7674728318260832927758) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975724) (lf 7969930296323065118788) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805715087) (lf 1080963977670688822) (lf 10805715087) (lf 10805715087)) (node (lf 101717040857240) (lf 124804636835862) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214162190496) (lf 855771900197208086) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3408159)) (node (node (lf 6107127827) (lf 1035940076561678412) (lf 6107127827) (lf 6107127827)) (node (lf 14027399367) (lf 140752723574840) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 1153040262198132762) (lf 811083) (lf 811083)) (lf 3408225)) (node (node (lf 8486322021408760414342) (lf 8855401037858544992332) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132505178579145) (lf 828739303424589836) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 882809992380973104) (lf 141303419347153) (lf 141303419347153)) (lf 16912842759))) (node (node (node (lf 1384601) (lf 1080987064931844192) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 1022399588180606988) (lf 12282388627) (lf 12282388627)) (node (lf 1558296054712582170) (lf 1044957168870948878) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 140203773386943) (lf 1153040265150922822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161191059) (lf 125355869110350) (lf 14161191059) (lf 14161191059)) (node (lf 4765294659) (lf 1022407286104293408) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 936853186164686870) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522871)) (node (node (lf 2214780943) (lf 138552827871318) (lf 2214780943) (lf 2214780943)) (node (lf 13758980291) (lf 1044959921273897028) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 7674674284960909033504) (lf 2056363) (lf 2056363)) (lf 3309929)) (node (node (lf 11879653541) (lf 1135033563625603148) (lf 11879653541) (lf 11879653541)) (node (lf 6107586627) (lf 999880490666328078) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 140752387964976) (lf 811059) (lf 811059)) (lf 12080578567)))) (node (node (node (node (lf 1204359) (lf 1008918475777507404) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 8486529212276024311894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 6789122473134578204686) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 140749837140024) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797105876965343236) (lf 138553901244518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 1022431474152505358) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269373654) (lf 1153022669609173012) (lf 123160269373654) (lf 123160269373654)) (node (lf 3514795) (lf 17181687900) (lf 3514795) (lf 3514795))) (node (node (lf 819738705199775878) (lf 1144037462198173792) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1630279) (lf 1022435873675477028) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 122055857766422) (lf 66527500755045) (lf 66527500755045)) (lf 3359055)) (node (node (lf 1351717) (lf 131953475911792) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 15235530844) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 1153035864554209312) (lf 7584211023) (lf 7584211023)) (lf 3473785))) (node (node (node (lf 1351813) (lf 131950321729614) (lf 1351813) (lf 1351813)) (node (lf 12819161231) (lf 1135033564565127258) (lf 12819161231) (lf 12819161231)) (node (lf 122609976533143) (lf 855780695753490446) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 122060287754328) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 119858848432218) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1022435872601735188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179297) (lf 140752387735572) (lf 123710025179297) (lf 123710025179297)) (lf 3211535)) (node (node (lf 10268893333) (lf 100067638362166) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 1022425978875985968) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 891817190159335450) (lf 132506789388457) (lf 132506789388457)) (lf 3539287)) (node (node (lf 8412526040113757855876) (lf 9371954895824997842998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1712209) (lf 999880490532110348) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1153022670817132582) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 12081004677))) (node (node (node (lf 79791760605869320014184452) (lf 138552827486294) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686377) (lf 9371981942711529554020) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 999907978457432078) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089087) (lf 1153035866970128452) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 963882481986748492) (lf 11879456909) (lf 11879456909)) (node (lf 417835) (lf 1022405086678351898) (lf 417835) (lf 417835)) (node (lf 1892579) (lf 720658409925640214) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 119857170497674) (lf 1144026467618766924) (lf 119857170497674) (lf 119857170497674)) (node (lf 14564270277) (lf 118760007295064) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1153049058291286042) (lf 1958125) (lf 1958125)) (lf 3514795)) (node (node (lf 3825541159) (lf 8486484170782192386124) (lf 3825541159) (lf 3825541159)) (node (lf 132506252353737) (lf 999906878811570188) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 122058542809136) (lf 141303419314353) (lf 141303419314353)) (lf 112162266734668))) (node (node (node (lf 1138699) (lf 1144037459715145824) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 124807321583628) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610245066907) (lf 7231799298206673846292) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099197104318) (lf 140752388145222) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12013756563) (lf 139649520484430) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 124807321747488) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 140750240268310) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 157232310435854) (lf 119858848006234) (lf 157232310435854) (lf 157232310435854)) (node (lf 14698504331) (lf 124807858061382) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 936853186835775520) (lf 7584194661) (lf 7584194661)) (lf 3285391)) (node (node (lf 15637815465) (lf 138552156291148) (lf 15637815465) (lf 15637815465)) (node (lf 14698569923) (lf 6493929531958414721038) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 104465953423416) (lf 2007267) (lf 2007267)) (lf 139650057412734)))) (node (node (node (node (lf 1335435) (lf 1080976069815566412) (lf 1335435) (lf 1335435)) (node (lf 11879669927) (lf 1135039061854912598) (lf 11879669927) (lf 11879669927)) (node (lf 12618104419007622332438) (lf 720654011879129102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523817079) (lf 107764890959940) (lf 8523817079) (lf 8523817079))) (node (node (lf 13758472331) (lf 16912416773) (lf 13758472331) (lf 13758472331)) (node (lf 135802505339063) (lf 1044959917650018318) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843297) (lf 7305793440084505690132) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 963870385950048390) (lf 138553767329892) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630687948871) (lf 140752723410980) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 1153049058022850582) (lf 66527500754985) (lf 66527500754985)) (lf 3178833)) (node (node (lf 95119098552483) (lf 139650057355384) (lf 95119098552483) (lf 95119098552483)) (node (lf 1062963875027697860) (lf 17181687907) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194343) (lf 1153040262600785952) (lf 16175194343) (lf 16175194343)) (lf 3219847))) (node (node (node (lf 188423) (lf 16912523342) (lf 188423) (lf 188423)) (node (lf 1071961176731369638) (lf 8486529217773582450784) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8191327264458147414166) (lf 828740402936217614) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164312) (lf 127556100358236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957263) (lf 131953476337776) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 1022405086409916438) (lf 1515577) (lf 1515577)) (node (lf 141302345441489) (lf 855768601662275606) (lf 141302345441489) (lf 141302345441489)) (lf 3277077)) (node (node (lf 10805780629) (lf 1080963978207559734) (lf 10805780629) (lf 10805780629)) (node (lf 7047028807) (lf 140754334122032) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 122058542628890) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067)) (node (node (lf 10846928731713944436742) (lf 1035927977907241014) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 62128917192783) (lf 7674566187574735667212) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 999913477626265638) (lf 132507192074449) (lf 132507192074449)) (lf 11543830606))) (node (node (node (lf 1646727) (lf 1080983766262743130) (lf 1646727) (lf 1646727)) (node (lf 1080961228892078224) (lf 1135039062928654438) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1008925627905540248) (lf 8560226076996030562318) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25636626542) (lf 1153040265016705092) (lf 25636626542) (lf 25636626542))) (node (node (lf 14027202705) (lf 1035940076024807500) (lf 14027202705) (lf 14027202705)) (node (lf 17114325175) (lf 124807321698330) (lf 17114325175) (lf 17114325175)) (node (lf 57731139018789) (lf 6789149499130388987926) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 10805747853) (lf 126455917625422) (lf 10805747853) (lf 10805747853)) (node (lf 15638143177) (lf 127558584090728) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 855780696961450016) (lf 1941675) (lf 1941675)) (lf 3457381)) (node (node (lf 7046766629) (lf 9371954907919625748556) (lf 7046766629) (lf 7046766629)) (node (lf 1080978823225868432) (lf 1153035863212032012) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107210014896) (lf 1153030368069730352) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 123157383012448))) (node (node (node (lf 2885804043) (lf 1080989263955099748) (lf 2885804043) (lf 2885804043)) (node (lf 1098979476296319140) (lf 124809469067276) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967331868826) (lf 1153006176934510612) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358904033) (lf 1153040265822011472) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1243006692703223812) (lf 117659287879766) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 6778560579) (lf 1022431475360464928) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563847118798886) (lf 1153029266813255702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522881)) (node (node (lf 270353) (lf 1080987067951743072) (lf 270353) (lf 270353)) (node (lf 51132727140421) (lf 1022435876628267088) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 1044939577892864032) (lf 16980517101) (lf 16980517101)) (lf 3457393)) (node (node (lf 1417387) (lf 138553095569486) (lf 1417387) (lf 1417387)) (node (lf 5973368901) (lf 7674521152677973508110) (lf 5973368901) (lf 5973368901)) (node (lf 2023635) (lf 882806688208945208) (lf 2023635) (lf 2023635)) (lf 963870384741597238))))) (node (node (node (node (node (lf 548875) (lf 100064484589622) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 1144039658134208590) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241853461) (lf 6789095451536813932558) (lf 6241853461) (lf 6241853461)) (node (lf 1859763) (lf 999913478834225208) (lf 1859763) (lf 1859763))) (node (node (lf 10403045515) (lf 138553767026788) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 1022408384407977998) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 1153009475469443092) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304291786976) (lf 1153049061915164752) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 3691192343) (lf 119858311135322) (lf 3691192343) (lf 3691192343)) (node (lf 125907571876035) (lf 1044959918857977888) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 936831192039817238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975)) (node (node (lf 1335331) (lf 1080989266974998628) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 118753900331096) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 1153029267484344352) (lf 15906676909) (lf 15906676909)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 1144026464598868044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468647) (lf 8855446081551400173658) (lf 16040468647) (lf 16040468647)) (node (lf 122610110881943) (lf 855775198195269646) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 122059079794758) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046280383705464964) (lf 139647037456504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617327796375) (lf 1022405086275698708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401323098192) (lf 1153030366190682132) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178765)) (node (node (lf 5972893719) (lf 131952939040880) (lf 5972893719) (lf 5972893719)) (node (lf 127008023060679) (lf 1044959919260631078) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 720660608948895770) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597)) (node (node (lf 99517413531813) (lf 1135024766056054838) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062963875027648652) (lf 5903597691702104670220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2089199) (lf 1153049058693939232) (lf 2089199) (lf 2089199)) (lf 3441023))) (node (node (node (lf 1368199) (lf 1026938371845161046) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1135033564967780448) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 104463134851086) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 999907982081310788) (lf 2089211) (lf 2089211))) (node (node (lf 5436088337) (lf 981884785868357686) (lf 5436088337) (lf 5436088337)) (node (lf 101717107974313) (lf 1022425977131155478) (lf 101717107974313) (lf 101717107974313)) (node (lf 1013431976446263456) (lf 6051252714582900473878) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227927)) (node (node (lf 14564139161) (lf 981896881033134156) (lf 14564139161) (lf 14564139161)) (node (lf 7047094345) (lf 1022435875017654328) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 1153035864151556122) (lf 892971) (lf 892971)) (lf 3539291)) (node (node (lf 15503515811) (lf 138552155947084) (lf 15503515811) (lf 15503515811)) (node (lf 101553901350691461298454544) (lf 1153018271025725452) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419347177) (lf 855785096081768496) (lf 141303419347177) (lf 141303419347177)) (lf 11543830648))) (node (node (node (lf 1253521) (lf 1144034161180262490) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 139654889193592) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 122055320895502) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 999913479773749318) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812127763) (lf 117659287601230) (lf 1812127763) (lf 1812127763)) (node (lf 3825606689) (lf 122056126259226) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644037) (lf 7305739397988488773654) (lf 134705812644037) (lf 134705812644037)) (lf 3359031)) (node (node (lf 10738630796) (lf 1008923976355545174) (lf 10738630796) (lf 10738630796)) (node (lf 6107553867) (lf 1022435875822960708) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 1153018272367902752) (lf 1859787) (lf 1859787)) (lf 3457383)) (node (node (lf 11879653543) (lf 9371972922318135263308) (lf 11879653543) (lf 11879653543)) (node (lf 712787) (lf 5903624714399380570126) (lf 712787) (lf 712787)) (node (lf 958515) (lf 972874282710007856) (lf 958515) (lf 958515)) (lf 131953476018288)))) (node (node (node (node (lf 1204357) (lf 1144014369836744758) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 139654889193550) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262711205908) (lf 999883789201260558) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8121131109) (lf 1153040264211398712) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624369291) (lf 126452897874022) (lf 13624369291) (lf 13624369291)) (node (lf 11437512781245968597014) (lf 124807321600014) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 140202833862875) (lf 7231952420594004721684) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227907) (lf 140752388292696) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 1080987067414872160) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1026930679425286276) (lf 1022413883442593828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 972859989058846742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440973)) (node (node (lf 11476967587) (lf 1080990366486626406) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 1044959922616074328) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1153030366995988512) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 565253) (lf 123154362794062) (lf 565253) (lf 565253)) (node (lf 12819194023) (lf 8855464095949909688410) (lf 12819194023) (lf 12819194023)) (node (lf 122609976631447) (lf 7969741115451901263886) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 122059750883408) (lf 17114783975) (lf 17114783975))) (node (node (lf 9961593089371192508422) (lf 112162267037772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135801968320663) (lf 1022424877485293588) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944727638820388896) (lf 1153040261795479572) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293453)) (node (node (lf 3825475609) (lf 139649520484472) (lf 3825475609) (lf 3825475609)) (node (lf 8486466154191170060422) (lf 1022418282294476848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1153018271965249562) (lf 132506789404873) (lf 132506789404873)) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 1135026965079343158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920481182758551566) (lf 7231790286609372577804) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 1153035864822644772) (lf 62129454063665) (lf 62129454063665)) (lf 131950455947269))) (node (node (node (lf 598033) (lf 1080981567373705302) (lf 598033) (lf 598033)) (node (lf 11879686313) (lf 1144052858850623584) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 882783598464761870) (lf 5973401625) (lf 5973401625)) (node (lf 140754468946164) (lf 936856480807256132) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 11879456911) (lf 138550680322102) (lf 11879456911) (lf 11879456911)) (node (lf 833265998702641304) (lf 124809469149206) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 7231844335302459260950) (lf 827491) (lf 827491)) (lf 3490079)) (node (node (lf 745499) (lf 1080976072835465292) (lf 745499) (lf 745499)) (node (lf 14564270279) (lf 124807724646468) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 122056126201882) (lf 811051) (lf 811051)) (lf 3440993)) (node (node (lf 1384489) (lf 963882478497087564) (lf 1384489) (lf 1384489)) (node (lf 132506252353741) (lf 1153022669072302092) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347121) (lf 936853187909517360) (lf 141303419347121) (lf 141303419347121)) (lf 16912842887))) (node (node (node (lf 1646745) (lf 123154228772960) (lf 1646745) (lf 1646745)) (node (lf 101716973740197) (lf 1022405085738827788) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765561280206010400794) (lf 140752387686414) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445881521099734106334) (lf 122059078991942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10403111059) (lf 131952938975310) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 1022408385615937568) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 972881983183716374) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178809)) (node (node (lf 1812127759) (lf 1008926175378800730) (lf 1812127759) (lf 1812127759)) (node (lf 14698520779) (lf 140752723673156) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 999900283083882528) (lf 1663147) (lf 1663147)) (lf 3359083)) (node (node (lf 12416524453) (lf 1080976068808933452) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 1153002877996924942) (lf 14698602707) (lf 14698602707)) (node (lf 13651122103079349665842) (lf 1153049059767681072) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 16912908421)))) (node (node (node (node (lf 1335431) (lf 1026932874152804428) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 1026938370838528086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 855771899660337166) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 140752388030520) (lf 16980549813) (lf 16980549813))) (node (node (lf 1207006482449645572) (lf 1144040758250029158) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957911) (lf 1022435872199081998) (lf 101717107957911) (lf 101717107957911)) (node (lf 139653010940122) (lf 936853186030469140) (lf 139653010940122) (lf 139653010940122)) (node (lf 3547567) (lf 140753058463836) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 1035953270164340836) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 56630151028807) (lf 124805576359972) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 140747555438614) (lf 57731273498665) (lf 57731273498665)) (lf 3440975)) (node (node (lf 1315073083908046852) (lf 138554572701808) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912724033677) (lf 127558583386204) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 972865486616985632) (lf 8523735143) (lf 8523735143)) (lf 3506553))) (node (node (node (lf 1613957) (lf 131950455947342) (lf 1613957) (lf 1613957)) (node (lf 16040386703) (lf 1135039062123348058) (lf 16040386703) (lf 16040386703)) (node (lf 135804653068439) (lf 999895883829346318) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 1044953873557291096) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973581) (lf 123157383315552) (lf 1140973581) (lf 1140973581)) (node (lf 9076626847213796245654) (lf 124804502618132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345490641) (lf 1153049057888632852) (lf 141302345490641) (lf 141302345490641)) (lf 3244303)) (node (node (lf 10805780631) (lf 981884786405228598) (lf 10805780631) (lf 10805780631)) (node (lf 4899528773) (lf 1022435874480783408) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 936853186433122330) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227993)) (node (node (lf 1368103) (lf 8486529194683838267446) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 999881590043754508) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 140750240399398) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 12081004679))) (node (node (node (lf 1187975) (lf 138552827502678) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 1135039062794436708) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509769) (lf 1153030365788028942) (lf 123709622509769) (lf 123709622509769)) (node (lf 210015244697710) (lf 972885277826285636) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14026940557) (lf 981896880496263244) (lf 14026940557) (lf 14026940557)) (node (lf 417819) (lf 1022407285701640218) (lf 417819) (lf 417819)) (node (lf 1859779) (lf 999887088273063958) (lf 1859779) (lf 1859779)) (lf 3227941)) (node (node (lf 10805797013) (lf 117659824472142) (lf 10805797013) (lf 10805797013)) (node (lf 15638012101) (lf 124809066823768) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 6789149504627947126816) (lf 1941731) (lf 1941731)) (lf 3375461)) (node (node (lf 7046766631) (lf 981896877006602316) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353681) (lf 1153029266142167052) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 140750240481328) (lf 132506789224625) (lf 132506789224625)) (lf 12080701518))) (node (node (node (lf 1006739467) (lf 1035953267547095140) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 1022424876948422668) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610245001371) (lf 7674521155976508391444) (lf 122610245001371) (lf 122610245001371)) (node (lf 9408965512754617893054) (lf 1153049061244076102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161240211) (lf 1008923975818674262) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 138001461280800) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7674728322658879438870) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 157231907782670) (lf 138553096306778) (lf 157231907782670) (lf 157231907782670)) (node (lf 981896882577490058) (lf 124809469542470) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194637) (lf 972881983854805024) (lf 7584194637) (lf 7584194637)) (lf 3375473)) (node (node (lf 15637881001) (lf 1144052857508446284) (lf 15637881001) (lf 15637881001)) (node (lf 14698569875) (lf 6789077437138304417806) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 140750240546872) (lf 2007251) (lf 2007251)) (lf 139650057355271)))) (node (node (node (node (lf 1597579) (lf 112159246712908) (lf 1597579) (lf 1597579)) (node (lf 12819243179) (lf 138552827379798) (lf 12819243179) (lf 12819243179)) (node (lf 122610110882003) (lf 999887087736193038) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 122058945577028) (lf 8121147495) (lf 8121147495))) (node (node (lf 11611021453) (lf 16912523384) (lf 11611021453) (lf 11611021453)) (node (lf 101717107859607) (lf 140752723230734) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555800657) (lf 7969876226739257507860) (lf 53332555800657) (lf 53332555800657)) (lf 3227913)) (node (node (lf 1253401) (lf 1144039661221429348) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 1022413883576811558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 6493974574551758274586) (lf 66528037642341) (lf 66528037642341)) (lf 3211601)) (node (node (lf 99517145063587) (lf 139654889635966) (lf 99517145063587) (lf 99517145063587)) (node (lf 936861435992506508) (lf 17181728990) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114734831) (lf 122056528855072) (lf 17114734831) (lf 17114734831)) (lf 3416479))) (node (node (node (lf 319495) (lf 16912539726) (lf 319495) (lf 319495)) (node (lf 1071953479747289230) (lf 8855464099248444571744) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076798002144061571222) (lf 999900281875922958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164280) (lf 17181425756) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214731789) (lf 12081004664) (lf 2214731789) (lf 2214731789)) (node (lf 8120639543) (lf 1022408384944848918) (lf 8120639543) (lf 8120639543)) (node (lf 123709622460577) (lf 7674539171474529533974) (lf 123709622460577) (lf 123709622460577)) (lf 3293461)) (node (node (lf 12416393365) (lf 138550680387638) (lf 12416393365) (lf 12416393365)) (node (lf 5436416069) (lf 104465953480760) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 140750240301082) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391835)) (node (node (lf 10847144912192706764806) (lf 1135033562149208118) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192781) (lf 720652912367501324) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 1153035864956862502) (lf 132507192074417) (lf 132507192074417)) (lf 123156846141536))) (node (node (node (lf 1187973) (lf 1080983766396960858) (lf 1187973) (lf 1187973)) (node (lf 450611) (lf 138553901121638) (lf 450611) (lf 450611)) (node (lf 123159866687640) (lf 1153035863346249742) (lf 123159866687640) (lf 123159866687640)) (node (lf 210015244697710) (lf 122058944774212) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 7674638256168252850316) (lf 1080976072298594380) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17047216310) (lf 1022424877887946778) (lf 17047216310) (lf 17047216310)) (node (lf 107598678076773038304280644) (lf 7674593214670058078230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211559)) (node (node (lf 87971266199692) (lf 131953475846222) (lf 87971266199692) (lf 87971266199692)) (node (lf 8560262142083443769540) (lf 17181425763) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958115) (lf 7674638256163890004000) (lf 1958115) (lf 1958115)) (lf 3506533)) (node (node (lf 3825606697) (lf 8486529206778466173004) (lf 3825606697) (lf 3825606697)) (node (lf 1080987069898653840) (lf 972854491500707852) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8892402629997261095088) (lf 7969930285327948841008) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 125356406251620))) (node (node (node (lf 9597722763) (lf 125353252028516) (lf 9597722763) (lf 9597722763)) (node (lf 1098979476296319124) (lf 1022398488803180558) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126021967331803290) (lf 855771900062990356) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224686305) (lf 122059750080592) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12147925139) (lf 138552827805782) (lf 12147925139) (lf 12147925139)) (node (lf 5167980613) (lf 1022435873407041568) (lf 5167980613) (lf 5167980613)) (node (lf 108203214782563297027211302) (lf 7674737329858134196246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567)) (node (node (lf 794657) (lf 123157382889568) (lf 794657) (lf 794657)) (node (lf 59928820162629) (lf 124808529150032) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177933) (lf 140750240350240) (lf 16175177933) (lf 16175177933)) (lf 3482023)) (node (node (lf 11611234467) (lf 1026943867054456910) (lf 11611234467) (lf 11611234467)) (node (lf 5973368853) (lf 675618015605342222) (lf 5973368853) (lf 5973368853)) (node (lf 2023603) (lf 1153029269094957112) (lf 2023603) (lf 2023603)) (lf 963870384875814966))))))
set_option maxRecDepth 524288 in
private def p29291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c7bd4f3b80863cea7bcc4d51ef13d5e0248f569eb707f47ad4f218c8e3c82797c6471e5d3cb63238f2c9dcb01147724eed80663bb2774c0491dd13c760228f1c9e0b19147824fa78b363c1a773c6491dcd3b5e0f28ed69db307ac76c41cd808e0732197c049065d0cce0248332865b0124196432b80920caa198c04906613a760248e9c8ce7191c33946718c8e19c233ac6470ce919be323866e8cef191c33b4e9b8c8e3a6a0d7c035035d11fe324847e88fb192423e44838c92120a23dc64908f5120632484808c9f1914327419389b2064a17cc4d705f1143e26a850e822f011408b4119808a046208ec0450239046e022811a8167010c05940a78062029a081c03302050456022811489df134c27744f389a613ca286c4d50a19142e26a850a8a131354284450789aa141a0d6c035035906d601a81b4836300d40d841b3806a06ca186c03706190c2e01b830a862300dc188430f806e0c3a189c037062513c626984f089eb134c27a46538c8a194a328c6450ca1192e322864a9f1f010c7c74d73806a35ca7c1c5811f053cfe3248f3e9f4b05fc6bf468b8d16002a7d1c2e71b4d3e860b58c389f3f022c2b84f9d80aa03f435d869c9f3731c40b58d549f330afc4df4f97865e135c17b860a87e30fc41f980269f2b008c00d83769f27059c0b08081014d3e462cb84fc9f1f03447c54f8d85ea0cb27c5c08b0165087610f821d0565320e0218047047d3206024843c97cf320c5f383ab190135ce02d80170361349e6b98c17075635d266ac045008e0aea60ecd2719aa05bc60e4f899d421d5a7c3c4b503091c663bf87189f0b00cc01881669f0700c401a825303fa08527c0c3451ee51bd637a85ee9eff07445934f739ee601527bec0551ee602627bdc59f0ce13de62ce85089d5f122c757473d8e7a1e8c3a584a68ecb3bc41c447178eca1e4c38b4f7782fe36923aec77f0eb93dd62cb84fa8d3f1e2c34f80549ebf3d7c02a4f6180aa3d840cb46c38f361b0a5bdc14316f51e163cf87850bdd1aee3ce86ba9ee71aa434e4f719ee2121424489da9ee328a424589d89edf0f5c0394f6d84be24fa375c7930dd51e1e3c987870bdd1cde3c587368d671e6c35947318c56106439884fa9ed712244fb4f698e3e1aa63ce86a8974b05145bdc0d900e52cae5d28b2b09f22dea7b3c7cf03561fc27b2c09f042d3d8e17d840c9ec31b5434e4f5f8d3e1e2c39046d78f161b5a7aec14700e53d6e1298f598b4209027abc3ef05ee0caa7aac2bb056603bc09c81169e87192423f847d0ac63d0a7a9cf3f090215c41fb83f504023d460ff80269e9f036c0c2806f07c11be612f814f1d5a11ac37c86ff0e8d3d36323862f0b4619c27a5c4ab0d271a4c39e42918c5a0a420fdc1fb032d3d2606c81848e5f1e4c3974f479336162c45f471b8eaa1c6a7a2c6ff0df11d9e3bf87668f431e8c3d086569e8717f433b4f41829e11b234cc73d02fe1a643a584aa8e1b1c343cf874c8e2b1e8c38a4efb89a23bea79fc5670c0a1202148c10d05213cf618e84fa9e77033c0594f3983e60b4a79bc43505753cd61ab80728d431a8402a4f3387d6106a798c5030a791dce2bf85da8aa71dcc2a94f2f8b3e19ba77acef50c9d3cb6318866e9e570ee42da4f1b9e361cba794c58d014a085a793c7a30e793c960bf84aa9e47166c32e4f218b3e19d278fc10d19e51d4e314865a8d2b1a543a94f1d81de047222fc4490835116e22d806f08bd110e31c82ba887b110c2fe843c9e371e4c3d34f198c4a165c32c44ff89a213fa78bc6790ce13c5616e86708edf1a643b785529e27094c10947458d2a1d12788c79f0e7d3c3e1ba8373004d3c361b8836d004d3c2e32b83df87be1cfa77ecefd0f4d3c2626b84d9004d3c1e31386568e231dfc3884f058b121942781cea10eed3c061f4848908d13bfe2c986589dfb1e4c3b24efb863a13fa398c7670efe1cc277cc0a504313bde09d81149deb17dc23d4ef387ce10622b0c5630ac211ea778c73d0f461c2a777c14705a53bb607481028d431dd43504eeb84da182c07982b49dd30bbc1964285806a07940c681b084f709ec2fc82849dcf0fbc23e4ee5822a18e408b4ee384ca0ad274fc6371d3d3b861a683dc9dbf17fc304843a9dbb12ec25c85e0884b107c212860a9db700cc09f80729db3140c1a884329daf06340d74ed380923b4a76ac1e703ca084a769c2f506553b160fe8ec48867011c2194ed1808e07a40394ecf8b4e0b7a766c4770ae13b2e0fe858d1d930dbc2b84433839a0094197442d886610b43054ec7869a0f82762c5a5047d3b0e6d385af1b293b060ab82828dab1e7436a4ebd83ca3af275fc14303093af6023818d03991c163cd87049d771324262818103063ae61e580728c9b19142c186150c99197e314865e9d6f0d6c03946f58f0e1e4c37a4eb580ce1172759c3e708921062753c25f0c520b6c75386588d271e8c3a543df8d261e921ecc3d900d60f7a758c3b709553abe22484a689db134c27646fd8c920dbc24046978d2e1bf2756c14f05b53aae750874a9d5304340b84ea78f4a1bce3cf86f29d4b0edc2534ea394ba12744c786170c8a1a1c327477186ae14fa166c5530f4a1e7c3b842cb859a01b41654ea18f461e8274fc4d50b4a072c2874e9d85ea0cca74dc6330ced14e6033806d04b914de29b80710a71) (ReplayFast.packedGroup 6 0x1274869c5a91e9d43462d78e98a19f01c403483e0a19b0cf434f50cb850e043483d8d12a19318dc2d281cb0a11431e2ad856f042543162c582b98c2e194a158c2b90bfe0ac2856c1f720c91b6e09680e3082e043a065c0cb21591b1e363810e8d7f03d430546af89d206c2001c051009e014c0cb86db0d7e1abc07e80030125430e15182970c154306153860aa17f1b6c35750bd89d60c3a85dc089016542e603b80aea16f01fc06580b2a16b181c2fd82b6a16707b40d850b184fe0a0c0f781aea15f036475f4f35806e3cd2856c07f014d42ae1f7843ea1531d2431f47338e661e5a853c62108a21062852c6230c42269a851c6a30f193226015802f005a32220dfc1d3037d42861a28b82a13f2bf4564816d1529427609f8282a1372dcc59184f9171d426636d869ca12f0a6c08d452b8d3a1b94295509580d2019c169509382720b426b1cd631bce12946f0509187e210fa847c06f05a12dee1a58b7aa11b1d243d3508b8312065a844c20b035d421e187839ca10b00dc01883a0a1073ea451f508182fe197475584aaa0ff18b408681750756107283ec3e70d4541ee09b811aa0db03f435d86c4982f05bc60b445f889241b422f507987ce410a83bc57920a51ab607e80930d5a1af283ac365071941ce30e865aa0e31df4466506f81de045a836c4a90e5a1d2a835c10d051941a62c5864aa0bf1d1c3a28f450f56417a833c19509c141961ae8540a0c7154416d5061829e413282fc65d0cb6152c2f582daa0bb185c325477d8c66169c3be505b83fa085a82cc1fd0481415e30c860aa0ab07f42b850538606138a828c1ab0505257e4a783b712bd413e15f8640a09b0fa42354fd38c323f4a825c58520931864276504780fe009a822c59b0cbd410e0869041889a106a81fc44d081940f6086831d083940ee09a8114a07306ac27750378c6a142281ac25f029e0b6c2a88f40a0671d24320503182d233ba148c25f052140be038806d08c93fd67fa841a88bf0f9c22f4f33821a3cca816c56f042d40ae086862d1e653fde09d811a919b27044668ff70ca540a60a28465204f01ac0c2502582860b42811c6950f2d408603383e2a03f3a84791501d9a2205b4631501b826e04527f4c3e71fd140660d5858709e9405e1b79004a02b162c32950138b12194a7afc65b1d5612a21e2cf5f07894046048838ca01f0684109500d85be3902801d0030f39402e1b7847aa0130bcc18550078c5e168c33750058b1a02941d150038e8a1eac32d4f1b9e36106a37fc6ff0e411ca618a84188e4b0c0c2bc861307ce103439487250eba1cb426f84192003144418a8506919b162c4664fff8b4a141a7fec2ef06553fee0b68c6a9ff315e4224861307ce122c181840d07121c443944ff78c2e24f27fac7330bdd3fce30783eb089a3dd27f8c5a30c5e143c28381eb0a813fbe0c184cc9fdb05a467a40b1840a02c41204feb9b2a363c1d58c208df71bec02a4fe9889a10627f3c7890c7a1d563aa878c9fcb36746c7841719b53f8e3a285ee9f97160c7e54f7586063dd27f0c13902293f7e0a384648ed3183c28a863e8ec70d9c1f587630ed23c4438d873308e20ecc0b7841c9fbb1a7436e81bc9fb7051c2304fd98482090c10181cc9faf106439787409ab3356427c8d9a9fab145478ac5791e293dd62448f750f393f4e0d5827c9fa31e94788879c9f9f33d420b8e389f9b043c36186909f9718542764fc986ce0fa47e3c14f08e13f160438f3a9f87021c0594fc18b4e3cb27dfc4871f653ef62d386749f771a4c2544fb989be1cae206872b0ebd3ede2298485094d3ed62c4864a9f670d942344fb18ac619ba7d7cf911e4e1d2c7d6c17f09513eae0fa853a9f230fa47bec36708d13dd620687270e813d5607781149ea71844229863c88db0d942364f3d891a3c5e1f7847a9e2b0c0c26f4f0188a218f277cc72f08313bd66e184f91cd92dee177832e8f471a2c348479f889a18f23cec3651e011e6e0148f7c8f2719247a9479183de0b3a398c4d10e611e2e66a8f548f1318ac79e47838c923bd23bfc4d11f211df63238f148eeb13447ba476d83e62dea0fdc02d03f51dae2c68ef88ec3191c78b44df899e137a07ec02b01f913ee26884fa833300b40cc4197805a065a182c02f0609025e0148096812700a404940958052025204cc0290131043e01e810e815f00ec05741bd807e06f20cdc02d033506fe01f81be86430104190432380820c8a18fc041063d13f626884fc8eb31e7c3ac46a38f461a8a3aac7a30ec11cb63d1872c8dcf1e8c37346cb8f461b2a005c77500151b663ba86d88d5b1dd435647078eea1daa347c78b0d1d1c063c587008d8f1e2c36346ff8f161c1a376c6ff0dd91b4637f86d08e671d54399472b8eaa1caa389c7550e251b3e3aa86ce8aa71dfc2a9475b8efe1df23a4c7930f211c9e3c987268e071e4c3ad46fb8df61c0a39dc6fb0e751c8e37d87228e131bec38446e58e921db2370c7490dc91b763a486e08db71d2436d468d8f3a1a32345c79b0d151a963cd86dc8bdf1e242f746a38f0617ba02ac6a500a91a7635180548d371a7402a46918d360152005c69100151a3e347800a8d1b1a340054fa9860615e4309838d012208640ca84e28e7f1e943cf873f08e1138626784e089c7133c2714f8d80923e327c5c0431f153bde0228ef69ef7)) (q (ReplayFast.packedGroup 6 0x8b67b58a3a844308841168570812f025c85f908a81cb039407e44e989d20a128ddc13b084e045a8dcc03f1fb946de0368071061e008c08151b5885e03cc08b51b381de3bda75ac06b1d6906660e88189033146c60fb81ef09dd46be1f083db235b15fc1d24ffd86963ff28d5c27705a53ade06e8eb6a353185c30a81b095572aac27c8ab0a34f105c56851a59daa088c15a81cc965f0b8c1728b2e96830b8c5a051a3810e3c228cfc569233d1cf61f4873ca34302e454a519f8432461410b519d8b5e2bf28cdc6b90e0a0c828ccc58b232f17d4329519580ba0164232519384522a428c8c147231f0d6423251818eb61d0a4f7c4d523020c0c4f789eb8a2627aa8c0c51f0a2a0c0c4f4517d81f23c227bfd17d16da0cfc5c14b1ba3023dfc58d518d8baa14da8c5c13102522ad28c4c29f0399461e01a80310431461626984d92165460e0a08464a13b0b2c84e82d0a30307740eb8b0ca13342640cd517f805e00b4588517d868e0d0c5b24b3b83123d82593c02b005e2aba51fc273147d2c7e58f8b3b03a62c9a58fc1e103ae2c7a8bdcab1082e2a8a8bcc06f00e20b4a87fc57521fd45de4c889890a2626524c7c9870a2a263a8bac3390d35291615f8938947f134c26c8ed8947b28fc51e851f148928fe28a8519147d45ce26e8af8a2e317ec30284d509ae0cb42204b4d97462e4c31d8b4ca2df0d7429e516d8cd21a1a849d16b1602424c57f516ba2d612942518b88a2d72dfc2508b7ca2d3134c26c81f103613ee62bc83031f71459e12d85e0a2cb134c26b830ea2c71b9434e50f784b207dc2ee50c185122af2849c49f15f92a860198aa0a0730d4c1874f31850a08f2775c0d707b53b660f781b0959f2ddc5c68417159d2dee12985dc954303ac0408f08910319e4797484586b6175c3f6c0dd07c11aee30a865289e7054c0a8802689cf164c21cc61d0cb10bde30c9038823300f408c8c02854f15542ae8240823300fc619804118ae0a9c08c829f188210e430c82f718ca13cc1a8834b18e2139c62944f38c3200fc619804118ae141462987ed18e2139e35d8c23081209e45f744398082315c21c82f718c910e67768bef0082315c2048c5306960a9c0208c5709ce141208cc2a70082315c08c842918ca10e44228c530a0a1864273c4e709e631c2422c84517de010462b81190852102463248458872010462b811908523194153803f18663bb413c82770c32308c620850518a61aec63887ed83d63cc235dc63b09ba2202282c2ef061d10e60208c57023210a4632834b18a6100c63541198082315c21c8c650a0a01bc1a5811918a603a42048bee8a0b10e4632804118ae00fc6198ed918e20474153802301d22fbc2798619061e102462944f3807e30cc87b8c410c761fb221cc04118ae04ec15742a78082315c15382f7827610a4157c34f08c10a9e17b8c21026e00fc619804118ae2a8454f82a7055e141487d8114855f00fc619804118ae2a8454f901b0046008407881cd086201c419742a785ee308409b803f1866010462b8aa1153e0aa415782a7053e3bac218811685ef00fc619804118ae2a8454f84f308620bdc21c82a9189510e60208c57153e13cc550803f1866141487d811d086310c421c860a89e700fc61984f3054e1aec8498c408d770b9c61c8223189513ce0f381e918720b9c62044338d7603f217bcc65007e30cc0208c5715422a7c5bd8c5305ee3af476c8c2309e631c426e8845089a220217bc2f705520abc14f8eeb022d0bde037806d065e10cc17b82af218145860f481cc9ddb04d477650a787d6429a8afc585061213d28aec58d0431443e307910e87a715fc1e980d3074517162e885c50ae1456e1b7847ea2b30fac23850338ea60afc2f2d0330f4d178e2f285550bc5455e2bf83cf0bb51e262688788a2ab04dc08b473d8e7a3df28a9c6931f6d45462498676a29f44dc2d8514d869a0cc27f3c59509a214647f3514b8272046a8a4c3ef0875451e1b183aca28b147c31e51438f4e1d2431e5141891a3b9a89fd10d09c144f6246900aa277443431e51398c7a1d5427d51378e921dea89ac6350a0d44ce1c483b50bb544c6296859d0bb544be2cf8f2ca25b423432c512b8eba1d0a1c6c38d22531c4c3af5127891e19ba892c1f10369448e1ab8312a2430c747d387a9223f1c641d6511d85f60e2288dc31d0e6144663238633222f099430550ff8b26187428f90ff0cb144562ff827ca20344043d45113891a10ea3bcc1ab0b0e084a3acc7590ef142a685487a6a223147c270910d0c7d443e28f84dea21b1d643c750678eba419a885c1452213036c0c2510784d203fc13f51058436085c0d08201004d440e28984dea2031d6c2d94f039e06195a81cc587207143fe78185b09d473a8c52250fd9226121448450fb81e603c430550f98b4a08f21d3c3a70ab60e7a87bc13903d20a7c16750f58052030c34850f38aba15bc1d145bd8b9216f42b850f184e6040a877c61909e943b61a88503065943ae2d186768dc31a74370824ca1ab43547bb50e9894a3a3a847c071211d439e0bf8d9c9deb3bd474850e580e201b422e46758b4e08a433a50e3828a061286acfc1093a4354813c145204e435a86ad0d51d0a3a3c24f8e94a1c30d4419850df8aaa158c1d150dd88a6112447e50db8b1a415286cc06f0309435e0a28462a1ab) (ReplayFast.packedGroup 6 0x8c0aa52e582da0ba2971d00509864b42828c61920a138160e392dc979b38141c08bcc9d9315fc76452bfa57e1902970cf8b047d4b7e2449110a5bb18d47bc52db81aa029a96cc44d14454b5e52d859d0a2a298296ac1a1043147fe07791fea5a7324c203840b1bf549164fa82bf134132469228d6e991f323c2018c90a48b491467452d1814a059a967c997133625b44b18fe713254b361f4836708e13cae2ca8f2aa59724a44968909255e2472964c06900ce0b42963c99b057e24fa962c92d057e233a961ca632573295c28a8a5c8737147c52f439387260e6c2b851118c260c0c95c846c9b8f15d48884d699b8e0b946b452c18c46428c78752bf851a1b9c3c652bd8aea147c95d910ea55f122495752bb8eb216ca95cd12b09c50bc61788570a56f155495ac56307394ace1788310a56307cc16852af8c2615d428f83e906060d9426f912b08dd4ab60b380d51f254aae0d28026a23b447427652a985e20c2a953c621089a1902952d29513394a8e0a0810294ab147c52a52a180920ca4013529f80e2118294eca591fce286294dc51314c14a6609d8116a1f3072c87c4eb99d7211ea52ac51914a944962d281c7032644942845297811e02041d14c939c16324c2048dfca52b0afc4a0529381ba0972948c23d1e76091276fcedf1dee1112947c01f01651d5630f85910a3213f43aa863ea51b0e9c1d180371e194a2e09c82d2a5131e2c0db9289146e298c5058a1d0c3e4a1e2cc9286a513164494486110a32187c27e87670f2a18f422688fea51328e45068a1f0c564a1e18e876309fd0fe600f83f8a50b0fa43c252839ea224fa7f3c6111fcd419e28f860f0aea440427382470f52419c109528183ee0d442a0527f8b02178288ac5f1222949f62c085df096e49ee934900f83fe403a93cc265034249b293bc1cb24a60aec159802324eb04e408b52738a220af431f527189223f02937c48f24b149b610181c5032549ae8648e9f06a23b4e7ab8ed309013c3e28f8f5084d318241348f0f0905496693481ff04ce06840c982dd04460704863925908f617dc84e5269a4ca13cc23e847f07ee499e1ba8026a4cb0fd41b9847aa4c70dbc052858d07493d463118f50a4c300d4031803300c20b4413d525fa13a09f292ec1a103253ae6302857087a30f4475c525b86e60dd4279802701fe058292cd2590c1211ea92cc47f08f617dc1fa827d034213ca92bd1010c3a0b8428f90a9a152139a880c5930aea139c28f9100a4ab07f42c08570a4a73a7c8ed90c8a27b0fbc89e50b38b1a45748598216a4a3194432785550be219c23c1c48f0ca2156c3c14f6f87aa3dba924c56b2491025e0e88096810b04fc04250338c3a40ca821c62d20853e5e0248f96a243166c89050798c5a41e27bac6131ee949062be9240a49f04ac072505789a6415a8d5c13f235543de2c090f68ed3187c3b4524d86aa118235dc5850d7548d606a9234a45307c491446af83e21aba8e4c1452391473609a91cca37f12c48df508b83a2422a887c575221d467e2ab919ea1e304fc87847898b321e22898c57b226142e605b90b8a11307b484450978272425a3bfc6250efd1dd631287748ec3167c3b0411980760462282c34b0a09492e1aa9164a1d718bc87550198c324062774c34b1dd13b5e01a8ed6859b13441668f18a4931afc0478154a48f1bb434b828d05d249160b68c3ea43f09a490f4f51857e18fa3c9c0a509a60dbc3c983a50ae205440a983091ea1490e129905aa48319e4328515f8c3206ac3b5915f040207fc013826901fe0a0a91fd1d90a0d48f631b850ea4770d742324f379d3e072c79b4f5d83e63d7291cc5a50a1548de186801f014d48d60f6820b04b948ce3c286e9051548c61ac8460a45f00f4093869ea09306b482481aea45b01c403585a104b9001e00380ae846f081411b8f9ea45703447e1522989d606c2913c5810bbd48967f88536a44715542b28212a3ef035c8fb4eb783ea3ada910c08f011a15c290fc267004d487601281aea4370724284521986c60e2290bc34d0659090e32385a70cde17ec2b8423b8486159411d52158b061aea909c47f09020fbc24c521198c6105c62a439f873e0e8c2c28504a41f1d7427151038aea440a906c0cd1f85482e8da906f090148261f7849308f53f9e315844d1fcd481e6318e7b075639aa902c59d0a0d480e7508fa68e630c7428a8730a40310d408b51ff82720a6c08a47398d421ce422a51fd8d5247528fdc57b09dd47e6011832aa3ef0e5c05346bf81ee1afa8fac38523e301dc8f851f380da01a40c251f1816e02528f7c34f00e547b625c8184a3d716a41ec51e986f20c2a7b9c07901863dcc8eb51e7803602ca85fc0d10165086e1ae90be842308442ae821aa17f051485f51e5828e0b428f1c357061d478606680b2a3bf051c8eec35d08c1476e1a8832aa0af099482b51d985de0d2c18551d781860e0404a51d580f202528e9d0fb022d474615282ad0c15473e1a7832aa39b03a408b4293853a0a4c30551cb8c6619ca8e4c359097e118a866c0412199471e007801500e50036006801300e509d613a826f0c154716033806b08c9470e0fb853c810b040c13882770c15020e04180850ae1470621391bca37f0d6409d842708b942f61ab90bca2cf16048b351bd827641ba85fc03101a601ca7b5c2f30621))) (q (q (ReplayFast.packedGroup 6 0x4b1c7b6893f0c461e2c237897702a6123c9348ae70f323cec9234ae7927e188c2d386110c824a0c22685110a3225b44c98631038e14223c5c3e90ec64b344b147638e821d1c3c38f450a9f153c16d42d58cf60b542f7c14b029e11be4bb848f1dce11f4960896d07ee0b2c96385ef127d0b5633e867b03fa169c641899705aa0b7496090f909224b3a16ac7ef0c220b2c9638f6d127e0b544bb848f24d211bc4c5921b0bda254c1f2900a85ab188c30883e91e52254c16a846d165a3f8a39cc355061517be08e810d19d111be2c381a3042511b6244846c878319ec1e0892d0cfa19ec979867d0cf624a433d846f119e19ec57392bf227a3c7a0c9c223032511be97892cb2602123c93243c1a02219f433d824f0bde298c44f88a303fa169c323852114b20f0416e863304ca4b04248848f141a287c93b8a390b2a297c3158513063a1d8c3c443c18c8e169c0fe88a3113e148452c89c308de097c51c814f078114868af92ea87832274450889f114612743098575078227d405290910ed628341e88195259a0e9c3a182fb241d11be2d3848f24de49a433b8267034217c464943c1860615d430984cf07d212241b2846f0e861d043ae87110e4e1e1c26f8389081a104c3168521068e0f0409687388bdf17bc8084755891e49a22f7c1fd0b4e19f433d86470bde0b7431982652582335425d84b309223e1493b8c91231a37c43aa81b725221e2c04d81629be3287452e8a57089a35f628a8e369923457c97747558c224634710851f1afa38dc171844d0eaa286a2f7c5ef029632422f7c1fd0b4e19f433d86471d7217bc6f88f43113622649374eb98b1a02943b5918702c605940d581a1098603fc80283a706da3c3402e830e9be318440fe85a70c8e4bac2f7848f1e8611f41f2926124de20342f6888699231844127867d0cf6324444d8899119a097c15f86231be242448af8a0b07a2295c80284cf06de28dc1f48fe3259937c644c889b03fa169c32389f125d617bc52b848f02a64994934926f060619dc90f8311034217c484e8df0992307f412785a7048e191c648858d1f32123c1b78eb89f3302940fe858d230e424494b876b034206ac0ca85a71f32055494880eb1d7a4b4425d90eaa123060408092d09f33198c33480a50c2219ec94b81550046005407780eb07a24b441d384c105f614148f190910a0e429471092bd1b8e16447cc4e2194a64a745024c9183fa093c2d3867d0cf6191c97585ef091e054c93283111c42324487586770be217fc9488ebd1927427488a4c9182a2123c1148c9100c201649374c91a562045464884c102ae323e9698c8f1925388632385a703fa4bac247926506220afc922880d1c4145762c6856521be45748c39288a52f1634009808d252e4574944c1a707a149760ff925c9e87123c7a15011a51240422f7c5ef25d7134c2c3901905e24bb2808c67b202224b433e867b25d64bce16e863304ca4b042489277125223fc4798fe712494bae33d92f1119e2b9e311825f25d6184448492bf07d2053c24888f3259a2b9c7f152f1a596450495f52cb9212053c97f42d5829e0b52808c5a70cfa19ec0fe8c8325e24bec3bc92f3259617bc51c814f202117be97a89c1135e053c2f752f58c22097c31192f5146e27c452b83e9029e122423684cf1fc54bd62f7814f13b2486c51852cb8b4e0b74960905909764b1685b8162a51319ec97a92cb2512123c89e92c1125a4afe852861111fe233c962844d021a097c95f5289a5ea19ec49692f50cfa19ec49492cb25ea3c7a1cfc3a706960e7a78fc6110cfa19ec48483e91e3e233c16e863304ca4b0424892772512249278fc5a70c8e0a1c2f6891d09a618642c292f90cc218c43318f1d1e3e23fa965d2f50cfa19ec965892d091e4b049328929260318440a987cf0f96238c46792c509e6487c90d8203123a06940c981b7038e1d5449252cba5ea19ec496867b0cfa4bd449492cb25ea052c33d930112124bfe97f88cea60319f433d82dd0c66099496084b30922374493b9289089a286a97fc3e90c22097c31188e325fb122423692f78e821d1c3c38f4525f94b2e0a5864711c6242496584d30c320b5497b88ce85ab15dc31182d4a5f3492435f8571040a055297bc6332582415c35f849107f30fe40aa52f5829619f433d81fd1e521de497d92f925ee404430885ef13e2295c51b88cd091211b426783e904be188c7f145ef8bde2764518921b135d17be30883e925ea1224957846d13761d1c3a2825f0c463d142f792fd8a9e3ab2808ca6313ea296451c92e909120d9423683032022444297dc0350062084297cc48f0b4e07f4641926924de068412090b70421486e30883031e1e44348874e21891e499496089bb1016486c181926f1c4243ac29b52f78b4e0b7496082410976021c85b85ad82aa03ac0b342d5891211b43a083e90c220b842d6854f05aa1e1a97ac9e50bda2682960c5a705ba3a6a2f6c4cf04be4b022d6c61109120d9423687430e821d1c3a48f451d5a17b42f585530b5a18fa975c48f22b513be87792eb09dd4bc60528f2925e2058a979c48f08fe49a40d090c6a02306543a182110e224042978c4c321e54bbe80c82f720ae0bcc97550418c424102976d01905ee4bae1ab830aa5d315dc2ba89e4a437144428f8519110e22144dd8a5309e618cc2d1921aa5cf) (ReplayFast.packedGroup 6 0x26ae12f8623209e2d5485149a9890a15262a48fac90bb162c8cc90548a931d347889060895f065407d828287172364862894885e3138c1c584af261e2414344854909b612bc98782f10c66191c42e45498d1212bc98782f1091628bc18185491209231e1aa83128a930b742d386890c8e162c8cc81fd0ae24acc70e42f18b4e122c22986470c2226b482787950eba1c44482858b233207f42b883611f5228bc1788972895f1a24513890f06ca12242c581fd029e11b44be874305e21d7438890828717138c1c584af261e1cac1df848b08a61a243238611120618542c185490c66129c3a787271ec60af445a826520ae09fc1f291b08a934c3c3958903118e0afc2a444af8716138c480838b09c61a24257863305ba1e743a1875d248e169c323890d09a618542c192f907b223ac0a78d36895f324c464438b89c61a242c591991352114c24583bf261e26ac39584af0c2a129c2bb86470ea21c443ad85a703fa15c41b0838907160bec04884ed042e144412385b8895f0efc4d88751095d26c62bb86470e221d6c2d381fd0ae20d841c58091042e091c2da85b90b2214448648a2c8e57122c2298611248e147c395875d0bd21e5431e49aba61e26ac1788549057e24da4d5c3bf0916114c25786110ea21d3c3ae8749248e413c4d549a989c61a242c58647136226a44fd8a250c2a38844b749fb9e8627ea4d4c9a924362894178896e9363138c34491990b16191c4d889ff0c2a38843198647029e169c16e92f907b234dc4ac49ff8c6646642c58647029e4abc4bc86170b4e0b7497c83d913fe34de1dc8d36936348544d852fd84be188c940c14f07d24bf24d8cc93250226c2649c3e90c22097c3118c92a55700dc01a84f489df4aac27745498d12160c30a848b08a63d8c2a4530f8916114c88e530d8c6210ea395c61106061cac92342f18c8e0bc288ecfad12831a4c3ce44af82fe12ba387c9410ead15261df85770e1e1d3c3bd84af05ca16d42dc85490a2244727b1c6110e4e1d2432186410a2217a47b184eca09f188c8274f7587d23dd27efd1791fbd4c2e1fb86fca6130f3c80b45ef87ce17ba983c31d083141061f39040a60b0f3c981c57f26030dbc1d152ff82260fcc07c52cb8a5a4322877c44d0f3e4b2c2064bcb835643bc5e590508f4714b417b431b86361e8a97ac2f70baa3b6a979d1d909d909a613485670c1509a61338268a5e3487c30552e3896e401296bc24704290e862c283a0a5a7137418252d18a223c52967c303243141ae316906aa597144417d84eca57f0d1c1e14c91a58226b242fc16f18cd217642e885f12e6324451743fd8c7a0ff488752bd8a22432295dc0470092143a953c2bf24b94a767b483c2a52f063415b5295a0f21ccc92e52898b0e13c2941c16d186d49f60be82e885e3134c97690190b0e169c0fe82f092833c9c3ce44e385aa138c4a0867f14cd250616a84e312822672936c195248b09ac93651b7840a080c013498d877248622d5c3030c26133c1b284890aee1d7438885531e2a16ac1c4494189c60b5447a90c5125d23d616a868089c7138c4a0858905aa23d415c898ca36303ec207512984a624c2573c0a521e63ca24a0c4e305aa1a041e78931014a43cc1298f28925744a483a44e385aa23d4271892b1319138e16a88f5131a0b5449882d513ee2504340825309c5250616a89c512621a0412991b68ebf2984573878e8e270fbc30544e3915622a413286110b0249e40fe8edb042e084c52d8091032a0c0c2bc84e30ebe1d74389879520ea28ec4a092690f3e12345115075891241d276dc61920320bdc0d590511fa646c41ab8211013e3b6a495c67f218a24aa8dbc2d504be188c3408611126216040fe87790426296c0ca84cf060615e427187570eba1a8c3ca83e91ea2250451d498d933e19fc4cc4941915622a428882f725ae49f247ac8f512820b548db92450b521a044c688c294ab09b4013479f8c221e7a4c6c611242a07f452a876b032a26344b2857509c2165495d5281829e4aba937c6370a19497630892a6a36f0b542d48681248a091c47a91b7118540fe1f3903e95cf184457351b78b1248540528f29042215bc0ff83a525c646dc0d84f458b2a3d12923c303221d491616a85a90d0223d490a8955131a3d0c4b2520f861e0e9a8aec1cb056543e631b81cb056d404686492811d3d295628890c914a923d616a85a90d0223d46f8c589057123d616a8df10b5223d43404ca9870232a27f1ce7907022f7a5e5c2fb01f6104a47ad21511ca247c7a188f48f3f18843cf4bc997960df45e44f9980da15027c2c5750a3e16c27a2c3b90b613d0e2ca851f0aea0c0c1dc910f0eb31d642d84f1f83fa3ca2710c26520320bdc9778fd3236218dc3b8494185aa250471088d09d73032c0af4e219c42250416a88c29c43250416a85a90d02185c809921511ca486c48f494185aa38844a08e2105aa4a542d4868103fa485475c81950ed6263490d89549d73188c3088dc71319388616a8df18b5243143404c93829e4bf2596c0a521224572573c4d10c3e4a123ccc26724b91e2e2d1862f0a1117be226840e878307e42a942d5878219ec16a88c088df03ac08142d58cf6266c33d85ef05aa09440fe85a70cfa19ec4cb846f05ba4b04259849112da4b3c22681cb1a723f0c122446f8fde1fc412386110596)) (q (ReplayFast.packedGroup 6 0x49949768a4097973b6c236915308da0e2c318849317961a243338fbb892607f41298f831906496276dc38b218a4cac341838b08da192416b861113b6415c22d8edb14820c0c5098a4f089a495c72e8a49224616048b38e910b3a3eea76dc26525de3f4c80c82f70b0e4bb430c92ab0c6e0b1c16483070a7e0064039825b1db5415e995846d0c9218e41f7905705ae276c520868307161844527861d24ae196c52487a90b021684129875d25a21772995c38b218a4c9a994c3031b054c9e3be838b0d124c962c082dd03fa094c7ad90b7042d4c8e90485631e594c662b7837306ea461c01352fd92fa0ee44ac5153a2a63b3c79652eb8afa19e4325524788b648fe98c896689df4aac2774bcb8ce62f2c33b515188da44ce24992c0a2230fbc249848287170e2c32a8913148622da47bc03500660a0a1c5c91311ee0b5c45b8617242a194c1c5857d121d23de48988f712293c2e90a897891ef11b416b85a70efa0b74709867907b23c2c22d88f711d6243c22683b91c553c2e16b88d89c3b169c709c63122a12f2e2cf8688859b165c16649dd8b3a2772521c617136b26d432743c18e221d74267857907823ea2515cf0b0f3925be2c38bca895f139c7c4924688db11b4257896f14561224438c3e910e12776296923f09d925be4b7861713ba192c2c5890093bb27744b7468b84c6098434586d3032d0e362bc83030afa19142d0825310ba07f41b090c7042e0654048838d20a528ae16b89490c2e28ac325858b11b128ae16b894913bb185c32a89b58d0e15f43294871829e1a8e82f846a895f11b451482d70c3a196c0a78e130f4911b6351887108da12bc3258617130512be2c5891488db28ac16b89dd0c2211b497e89b488db260c343857d14560b5c4ee86110c2e099448a814f07d2122423687410e4e2f2c52183030af24444257841290e31a8c4388e1c9ff715e418183650b3e15f43ce87430eba1c447fd8f1490e3185c4389132a2cf448c18983530bb544ce16b861112de252497e893890e321c43be4ffb8a2244ca70ec6a310e2192c2be858b0efa0b5c326838b121d21c633c82f08d47293c4c088711226191c16b85a703fa4bac4d98a290d462902438c8711226167c323863305ae4bbc70e8f7b12263dc49918e150536345c8b38da105ca37ac1148ffaa2cf3afc06d9166a6470b8c1708da11bd63d240378101028a0c4c659ccb31d1a102473053218f4e1d4a6fac2df1be94c7e12f8786a63b0f7c966531b8b36196298bc3151d3d420e79f908309014c566ce8d1302d23532989c36f24250b5e16b93130b524c5c98a8912a62f0dbc931900506a60f841288f1ea6270b5c9898df112fa388498acdf1116d4c4e1b7891324c640141a9916514921d8e32485a11d950b5e16b93130ec616a43438f04a6274c4c98b82d712de0fa4322897d0b42053c82f847106c24c5298bd3130ec6260a989cdf105ad4c460a78b9da0be3f2216bc763092e1a0c5ce82d6a4ab168492a50a386aa1192464cda11c2a0b9c6f542d78c2228a45278a010c3a196c1b382d70f491d8e85188c926264c4498b845b0ec64c6447b9199261d4c6652282cb0c220f9c2268b45144a24e298bc45b148a0b2c3448e0f089a259a989c76321460dbc46493130c8e169c98ac85d116d4c4e344877ca6231d8c957c36f2411454e31884930ce523263b1915306de482495788c924c640141a99165261f191c2d38eca9193116c30888f707ce11345c88a2511914c1e6ce8c6502da344a957c77d22a7428c6f8868890e30bc43be476390e2195485182f11e0a28a43be876290e337c432a90a305e228a450090a3149221cc43886111f921d043a4891322be2904787877d13650f361e6830e9edb1d243cf4763829e0fa43088a0113663db47e486230ec5428e8519152a517193418750a38afe0ae48514f2d89263cb2940c6330ce146de29685dea3630f9c2268621260d454e71088b6a1473884489508586de1bf479f908387ea0fdc8db8570a0ab019401b803100be46bc8424fbb8a2a291a70ece1d0cf2244a7c8cc4719e205b46bc4e1d9c3a38861298f1e9a6f041469b42d787d23c4494282d708e11a8e26783e90c22188c15f8a2504be1134351923314261e340db86311ea21da42888509148d387633c8a290cf23dc42c086471c3a18cc9778e209ec70d4c1894e2193b629041b2814f08da1d0c3ae871103fa3ea270ec9b30c46184412f928113b5384e788846d13b5377e2518dde9c1725644b392531fce25ea69bc2bd1dc5324e2428fbb13f52d562428fbb20990e2e46c88c924362432178c4e30d120bc41c5858905722d5422989a912e52d562c482b912f90e2e3449215071528be85b823a8bdb0ef48a989fa87171a241c585ed13fe18cc16e85890572194c2fc88b503fa289c7948285049e0acc94582ba8bdb1a242c482b912de1a242c482b912f21a242c482b90c2217b43a18fc912b117b62ba851f0eba13840ca8a27116d0e2e344858905720b2c517845313fe24dc2c482b912e2184482787950eba0afc28f85ed221e10041c58e0a945f24e451783e912dd28be30885ed12f1289e0fe876a8717384c91d835d1f310bc627182f10715289612f86232146413a1c5c689071627fc4a386170ca6162c46b49ff88a626a24fdc4851f2126c61328101059209fa4d6c5a30a0d) (ReplayFast.packedGroup 6 0x199e20083fb1476100430883fb0c46283c236c3e9243510062008f050c9a1944327858b0c2e22c445e88af1e8622e2200c46d05ae48541fd82bf26e23e144da878f08a61844311825f050e100420a83e708b61e144d584cf168a2e1c33482cb09164bbc86288da880311b416b921507f60afc9b887951f0a26d412f86230f1a1b9c14581b7051a04143ae84530c220a1c33386690926116c7198df31356122c20082cb139a443c6f889c88ccf485422992ef07b2199c22d88e7218a0b2c4b48957077a380a473c8e711f623e47a188d48ccf49941f786311c3a10fc2228667069e0cb42328f990a113e1617889b49c2b16541de8f84936b1a1c4da8e150ca111b623683fb09c64dbc3c1927aa6df0fec9b4c4e30ca2193c70ac58b0c2e230a236c2bf07f60a1c233903508da138c70a454f889a1e3c51286f30a9d4cae15f861124ba3d4450e8519143540d69b8878f0de63c442429034a4f71944327858b0c2e22d270acf050ca2193c2c5861705963854787c489115d27364e68df112d10fee1fd875296b3094c93d43fd84a6489a1fdc7a70dd6097c31182bf051606dc1fd83fd0e9218447a88511242a2d642f8861711724cac28a8f7911752d661fe87a70e924dc416b92150c221e941fd862304be0a1c809864f0cfe4da45ac84cf1e1e4a144824b598c22195446d8903250a122416f8b58a6d30ff43d3874926e20b5c329855b0c9e19fc90a82bf24ba18441fd8f3d11f2495c47d532b917a3c3c45c4df58afa19fc3284787891a0fbc995865287f70ff486286110f4e097c31182bf0e92413c14382cb0caa37d416f8b3f07f61e1a177c2ef0619418e3798f1120c54d4612985de87fb0ff499dc6230c2215321fed3690f4e1bac311825f057e0a341459351036e1954311825f050e0b7c9aa934d07fa4cea9a8c65526a21a04375825f0c460afc14581b7051a0a1c16f934d26a94d4614382df26a14da63d387490dd6188c12f936f057e0a2c48481b70c223d444bb851105ee28c4787876926d228da9b7c3ef26de1e9c37586550c46097c14382d7091a280423d82df0ade158c94881b7057e0a2a5bdc5810b422dea9b7c655093a1a0c14382df26dd4dc62298611209d4dbe24e8287057e4db60bf8df71afe4dae9648ebea6a30a1c9a85369a5ba28d29b3c3bd0b694d962c985b0a6c7122c47153618c9213542d28ecaa6bf0ef44f8535d876e451a8dbc59d236d418e8318470a6b7185c32751458c1e45129acc3bf12854d5e23092b58afe0f3c1ae8355256a455a9aac10d11fd4b462ce92d0a6a70434508535185960afc6fb534f857e0a329a6c1fd0b42094c11e534b8b4208fa9a4c5190f114d1e22982d6a68b032434d53438282057a9a0c1fd047d4cfe31a85a50a110ff630883fd09ce42a43d385110e92497447f82f714314cf6264923109954cee4bd8a1c841b081c1068570a67309cc0b3533783e23dba99ac0eb2545142e2ce850a864f14bc31a859d064e141a999c3cf09954cc604e837107454cb62c28f0d265a009a997c635087d4cb6184839ca1df184487744ef8af6186427751358b4a44d2995c5f1087d4c9e311844d1e654bde00a92f6a64316042ee521ba4363f2298cc10300da06c27eac61106063f5283cc563047d25ee83c872f26411e4e4bd8792a617047478e930aa5fb16744ac45ef8c2217ba97bc05902054b462bd852d25a14bce2328440a5df0dbc80985f708f50ff61fe84e68ec317c43b052d1a5e6142a800c3630b6240041d65267a1f60472923d0b724560e8a91fc35b07b541560fe877892cf18bc2d192bb0c920dbc2c69263202e41543c989669fab147c89d910e8deb18447ea454d84be0fa40a7921b08e215442a686f51d59486e12f92f6a2cf135429b8ba2a1df0f9c87751518b3a18dc4ac4f0b82b20e8a1fec51f099e187430887a90f4e1d743a483fd0f0d3be62b782409dd71684324857f2109382e77c87a69797159410b44ed8af613b2522c30905f12906932926708f528060a98375090525f60e2929092f7159479444ff8b2e13fa4bcc9590e81259e1a98ffd1fe12566310844d07ce1cbc3a4841920021e7a49cc31106bd22060b08167010205521ffd2ab00e50e364ed8a01077229221c5d2fd12910b5e16b83ff248e0e2c16b83ff1306259c30e83e7089a25647d387a70e5e106418a831d1d3e25ea1c5c2d708b60ffc91f82d7264e0e2c1ff846d0c92169c3be885d0cf20dcc705897c85af0b5c5208bcb07fe0e2c30888810b16260c49c89590c3a097c2cd92150ca219644bc86870f4e133c1c687490f0e0fec827488185ae2f2c1ff8a4505961a0c16f8df685af11b4249863107fe2f2c16b8881148224e44be921b1e150b5e1c5846d09263f0431883ff17960b5c34482530b0207f42d38217042642dc11f8ebd031a0a144ee86af135a489c1a68eea979711b41f783ff071618e48a889810b162f2a52ac26b14a92f2e5e590578d0e19425e5c58b0c9207f42d0825310ba320c109821717960a1476dd0b7047d2f2e8cc858b0c9218540d1860b04da4c62520c3ff05ae25221ffc3ff218a0e2a1ffca41149e3b6c4d9825f0d060afc311861105be2d7c6fb92c91d7e35fc1728dd72562051c0808e3919360ffc3c3932094832f2c22d8a1307ce113476d89b3071611b416b8611144a26ac2678b910cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc1de8493143e116c2248e7d1e9e36723a6c61726ea298c9bb861707d218342f885a70efa19bc4e1814f04be1534831862d0e9a287c2488a4b141a05fc24283bd09553fe69bb86cb0c2e17c453189f50aea0c0c2d38a0d07720d8c9ba8ff9147212243ce8ef113193fe63378493224e287c7fc8a4a9ca7144c729537981ba0f729bbc61714cd4dd62718688a6e71684764536f86a207c42a0515d8bf217c48ae536d814a16347a84fc78b3e449a2b0c5f70be2123c2b0912694af3b7492d4773884e116a365c6190c2e1dcc52d8a590be21b2c2d38a570ce11b2e30c861714b23f1c16b877314b6114c2fb85f50be21a242cf8a570cee0a2c4dd817f0d9612a4256848509160ed451889e509261bf4764845b21e605646bb46cb8c32185c52c8fc705ae1dcc52d859f14ae05fc2f8867708a61d3c365814f1462124c50c83e70c4234da365c74b0d9605cc48e80a904a6416252bc2dd26d91dce30c861714b218747e382d708a6183481989bb0cb61e9c3d587490d2a3d4c28890c914a6146452b85a114b20b5c30e865508a605fc7af8683095a122c1da877313c934de30685f10e5e1d2420d8d370c813f1e30c86171f8e296c271936f0efa26ea9b7c6170c320a2c52c4fc78c2e18649b78a311f8e29629b7c6190c2e296430e865b0f4e1d243978885110e0a2c4dd936f14321234934927912394dbe30c861714b217e42f883e7089a410420c925d020a4dbc15e82b6a6df072c529831d14094db614589ba9f8f0fa430e8a050b360d9c32b87a51e223f1a901d2030f1942a630e90a8a6af16a4340534d87d63f1a8b1c5190a262962294d1630a513d7e0bf8f5ea2571e748959076a67719ec938533793f63c9c3a5932b890a3eb2758c17f1d613d962c08f64a5f7036412e52dd810e0552969c3ab1a194aae1e783a6a52b31bc0b68d1a9d5f0edc75752598afa192a919c5930cb92cee0e88b3aa437361c6ce8409190d486606a825ca36f15fc2ef85dd079e1a0a8b3cf15060624aa8a7c4e305ad44de28884f0a25f138c3414f7d87d63df2790c57f1e41443e1b28552a21b134c8b350538c26414a87bc34325a543be89992529d9719247654ec98c923b22873c57b236d41de309907689ff189427f485d8c8a217278ac6131e291e0e33d8782a0fb01a42a050358afe17724d5c57913553e661ac83da9f0b162c32849ad8c5e26b27a8c3cf07460e9c86f836d23c6455a795c5a122ad3c861e785e09d9f0f3c99984c503024d5a701c3cf2666131495a8ba49723123c8054b8b821a34425c3c66f1d9e19ca373c06f0dcd2d7e1de8e2a8e5318bc39489ac96b3146428a8986969719ec3264b458e4e1d248774a258b064aaa4d5c30313551e4e97d86490f2527362018ca49393019c1ed49b58a2a1bd48868f5293570edc90c48e7891627da3d1c5750ebf147c8a291370ccd1b9e03383dc8803164428c84008ccf16541de85b08a9f35dc0b68c4488db19f43af4401a29e3d4a145c2bf0a9e0b5c2298667080211b42cf8611050e239c22d828b1722383c51283e711fe43dc81290e68517239c4da825f0c46184420086670a9e0b5c81a93710f1e1e8c22d82bf0f1a1b9c14581b708a611b414389c9135619a46f992c91d7e05fc6bb49c991ce097c31186670a9e0b5c9b882bf0f1a1b9c9aa828c936b153c22d82d708a6199c15f8611050e0b2c4b68b4507ce28924d5c79913560f9c5c587849357215c42a92688f4728444bb890907ce1e8c3c248e7857e097c311854f05ae4dc43c686e7051606dc14681050f2e1a5481a84530cce11b420088e7121205fc7108f710951239e318849307de402c222843f069e11940308067028a05047c9849307de28042cf81fd04a602cc11f47a3899e134451887a31469153e1fd84e3080211b42cf933b11ce449c2fe848f1e421d7c33382bf0c22097c23e814b135649741f3854e935723fc42b885524b225b2473c40108da0fec271875f0cce0afc3088977121228441f3844d144a133c5a58b911462477c17b48a98b0249540fe8f8304a6320c2ee85e1266e431a3afc491225d199e200924108d9129e2be865088db0afc143846d05ae129c34182df26d9129e200857d057e097c311846d05ae4dc43c686e7051606dc1fd82870572230c16f934c88db0fec271840126d2267c45488ab126216042368a3b11ce2d62236c401057e18441fd862304be0fa42368a5b099e4a149198a250f1e06dc2268f510ed2288c28892dd14c111b630882f70a2214b43af8f5088030afc308862304be0a1c200866708da0b5c344845326e240d43ca878d0f2e1d6c34a84a71356124c22d8e0f25923afc87349aba1aa401c52e915309a241f450e44a792ee27f451b886510c624242ca83bd095a129c1728f710b6a457c2ba8a3088db0a1c12f84010cce0fec271846d091e401c15f862322a64cac3c686e7051a0a2c0db810d26aa215c4b688550f3249a2236c3fb09c6199c20082bf08da4cec4fe89ab09224a5450849aba00e28d47f38fc1142111b620086110c4628dc2368a0a8ccf10041fd866705ae114c9b887970d2a299450783bd0ed5255e2bb8f2a8ed705fc25646678cce100434083fb14ca283c49888e70ed6267a473c61107f60a1c24682df14462d7c1f3844d14491dae45588a924ca49a40ff81a10ed627dc9768f4314b5) (ReplayFast.packedGroup 6 0xb5c9a38a0f0aea199c1de8763a2521e023abc7570c2e17a410e8a651ef209e489e8a23141e18841f38fe70f3e29843c6872d20863fa498b89c48eaf1b2c30b85e9043a299413c89f71e86283a2f4cc7d1ef20874365861713ee3c543ab8f270bd21e7451d45e998fa185c10e82791ef21b2c4fb8f150eba1e543cf8a230c1a17a416b8fb90c32141446387629f7309e430686cb1ef2087430b8c7d13ee17a416b8f150eba1e543cf8a23091a138c1818e628e1f1c3c78a45e99e2a1d743ca845309163d4c2f48fb898fb087430b8c7d03fa24c2894c6950ed5444e16b90f9a68e26a263ec61704f2087487c91130afe186450784e320a61d043a49129088e31f41e081591ea131f630b821d21f2283c82987410e9244a451d82792226138c30c814f1aa2111c27183cf0afe101c7a884cd02ba31f2894c617043a183413c8f7921f2444c27183cf0afe18f430f8a610b3a44a42f0511385ae4d1c5079337147543e62fa9372a1b315fc1e79044a0db0b5c830d3472655414e7e48a3aa08b0dbc1ce501f8ade0e72808c27902fe0b5a7ffc6211fd13f1e14589c49ef317c430b86cb04f2087428a8a610a3e29942888f790516072c4e24fbb843a25e430b89f692f309e430b828b13420b7413c86170be208744bc82d7268e3eec4d489d89f77185c13c85f1051626842d185f91c2649da4bcc5a31f12138c4e8912713b2271c4bc8fc89f131244794c4e30cdd24ae4958f188eeb14543ba4f138a2a44e2751cea3097a12fc6d24ea39d0a13046c94e2587f6268a702c9bf25fa269a52bc3fb138124ae7c486f48f431d7478a47638bee17c4889421d8c2e1b2c13c8763043a0b5c1fd90730f521e9c467875d0e921e842888515219224923d0cf150f3e238c47f913d12124c44479476384f20fec10e82d70c3a1b2c30c86170c1a1d8c92b9073119a1ea43d3875d0e921e8431e851121924ae23d0c44d143a1e8431d8f1513e244f45059311146d1e861fd88cd0c3a1da431f92bd14b91d8e13c8581043a0b5c2fa85f30ec63e0c92a825303fa16848078c8312551d8e13c8e2120e6187436586170f42400c3b189fc8f43185c4ec93110f4124ae52b92688f43185c4e347638f521d7483b81950af21604267859b06c6154c0fc8f1286531874273908d2289087613c821d0ea61e9c3a49370843b1d8c3d28f110f4e1d2413c849d0c3a195436584531ea6451428a8329043a1214830476fa192269a194c5a50b423a8a10ec2790d961d2430e8f530a2a144430684530c82451430b85f1043a4aec4ac85071ebe122c86488cd1016269c4d789a106523bac70284f2843b0af413c8453093a187432a86170bf217d42f88ea3137e28d47af848b13da3b2410e91b68ec741cc13c441b8cfa3f1a1e0c3cf099909e630b827914ce106c365860d0ec628e41e08a4b0cfa11b43be8a1f13861536316854c8783053c1f4848508d61d1c36883c113860b740bf8173125a02a47ad43c187d212140a7846b0e861be42a58551125a160471083c113e91d8e30b827914ce106c2f887631e5e19f452586cb2582270c2cf8677099e18349bb8a1f0b3e3eec49647638c2e09e453386cb099e18342fc85f1091e124c5258a0d143e116c1f384491fea270c16e927714be05fc18e8d771c4a0cc43a6c06b21b1104e1f483030912104a38ac0e3024241b213cc61704f2106c5069311147217d43b1892c84f3185c13c86cb13ea28342bc84cf0b360d8c3b785530eae1ea478a90450cb214444e186252192297a13cc617125a106c30b82530b0209e451c854703f21b2c1098217032a024438a8f2913e91c56181892b20ed09e62a585470c2e106c36585f50be624b43b1925504a627d413c89c30c52431c0ca90530f421d5a13cc617083624b42fa889f114617cc92a837306ea49e401386cb0ec627d450682530a8e17e4863819504f2414c3ab8ea11f4e287c27992fe8caf407c3bb441b8e9a1b2c30b937d0836292c38a89f50916195c50647158c2e106c525871526fa1d343658a0d0aea3c8c3d4875b0cce144c496936114bd3fe62248a1e8e2b4dec38a441ba6f6106c38ac6171471106e3a6937d27021b2c2ba86170c1a1c547fc8a5f2022287c3138fa707ce1ea43d3875d0e5e106c20e8419021a100c4e192bd09bd106e30b8fa70f4e1cbc1f38627062a3ffc20190f908353ffe18a8fa70f521d7430686cb0aea17c426f85111ffd404630b86cb0e9a195430c913d091a3cf44fa92b306064dfa7fcc5131e321ea43ae87671e2a1e244fa913d143d1c563a6937d27021b2c30b865713ea44f450f8fa70f521d9c38a8ff914bd1c563a6937d2702185c365865713ea44f450f8fa70f521d6c1f3836f0b2615d42f8871505f6404418a8fff0a2216c41da839d0b1a24b287cc10d270540463a68fa70f4e1cbc31386170c3217e420e8105021a270c80890f88e2b1d347d387a90eba1b2c9be85750caa186430b860d0be2137c2888fff0a0a1a0473046578b2615d418183b906c626343858ea10e2a3c6432b83ad14be18a418a93839d3e270a9c0c61714194dfe3408e62a6fb185c53147658aea121418183650f3a0efc3b2537b8e9a185c0a78b9d14194dde1f384491fe93fe628987889feb097c086862d1fe91d3630b8ff90e9a28e27fcc61726ea298c7fc93770bee2e445258a0d21aa)) (q (ReplayFast.packedGroup 6 0x40ee2ab85f50c95404626984d91e253fd653b838516c93bee77d91649fd30d7430c4fd589722e7a7ddca8305c62a327dcc4bf221510a626a84d708520cba586cb0d09ba2c827d7c35322c93eb62fd8607056a088c85a4f79a2e62bb27a1d29b14b51b2e2b385570d953cce26c84d71e653cde2ab91969e6713cc79f4f29965e2bcc1708af09e2707b40d74f0b960e46745784f01962e13745b44efb8ace134c2ab84d706a63b7e1d183109daf03bc8d14ecb86b20f82757c35b0c313a0e2ae85650bb919ce24886729cdf3c6477e84fe9c0b0b5c30b4da19b423a342528e809b7b128c2508e7c9b174d1c3204d378be217dc4ca4cd5a4b20f7260dce7f18ce0eac7374b8b98d6345c0b68da094c73a1473a83ab18dd29367338dbd09f214fc7414a4b8c620fbc4ca445d80ba016422e4a2186c6448221cc59b087127062d1862f257526d602c805d08c126ae0b68d8b075636424d4c61f136926560228049088920d641b8835004d25fe2ff8ede92f3138c991436986d211c24b3c4171a35249e074903a922301248f747a3891626aa3cbc6871f09001e02a869f0e121adc0038320851b0b8c146478f94c6249c86289948f1b169c893477f82d63122398cf191dfa1dfa396c34d065d1ca62888788881f18ac2074713822619242b3837525e109a6089864907de124c318826922211b2e04e83a48c331354269853c8c2f292c48890c512fd17a62be905c8953143c28482f523b5117e0f881ae8833044c141827f03de4092207c5991df51036040802685fb192438942798b521a1a13ad347149a1124510421d9dae143c9b78508829b19f4797411384f2044c22683e70c4217a410e86cb0c32185c306814d04ea144428f92b926ea1ca4396878d209e1df44e04275829a185c10e937504f2044c310860d089a18f43c6872d0f1e3c4413a85e91e66053c966877d1345053630686cb04f2044c13a85e9083219f416b84a9090a11341f386211f5a05fc3a78b5508be1c9c3978749029a0424206840f214e18f417e830101fa14548cd44a9890a11347d7441984ea09e4089844d07ce1b2c30b8ff30832271c27e8730883317a42f8860d0c2e09e408982750b3e3cbc7bd84a9089a0f9c3108f2122ae144431e878d0e5a106418a877d0446143c14589bf063a268a254c467082a125213ac27509521e5c13c8113089a188436586170c1a1e8c50489c70a2a44ec37a47a384f2044c22686210bd21b2c30b85f10b4625e47ea8a0b08360b5c24587248f2f09e4089844d0bd2185c2fb85f117220b5c3cb85a302fe25643a787a28f2f044c13c85e90bee2e4416b86170d9611343108a090a2a05fc7a987970d2a1e8e25683b5202e23ca254c2750c2e27f213ac279022611342f48617095209d416b87a3022609e416b860d0d96113478086170bee17c44b38b8b0e9e3abc398836f202226a423d4b8b87ce105439790431c0926a62f4827905ae044c20a845b12ce2e2c334844d135235da5c5c1130c1a1b2c13c844d1e02105430b85f102fe36748658e050e9e26a24b3c27905ae05fc4b3811304f20b5c20a845b0c1a1b2c2268f0107ce18842f486190bee2e2c6ce86691a6e1d3c75784ad0e620ed42bf836f09020e74923850518360eac6c44b8b8bd2044c13c82d7089a0f9c31089a90e9e0b7469b49a9822618343658279089a3c042fb8eaf095a1cc41da857f06de3c2c37e4967a58217a23d1c41508b612540bf8d99258210544d7907b171509d62f484a90c1a1b2c13c8113089a0f9c26786170be2106c13a8ff5135d09d616e82748953183436582790226113478083e70c4217a410e86170bee17c43d182d709523d0c8a287310f1a2e443968a350832410c18a8e9f135d12a62268a370952123c2d18f288f47183436582790226113478084150c4217a430b85f1093a1e8c51b84a90b4625643a78eaf0e62259c49447318c2e3eec4f644fd8b321cc2254ca5d1e02282a1e9cc4119d605b46b8411389520f4c0898cd50bd2167c796827908da0b5c9a384fd0c2e26a44d74cd5822609e430b875e87a70f4c08982790f2b0a2c46644a9822617a410e82790d96185c2fb84e305ae4d1c3af84fd135205fc4d7849313461e5425487510e2226ac80589a08f2b122c904836f134113f6145827887a709e436585a9022617a410e861726ea0f4c3af927109f91d7e14589a689fb4d1c16b8575135227f44d786230ebd0f4e30b85a9043a4dd408985e904f21b2c2f885a7224e3cb416b934713f242943d14277807e2cea089c27902260b5c10e84e30efa17a213ac67d1ef5044e2f485a71ef23c4c08982790d96185c2fc85f50be2284493b8a1b0c3e26d44e88ecb11fd044e2f885f919aa09e4229849d0bd21b2c30b85f70bea17cc79b913310c627f451a8fb90c3e14542cc89b51ea627643ca879702fe1d9c34a84fd095212b40db83b505660aec7f4827704ea044c0aa8161248a3c341e98ebe9f7327f451a8fb9146d3cde2f485f90be23cdc8754fe9893a3dc42bf93309f73187c3d14f7993fe09e2789c2dd0bd1344e3348d129e03188418e85991e2531f66d086691b3d1d5e3108f008ccf160492145e9843a185c33386cb0bd229947bc8279141e16547a189f70eae1d0c82947578aea1d6c2d985b1048e0ed457389308ccf1b2c30b85e9043a29947bc82790eae) (ReplayFast.packedGroup 6 0x155c2fa86a515f203960ae80e48d4b000455791cd065e2b12300c32f15f103961d280e48853010c823432f80022abc0b4816d15be013c54841eb89a6135451e41db81d23c220d9c5d30a6d03963298f70809f010c921404d89aa135c39640018002013c5a180fb03be076c59986ef162100060d98b65009e2d0c0958001158a038c07e86bd009a1b6406486a516662c847d681e6809b038c01e8b65009e2d0c095802b09aa135c35c86bd0d861a8419a8f7f06722d8c1978415021e0a1c14481eb164100060d98b65009e2d0c095802b008a10a430086bd009a0004548803b0d361aa492780fd15be0384072840d89b2135c018840c81cb29dc36291f08003180435e8045009e2d0c0958001162200d476b80e515bd000630086bd03662d940268429009e2d0c095802b01fa00040048f60809b013c5a180c9017a2ccc548804d0d8118060d98b650db2180406480bd0d4a2ccc54886c1844a2c82300c1b316ca10a40278b43025600ac2af85570d42010401f803b16c62c845488601069e0d445b38b6d044a18ec59985df0b5e1e3a300c02b03662d94214804f168604ac350804122762d8a214c335068a0ce42148b668367013c5a1860115f24af499b8a910c022be40d9816b15bd18060278b4301b61b040268b2103ce3eb409b860103091b06599804f05c22d0a0d9c04f01f6159c303855709b2135c2fa86c103660a048cf87b70f6a13cc5b483a51e1e22d20d9c6c1009e03ec2b484d30aae136437786df042e06ca36fc04f0c0e03ec2fa827e8d831b040ac8af88d83013c5a182e7169e2ccc111804d1641013e360804f16d2101c8c88b668d832dbc02784bd233518062618b6e837f42dc7ce404f809e1b5401581bf164200fc352873b1666074c3608af902522d9436f86010dc13e760b58a9096770e1404c46c1809e1b540df8b210d4a1aa42b38557167629dc0ac8f3716d20e7479f84070d823dc259dc0910d8a026239dc04f0daa06fc59086a50d524cdc548873b14ee2c9e03b80928e7713642699089162206fc590804f0daa422a362cff516d11a965b284d309b203240618b3314ee42249bb4601866a1cea027c04f037f458414c8b4e809f180453b8031164206fc5628121009e00ac01f86c50d3603ec3028607169e1a9459980c501762be4548804300fe05648be46c589aa135c19a873b1d5e2db419e832d16c5180659081bf158a0484027803f005617ec303860109aa17d459386c500de051c0a18b6715f202fc34d833b22e24ae2593c06b016a1a6c39d80d101b62cea39dc4d309aa2c9a362cb21037e2b14090804f007e00ac3628b330e762daa362c1bf158a1a945a741bf837e1b1459941bf827206fc590803f0056157c2b484d509ae091c0e9823f022a006c7cb8f9d00d60334068832d15f22d945b1812922e93e7609c81bf0ad2157c123823f23ce04527cbc0b501652c9e8e18f7e8dbf134c26a85a90b5e14dc5b646c582724ac40dfc6c5037d1b6e061869a8d8b0a6c5a74319886a0cca027c1d303ae2ccc0278b6c837f0a1c590803f0dbe1b1401585fb0c0e180426a85f5158a0aec09080e3021e10543528b3303a62dac36d873b00d602d47cb869b16c60c640df473b964e1cec59dca9102da2be236dc12101c6043c20a85fb0c0e180426a85f500de051c7cb8b670db62d8a593c73b15f205a47e18ade8e77061425a84b916ce2d941a293448d4b464c0b68af916d6050c06c818509762dba291c03f03ae1a6a026cb6f009a047c097813315f22d9c2608f48809b0134291873b03aa00fc26984d9164e422453b80290d361a4435486a5037a00140494b27807e2c448bf81891fb9148e29182870512249c562473b89a6135419a8b6f25e20cd45b68f7f232e03742ec84bd07c1148e15e86ef0a460a245628aaf162204ac593803f009a2dbc59d84d309aa0cd439d92f116d91cee19a9197067a10a62148b628ddf181c2fa827f2309148e557812b164e07540db803f162206240de86df0d4a1b543779173058a013402786910a462db2369c0e31f391b065b384c116dd013e26984d5231a2dba026c1d5009e013498b8b1103120b84599932b0da62be4352929b037a2b1414382bf26ea04dc5a780e901de3d245578adf093a046c20a924f0d821cec22a8b67045212fc54880bd16c91b4e369931726ef422c5885375850e0a2480d8ac4a66f08a45a7532b8172464c5a75317a62e0b845995317857a181c26984d90bea42248c28a7704fe0b8c0618af916de2d9409e84c31e914bc60fa85d50a754af61738b32a5733e5c5b1529b83aa0a240de52778172031454552598a2a144c3c75247a48e05a40b58a8083cf135426c81e7039943068608af2a48f2af40b78a82a48700cc26c84d7010e03ac01341eb89aa13640f581cc957f2afc56884f9158d43068608aeea4770b7c1224aab95562ae2904d1ef15f542868508349068e2df2850d0a1171d47be57784f9160d468e1bc8310a33b467455a840b171146762048403156d466e5b3840716d1465e1a1834916cd45ce58881991641458626a84d922c144ee26a84d706592c4e5b184dd162544e658a8409155129ae53b8a79081229aa899c4bd08c9442e0f99292a1d72e8c5b784dd163942d67bc8b06a14f0d7491d806d0c3142961ae90529d5f07dc757505383ea1862821c17f1c09))) (q (q (ReplayFast.packedGroup 6 0x15a430385f5153e1764885909d2332091416e868094a32a5c54e84d309aa2a3431d8a5094e302e403f87ff152600040df86e1153a13642699089150a137401880b509aa0d645388a8114da2a1c27c88791eba3eb45468289136d29c605c807f237e2a6a536c04703ce3d747d648e980020bec58984f9161901fe03f8f3b037d1ffe26a84d7242d1b861ad88e8863f0bb418f41bfa4ee42dc0df46c1973e2b4c8e08aea8367134c26a81b281c30cf435040018002492c070460189a6136458f90891635145e2208494886747f434d43c38b52097218cc1f71e690b1626984d50a3e146443c41db808a076a070c00109a6135c8f180011f5e03820dfc0c5017e29ca070c319000245ac85086e10c02145c5628a8b01c22a5c54282c5026200b40ee80550e462a543708a7709a6135c8b2806b06960c441bc83c9078616a412e8a7081c30c64000803709a6155c26c84d701c204c48c58123159603a4022802726620c42070ca8b063205e43ff84cd098e000437086010a2e29dc56280e1214200dc2fd8605086606fc58d81dd03c2011c8b08b0f1e66459414f806b069609742208aa4837f000437086010d8200ec18c8179099a131c34d86a902da06fc56e8abb0cd20a6c16f41bf94da06fc8ff8a7516a647d45ad4a6d80021b8430086070bea2b2456691f514da056c141917922c91b060168aa90d82056c56b4a8b8632145c0708a9d08662ba40b68ad123fe2d72538c5af15160eac59a47ff863245ac70246f18ffe2dd228bc0010ace134c2ab84d7062242dc1d140e180021b84300851701c11b8603891648c03159c26984d909ae06bc802831081c30c640bc80e11f750b1602086011525038618c80e1026204bc5a340e181c20c6456290a10002159c269855709ae10cc162815b1dbd1b06016802914e110ce0b58318858b00ec5748adb0d822b5c0f1802d0d421bc4162828702da249c55d40e186324284000856709a61364370918b200a4594282805d00e206bc576803b1552181c2fa82810aae00043709331006e3c240708319158a194c559843315612bb654b8a99080e29fa562c0c723412ace34d8b1b1682088c5974ab194fe2ac455983ab12c52aa6015802d1551145e28b8000955f2e3c8d38b78954b19f424d43198002145c18c4a9189861764344473b80fe021c0b246c195c62ba431d8ada86332a94360831900022a645488a7f0e7613042038a9695233ebc5484aa58632000426984d71506478c7d78b07154a2bb40ee802d09aa136457e834724962bfc5628af11e162abc0648af50dae48bc55e8aef03d24622577d08b15dd2bd606487211602492c57f84d309ae127c8d183c8958b2bf456280c314de01fc79d4ac5954a2bb41128aef03122b149258aff009e2c1c57e834703ba00b4021803709b2135c57a8a6f00fe009c0748abd024e46e4143828915e604fc9584af595da2b5403c8aef0dc22b7e1bc8096958f08a457a4ac5a4962c04553840715fd2abe5798b070c762aba552cb07154a2bcc0f18faf15fa0d1c26984d909ae492c57f81330c762abc8448a6f06221414061837915f601043cd4aaf8abe155c78585df0f1d2a967d784d309b207bc0d78a778ace401437046c186321b040004a3d8abe134c2ab84d50a6e414c2f046c1953e145e85b8efa863300042af85670c0e134c26a84d909ae17d428b8ee90d82459418891e3249601c41a9872d063228f425d9157152240140d7828322f22d348bb4a3d8e760002396cb8307562de2362c4b521c51b0626a8ee915f60eac51e45178002134c36085170a0a2bea28bc0011f5e000426984d723c62a4453b85670c0a134c26a860116f22ac439686e106f2056479b8481140a28240158347017a00ec2898517078a04840968ac716e62ddc25a86c494ef134c2828b708d8300043608a3d1f5e29dc548c15d0e5929de7d78ab324962df42038b7e948f04dc0c248e989a613544744a3d9f5e2bf2474c5d71f551c7614f91608d831b04580871d00011ffe5c4841715991c761da871d0e591cee3a691648e3b159c30384d309b217d479b815d0dc2401485889628d830c541da833900021b0438e872d02b20574552916506aa101c571472d8ace134c2ab84d71dbd1c7656a871d017a0ed42b384d30aae135c1d18a6f061a01dc1c2809506aa1ac457f8723093e0f0a38ec0370aae136426b85f5037e194c41f84f316062bd458485fb0c0a19a424b849b09661102360c6050ace052c24086c113fa466447446c1890a1b02370c4d309ae0c42362c42709291b0626984d723460ce405e807b07861c7435980ae8c03134c282440d85121ffa197c4bb17090c665c083ab16ed06fe02280ef08190006000860116d612cc5b74001800218045b584b716dd00065b386c115f22da4300849d00022abc26a84d716ca131c1a280c7037e2b7c027815b152229dc7fa91f10d621c8c1e183ab065e2d8c18c8ac4837f1b0457c81bf0296058c360c60116de12ec5b546a5829e2762300c001155e180407481350d4a1b1436f803316d23ccc36046df8bf61814022804908811b163528b6b084e1806562860116d2000455785670c0a055c24080e58ace155c2fa80e48d8300cc2ab8f0902061b2c15c8f708d73291c2428a3483d707ac30b46a580022abc8e68ac50d4a3cfc0ab86008d4b00045578b690ace) (ReplayFast.packedGroup 6 0xcc01b867f19650ffe031806500be1f143fe8409089a0ffa403c033006200dc5d98ca919411fd601980310fea201c1c384031761201e03280110656017c019803700c6327c64e8c75082e0ffa3fac031006e102c2038bd3070a39323e0c32f0f821fd401b8e5f10030c0c3ef47f5806200dc3fa840b17aa39641c288011cc51fd60198031006e328c1c38bb48f8300cc01b8806865300cc01b889f0fea0ca422688550f82201e4038403080e328a403c033006e32c42048e5e900312f42598e508653227c30887cb05ae187401a80371f06226427383290f4e22143a48587226e18f23fec033006200dc7448e57196612dc7f147f585ae227c30e8e05268e122c7af82d68f830b5c44f861d091a20f4431877b8b3628aa37cc03d1f991a667528eab0871190e0b78cd68a9b0bbc93045179a46305c666446982fe349a21fc69913f50b5e16b843f05de1fd21d0c63121550b5e1d0877d08d20b5c403861724e2214444f832f0f0621fc43086130a990b5e234877d00c2019416b927108c20a2c01980370ffa1134278ce5d195e102c659446980c2019424e8465093a018402f8033006e06140bf921a8853121437c43a18742138c43788390852018402f8065093a11941f084290f1e0ef424e806100be11a4334818502fe364a234c033006e386c7158409192d10a67c187c488030c7477943a1874219e47c187ca8743018403283a10516200c16e84e308ca4d1c200832f11311006145880300c601942a0887b219235f444543a1a29e017c0188011006e018c032849d0a2e1d04200853f0a82136c19787571d3e43bc763886307d21e74242846910460d841d044018a2e1dec0308065093a11942298033006e100428f8cad1cb6102c7454401893a017c0188035006e01943ab90c9080215cc2bb84f1102e0f841d34401806200d4200832f10ee1f0428c859103fa162c96b85b28803018c0328893110a187c2008429077e208a28bc06100ca127423287490a76145c321851f0eaf0a2c400832f1015190e229849d0d121274030805f00c601941978541030a05fc6cd453b8c3e14647a9451788a6184428b85110a3e432443b832f1125145e16e92c100c601943ab8643057a145c29f8e368a2f018c03290c91d3e072c2a082b1065e10d442a443f901e0a2c4524429806a00dc2c2853f09e10ffe424884310520de401b83dd0a7621341dc8e52869718e4089826505f90cbe30a8a2485df044c13288f6848b07f42c59186844b044c79a901904ba15ec29983fe837f47c41d5929c816b0d2c177404d80fe000402680b5157a0574566840b154502d6026807f016a0574197822515fa02f40df422580fe013405a815d065e056c56a924709b2134c844800105f6057437090b509aa089412287ff241203fc4c2432f809a02d40ad807f02ba181c30285670902155c2fa8653160200042fd84d309aa2bc405d80c915062bf412287ff01fe2bec2018aff065e28fc1429169056e43048f789be865f155c2fa8653160215a410989cb21f902d6026807f000202d40ac8aa708162c0205ac04d00fe181430380f9048a0cbc302860701f210fc0268031016a159c79b84810a2e02f405d8429097e0d6447486e114da26940b78ae4934b000417d84d50d723dc43658f0900922aac205800091d305bc56c45178002091453f840b153110fe8ce8000885305bc570432fa48e2b52122c03109b2135c214404d848a030421f804d166e00042018b38809b0cbc12280b700fe02d40268ebf037f2b1c541404d8a2e1b8421f8a51009a0cbc12280b700fe02d426a8fad03ce26dc47481bf15962b445608abf14d123a65358af2837f3eb40f386e10bea29440268557037e23a45a68653152123a626984d5137226f44d288e9155d29ae26a8aff160e4824534c63b137906fe80891990dde3eb40f386e114a2013426a8a91169a26f44d2909b082e2b3c0df8a92936f3eb40f390c1136e3d22528c5fb0c0a294422049b79f5a079c370806f027a45c4377804d136e29a40008acb08122a8a534ca690002134c89c8409268e2ae48bd84dd142d29a65a38289164526de00084d309aa44e4534909b136e2e3a534c00108124d1c8bd89a48a2f29ac21fc43f048a030c03f8afd028a0cbc28b49b789ba26da21fc0b5065e438c1ac832f048a030403f80b515e20f842ec8b08865f091403f832f087e12fc4e5c4b1160510fe061807f15fa13045c2432f848a030c03f85fb0c0a272c220843f0ffe0cbc57e49cb848a030405b807f000229a45358a73139629bc2018acc9397000426a8aff152e2cdc25c86e1044a2b3c5c4909b070e272a539c00105f629c62b38557074929be06080b700fe000426984d514de2a0c5788afb0dc2089420b920913960c0c50a4a6f8002130c2018b9894d709140618b7d0002100c5bf4a6989aa135c1994a51869a45c2122c245000201fc53782fb14fa29a452884b514d529a600082fb028a29aa528c07f14de145e05a8184848b29f403f8a6f027a02d40008a7b08063e1c53c41bf808600cc00082fb0bf6159c30284b9235e3ccc1ac851680ff01fc05f81bf017229a41148a7480ff031c03f81bf158a08a45a9407f837e02e403f824504462a3a122c0b900fe29c43ff8a93000206fc3708a9d09b2134c8448a8509ba2a1c27c8a5103e6136426990890abe)) (q (ReplayFast.packedGroup 6 0x1c4a545c5110a32432448b4a878516246a542d11f0e851c0e3088d8a89c3183c381874909c218fc0ca82bd04f92a0e9a38b54928325047db4759a4b21d648814a8180de408253fd2bb111d29f629684ec8c27184c4c442f385e60c3a076c48101da040a53bc1f303de084253ac57d0b3e19e42ed46a1805203043504a73808e06344db4a6f84ca09f2536c48520991bde0f6827c8a971eac37b865d0a96196c2f58eac816b02d47b588c7087529ae2aa866e81f703ec15e827e8107020c05345018a023af2515c397013a28aa534cbb917c2105c5ed4a5586a60f72528c6e7098d0f5e1eb8fee9123138c7c2487f90fe1e223f0c10d1e36197a3e1c7e1112243143e141dba1161b6435e80fc801f003c0ed4a4b801e3cca134c00f04d11d5600787548e27003c3894911801e2442520c00f1c0528ae007932c944b003c52a49ef801e29024eec00f2105272e0078eea937f003c84249bd801e4a824dcc00f25590f4600783d08a43003c29049b7801e49a24d8c00f24b526960078f6e931b003c8af497f801e487a47bc00f1eb913ce00784f291d3003c75b48a5801e44121f8c00f07e1227e0078f928edb003c3b64899801e3c32449c00f1da1222e0078eba804f003c0134073801e01ca442c08f06ed103e207887f9dfa3e9a43dc6050bfa180c2fb926690ef0fd41f783328d1706341059089209215ec91a40318c2600c2016c02d0d150bc632a82f090df04f47a448638c1225fa13bc02d04ed21862bc92ce90b719547c446238c464d3a42ac0c316750b5e1dc82d68953158c25448518c2240fa209c613082521362bc9166909315e496f467382263b0207ec12101f90c7e19b831e8743124c1d043ed8c6219ca1b4c3ed06d1210e13692fe907b044c4d848398226441a416c113223109f6089827c8507044c141427f822609fa30dc1130c3520a62498a4a8d5f044c35745f38be617d42fb85f1010900c633c80308f2716143c948278afe3d42411c57b25e9205e1019124901f1054865480b8af62772403c60f1b8d200e30792569003159c92447fd93de00023fcc57713191fd6007835d03ea2e9207ec0e301f913a608984e8853f0a7c7f040f385760acc07992748fdf3524630816f1a1d1f9e0b58bfe8fbf05a468b47db8c6a4aea3e0c48510c91e0602c8049008a01742f885f725e50d861b088ab06c21fd441392150fbd1dae24583031c9d0d8670287e706c21e043e083bd0ed61f7c1b7801900ba226c2bf90868fab0124021804517e20eac668476b8fea38143f38361077a2074412857d05721f521b0c05d0f8200643fc830d0fce0d8470287db1e461eac34a87ef08061daa3f7c05900ae011467b816d0fdd1fe61b087e70fb61f043c08019008a01741b792130ff2102c18783a719ee05640b68d808ff31e041b79213003201749078049008601140ad815918ee05b45f343618f820064021805d06c20c3c62643618f02010c3f38c5b09320fbc3ed82fb06c21bf41d3815b08162faa1b0c0431c0a1f9c62d84990fea166c3c08f230f521eac38c8695075e15441b092130ff2052c75347f980920fbc02287f90c721104223876a8feb38143f383b709161f6a3f7c1851b011fae2f885f708811f6e02180450fb51f9e3e08e050032017441f87df10220c34245805900ae1fac0c287e68fd70c0c41847e7808601146c18c4f02da33e23f1cbbf1b220e046c147df8f02006402e836f0b12421a3edcd0718b2016402b8049030a26aa3abc05900ae1d5a3e0ce050f82160c2698781107e016402b8049008606140bf87b91a4e12641a582de8f8b097464147c1a42a1fc23abc7570f8206143dc45838b060ae21ddc363077602ac1d747818086011424b87810f8a216c41787cb0f723c8c3d28f110fb630040b492cc8fb70124022816d0fa7340c1d58d088f97016402b81848f83010c02287c08f8b016402b81850f8a20b40bf87b88f8b05fc2428d9e8f83128c62d816d1a111ee602480431b26307c1d58d8c8f6b127c6c94781892e21d44338841090a1d5e024804318351c6e152860a8503044c1404717884e3fda2d9c0cd1d7d04e609c91b52186045408d843721f5153638d8780886700a421944fb8282493226fc14121450cbe27d871707590ca619f83471c910bbe2ca875b0e320ee480042d786c616541d642459afe0b9c6fb40658422085c0c781b080c7003c1e8900480c335b460a83ab1ad5017e00f8371266240e41d240378a5e176a01ac365090e3d02019c7a31de227ea018c4891ff500462c985b2801f00cc0088033001e153419782d7006200d43ef87b50fa607f47c1858d042a1f9c12391008067003c16b8031006a00dc44f88230f9607f47c1858d042a226412387ef20324404442400f8652003c19780330eae21fa019c011001e0b5c019828b095e200a019c30300c6018400782d1006e01947c187b9057e37fc33f8465268e37ea007c32f001e0bbc3f587db0fbe1e743a1875d0c220c0c2bc86f509be144486487e2802309143e2400f865e018401b8065048a0bbc0078e0508ca122c3e293471002395a007c2ef048a018c0308065065e003c00887c1091a045c23092530a7a0b4c019805f0b4219fc2be85dd0c9617c42fc83ff856a088c15b405f86f2017c03283dd0fe900ce032832f00c211841bc805f00660f741ff88068067) (ReplayFast.packedGroup 6 0x2c4c22d84b1096a47045d28ab2810302040528c0c81032c4c6068081041e2ea4053420f981a2c4c5d291c108b6123c25a84b11f0a2acc3238a9f0cda2dcc30d820f174a19ac589814b0c8e1b025b9c20913fe2ebc5b94a9f953e116a609c355074d303e56d8da6981b116c25a816697b7116c5898a9f17523f0a54fc4b5174a2a7c5894ab3976e2b6c59d85af16212a7e8e08b2e8d832acc54f86c102da2c2205cc0b9017e2eb25e7c2891a090fe623a83f896232c446ca4b139626116c25a84b1179e47340a08ba508c20d545ed83a698170354052825c97ab49341d34bd3a39a145a5e7cba51626116c25a84b1179e42dc03685a9014a48640508bd3237604ec8e3835d17a930269258392980b0e9c2c4864d07460db41874bcf88b612d40af4bbf86de1252563cbbf04920b9c5e78dff158e34ca5dfcbbf1b652ffe2c6821697fb347467285af1a192fe62d78e42962716a45f5845b096a05840b18141239a2c4a5b9c20b25112c4e5d2846106ba42dc5ea877d25622c4a570d35b1f0a2b840814aed96e62fe40b58aec97f3302c0b48bfc97eb317c6a3816f1a192c4e1e982e316252c8e57a8b2295f32edc465816915f224342d78d1c97e335fc7f68d3e97d32fa46464bd5976e2f2c5ea85af1f352fb625a90d697d70d642588a8108c52fa665b85af19552f8e0b58c4a97bb3a046f585af1d2d2f6e85b8bbc97af37ac646840b1bb12f567d088ca97a742dc5d28bbd96262ef4608816d19892f2e5db88cb02d6317a5dfc03f052a2f1c6ec8dcb1a5e07545634bbd82d605a4601491b92362ef40b5816917e92ef6609816f19911f7e3ef8c7c96e7334c60c816f1a492cd664382e71929243659a8d2e8fbf1f7c6a847e796e624343f38c1c976f3b0c6b34ad995b231b25dac081014d159e2ab85670739245e13f891704f52ece4bf827e9763088c2544ae9807a2ba25d7c355255101b6038806c975301ac0338460974f0d7429f806d80da11825d2c2d508b52e7e94f91e496e724346604b47a4ca2d4a5a1cb4716852dc6104820f0ae12dbe1728b4296db425441692c896d7156c8164b698aaa2f2a4efc51f0a32277a5b3c34f06612d961aa830c96c715d4307913f228900368e3800d02a92d662d3823e936726cc1de89a2930b16a45ac851f1309294e1a1833d1c890e6e8b1839b14a500ee020803f007630aa5a7c01d169d0a56015802f00522eba0c8c1e9052a06425aec16d18852ba60208ae896b716a41c583bd26b12d56249815496a7007c973432986720ca25a7c02102a92d362ae901e968f0b8c1728dc89687357c1708d6c95e305a469e40c981922bc25a0c0cd148d2cee6b38c3902da339259acd6702d23392599c3bf077a2042597cc4b1afe05b467a4b0f818e2c3a47cc04311f12ace2d392f88a2f145c5594b239ace0b8c6e54b2183da07cc13d4b1f963e2c8406180bd174d2c865de80b718312c7e05f80c701722ea258dc19f05012c4e6958c2102de336a588cc5f02da343256bcc8515ae2fb2587c0b918bd2b4e5698ddf1bcd2b4e25284a11bc12b3e5698be88b730d4c56745b78302060c03945438b72150c2db4acf81ae2b3a2acc5590ad60e8a586c8e1077223c257dcceb1a6605bc6204af99a8e36540b48d0c95eb0b941708d7095e708147cf823e95e302ec60c4aef8a7e27040394aed82da32fa491c51f0a26248a575c77d1fed2ba601d8bfa95c3006c0534add81c6043a56dcd1d02da31c256cc16d1a312b5e0b68c7895ab05b45db4ad382da31ca567c00d23ed2b2626c85570c0e412414040e180820382563c33f1ee52b1633486828e373bb4089871a958336d40e98dca957f15c423b92f8957b10bc43d400780760eac19c80068fc3189c3f04abb88a240aa351c3e90d452ace65e8d2302da302228bc51702d605a45fc471b88421c6a321cab10c8605a46004ab19a52190c60f4aab8b96162c12e4aa7954e2aac5f1837d17ad2aae1c083851cc12aa661c8d2f02de3392553ce5517ba0e1c7404aa598720eac6ee4aa397de0eac6534a9b9a2e102c67e4a958b32446a549c3eb1fae3df2545c11309aa18dc88b4a8783fa27fe26985870ae11156093841708a9247e043808d04812476066928f0655190e0b586429237301468f816d197124661f3862d207906460c881cc921b041460e816902da3032481cd81070e2ef2477c3b711dd23ae1df88ea91f3033c03948eda1d23a12475c3b911d5236e26e8712919734bc6a385af1aa922e6661816d181d1d4626e83430a5508ce1198f8f0ae11c4e3a8891f11721c4c48648b99172232c48e857d0cfe4172465c91913fe1e9c46d88f912361d243a8891f07f6232c48c8a8b0f3d236e48c89ff0f4e1d243a8891f11b6111c48d861d07f618444658a8b0c79236e3a8891f12360fec4658639123227fc3d48719150e240c246913d2292236c18a82d711d92a1e48c89ff0f4a3c440a792cd11d927fe3a89233123d245e13381ae8ea32a1c3a882d512191c0e3a487028ea3246c48b87512581245e14588ca8ea3246c5438917120623b43a889190cf2247248bc9ff12351d461de817f150e1984332849311f2114425687510e9e1d9c9a48959122d2a36686907b1b292a1e3be8a8711950a4612f8291029e2a32547cd1b212e385a546d0630dd11c4e48e849d0caa290c45c437386e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x499a654c4531ff1329e540910887f303dc1fc42b183de0ac24e7c48b0892114c4e74c47988e33c40b78d3a92d7114c224896a95b32b646bb4c459a7233bc0b78c44994729dc1088ca184e60b4a543ca8703fa3cc2476c8ed1b49327e29a853300e52b5656a8d7680f701e403d8bac84433e3c2e88220993b156c2b185de992f036c75f4c49989234f40b78cf2992b122c4124c7d84ca09fa5d5d0570d092bc65d58af1198531e65b4922698ef11244b642a581e20a9408e4bc185ca375a5d5c16919e5020e06a8b7101052b668188d3895ab34e40b58c44921f2f0456a8baa91d73124679816d1af5161e46c88eb121d08362c38ad8836b08340da4c7583c64332639cd591b1131b67088e930c763a22569cad31ac6357c24f8d6098cf01ac83e4c59a6aa233a626cc59189a127c2508d748eb3044c88b45918b221d62630c0d7176931762fb901498b7067c13e4c59989a38ac2518d768c1f183c6154c4f93ea0fec4d04c4d9c6638b42528d789777080c5dd4c438aba08fa615c61d225a18fa60fc60f0c7d30764a88515129930365cc8b9309422c223dac7b518191a6624584530d3130666bd8e35094238ea3c2c4050f0930266048da0980f301c74a4c1784064dca609c683177930366068d9e939301bc4e4475183ba1d42606ce7f094a3a22605cd6905c23572604cdbd1b3a127c6ca47b598121ed46cc4c098942128c73d4c079b4a12847474beb8b822faa58ec55b0ac617820ccc00105f62c7459490eb03312c6e1338b1a93af121424589d6947b157c2ab8a3d0bb52fe600082fb014a29c25f6c59f24fd217e68a885f1a9d2fae2e6857097b7341468e84f919c12f5e73a8e9909f237125eaccbb180e05b46904bcf86ba0d642ef4bcb9af233c40b48d3a838308ec2d081c703823f625e4c35d06b2178a5ddc1c1047d2de60008343066e2de249ac2bf12692ede7e38a66902b21a41818814945b095412b807284b3096412d807293ab27541818a2c8e7b121439e4bb1890a28da067c0cf1f1608825d3cba707451dfe3bf8d3c975f2ef41148bf0974f0db49074ba5843e08ac2b84b739b3e34540b68c669563312c67a816f1a7d0c8e38283229173190c45c8ab0813b40ec04e8b9895574a546d2409d94963dc202fc09d00bd03ce30480f2837f0ce40df49df848e277a351c4850d45190e0a5864288ab07d4555433b86761152529c62b250d216e318885a868f0d1c5294add82422b72064c0c5019129161b68a4496cf04dc7a44269905209a2526c4f714992be67da8cd491531684454432f8b320cba219c0bf086508960fa8224837f030c0df49dd8c9227724dfc649137d2bae6ad8ce102da30ca56dcbf91c611f063e08872958f40248ec8444848b09146eb432d869e0cb2535cef913b927ae68d8d5302de31ba468c28b11a1277e2b1856f190502064ef80808fc704bc0918ce8845f08bc3f1490397920e141c38df8847b15542ae823c845f08bc48149e39c0e0b8c6c9492384a2093c03941b583da06d2465cf030b690e662ba8712836b245c0da424384863692194cfa31c31090e6a981691a3502064f589e280772e94040803b08b6050499e803b02ba2b1c5d28081048616a433a803b028211841aa923100da401c5b38adb25f5090e5d280810076050422d933d0076057412183290075090e22d803b028202045d2824302ba4cf2121c45b01022e9401d8141267a00ec0a0846106aa2e942d48081200e2e9c91881570722090c23e847f0bfa3ec21c8c64f0ca217c4535424391962a9c352420981b612fc765403b974a2bac01d8af904122e9404089230722090c2654391924600ec57c85a921ca302a121c39107323ef410f824292472e940408af90412248a57ccba5010200ec10490b70c360b946d24209974a2be410481f30efa4092589ce8521a237b257cc5a9174a020401d80d321c6082491a84bf200e2d9c33a806d24323e14531827b12c52bd61708e1895b3068c27a403b82ce00ec563c14523922f52559cad91b4500ee01d8af5174a0204491c5a908b6132c1ac9378852b248c389403b8b5200ec1ac8ba907b900ee5d28aeb174a020480385a9174e2e9457a803b17523f0c57c403b95ea2e9404090070b522d9c559813b237a3fdc92691cb05360a54154803b174e2edc5f48129158e2f2a559cba50102401c2d48ba7174a2acc57acba5010216a40a291c900da1184157835504124bec7de822915b73e145538a63138d08265d291c90b5202048038ba7028a11841aa8bdd17d208245eb840b0b5e399254fc77d20f527fe06080c31bc91b0662e8d0b02de3512336cbcf1b75186e6b2928319c508266558e8108163952040cb130102056c104808106530504230923118250826589808102b62c4c8e0808102820abc22d8ba91f8616a45f5815708c20d541ae8ba5093a2f6c5598b1104460822117c38506fa2eea104c32915d22c7c553820902f608bc5d68c330f36075c56d422f82da2ee40df8d0484132c7c5e18c21037e363a040cc0d216e16a45d2808106ba2fb4606864700da2ea48ef8ba71e9a168c3178209014a09741178af517ad08be6048ffd045e143a104c5a901022e9c31785a3174a3d34036906517522c4c6068647176a186c1048bb113fd186e04091df174a0d745f68b22841f25fc1414081981a16a4040806d2432) (ReplayFast.packedGroup 6 0x666000902f1fd2102c55c411f80fe013c08f81b31c09047e03f800f009e47148178fe9160e047c7cc8b82823f128c702409d80020bec780821480ff2c0403f800f009e000417d845b238a40bc20a8fe91c0a0274039891106b22dd45bf8b9500820bb43b98acd024606642b3811e833301040008b97068600bc17d83b707020c7c53d87050d2207840ee860116721a2c58b411f80022e5c580807f05f6155c26c89d3023e21ac824411f80020d0c01782fb1e022c5c18281dd0df502760008fe9172e0d0c01784d509b2047c0a0814702762adc5a48acd01c6078c37c828705120734592400f809e000417d85570bea0274702819914e2003c2428ab515423cfc32984d309aa28e435c85151461003e00082fb033229c45c48409156e2a84365800f19950666027809d1c0a06640d9c48b0002134c26a84850366292c38041b39496275a0ccc04f09a602747029093000217ec302855717121ffc0d981e7089210249a38303156e285c0cc844083cf013c2698b8900024d1c1818a588367013c26a84d31c0a424c5808b890ffe2dd4020813100fe0004017808108124d1c55b8751162e28fc68a409d813a00045948b96813b013c00082fb013a159c0d98c0d1c09027602781e7036602720f3c04f21263812027c5fb0c0a013c0f382c50962181a196c61917350b1600084d30bea0b141e7832d0606334444342c58dbe18640248047000217ec2af8523171e0b14201909b14fd1b7e36f86190092011c02284d5172e2c945ba86f11095079e02786190bf6157c302855703ce176c06e84b30c0f26544da45df89a6135440f881b0a2a206206ec00105f6159c02480450dbe204c37880dd065b012430c86df1026011c26a881f1036113484d41e7809e000417d856711060114021813503ce274c1be909e83cf010c024800105f6159c30c8b83153a0df43968810809f155c2fa8653009d066615c8eec81bb100c38e404f955a0cb402785df097a155c2af85dd01ba0d6451685fb0c0e050409d86ef07fe079c0cc45df897a2b2a26bc9d322190cb602784d509ae0cb45568a9700020bec2b3804f0abe155c2ef8b0715fa0df44e985db09662c0a4e9c4d509a602044f0925913d1177e5688a970002177c1be8b808bbf2b442ef8b808e03275428a89d28bbf000417d8a97155a2b445cd85570abe2e4c2ef85a900fe3dfc24e8b7d0e421c0426984d915fe4044844866695ff2ddc00082ed21ee2c62568caad0abe155c02784b30bb62b2e5c9910c955b013c1ae84d509a642948e18f28952f013c09acb9509662e62027caad009e04d425b800108062e3209ac04f161200042af8557098e04d489d83510bbe2ad45658aff0002100c54b4acba27601bc68c4a97959605b45ab8229152d2a66568816d153904d600082fb155a2c2433e804f098e2a6459b835f0aae157c2ef8ba3026a28b25bec37d07912cde00084d309aa463459b8aff88062bfa59bc00108060b9459b4a99956a013a38ec37d16f9013e556804f096e2e52027cb01098e1c7489d806b00de2a640278acd1a3303a49004a99960205847e18a9902da2b3407792008e3b131c5808b89026200041a08aad161219f417d855f0aae2abc5d181350e3a177c1af8a2c8e3b01fc26984d5231a2ce41738b49147e1c7458b827716492e8e52585fb0c0a110424d4b9389a613546624b8f80022ca62018b8e961323d4556404f82d205b4572804f15312abe0008d1917112ab60008b931731220e02280490c321b7c4098aaf09a6148c16287fd1105148e36f86190092011426984d5109e21f44469259155d0666000802f16122e8c594819900fe2ab41a186d50a45037606e835911ed348685b8f58902b1b7c02480450002134c4098815192a1bc25c2c37d1709347e5a482e11671262e181898a9a3b057468cc409156d2e4e2018b92842b15a42698557042a1c4a55acab50001345e1be89f0955b04a40978aac9a2b0b8c5a44ab58806102c55a48138002134c4098303108d343e0f8827c99972c045728169159921ae2af855726a10f8e02e805707c5212e27c884a90d3185c434851510d5186602e805b0c312346468892e982b18e43ac842f1dc50f161d583c497ef0a7416f4ac18c923b320efc1df15812f5663d816d17dd1d865ea8761182a05bc665476182d605a45fb46ff8ec24baa1e3c33906421bfc1e345bf8b7e172c9104cb9989e27da1e6c3cd1971342e31c82b69a0f1874896864099fb33f473e40e183ae0382681d29300e24de2652c02b005e3292657c0b9195e2f0a67ec5af1d2133e68e288ec926f24dc4ba4cf7917e0a2c4564193a46a064a4afc1ff07e10e2e1c5849d16b6257a4c7c98f0f1d24d649a896080cb163403244018c56100249bc28b126d33ae1db935e878b0ce41e243a3879e15fc1d14ce984a6168479043df88e20f7c7914ce38b4a0902670c51f0e25335647083fb118933462be867f0c952d8e0ca851f16c5333674a8cb50816398a0fac22303ea1e2a3afc75f143d33261328280998b0e6c9614cc39c4a2832660c5a5038e143a197c5a505df15dc177431b863a0cba18bc317063532fe1239058997b18b498f4cbb8b42094c93f4cb986de46b265bc55b0ac6176a658c5af1ced2b6e56d8dd695e32bc46bd41df83aa077c6d94caf817202dc6104cad8ba22e92655c1130eb2)) (q (ReplayFast.packedGroup 6 0x2cec6728ded2456379419f80871f2e00f46eb8129086637ac1c2879b01d643c46d581d1046a36ca219c42702f2059a213c03f02f242dc59d442382f22c8a19fc34506720cfc6f48ddd1bb2108c7fe403f9bda00fc2138437085e2cf40ef8c8d124e177c7764427807e37a48e6813119190a5e8fa8dea83bf37a4098c4071bd500fe09481311bda375c8e091bb084e1c5c697802300360aa40b58db303be30e401f90b70166473c5e380d11bba379419c8433070a37aa098cdd7212e109c6f64129967a04c40978123025237a46e58ce5191a249c07491cd05460a5c2f9842106a121a62448a308fa71f4c600484b894a38321e9c17905c60f4a416c8e112a243144fa481f8afa19e482e48198b4e19c240acc330512300a409c4491491201e2508ef68fff123c5a9849106551ff66ab8c2502da33723ddd25d211a41ca3bfc9770b1222d490a80a512e21dfc71089728eff419c87f83b521e50d661ac91328ee7011464047598aee3d123a8c64d20d21c4a396d215202a1c4a124c249118a0a2c4704249805a239416e877d0b52092470e870585e22382124c02d11ca22bc124842d25820b7437d809d036e072c46e88d3063a294c46b847510ee34d2124c2dd258216a40a788d71c3a123c37d803b11b2234c1ec844916bd00b645787050df633541a588d707d2164c3dd82490cba053c3d282e120be11c483188e306d20dac2f58583005a1c4c40388e08e37053c1f490628e0b105447186bf8d7e1c1438d471d8afa0ae238dd0c5057215f446f47058e0a1afc862858319c22382382c6fb0c4e3bfc3d387490d7e43143cf88e08d7f1bec35f894f12a2189c77f87a70e920fec499879f0a221464864894c8d7f1bec4a886bf129219fc668864d0be2252c83987010f4e30747b64701a0e64bf43d346bf8df6254483987a70e5e11441fd893322a22534200894281e3047407886be8df7251446a90c513a11a9613386a48df30a2c49e46f18c4e3c1c1f58e0a8bcb1794839439585260b2a1c7c395071e0e02377c31d15251b864d7828b14711b7e089925e8d9717142f0413982722cba35fc927229609fa35cc57b193e176a204ce351c3e102464c46a5834209f21a0c341264d1a463ce87450f5648ca345c62b063508e69158aaa846708e4119400180022b0230dc001182916f600085bc8b7f00042df40838002020a30cc0011959182e00091d0844300041104607800232aa302c001182d180600093728bf700045b845f580022faa2efc0010eb106d600081b48b8b00045d245718002474a2b4c00116d9159e000871a8acb000455f455f80022bca119c001046504e60008138872700041c9434b80020d2a17ec00105f9155e00092f88a47000445444dd8002488226cc001261d135e0008ec889ab000492a4237800208da269c0010d7d0a4e0008292810b000404244a380021712218c0010861128600090fa88bb000486d442d800220b2212c00108590ff60008424870300042b843518002182a1a0c733254d0cb62ae85650bb50c8e08e811b0036019c059431f94be0c7450f43058b420ff2162cf1d165d0a9e143810d1e3a335a067c001019d085e80e8d98842b0afc3c741eb9566186c2d78e2e83cf0aa49a041b38c3a18fa0ccc77f1af504d696c8a6681e700048e882de81cb0d447ab40dd867e0662017c4bd005d02762fe80f280ff0a9c5354007817a001a026c49d150500be1ac8af8801f091c5b74001805e017402c804d08ca155c2fa8653005e1b7c026800f00020bec40a87c114e2056479f404d805e1864007855f09a6155c26a804d096a130425f832d2076176c662404d805e0b1406e402f8aae17d4329800f00fe0514017918f14960134017800105f6159c7b8407f809a2ad4525804d005e003c00082fb01c90136017804d00fe003c0a2855f0aae11947a48bce80ff429c5cb81eb001e051400082fb09a611941ac856716fe274c3fe83bf076e280a026c00f00020bec0268a7102ba2aba026c02f001e01345cb8aaf02ba21bc04e8a3f1a3d013e09b9108809b2e2400780010ad2134c2ab84d5155e057453d804d16fe0e045cc918d042e4d1c470404d8dc23abc68f402f801e00042af855700fe00bc027802f00fe292c00780010aae17d40268403156a29e40ab83870ca61a94571404d801e057455a402f826a1274007800117120d04017804c83330e0406191d71ed20f22026c5570bea194c47a8b98805f00bc2d48b7f033229ec1c080c307921c7c354804c833300045c48d1d001d01fe007800105f6159c2618fd4809f130425f804f0bb62e1426b404f89aa134c29b800f098212fc1ae8a3c809b10248eb8ab700f2055c572402f801e130c5cc400f80020bec26984d509b2003c02d8047009218640179209160e21e47bc81af23322252017c00f0c32016402d805d009e000417d84d30aae135426c804d10d200bc250807f17f2412423286190092011c00084d309aa2c5484d811f89ba21e203fc02f001e135402784d3009a21a424585de805f003c02786df005e105422e404d801e18640228043153100be30c804916f201140268047007200040178acd164a2dd45cb812303ae0bb427c83230d21003e027800105f6003c08f856706b2460c08f800105f62fe4007856706b201fc02785570bea066481784650a22051c56486531181) (ReplayFast.packedGroup 6 0x4352211c49300ca0e2c01d83d918ee0ebe13783a58cd239f211ac8c1046a266c14583a4846b258c4cf833b046a166c1da848b21010e96992893e867f167c26b433b9182405c4b183a5093a0cfc19d83ef093231dc73d433f933e230480b8963074a111c79191290f550cee460901712c60e9424e833b067d0e961db823519d50cfe19f86851cf90cee4cf89630b36230480b833b074a33ac84043a58676267c4b1859b046a0edc840433b9182405c24e833b067f1a0c65d433b893e258c24e868506761264742433b933e166c79187a90e321274342849f0cba38c43d482df0eb618e44a9899726ba255c18a82e108820a6c704418d918206343aa43378b2a0d8c1dc83ae816f267c4b188c103fa166c05b8f5b132e48cc3d4875b066e25b419d8953202e4d8478f83b51326091c89085450b690cee1dc89571442091c6718992866f44f479e89530ac632fc4ab42518c920dbc2c685c51e3d02de32490b7016e094479d8fc51f161cec0b1813d01d90cbe0fe82531a42199a0c6c1ff0cce168485b818c84ef230413b809f01361fc4059832f136e07fc0c6432f9182195413b809f013602cc324858109aa07f41298f59268211dc76e82df05320aa43b082e112350a5e5e98160831b16041299341031a084a13bc667118108d64608e2112a5082e3628e3883bf249c0b240db9336036c7a3865080cb405c9318353014a433c3f6879300c9036e10580db12ea12140ef420b81b625d410581df83be185a105c99b041626740bf86790f1e036c4ba814f209a3c9c3a584ab077a2582105c0db12ea053c35140db9336082c33f8679133a22fc80a89610bee3c8c75080da84171e3c11a86170f06267410589510aee22fc90a90151312184c2f8896106060ee42c88f2313220cbc3d442358f1e1274343823512a24abc01d817f25de45b44b083bd12d609be6bb8f4f1c5508d67a386530c2a26244b0830309163ac438687f884171954105868103be22fc4ba8c5d03b5082e33f899a83bf266c4b0867b262226720edc36f25c6402a06dc9610c2e077c4a8899b12c23c8c3d586cf0caa402c24c86fd02963d1c0ed861506de4c041d2850501b6059c26f8eed0fd5036e0bc80db02e2438c08287ea83bf1c2c4cd86150f4626220edc0a5117d07566c28c5102da33ea0d6c2ad0ace47320d5cd7516ba33b2098cd750cd23652094cd7f17c634fa091c16102ca03f6069818481d3357461a816b1a59039e15f8a8e81c3201c2158ff68173124c01d409781de406a043c431088501ee05c8c2100f605745f780451806021c9ad80471866006402e81db0f9e308c0d580a5110e0c34412830318a5021e05c8c2100f605745f7804718660114601801700b6076c61181ad1ae63e147b3407b810e4bdc5d680b91842021c63580e118a60e1c0ab8c1100f6039c6208047186609cc04b8c2281c302e4610808702ae304403d8bad01ce31040238c3300320174070827318462b7c18540e1a5ee021e5d680e71882012462b8047186601146018059002e2fbc0ed8c23010e03849148c7109f21e4493787e481c3006402e830f17de011460180fd0d7a1c1c0238c3303b6308c0738c4104de048405c8c210092315c02d811909b641442758c7103ae13e419e86a10a4e00fc062c5a925f502e60bc80b9018a4bdc0b340c581720314611805b002e06b410582e5007d03160238c330172011460181db025102e60238c33008a300c0748bef01c202e40628b0f007e048c0ed8c228247016402d820b0b72021a070c045180603a45f780fd0d7a00ac091804918ae011c619801901c231c40988c23217a021e0438c528263011460180e917de03f435e86d9008e422c61940e9808a300c09180e71882012462b80471866006402e8273184604c40748bad211609dc36b83370d56314c8f4809881d301140bc80e8826305e402280b901d3056c5de40e7808e011460188150262039c0748bee81cf08d40ef8bad0262011c022881518660754601812500b204640ab8c1101ce31bc08786c305c200fc7a484b9096a317c632834521e908d60ae81df85c630820e7c2e1007d04c60228c030092315c20b8c65082a26d2094d2f717dd03a638a8adc810f102c635403f8252021c01f8d67026203a455480cd027a0612098cc8d007e359c07481291552033404390e303bd04a66f5803f1ace055c6468087080e40a46f440e9826e021c5a08a4700d644246f280e91872034c5e390b9010e291c0698bc7026e44246f28b4118721ad4354829681d32a946f69201086a47e205bc21116d22dac5434095816e00a47c091f4810f021c211809519ca04c464691cd026203a46464095810e08d42138c8d012a27fc2f94095893a08d42198deb067e37a42138c8d080637646f28345027a34bc0948ddd0d8e05745e3802900f206fc04a8c390d561ac402180cd0e6e48bc391833b039e0f242928f351bdd1b1e1c285f2825337ac19f8de9084e32342018dd902523ff22f9c15d178d10ce0ab8c8d084f37ac20384239bd20cfe25a8dec846b12e46f641299bd203a659e803f1ace04f40948ce501d2249c7728eed0bbe10bc6f64129807e359c0ab8d2f1bd61054082812701ce2aa46f68dd7092204a48f090b71bca01d45e389ff070a025416f86ab050e1b1a094c4b9010f359c01fc427178e108c0bc803f121a))) (q (q (ReplayFast.packedGroup 6 0x1741878d731caa047c6d74095808601ec02c804900b6017421a859d0fb60b3c2308095031639f208fc0491cd2010c03d804700b6017429e8e8702f6047a064c061008601ec023804500b6017441f8f230f521d9c06481271146221c0d583ab1a1a36fc144880d086a14f40b488948357012402380450cda1dd440684351129062e0248047008a39a46868dbf082e10320bdc3ab09f236fa0b4c5150eea0eac74341279e461eb434b87a70e92010c03d80590092016c04a812702d2223c21a82d082d3010c03d8049008e011402d805d09ee14f42f18bdb048e4b92093c61d0092011c4438c1f0ed21444285889481933c8c3d4876700c2228c0648611024d03260309131112a15ec0238045057a0afc40687f104ca342c064872910ad049e2bd859b185614442d085da8193012402385e3165632dc2e240959c120eac700406180c2025406481270d0619a4439805900ae0124021818508d220fa093c06109ae018404a817b031605a43348e051666049a0c5c0610d0d05ee2c48061232a485402d8057003201745d3830f014a0e7412e89df1c0a016402b818515a505a602c805700b60174436868713822bbc44681691be21fa20b4c81d0032017418589a91f9621f2064c0c9012a018434386690c2e1e3c09383bd1075049e02c8057008601140c281aa8193228c33c836100c30a9c030878f0cfe228a030c2a70192118c0b484e31e321e9c397801700b6018415e82bf024e19fc8628583100a06bc5374127808e011440682651a1646c442b40c9907e19fc41b406182d2138c78c87a70e92189403086110c7d01860b480950976016402d806105a214440b4809509c63c643d68697097612cc02181270316032493e41278092011c022817b18e6049c3ea8cd28317138c143849d012a12cc25d8169054e12ac28e851b00c23c643d686970f521c642cb80390d3e1a7437187210dba062c0de816d049a0ba20dec1bd07620ecc1b183c8837b044c023804300ba13e46138c2d151230c4617840307920a4c61483792011062e0238043008a062c27c8cdf07562fca0c5c7670b2e13440248043008a13fc67f8bfb1a020f241d48383037a062c2a940618092011c021804500c21ff424f84f919cd12ae3d8867f0f5d118e15384630fe1127e0248047008601143fe816d09f230ea231c67f0fd10a9e04a816909c612cc153851908c61fc424f887f0fad127e02480450fb21fac80a87b688c73c643d28f1108c620fc7f38857091a3f2443244638b52110e02b80470086016c86282b904ba10e62aa8c42854f228c06d90c50f8d05a60b482a70cfe20fa153c16910662704420883b002a004c00b8019106a0a9c255883e854f139c3d4875b107e20442bb82a70a3e485441842a7808e010c00882471d8a1ef20b4c16905aa223c44b82a7112a19fc446851f242a21e2153c4390f521d6c3f288950cfe37c415c888d103615cc7a2416993820a9c221851102d219fc21a852d11562034443859b057e183a0b4c4431382016c02e81690d01110e024804724710a9e0248047114619fc153850d0be240543e342a780b601740b4d2150a8102560b482d502d202543e58045008622e44178059002a004c02e8155105220ac96087fb021a0a9c68484a508c6085a04ac049008602548ca9206812b02544398049008a111c21e842682d30254221883f0092010c02288ab0fa60fa426f8169093e215a0b4c043009201143e983670ee6130445187b9087205a439f44df8eae21ca24fc3670092010c0228fa707d61e9478884710c8605bc2609210888702542218864888b0c7444a4443907e111442b80590092010c02e88a308c2110a222c049008a0fbc4518445051618e440644658b0a4c0204ac09508ca127c26bc67906c1127e24f8841105e012441b89c11066016c02e8047149a2ccc255cdf10fad119604a8655093e1a1c41780590092011c02e84651076187422986111b8239ac81987fb086a20cc78c84f92285127e3ab8e04884f4d1c2248852812b016402b805b00ba19fc33d8095088e13042308d37202a097427187bd0b361ee421382e70f8e184468344278092010c2138dda812b0124022843d012a213c42c882b10a6127c87f9215108d127e1dc86fb1be21f6204ac0950086012400a8013002e006441a878f088711349034095812a210441d9215100620c204ac0570092011c01c8043008a016c02e8c1b240e1f4c093841718aa36e473383b9242a150473985af03ae376c04a825d17b248e40528080888319a45de44358092011c2ce923c8867010c0228517177a2b1445c44318b2a4d9a215c163266a059a213cc370756378a211c67b1e090cee06b80a684ef19bc2f88fb4846b044c4bf8350841b16341c0820112bd0636247847f08fa158c2fe9126816f09dc4b680b7031a265c01d833b12a608d44c0848f24ca1fc43aa88c112c6108c2b084c9098a401c0c18a5513260ccc106831d1316391a211c23513020b5405b4277846a260405b865512f1063611a89810fe2063405bc2351302267c05b89970b4209da05bc99f046a260405b82df0676258c2c98f2312a61ea42bb83b90e321d6c16b85b1062a3a7c4c9851901b50cee11a89811182136412880b6846b1fc411a849d1182108c19d806507b1108e0bf87f1046a265c24e88c10846127411a89970d12) (ReplayFast.packedGroup 6 0x1274032828b119a32448b6866503fa25f4859437786ee40548628615093a0f643c7817f129e261c1c5934709161dac73f88c7075d0dde24e879686e7121424e878f268e15221b0c0a50d7642cc0b1816500420c860c08102806f16741ea8036863333bc6898d10862f4b0425d877c846b116c3da400d801a08d2106c00d041901960068064861b003435c42e9801a327a168c00d145909660068258859f0034491407f801a01fa166c00d25190a9e0068bb2841f00341074289801a16da13bc00d14550936006831880c70034031423b801a1fd2112c00d0449086e006875483a300341b941bd801a29020ddc00d09dd06e60068a24835700344f7418b801a27720c4c00d139505ee0068822824f00344df411f801a0f42085c00d0a41041e0068b2c81c700344db40c9801a26c2055c00d134901f6006898c80f700344bf4073801a23da030c00d0435017600684f280b700344744059801a229202bc00d1e69015600683f0809300343b64045801a2262021c00d1115009e006802680730034039402fa05e4792016c84b1c0d005e2208516802b167c1c040138b26232a006c015005a215c0098017001a010c022803900fa010c0068013002e0124022843d097e22e2016c013001a00bc0168039897a12dc3b9402f8026005400b800d005e010c02284c3096e22e2017d35b0fb100b6006802d0afa01ea016c013001a0124022864b00c21faa00ac013002e00340218045002a005c02180451172004c00684bf0986012402280551d1d005625b807c8027004c00b8059001a442402c8015005a040c0b04013802e004c32a8043008a1f2c609402d805a003200cc7030f4d005e00b800d00ae017400c83e103fa094c2d08c8280331edc00b800d00321f3c016d35b1be20ae42e683e28033005c01690c510e6004c32a800d0032010c022805d0f9632543e0858d24c609441878b2f05ee174c5d54017801a00e4017805b0cfe110c2618049008a005c21e8043042e1f6422680da80f7015c02e858907b9016e006805700ba129c78283dc805f00e4017800d0086011442b8773097e011e25e8aaa805f00e40068043008a02ac3e7802f11d63ee4023402f8026189c41f931b0f521c642cd8655001a0ed402482df04a23a7c412802f228d011e02480451c4e33cc20b8e348073003425b80ab091a00e49ad87d9001a12dc25880ab091a00e49ad864d0032017418784b9002a016408180490086011403d8fe502da2a6c63d4039801a12c425c84b7002619540248043008a215c597807b1fca0b7c0b68e9f1a0a00be222883e805b00b4006805900ae47b400986550092010c0228f9105be3a7c0178039002600341da90810b36165c419403990e61f7486287be805f010c022802d001a12dc5c5402d808601145b9800d00b2015c0c284c31d29005e02b8061005d004e01c84e3002e00e4271802d0cfa00342ec805900ae011c0218045019238140c28013047619a421382168027016402b867d030a19e400a80131052016a064c05906b1016e0aa8432807300e4071805b0efa203414588a281570054009815480fb12e45de406180b2017425880c880b7016c02e800d00ae108c1ee405b8f062d2c4e08647001a004c00c805b00ba0f3c2cf857d0dfe0ddc1c0853d0c323a0a02ac9671ce900e600b89c1008601ec02c80570092011c01c80451c0a015441f87b1112a02ac056877d030a20340bf8aeb19b6363c0dd81b9020e042c18b4055801a015c02e83e10b3e0f6c4e0864700b6193437f92eb04ee14f43c09035177e186200bc017001a229c4338875076a4d1c39e8840805b003402b805d07c1005e006805700ba0f841ed864906de13543e8400d80c20154006807d005a005c021807b0092011c0718f85104a15dc08f82471d8a225441f8f1907721ea4734875b02f63d1208fc593009220fc4ab87771d42197c78c880d1d3e2252016c01700ae004c00c805b00ba097405387d1007e00b43e7864d061a2a9a03ec06100aa006402e811f00fa4a2c3e7411f80c20034071804300f63e1480b8865107e062c791816f2639038e3e88f85115501f602b805b074e2d3495b80a50f89005e44d935b0fd1003602a8061023e003402c8057002a004c0218045030a20dc5558bbd16aa00ec604882e801b003400a8013002e006441a807d012b49c401d407d938220cc00c80170026005441a883b0a32016c02e853f0092011c03e882b09222f5a03ec049008e011473b8ef5082e2f6a02ac1ab012a16a403080590092011c01c80150032010c022805d00f620fc2be905d024e19340818d73061e322467a8e311b6e38a464d8dad1c4602f419c80e3024206240e882ed00aa1a6c1e2868d0e120dec181837f00fa0c8416688888317010c03d8049008a062a0d5c09500c20124021816900f5062e9698d0482d338c41d58e28824f193402d805d138214f453a40c99a6e118204ac06100b6017406480951382049c41f8a750c9a14f2093c0c9012a047e030800d808601240068a62812b22ac04a8840801b010c03d805900ae0124022805b00ba047c0c2848f001a2fd41d58d0502de350a08fc04300923fac03d8045162205b41d58d0481930184064857d20ba1f5c04ac0610afa4174326805d00320c3c00a80590206010c03d8049012a0eac5518e4b081639c204ac0950032)) (q (ReplayFast.packedGroup 6 0x476224fc0eb01090a8e1a582a288d30efc47742378b4208da233c26718b5118e01d84c888bf26ec0328712888b16ec2e38380805704840154443899a11066048e04817702ec593443b835e1b7a21ac1570ce607bc13f4433980e3812218c1f71a1d07960f481e504f9109e0f986f685930b1c164803888470bdc1269018805700f401586d28827038c00e820312fa07142b18f3d013a11ea11bc2050abe08dc120440d9d463a5468b8e62881323d434440f981f2263a1ffcaf5007d0fc604b892702cd0f8e09f846e87c309ec141826523c90f566678cd911b6331a00ac64700290f161e28cb287a3019445740338066279a1e6c333127108662c08218878b101c4e643b18a9e33ba0b4c16918950ebe39c830b06a6131212cc2592641069e0d38ebd22290ea615180f085230fac1484389a68e324a109c2d31e7207bc10943778a1e476c28442ff86060bfc84c4361a2463d8c2f1434982260a4c63e42f987ea0be210ac64904290836301820c864b1f7c5e54321879a4c0a18dc13f194501fe324807e80b708ec02d84c4859f1cec8f042bb85ce00fa15ac4e508bd04b6096802b068a1b6a159c48914690a3e2d48a8083e307c4275921d2179069e31a846081470b3c0fe858d17fe084c05181a7007109b631b826d06a10a16289831a84eb078c0eb828e849f2ee45d6816d1785076e24381da847f0fdc01341fb89c61a1a0eec8c300ca267a019c955006615e4244830306ca1fcc3fb84cf0f3a1c3c7ba912b0e861d0428881dd06921c44393838920ea104c1da80c3025a1a6c36a81fb221e16ac2c78999133e138c2be85da806725544c1803312c9089e15f84510c5a04340bf84ad0e9e1bac3a486230bce190210ac3ef140200320f6c0d9252613320ced2c50fcd059644084d302c1044620a845102fe36747fb8cda813707fc96a4059803e006c04d805880cb431403240f9930a036a05ac48b1c59020e2d6816280cb485405a811102ca020c2d4858b01f2017c0328a27126e07f42d382dd050a4a4207cc11101b64d1c90a8f851c0a020c2d482f107b22d6c07c894b12861d8c70a40f981b64d1c2458e7908b63f7c814849313c502d605a889101f1059690a8165093a03e4041816501b617b44ad80db02ca12749a380830bda07b405a85a912860674513861f16c506760fe894312ba029451390b30c5e3304142936f033907b606d8165016a020c0f6872b0bda281a0f6c16501060efc1bc80db093a119c2d485ed05e21df4165893507b238220edc3bf1e4a1a4c01a41b193f64604218419d8b4a432481b878b05964a9422d82750d0e383a0b2c0b51122381207cc0f90105044633d8f8481f316a43cb40b581b603e405a8f85202a18542fb8655010616a43cb81db129602d480a861501f2020c2d486550f2e256c7c285f10c3a164c2bb83b902ca0d8c25d84b7091a139c00987a90f4e091c38c875b0e920eb49b283150a2214640888b4324460af4165828524ba49bc50a4165810602d480a861501f2256c2fb85f108f6158c088c3b90aee18742c986590f521d6c177898526c903e605a8083095e3e1480a85f7010616a432a879703b6162c35f8f3d0ade419a05ac083242a02d42c58083202a03e42fc85f1242a0fec49d81110a2243244c241118b26187432c87ab0d9e0fec49d861121520af4088814f020a0b8c0b840f983fa419a05ac971095e1dfc4a34083875e3e1411f83a90f1e138c83987ab0d9e1e9c39790c50106027c80a85f703b618342fc85f1242a162c07c82bd02220414776904112d2123479e914101c602d42b78563029605dc0b880a902f2059c0b28e3b1c3e102c64c41658326079a088c2b7056a0a140fe8223042503e683987a70e921874320925d088e25a42468787016a3bb4647829b0811027e3ca878e810708fc1d490c512e60ebc80a860d047e0ea43c78083119a3e14271867b0ea61e94862861d119a085416582df04be2cfc9424083875e40542fc85f1242a43142c5864503fa0d840b2809b013e05545a780ef0106084c1428320810717e42f88083064a0aea041c2271f2a020a04fc58b075e431490a8165013e07f41b0823f07521e3c7c284e30c3a40542fc85f70be219ec322819d0362008c18881ed01f2210c0b0811106ee130c25d84c1049e46a4169803904260c948ae82b30a6e06dc1af83151cde400c51943259f2a1712127c1fd0f1e093c10986af1db231b4244897283db07f42fc85f10b163bb40f6824f1daa084c190ced9056d07b60fe85f90be2162c8d491ab07fe084a0d8c19d02ca026c0fe85f90be2009c0d88213049e07b40b091ab1dda0ffa0f6c5f90be212ec2608289030245e40f6811707fd07b62fb85f1064a10ea0d8c78f0bf217c41428ed926320adc440810502f206c20cec5f90be20714922819d03da05848d58eed056d07b63c78179051245e415b8105036341cc3d586cf12e6053c0b8416583fa416c10c81ed036200845a78163064205921b0d215218a02941b08b4f21650ebe11f8e04875337d4702438380aa0dea1b9c9c922110ac60f282b08547099408991cd0ae20a8c13f402d805a35ba11fc373218a094c2d0885d218e199c0fe90b7047e4854142437f858e069c53740198c3a0064839437b8c72177a1bbc6bf13e50dce24e87970b160ddc3c78f051be21aec02f80a506e6) (ReplayFast.packedGroup 6 0xb7c6ca91f301ae150474390c901f102d614a800f07b2019412080b504b10ae673f86691c5902d64578cf705ba02d214ac241001e0e2a120c00f0e3a090452182b90ab611ec1f7847f0aba038c133800f1be20f640328e05052a47cc339920d25f629cc5ac4241801e090452142fd8b0e11a446983bd11bd090638e800f05fa0ca48f9806525f64d6c15c86650aba0cac0808185019a0902195c00f0b0601948f9891702864094091847508590ca617e84930e3a003c0328df120860f646ba8587189a11a401d88de85fb19a49ad4295801e08d212cc00f116d07a624981e8846f05fc0e0421d8b3a00e4298825883eb16a42044095877e05fc04a41bf80be009a0aac00f1c0903d607080f52531035e007874c812b121c7a58fbe81030504918400f9bea003c1cc40338f1e0a2c838400f80662d2c007935b00ca08dc06b8181097205540ae81031e0a008c1888aa70102092401f4081801e035c0aa8f05043a08dc25c803326b605745a581810206008c1888aa70df6060c04a801b0166055c928865100ca2a7c2d4849d04ba115403881f50656020453486c11cee06fc6384155846e035c25c8183065217c404a80330b522d2c00780650c8a055412e85a7103201c410f83c506260e4c6024155801e02541e2800f006600fc5a5809501ae08dc25c85a90a0a05545ee8be9080e33f20aac3572449035e019821d0b52003c032829501ae14e419b40d78066025410e800f099a0a5406b935b1dda2d2c3c1803f05fa162402f834d02be03bc0aa434d872e0f1219bc77d0235035e03380d708550a5604a800f0066133411b85a91696019419b806b01a2319c5de8c0f09a60a5219bc095001e13342d48065066e00fc7828d02866f003c78282fd812a003c26685a926b61b9c23183dd05a602540078033099a2d2c032834d06b626b417e4329801e193a17ec295065108de019800f0721087699d8032812b00cc00780948067003c782803305fa0f4206ac24911bd00ce007821d05fa37d432785f10ca2156c2aa8f0500ca00cc06a8aa7073e231c18991230a0e1334038917925f60ffc3899259052a248206ac00f043a3c14032803301aa05740c180a7003e0c440e584b50789072e74a8e8506fa398a06ac03305fa003c26681cb212a035459141cb801e3c140328237113d00ce0328df503960bf4007821d066e3d8c019848908de3982019c3b50066253a237c3030e2500ce019846f1295137e7b183c5878a13c20e1c2df038610e20e5c1cb001e49ea26bc5a10d9511be87f80da846f05045704221844208dc85f41cb83964da2231c07100d20f7221ec903179a37f20e5c00f26b6036c0328337001e4d6c10e83d103960e6466885f10bf21c4c49588bb0e0222cc40b848d01c50e66007935b09ad0cde0078f0485fb003c9ad421d8c9a003e00784e281eb03d417e400f843a003c023cdf101b5003e00780650cfe08743c788e10d22241c02380da801f019410e8463096e12ec33f86bf242a0b5438984cf0f1e48cc3d4875b0e320e642c988f1161a10f41b183370eb2091c14a800f0aa602a42d282ef03f22fdc1204463843a19fc3c780650d7e4854237831124ca118a237c21d0cfe1e3c03286bf242a0b542c9871311fa0c0c78386911c3e1ea4483875d01c641dc93682de88c71a44483443d91c223c432b8956843b19fc10e8065242a072e4018712838f4cfc89a81c71379021e1328a8b1d3e072c043809c885741bc1f8d1cd02bd083e0fb91e480f301e406e41eb8c561bba023c34b008d025e1a5809683bf011c2478462835717f45c840f58c1209ac07a81aa8383097c1f5814f20c61b3475441a787e2077a04bc097091a454c8064097812e12341f782d5098612f479e914124ca13ac07781ab1f1e137c2ec82df0381025e24681a7012e131c8d98ee6812f123404b8ee6834f069c0f582d505bd07ae99182de834f069c2468f3d22824994047815703d6083c2ad82a708561e1c05b442b88ae0a22107d141091a055c79e855b01c62c6c05b8787098219420f5d025059607bc10741a7891a069c9648f3d1f1623aa0d3c48d098e116422b8f3d22824994265856f0ac6023c0f5815108564a8c10a81a7252110ae04785630ade499405b807b050229cc94841eb8cfe011c3c78f3d0ab60ae437c4047891a44f48a08f3d0ab6011c21e84c70996116416a935700ca0ae423789b909ca123479e855b227a4504023843d098e132c22c82d526ae0ae423782df00ca16a490a889f0856319c85b81ea887b12342728f3d0ab649948a081530b52055c21e84c10ca202dc03d8418887b0e8427787870d01011e27285a9091a44f40238183097e3b8421e40479e7a3e3c24684e524ca011c27544ef891a49941f7932f087a485c26244eb891a0fbc997843d242e131a272c5a909bf123489e9141012e46cc5288f54843b0b5414584df0d02233408990c509c6187490a90130ca61cb446f85551256400c49089050c6e08741a58a6f11f60af43dd44df85aa1a0426bc06511790bf631c82fc84fb144428f82f708bd07a63189265042906861338799034209f40f486de859b0dfc848858d014a047c04d82cc89a71ffc7f844d187f210b214bd2c5052d12be1b3831d150a4562256c2bd05c6302a255d2c11e3905ae61f816b1add129e1a2922e884310841bd439f873e)))) (q (q (q (ReplayFast.packedGroup 6 0x42616a818c80370b5416288190efa3ef41f6832b07ae04240598fc3003613ec08e84b917e113ee16a877d058a206419583d70b4e0424059801f216e38e471f84cd03020c3441384030622388a195c2d50efa3ef41f684b51fee2ea41958fc317e10cae16a88190efa0422162c2d510321df47de848f07da042404f803b037216140a78d3e82130b541f68109058a17fc0ab84190a420b2c6fb4245a41a3f1412242c5858a04a2084c12920f62ac2007c00f08a9030e06181831d69030e0ae90e30186130425a84fb097e0e9c09e8461055e2a9c18b8109211e385a084c4c1097e12d4170803f0cea298c1bd40c389f6438c26084bf096a04f40ab8461055e0d748e683a7154e1bec1ff832b1d0a2f946a98d1b1d3239d406191d5105a1eec0848c750d5515662ac84a08b2b0d740a380388b23097c466423f8c9208fc006458f8c9207d2206c47303a1002e005840c845b002c11642b380160aca05bc00b016d162e00588128b13002c43445878016330a2c2c00b0dc1160e0058a56863f002c18f4135801604d22bec00b197115ce005875e8ad7002c6274567801632a22b2c00b176115860058f428abf002c5db455d801631622acc00b11cd0e36005838c8737002c1cd454f801626ca2a5c00b15211526005876e8a83002c8db453f801644ba29ec00b26c514e600593528a4b002c974452180164b1a28fc00b1ee11476005889c8a37002c450451980161a0a289c00b0d11143e0058a5a8a1b002c404450b801626ba284c00b134d141600589f88a03002c4b144ff8016296227bc00b141913d60058a1e89e7002c52444f1801628a2277c00b147113ae0058a1089cb002c51a44d38016265a256c00b130112860058a4e893f002c4d144918016284a245c00b14bd121e00589c288df002c53344698016276a233c00b1411118e0058a1a88ab002c511443f80162982215c00b1439106e0058a0a8813002c50743ff801627da1eec00b14c90f66005893087a3002c3e643c780161f221cfc00b13f90e760058a3a8733002c51b4397801629721c9c00b12d90e4600589768717002c4c9437b8016271a1b6c00b13e10d6e00589d8869b002c4d043378016254a198c00b13d90cae00588208653002c47142fd801623fa17cc00b11e50bc6005892485db002c49442eb801628c216dc00b14090b4600589e4856f002c50c412382c2050c09140a78c92180426a80a68563002c20442958016244a137c00b121109ae005892c84b309ac94b42419f1e42fc1ec8241040a19242fa42419f1e42fc1ec8497040a173400a41e3801624fa0e1c00b01b60a2c49f41a98c620b542488b868193078c0eb87fc80d309941a58071058e079463e8a6f239a06a415882b70bfa18dc198842703ca01a406480470ade158c97040c988ce038c10d842700d201c4064848102b63f0c02e81c305f20c4c98084b71645089e319841a83eb058c0b383f9093d06f62e185cf09b906e6915920d099906c62ac837a82ab0b54938410f8016233a07cc00b03e902d632388b9033221ec331860680c316842bf8ce9079e3c84955839d266209540de856b06da018405a81b901aa044c1fe84cd01af05741e240d58016230205ac5a11e42095c2bf83cf073a01847c5846d06da455c2888b4d266233a424e85a905be234494881b721da38c471481691c46312c39882ed017a0f1a030c00b21b215fc1e7839d01aa0db42d08f2104aa4cc49558ce900c213340ae9025054e2302030c5a11e42095c2bf83cf073a02d47c590d901aa09540de8b4d2662455c9558ce900c2035c3358ff700160e742b58b4d01f2044c46040f98aca2ef206bc5a11ef63d3494885f10a0213d48b740b5a1b2168405a40d58b423c8412a81bd0efa126a05acf2104aa126c0de40ad8b420b445dd40658016025c05b404782ae1202018c4a12531003e005810d1389002e018800f1be2381406d80650016003c87c88b48063011c05680650062237c33c85e9115d00c605680650016003c70280b50cf2207c06a89070062193438940d589160194005800f268e447445a40b5808e0194005800f120a1e3c17e8940812b12141de843e808f02d4032800b001e22d445b83e9008e0254457404780ca02d400788b7001622d402385ed116102d62d480b51be2035c0078e0507d2025406a40d7815a019400582f1120d0356056806500161c1205ac11300ca002c6f8905d0ea215cc0aa80b50e561d9448340b58b52019400588d701aa06c446940ad801e381405680b500ca152c3a2869513f623c40079060816b02b4032800b001e2404483861d116a37c407c88d6815b0194461800b00ca242c0078915090a0fa46f888e51f663c9c3a59061125d0106228904f0e662aea01ec041007a107200cc4ad1ad1002e0078e05016a002c12080db02fe4abc032800f116222cc2288019117a0ef401d822704de0b7445640198cf23c12005c00f00ca090445b80d7016a162400790570482019405a800f2626052c0bf88b104b241cc3d586cf02e602b414587b302e200f43d286f30c0218140fc80e300ba0b6c24c82eb04c6098420a800b0d920064161810e84b3019412088c281af090406d40b5816a490412080db00ca035c46188b10d3222ba07cd34709163d7a06bc06504b102d61208065052a02d400783d90d0e09643268e3102fe) (ReplayFast.packedGroup 6 0xca1b6cbc900650d3e5f68032841316a4104433587ae00ca193ca7d00650c6e1938032860313b401942ffa06a00ca176cb7b00650b4e3338032829b053401942cfa1b200ca163d36d00650b162a0803285633c8401942a1878200ca14fc52300650a76873803285374b4401942839e5600ca139c46d006509c6767803284bb209c01941bb837600ca12bd333006506260c4803284ab202c019417b82f600ca129d2cb006509367108032848316a43b8423b89aa00ca055c0ab00650886251803284273d6c01942119e5e00ca107c52d0065082e29a803283ef14cc01941f38a6200ca0f7c52f006507b612b803283cf175c01941e58baa00ca0f0c5d30065077e2e8803283b3173c01941d38b9a00ca0e7c5cb006506c62e48032835b1684019419b8b3e00ca0cbc59d006506462c08032830f15fc01941798af600ca0b4c253006505462ec8032828b0f3c019413f8b5214da09cc255006504ce2f08032825b177401941218bc600ca08cccb11cd101161018044815b01c40564111896e0902083c599095d03a616a81de810f044c04340e788ee221206cc2d5224d03060fb85948147079c16f409f83da0972022c01d12f900ce06c8399029e00cc2798565209a3c9c3a590610f1d00ce158803307ba1e3c30e80d90732400c1b684d3013e20f4269809f01820bb493c8107014a028c02283cb0361036606c83dd01ce03041a584d281cf160c3c740d98182124c1588fc08183030446680d9058a0f7206cc41b0856166c31386590f4e1cbc06c8fff0f1d036606088cd08560c5418e8e9f072d030614380d901820f7206cc78f12f610aa060c0d90562030206cc42b0b161e3c27988cd021a144c0889027101d030600d88cd08560434060866b01ce1e3a060c42b119a03043c6839881830fac0868591029e418c37486230f1d01ce1e784cd256a01ca05fd0dd1c0902ee30e862709e9024e1a683ff0fc21bea042c1ad124d01de5ea8c8680a70c14135404b9f9e38a2017c02f009635fc1718df700a6056c03b888101de021203bc15100ee021685b8b2e80a7012c029816680ef08347f04053809635fc5e880bf05c637dc0178113005203fc1398dad00a601ac7e18c4b00ee024c35586d7211636dc14f8b2e80a704fc0f98b6111f204e4720404b8052055c64d8e3f01b2101c1058e408093101c71c402f816e0e4471f802f090a12b2017c0b70722052c00d81dd173a1402014c04917a200bc5e08d7f0052060c720849d007e03040038e39028612e471f8e31070a21541a286b10e460f2456d8403049a388a014c03f00922f440608029005e2f046bf80071c72050c75f8c97019a38c408c8c4b01761aac35386a90d66390485c8169009604b42538c9b1a3233d2025cb6103b207840e98dad1c8636dc274850321c206442124049805e2f046bf80071c72057464d84071c7d00be0e78df6803304bc0998d9880170efc1de837a80132cbc8e08128800f40a40c184b50982001c039845706aa030c6664007800e40a40048145001645e400c400ba05212fc0048ae7028a060c2118007096a13040bc8cbb215a00641aa800a8033060c1448893145e29da003d0290012130425f8cbb03fa00bc00c8779215a001a00cc009205200640178f1f03fa0b7c14e829b0532130425a84bf028a0cdc0248457158e084c55385551db501260e583551fb5001e814801909820b7c14d829903060b1c164845706aa030c65282cf018605140c18911096a130425f8006805f40a400c82df05360a640c184b5098212fc11d80730452115c1aa834f018632940034019a052006c0aa80c30c8e002425a84c1003207cc0f792230cde17c42ff85fd05060e5200cc02f2051002681484c1003207bc0a2800905120d5425a8ccc805f0c5c8124019a05200bc22b801903060b2406a4019a052115c02484c1097e083c00c804b02aa0b7a025cadb013d00be017804b058e0352025c0c3028a0f84169402f828a2e7a005cb130015006610785e2800f37146378d1b196a3a645eb8e851cea075c0908006801307bc65040058c6e141a001c0030032058c1f18166800700bc00c831b178a02fc01f8003000a0ac42e98dcf0012012c6e884a51c09012e0fb91c50b2900262d48bc5093a374c1c283c90e3e1aa404c4005863600bc01f8bc5000a373c1588c79193a00241d18dd3070a0ca2004c17f0529001618d803f000a3744004804b00a3159c70240099662044c004804b896e3752004c2b10b82173428c86311c2608842ab80e8800b00640a3835880070c6c017803f178a02fc00c933900a22f141088da90096322c001800500121ab2025cda900a60cd4598811304e203fc02586ab0dae065c0cd908b030e136c1808db11b9a07941798085054210ea025cda900a2012c0298335005202641bc82ff1b9a0c4c6e988550562373c2e991fa86370b94017c1671afe0ac400c831b04d603541b8859f005d0dc61ec8d7f0a3209ac15882bd0c3a1eec17e809704de400c194808306e20e8a017c01b052a2bdc089827108a635dc017845b07fa3a6a1dbc56f20f106ae16a81ab224d08161018205047d0cae1db8e7c858b0ac43be425b84b63d9215cc2b91d010a8e03e858d014a017c041420d8c9220f4151404587e6011410642b58bc60ad42f040bd817a05ca07dc5ef01f649720c6c3e90851)) (q (ReplayFast.packedGroup 6 0x4e448b80d480b70054001818105aa0534095805b0bfe0bb420c80d4803f12242c240158006060400a82d503360ac400f812d02f20d841e2401f85aa066c1588003030606041749123002a007a03bc34901a900b60f981ef0071007e16a83c4802b0b541398fb923ba0482001c00302c2000c96282d504e647345de80038006000400f815b05aa0054266864705422d4c073801b0106023411082730cd6191c0fa8b22803f000c0008b5305aa005400f82a101ce066c323830905fe059a00fc0030c8e000416a8015099a0a845a980e707c2023400f823b0675007e001864700020b5400a84cd05422d4c07383e1011a16b200ac0150006006c33580010c8e059408984b105aa0f8c06a4015800600045a7815b0036020c04783a316a6191c0cd84dd02f22d940c884b101d64b7413991bd028219ac16a801507ba3c4c08183f903ea10b400f822f05c610f200fc6fb07a60f54086810e802b000c25882d50242037c0608b22800709cc16a8001025613247fb8003002a03ac96e8aaa802b0b5409584c9000609cc7fb801b11720504114836d08c1000e13982d5025613247fb82570036191c00188b904520e5411d8eb880070b54095827309923fdc11c84ca8003066c00082d5035609cc2478227000613245d481091fee49941d784cb1f86020456b81d508162dca001c19b000203642ff822703c20422000c02d002a124c092819b0006055c0ac801f215e01dc334854b03b238141eb80010ace02dc13d82070a7a38ca03bc003002a055c0cd80770efa19c42ff81d280ef000c016801f215e00540ab8477016e066c323827b036a05e42e2401f80060054016815323e6055c23a8493033601fc05b827f054e09ec2ff8267013a007c48b8077056a45345228372813b0494016801508ea000c03f84930cd201446e882e11be501fe2b48ebe80ef081448b401f800600540ac82d2802f2e2c03b8407260d000e092802d0926005423a84770c8e02dc21680f10006110c915823b017e4c1a001c02d002a11d405b842d092603c470281250cd2005c7e290b70005005e2b383b0802b00b42498125013a19a47028015002e42dc2b383f115b1005604e802d0cd2124c00f864723e601fc06691e11f1608ec0c2801d011201bc09e8425002a24740bc81d9047a26b40d781cd199202da03fc02d013a38143348493024a066c2b38c4516ce01fa04ec02d0926066c323809d0ce24a042fe80b120f62ac412a8480816338140cd9281005a124c00b832317e1027604e80b1005a19ac092802d0926014470286470902103412a801706e614041958336816300b42498125033611cc3be818b02f23dac058837300a215cc72e8e8d1cfa203c1be834c816300b43be8abd024a38142499315139e0c9204ec19b01dd007e05a877d005a124c09286691c0a007c00b8143192e3afc0698569236a0f5c62389cf1889007e01680b50cd202740c481110c66124c092819b0c8e011405880b31f16007c00a842521de05e41e682c9016d02c60cd81ed016215a484a83f5047d02762498089046202cc04e8568816b049c19f936b259242ec05a4127805a049470292c9211e3afc1ed8017216e124c60486610b1d02d67028017805a005c0168493024a02d42b38ad481df061c09340b5805a19a405a802d09261df40c489c9023502d601681250cd23022016d2c1033603bc0b781991c0a049432380b504d2444429082cb0ab634c4016823302d502d60cd80ef02de06648ad8e05024a071c45c909702362724476802d016a14820e3c0ef02de3814092847f1f1e1ed20ccce131d362bc4191819882df03bc092847d08fe456c77383f706ea455470291e110be273c6a58d1102de318a077c125033603bc33b8e9b0bfe071c0f0c15703a7106405b41c798323812077c0e3040603bc8f981c7215e40942d9829916b1071e077815302ae499408ac2a7016d03be08a80ef1c0a04943238c070f6a074c1198567042d045625580ef824a0e84077806725823d52077c1e1024a0e84077819b1c260fbc98682dd022a01bc78b8375038e3e320f0c19b024a0e847968a471c0a07843da4125824a116a184c9b90bf6059a12ac55b019e0e52102c113064e09541cb83090409084628c8e40825718cc10840e18276044c09580e1055a15c2121c51904850e567c78394843b2b3c63f41e9884e0312097d045093502666578099049d006600c87e31add04ae089842101c104960f480b6810b19a413c4019825e049400c812b160a335c0428c84806f064401b821c85ff0bfc090837118c103d607785f701ea10ca21dc4770475107e20f845a885703e43be41bd837a247a214c839059900ce9a5803280a7014c019407380e600ca15ac2b500650cbe197803284b7096c01940ad815a00ca113c227006501860308032837b06f401940a7814e00ca182c3050065087610e8032867f0cfc0194425888a00ca00ac0150065086610c803286c30d84019432d865a00ca20dd305006500de01b8032813f16a404f41fb8b5207ea1fed30900650fce8a8803287db135c019430d861a00ca1f1ccbb00650e8e1d1803287c316f401943dd8b7e00ca1ebd30300650c861908032832716a40c943cfa40a00ca1e5ccb700650ba61748032878316a465343998c0a00ca1cbc60100650e5658e8032871b16a41c64371a642) (ReplayFast.packedGroup 6 0x44c00c848d0c92000c8e6815f216e04a416f80e10c1606b415484cd08e6062c0ef84388013012c271802100ba006432481cf019e00241ae84b1091a11840a083ed08ee058202ec019091a012c8ef835d0962138c010803f035a04cc0bc831308c205044648b35081637fc15d8d868097138c0108019091a192400184cd03ce06c401f81351b3a0b9c7078e39212e08cc9834049905a1d6427b40338a9a1d62010c019097612d4010815708ea123c32480b700660d2416f40339c7e00960248c9a8043006425d84b5004a00841e28025051200642468ed3004212d425c84bb091e473402580b700d20b7a012c0b700d601bc0198025003a006425a84b909761234247807124d604fc80c8225007e035c553824880972ac485b8aa700961bea019c02500de01ac00c84b5097212ec246848f06be00cc089805d00ce21dc935807185be388c71c84031c7d019e00c84bb091a123c32484811f163a745588a8b05bd01763249155236a482c08d826d1d3900ce0128019096a12ec2468033239a0f12019c019097612d4012805d22f22bec019852080bb01bc0358f8b01da0f12019c019097212d4012835f091a00cc240926b10ed00ce9358e9c804b0064012830706ae12347fe807100de007425a84b90976192405b83a925da027c01f8bfd19fa046420b82fc804340249548480803b007400c84b90976060c0c081ad0619007600e815d003212340108025096a12e425d849d154e1bec019844d105900ce72e8d4d17c201e473e401d80420074012d2b31ed6120200ec01d0031008600c8157096a12ec1e280190042055c25c84bb0066009414483130416048459080d4804b00940388307035e035448b867304ca4092019c019097212ec1f140218032056425c84bb00420c2c1ab831100d601bc1968121061a017491681a30431008600c8157003b12d425d83c480330194033801901c600748f08181004200cc04084c48067499400c80e3003a001c0618114804300840338019083605648ad40218032130c26080e300424554033807b003a478493280b70376020c539818f033e0a240d6923b24a600cc0f283cc8107099c3398c49248a0b7a040c0ad0155019e00c80f900f6038c932818300ce082404082df248a02dc04b9279033e069492983c3027e2c4a040c0f91c81019e07c8e41003201ec071801d23c20b7c92281c5016e49e40cf8067018a055c041406781c6006403d82df248a03e42628181033e019a03dc0190302038c001815505aa042401d84c502ae02dc1338673086a019e0d2811f09bd006603280e3003a02040338019016601ac0688461098d006605b8081117223ac03380e304060074324811300f60064046924505264ce423c933d175203e4053408d85be03a4001401981022aac040926500f6473c5748b7311d6038c00e82d5097a0b7c9299245038a49e412c81a5033e17f48b7900b08f62acc5b283b701920d1c0ea92db121e2c7c1c380190f3501ee071808111d6019c26384c905aa0b7c922819f01f202aa033c0e3003a01bc03380b311d6023405b807b0992052416a82c905bd01ee93280e3003a01ec03380b315ae2dcc037814705020694187840b03a9023608080b681070edc23f408181c6080c010811d0102007408b806701664a6426491cd098e0aa415281670106064c0a84083899203e4019408181c60084209811c80ff144417b839a809b011400182d50efa043c0f181a1043600d2022c07f010238140bf804d0a1613bc2169347008a052c216864705ba4b0424a841f085e186c6bb85b3188901162779347006a066c323877d05ba4b040228495083e01540de8d38809b38140bf808100fe053c041842d07ca053c01a817f090a013423587470da205cc16e80a9042609aa041c04d090d0206702807f072205fc06d83890a0101fe00080152086381486a80b90926159c6ce90d31cfa10ac2a7405b8a3e47ac15c4035803601d401a805b05aa0204041877d00fd020e2d1862f1f921d044ac808c810301d402d803505aa053c00d808101061134046c77d0ae5020e01d82d51d1e35345a981b90666319473683ab1cfa1df425c8f1d260d02060a7803b0a0a01fc2268e8f1a9a1344280407f8516127a03ac15500b700d4889801a806b10ac2c2401b80b6168c277801b10b600d200dc4ef04d6016c00d807505aa13d42d1862f0c8e11743be84a9090e06dc148407580b6125407c900680b709ac02d801b09de13dc16a86470b4e05543be845d09ea0c7c74e8487029e350c0868f1d1a09016e27780358c2e025427b401b905a13bc00d80350915006e27b84ef029e20b41dc81070b4e13d442d801a806b0d9431785a309ee0bbc3a18035269a185c42d84f48037076c30b40158a3203e400040038006060c00a815d03020b54000819b003601d418b805a80eb0514186825c80b7007c416828b0699006e001818304e60054061815702ba47340c082d5003612740cd8647062e0a7c040808d09720c34041825d00b602a48f0822900fe01d41b080dd1a81016e02d87ee811b0b5474a407f84e60b54323801b053e020424e819b09720c3412e808300f201fc1b0912304524ac463487ef187a18ec135408380b639e2040c05b17bd01fe72b805b8ae61134135401580060c5c001818103360b540c1805b09720c3400a92b107c6))) (q (q (ReplayFast.packedGroup 6 0xfe1bc8014807707740268287038500ce087828b04d500960528e3f202e498c1a9858d06de01f40d382f300be42fc59780471f72009200dc83d06fe018a00ac00d002a0efc24e800b04f247ac2ac8e80802b002c250800d002a01941ce822d0f3a1d0c388840907721fe443082fb0a1e0f6480c81dc802b002c00a82df002a002c00781dd01e2138c67a4015801611540068015087e18ac204836307720a14345850f0a220f6417b81dc802b002c0068e9f062a4324288840900660b5a005c02b003647ac00d803f0016005401d805101f239f201fc01b001600fc278850b09d614e4020828f0236112401d8318808313c400683bf0076010473d83a51c55010622484ea807f002c01f801b001a076c248403f8036011412f862d07d604340a781c120c61ba4146401b8056006c0358584803701ac005802b009a15cc1a0801a8017002c035807480470d8c1b2839e8017008c249800b00b5008e07c8fc0801b0cdc194800d00f200fc1ff80410df618c4005805b092608545a38268801b07f401f83ff0b4e044c03c8045050e010437d86310c8e06440b4823b04b6403c02c8055001a0d4401182f5065e218c3348066808300fc1ff8041082a01e4234804502fe0434143823706b60054038807b19ae364c147811a80f701c401f83ff00f201042348045046e0d6c00a8287021a10541e0907b1a1101c601f83ff00f201042348045046e0d6c00a8287021a05fc20a91eb151a04c4042907b00e1010603c8469007e0ffc000835b008a20b455d8041057e1cd42f386ed20d501e601f83ff00d60d6c026828703521bec1a0882c80e30434676406b891e0062033c34f247e0dc201fc03f0ad5014e8f5800b1c6100fe19b8067105a014c234834b0df6114432a851904ca41cc3d3872f0e920ca4035819108b6497482083f300f238e46e182bd05c2041415581fd0d4a469401f405380a600240334053905a01c437d84e70f4e1cbc32a837b00a63ffa03cc7490e5e3ffc3cf83f309f20cc2038c06500cf019c1ad406b905a15ac30e861109ce200c13287a705a21d2417b92731fa5019e0a7905f1f920dea025c6470b4e117200ec56d040207fc1c1400b80160e3200ac01d255e381400a800100ce012c23a803b076a00746048609016e01c4080815d030a0e9c232806b05e501c6091827e80cf0ed400e90170dfa019c0ac815708ca47cc06a842d204a245a034d1f30189019e00a83b5000200ec220404b803a402c00e83b50bfa456c702823502b2437c00a866e80570a1c026401d80020e340058000802f12cc00c4009803a0064246802b002e473400483350096000c01e889e802f00ac00484cd009600643248003177a2cbc21d82df01aa005c08080690155005e015804b002e0026025802b001200642468649093a111c2588ba900ce02ec5de8b8b1622196c3d3872f00e210ec5da4071995e093c1c286fb1de60ce41e4871f0d520262025c01d00560064246804b09622ea403880671f862eba025c01d0c9200ac12a81b90476012c06a4071803a006485b802b091a01b45d4836d1f864d0c01c406782761184905835d079501761c9831d0715014e18a86fb0afa0c7474f8330807b06b40b480a3042500ae0048019091a02ec02e865b0f4e1cbc015882d09ea13dc1f3859b007a3bcc3f08315063e3a7c243403d89ee166c00c848d09ea0f9c1b180bb0cb61e9c39787a90e32101c2028053007a0ecc0b6841c807b006424684f507ce13dc05d865b0f561b3c3d387a90eba12ec25b8003062a0c7c20b819700ce05dc0a58071090e0014288820f007901c600c848d050e0b7c14b40678032123427b831f062a13d41d58e9f090e0b7c5a88cbc80a7006424684f509ee02ec32d87ab0d9e12ec25b8053062a105c0b88175029602a41d58be7239a2bb2029c019091a02ec32d87a90e3213dc2cd84f507ce0d8c3d586cf0f4e1cbc3ae84b7075a41fc24380b700a60994135851102f600f678a84fe80570064004848d00561bec03c8019091a02ec32d87a90eba1e9c143803d04ca0bf40bd82b70dea15e427084630a22152201ec019091a0e4a015c0190012123405d865b0f4e1cbc3d487190eba000c4bd83e70f7600f416082c300560dec24f850107e6099423386f505b605ec17c402b8e921e7c3978fff067a410422683e712f61844393859b0802019c1f980930a1a00aa033c7c3066200ae1dd802b0d3a104437283030a4d017600c8009091a02ec32d87a70e5e1bac3d487190eba12cc25d84b700ce01c400c865b0f4e1d243978727091a01742b94079803212342b94071817620b427a84f70a36121c28e83e70b3604343f089190776113c225848b01b6044c03882750a5101c64168f1509fe0a74107829b044638f2033c0190012123405d865b0f521d9c3ae84bb096e019c41684f509ee01c478a878909fe094c24540718a22432405d865b0f521c6427b859b077613d41f383630a3a146c3d3872f09160c7c890840f080210741d9834503ae113c4d5816d0a563ff4994406780e2006425d848d0c920e4c03382fc80e3002400c848d0176196c3d387490e5e1c9c25984bb096e0172033c43b041a067202ec44d10a217bc820879f24ba365c73c83430582031c015400980120174176805d0012006425b830480bb000c1ec404b80962ef406581628097) (ReplayFast.packedGroup 6 0x2c0098e05082a138c002802d806a09c2002c415008e00cc3108021001a01247ba803d0052002c0f58a9300560c540cb820f0009004e24e8012803f00540258011003e20f4025800b0022007c132803705660dfc055830503fa096c0164037806e012c005801109c605ec2c48489125613ba008c00b002100de0058037001a01f41634037809a06040058183006e012c159804b06f2122400f804909de0994495858908463f4a026c04b05460034005801f107a0dfc05583e280970054025800b0011012e00583fc800300040974049800208b2023c00102690116000855e808700041624041800214fa01fc001093100f6000850e806b000424d4033800211ba018c00108a900ae000843e80530004204402580020f62010c0010739005600085190026005424c802106960b7c0128029005e000424c9213156210dc206402980021924005920d04aa484a012c001002a1264009802106960b7c28c8fa51c09008605b8012802b004c00a80251dce000400a90290a320084702402580021464005815302ae05645a380e3016e099c33982a72052069485783c506420d8200ac0010026192428c800b002a3904555802501ea00f4079811301a900960008519002a2aac0098e05262600944e4813b11d9009600080130a3200545558e41001600942418027055a074401e80d4804f000416f40258c9217dc2fe83ef0ae1005600080130c9214640058e051c8208a41ca80150486120c2fb85fd07de00c4010c5671d1d00567028fc3245633e2009c0150002125c28c8e410002146424b80251742002c0108187004e158c014801313d500a6005804f16ce04ca013c0010016061c28c8ba107da004c02789ea804b000428c84971742002c8f08089035a08440458021030e0e02010c0010a32125c5d0800b001a0dcc7428025004208a41ca83ec8043000428c80210002146407e8159026e27aa012c00106e6003424b8519001605e40c8802501fa034c0e5806f246d009600085191d0a0034010cbe5070a3a5200ac0010a32125c7bb8e048027000416f800b035a061c5a98b4f09ba009c07b80eb0016093403b4003841e0c9c7fe83ce80030054010800b0002064400980030336191c02282870b0a12140a7818d14da07e42a8874301b6042c3ae8711049a13fc7d4800c802b004c00580030002011400a82870b0900860158032802b4dc4811906c8027002c0018e0480230934006400f8c2202ec2f2800b0a420afc089850b0a1212247f9879d08be1d040bc8b44800f051c003846106aa002c8ef806d08b63bbc089830123ca12cc00c82af06b20af422384e30176003c30885e4801f13d427f84ef09ee3dd42cd800d0de24adc002831e800f002c0a3800723be116c5d492310006048403980090936132a005c0110016003c1c84011801e02da005c00b0b2619743d28f11001e3f24280400f801e00441bf801301f2009401040138016003c00880150b2619743d487a50eb63c4427b8fc909de09440098048804b2d8404340218042090480c813e8043003c07c807f1c850046010800b0caa0b7c012800d002215d426792330f52164c011855301f200bc16c8d3e8043002c32a82df004a00a40108065052e03e401740298016195413c8052804b009400592330f4a3c440148fc9093d00a6012800b24661e9412f871a804b009400a84ee804b002c32a800f05be1634052809b004a405c07184b704f1004600780110a220bdc00a84fe8023002c91987a90eb6003c00882470052415478f800d0eb20b6a014c00f001648cc3d4875b0022091c0148f1f001900a600592330f421ea2008c00f0016164c00885430a8e15dc2ba83b5001a01f480b845f05d6053c7534015801e002c27387a90eb6200c1fd801505c200a413e845f002201f42bb800c8053003c0058015057a0b8427387a70e921ea43ad802900271444009402984ca3f4c308861d0c7a00449a384290a49005600584e70f4e1d2400a861103650056005800f07f6144413e8013a19201fa007c00f0016164c00980650cba1ea43b3801505fa035417c864900520bc474f90c901ca2a2a014d34904d500560058593001e004c032865d0f4a195416f859301aa043c17e80f10aba18a412f83e70fc233c456187848027002c32a827900260b7c14a802902fe01a46bf40138016164c06a800f069619743d387490e5e0a5417e86271d660c5474f82f10a7609aa007c00b0b260f441e3826f0d22053c1f4865d20be1a8c23883690f521e943d58fc90a8a0dac3ad871b0d9e17ac13082630d1e1adc390800f04960b940578172801f004c00892bf02fa02f2005c00f001601ac01a400b801e01341438033001e381407c90d50016012c26c8075177d003e1ec803f001e0ed401d8015202e0a8a01fc03f008e005201fc015007e003c1da803b06f2157c13281e90036405c020403f8942003c1de8408801f00ec0fd800f094205fc01f8015008e010c6ca8d7f1616211410f822b1b4e43241c7904b0ac1011e78f83d8808720f47a4403f801e12840bf81fb05be38c48698d7e801f157c00a803b001e0f6400dc63900ca044c00d82cd100203fc421400f807600fc006800f00820dbc00d83d88083003401d81fb07b210a41bf82a3000e126c021400f807e00340fd800f00824c2c83d8ff709361322020c2df19e9)) (q (ReplayFast.packedGroup 5 0x9940d680430862015a001c0150016001406d806500060e4c28090730f761e9c290872f07e601747ff4005802a001c007800d000a1404008801b05f100462c38002800b004400287a51e223f242c24011802a003c0068007000a1e947888fc90722006c137400f800e008c00287a90eba1c44015858500160e44000826f0322007c00e8fa9004a0bac0fb82f6800f002c00380210176196c3d3872f005213ac277802d089a003400783f309ca10041cf4007800602ec014802d0021000600a8013001a000400b8459000602ec003883d004d004e00a8001030200c415180150016005c0a38007028200c466480010052004c0f8806080630054000802900261444001801708b2036c1c9850124061e7a000c00b002a005c0a0814708b2001c00c84b3096200c40c380130002405c0f88cc901a9005e00a800b002e00e40148019001212dc80b80d480730054005801701b6000c30e81810542003400480278a021dec1c84017907a001e00580150302005c00380350011001e00580150006060400b81c3000e0a842c2800d0b0e3f447914017838600540138017000d009e00a81810276051c0138bf1048a2cba01bc015041a42dc00c864908ea056c1a4821d080e0ec201ac00b002a0ff420d90b704d60194046930b0ae611341d84033802a002c0a2818707d900c60058009002900b6005802d00290096012837f007100ae7e880048053000c00380db0722187406a800b00060934008d0030019001e003826f0016000c00384ef0c3a007c2c2826506fe20f40bd82eb005219643d487a70eba1c9c3a480fb09d6009401c831b09ca1bd400840298006166c1cf4007800e007c0a783e900060be41b383de804b002c00e825a800f21c40014005800641cc79184f680070114002803107ce00a4003803d000600ac019804709f9000e0058637032e001c01e8025000a00c4001800d0066011c3108725003e00ea003c00b004a00140188029008e001c129802a800f0f9c54a851105ee00ea002c0070009000e0028003000f019400a400380160014001900b0dfa00fc27181450836056c0ac84cd000e31f405b4003801600141f7804700620fd41fb85fd07ca17dc0198029000600ac54a84fd0a2200f418083990016038c13b841b007d000e0058187032e0ddc0e48003037d00160198021000a00d4024800d0c220fa43ce803b0e820094132872712dd00d601d807d0049001601a8e05008200140188021007a00ec01b800d0096002c0a78025109200740ca8218809700f40108041006a381401b800d012221342888515219200aa01bc00b058e009201ac49d0029004e0058282800b) (q (ReplayFast.packedGroup 1 0xe0058015000a000c0008065003200241b7920b083642dc25d84b3000e3e4428b80370069001e00a800b08360284167836f030e1924000808d0b8a) (ReplayFast.packedGroup 0 0x2c00a80050032019432480010012106c1b790b72416000c019802f1561)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29291 : (runProg 6 (evenMask 217) (s29291,get4 s29291 0) p29291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h30 h32 h42 h47 h64 h78 h87 h93 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u26 := (R u32 (R u30 (R u29 Z1501 29) 30) 32)
  have u22 := (R u32 (R u30 (R u29 Z1502 29) 30) 32)
  have u62 := (R u32 (R u30 (R u29 Z1504 29) 30) 32)
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s29291 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4346,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1059 117),(R (R Z5736 u62 62) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u42 Z2141 42),(R Z6914 u47 47),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2939 121),(R Z7717 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4683 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,Z6034,Z1338,Z1338⟩,⟨(R Z2346 u110 110),Z7075,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7839 u64 64) u110 110),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z5165 u22 22),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u42 Z1726 42),(R Z6334 u110 110),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2648,(R Z7274 u110 110),Z2648,Z2648⟩,Z3635⟩,⟨⟨(R u78 Z797 78),(R (R Z5401 u26 26) u62 62),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1937,(R Z6662 u47 47),Z1937,Z1937⟩,⟨(R u117 Z2783 117),Z7462,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4505 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1158 87),(R Z5815 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2219,(R Z6945 u64 64),Z2219,Z2219⟩,⟨(R u57 Z3002 57),(R Z7774 u31 31),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4723 u62 62) u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1376,(R Z6100 u64 64),Z1376,Z1376⟩,⟨Z2467,(R Z7148 u110 110),Z2467,Z2467⟩,Z3355⟩,⟨⟨(R u4 Z548 4),(R Z5183 u22 22),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1788,Z6418,Z1788,Z1788⟩,⟨Z2679,Z7296,Z2679,Z2679⟩,Z3691⟩,⟨⟨Z895,(R Z5452 u62 62),Z895,Z895⟩,⟨Z1973,(R (R Z6708 u47 47) u64 64),Z1973,Z1973⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7485 u64 64) u110 110),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4552 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1179 87),(R Z5841 u62 62),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2239,(R Z6991 u64 64),Z2239,Z2239⟩,⟨(R Z3075 u64 64),(R (R (R Z7795 u31 31) u47 47) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5086 u22 22) u26 26) u62 62),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1412 32),Z6190,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2499,(R Z7184 u110 110),Z2499,Z2499⟩,Z3420⟩,⟨⟨(R u68 Z587 68),(R Z5326 u26 26),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1833 4),(R Z6498 u31 31),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u124 124),(R Z7373 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3737⟩,⟨⟨(R u87 Z944 87),(R Z5504 u62 62),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z2046,(R Z6790 u47 47),Z2046,Z2046⟩,⟨Z2893,(R Z7624 u47 47),Z2893,Z2893⟩,(R Z4166 u22 22)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4638 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5868 u62 62),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7027 u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3243,(R (R Z7814 u64 64) u110 110),Z3243,Z3243⟩⟩,⟨⟨Z387,(R (R Z5135 u22 22) u124 124),Z387,Z387⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6270,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2582,(R Z7226 u64 64),Z2582,Z2582⟩,Z3505⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R Z5370 u26 26) u103 103) u124 124),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1871,(R (R Z6600 u31 31) u64 64),Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z7429,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3784⟩,⟨⟨(R u4 Z989 4),Z5694,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2081 u103 103),(R Z6877 u64 64),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2909,(R Z7674 u110 110),Z2909,Z2909⟩,(R Z4293 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4361 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R Z5745 u62 62) u103 103),Z1105,Z1105⟩,⟨(R u42 Z2151 42),(R Z6923 u31 31),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2944 121),(R Z7722 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4692,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1349,Z6052,Z1349,Z1349⟩,⟨(R u42 Z2353 42),Z7087,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7843 u47 47) u110 110),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z5170 u22 22) u62 62),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1744,(R Z6346 u64 64),Z1744,Z1744⟩,⟨Z2661,(R Z7280 u47 47),Z2661,Z2661⟩,Z3651⟩,⟨⟨(R u1 Z814 1),(R (R Z5405 u26 26) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,(R Z6674 u110 110),Z1945,Z1945⟩,⟨(R u117 Z2787 117),Z7469,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4518 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1163 87),(R Z5821 u62 62),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2224,Z6963,Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R (R Z7781 u31 31) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z281,(R Z4730 u62 62),Z281,Z281⟩,⟨Z1384,Z6114,Z1384,Z1384⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7159 u110 110),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3373⟩,⟨⟨(R u4 Z557 4),(R (R Z5188 u22 22) u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1805,(R Z6446 u64 64),Z1805,Z1805⟩,⟨Z2691,(R Z7304 u47 47),Z2691,Z2691⟩,Z3712⟩,⟨⟨Z905,Z5481,Z905,Z905⟩,⟨Z1981,Z6725,Z1981,Z1981⟩,⟨Z2859,(R Z7503 u31 31),Z2859,Z2859⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4602,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1200 32),(R Z5848 u62 62),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2243 42),(R (R Z7006 u31 31) u47 47),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7801,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z5095 u22 22),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1423,Z6210,Z1423,Z1423⟩,⟨(R Z2503 u110 110),Z7190,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3427⟩,⟨⟨Z595,(R Z5356 u26 26),Z595,Z595⟩,⟨(R u4 Z1838 4),(R Z6518 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z7388 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3756⟩,⟨⟨Z958,Z5674,Z958,Z958⟩,⟨Z2056,Z6831,Z2056,Z2056⟩,⟨Z2897,Z7637,Z2897,Z2897⟩,(R (R Z4181 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4652,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z5954,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z7032 u110 110),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3247,(R Z7822 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5140 u22 22) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6286,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2601,(R Z7245 u47 47),Z2601,Z2601⟩,Z3574⟩,⟨⟨(R u15 Z706 15),(R Z5386 u26 26),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 Z1888 53),(R Z6614 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),(R Z7435 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3791⟩,⟨⟨(R u68 Z1004 68),Z5698,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6892 u31 31),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2921 57),(R Z7681 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4300 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4472 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u94 94),(R Z5794 u62 62),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u42 Z2160 42),(R Z6931 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7727 u47 47) u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z228,(R Z4701 u62 62),Z228,Z228⟩,⟨(R Z1367 u31 31),Z6070,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2433,Z7123,Z2433,Z2433⟩,⟨Z3323,(R Z7848 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z522,(R (R Z5175 u22 22) u124 124),Z522,Z522⟩,⟨(R Z1763 u106 106),Z6370,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R Z7284 u47 47),Z2666,Z2666⟩,Z3675⟩,⟨⟨(R u65 Z851 65),(R (R Z5409 u26 26) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z6685 u64 64),Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R Z7475 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4532 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1167 87),(R Z5826 u62 62),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2230,(R Z6967 u110 110),Z2230,Z2230⟩,⟨(R u121 Z3037 121),(R (R Z7786 u31 31) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u87 Z310 87),(R (R (R Z5077 u22 22) u26 26) u103 103),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1388,Z6142,Z1388,Z1388⟩,⟨Z2485,(R (R Z7167 u47 47) u110 110),Z2485,Z2485⟩,Z3380⟩,⟨⟨(R u4 Z564 4),(R (R Z5192 u22 22) u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1816 u103 103),(R Z6460 u31 31),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2699,(R Z7350 u47 47),Z2699,Z2699⟩,Z3721⟩,⟨⟨Z914,Z5488,Z914,Z914⟩,⟨(R Z2002 u47 47),Z6743,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2880 u64 64),(R Z7569 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3966 u62 62)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4610 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1211 87),(R Z5854 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2248,(R Z7013 u47 47),Z2248,Z2248⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7805 u47 47),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u68 Z367 68),(R Z5101 u22 22),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6226,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7195,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3467⟩,⟨⟨(R u78 Z632 78),(R (R Z5360 u26 26) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1854 68),(R Z6577 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R (R Z7394 u64 64) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3761⟩,⟨⟨(R u4 Z973 4),(R Z5678 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2071,(R (R Z6855 u31 31) u64 64),Z2071,Z2071⟩,⟨Z2901,(R Z7655 u31 31),Z2901,Z2901⟩,(R Z4188 u22 22)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4666 u62 62),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1317,Z5974,Z1317,Z1317⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7036 u64 64),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3259,(R (R Z7829 u64 64) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5145 u22 22) u103 103) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),Z6302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R (R Z7261 u31 31) u110 110),Z2609,Z2609⟩,Z3585⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5391 u26 26),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u117 Z1907 117),Z6630,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z7443 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3803⟩,⟨⟨(R u68 Z1012 68),(R Z5703 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2123 121),Z6902,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z7697 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4308 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4492,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),(R Z5805 u62 62),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2210 u47 47),Z6940,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7732 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4714 u62 62),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1372,(R Z6086 u110 110),Z1372,Z1372⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7142 u31 31) u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3341,(R (R Z7852 u47 47) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z543,(R Z5179 u22 22),Z543,Z543⟩,⟨Z1773,(R Z6390 u47 47),Z1773,Z1773⟩,⟨Z2671,(R Z7290 u47 47),Z2671,Z2671⟩,Z3684⟩,⟨⟨(R Z888 u26 26),(R Z5414 u26 26),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1966,(R (R Z6698 u64 64) u110 110),Z1966,Z1966⟩,⟨(R u53 Z2818 53),(R Z7480 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3864⟩⟩,⟨⟨⟨Z88,(R (R Z4542 u103 103) u124 124),Z88,Z88⟩,⟨(R u87 Z1175 87),(R (R Z5835 u62 62) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2235,(R Z6981 u64 64),Z2235,Z2235⟩,⟨(R u121 Z3041 121),(R (R Z7790 u31 31) u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5082 u22 22) u26 26),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1392,Z6162,Z1392,Z1392⟩,⟨Z2489,Z7176,Z2489,Z2489⟩,Z3412⟩,⟨⟨(R u68 Z580 68),(R Z5320 u26 26),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1825 4),(R Z6478 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u124 124),(R Z7365 u31 31),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3729⟩,⟨⟨Z926,(R Z5496 u124 124),Z926,Z926⟩,⟨Z2033,(R Z6763 u64 64),Z2033,Z2033⟩,⟨(R Z2885 u64 64),(R Z7615 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4130 u22 22)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4620,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1221,(R (R Z5860 u62 62) u124 124),Z1221,Z1221⟩,⟨Z2275,(R Z7023 u110 110),Z2275,Z2275⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7809 u47 47),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z5131 u22 22),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 (R u29 Z1455 29) 30),Z6246,(R u30 (R u29 Z1455 29) 30),(R u30 (R u29 Z1455 29) 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7200,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩,⟨⟨(R u78 Z680 78),(R (R Z5366 u26 26) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1862 68),(R (R Z6585 u31 31) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z7418,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3776⟩,⟨⟨(R u4 Z982 4),(R Z5685 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2077 u103 103),(R Z6866 u47 47),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2905,(R Z7666 u64 64),Z2905,Z2905⟩,(R Z4280 u26 26)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4676,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1334,Z6010,Z1334,Z1334⟩,⟨Z2339,(R Z7050 u47 47),Z2339,Z2339⟩,⟨Z3292,(R Z7833 u110 110),Z3292,Z3292⟩⟩,⟨⟨Z436,(R Z5159 u22 22),Z436,Z436⟩,⟨Z1706,Z6318,Z1706,Z1706⟩,⟨Z2623,(R Z7268 u110 110),Z2623,Z2623⟩,Z3596⟩,⟨⟨Z758,(R Z5397 u26 26),Z758,Z758⟩,⟨Z1924,Z6646,Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R (R Z7457 u31 31) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3827⟩,⟨⟨Z1023,(R (R Z5723 u62 62) u103 103),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z6908 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),Z7706,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4354,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5739 u103 103),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u42 Z2147 42),(R Z6916 u64 64),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2940 121),Z7718,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4684 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1339 u94 94),Z6042,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2347,Z7076,Z2347,Z2347⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7840 u47 47),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5166 u22 22),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u42 Z1729 42),(R Z6338 u47 47),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2649,(R Z7275 u47 47),Z2649,Z2649⟩,Z3641⟩,⟨⟨(R u78 Z799 78),(R Z5402 u26 26),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1938,Z6666,Z1938,Z1938⟩,⟨(R u117 Z2784 117),(R Z7464 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4506 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1160 87),(R Z5816 u62 62),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2220,(R Z6958 u64 64),Z2220,Z2220⟩,⟨(R u57 Z3003 57),(R (R Z7775 u31 31) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z270,(R (R Z4724 u62 62) u124 124),Z270,Z270⟩,⟨Z1377,Z6102,Z1377,Z1377⟩,⟨Z2469,(R Z7149 u47 47),Z2469,Z2469⟩,Z3357⟩,⟨⟨(R u4 Z551 4),(R (R Z5184 u22 22) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1789,Z6430,Z1789,Z1789⟩,⟨Z2680,(R Z7298 u31 31),Z2680,Z2680⟩,Z3696⟩,⟨⟨Z897,(R (R Z5462 u62 62) u103 103),Z897,Z897⟩,⟨(R Z1974 u110 110),(R Z6710 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7486 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4598,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1180 87),Z5842,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2240,(R Z7003 u31 31),Z2240,Z2240⟩,⟨(R Z3078 u64 64),(R (R Z7796 u31 31) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z5087 u22 22) u26 26),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1413 32),(R Z6197 u31 31),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2500,(R Z7185 u47 47),Z2500,Z2500⟩,Z3422⟩,⟨⟨(R u68 Z589 68),(R (R Z5352 u26 26) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1834 4),Z6502,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z7382 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3738⟩,⟨⟨(R u87 Z948 87),(R (R Z5506 u62 62) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2052,(R Z6792 u64 64),Z2052,Z2052⟩,⟨Z2894,(R Z7626 u64 64),Z2894,Z2894⟩,(R Z4169 u22 22)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4642 u62 62),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5869 u62 62) u124 124),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z2293 u124 124),(R Z7028 u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3244,(R (R Z7816 u47 47) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5136 u22 22) u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6274,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2585,(R Z7235 u47 47),Z2585,Z2585⟩,Z3547⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R Z5371 u26 26) u62 62) u103 103),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u53 Z1874 53),Z6602,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z7430 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3786⟩,⟨⟨(R u4 Z990 4),(R Z5695 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2082,(R (R Z6880 u64 64) u110 110),Z2082,Z2082⟩,⟨Z2910,(R Z7675 u47 47),Z2910,Z2910⟩,(R Z4294 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4362 u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z5748 u62 62) u103 103),Z1114,Z1114⟩,⟨(R u42 Z2154 42),Z6926,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2945 121),(R Z7723 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4694,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1363 u31 31),Z6054,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2359 42),(R Z7109 u31 31),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3317,(R Z7844 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z505 15),(R Z5171 u22 22),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1760 u106 106),(R Z6348 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,Z7281,Z2662,Z2662⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R (R Z5406 u26 26) u62 62),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1948,(R Z6677 u47 47),Z1948,Z1948⟩,⟨(R u117 Z2788 117),(R Z7470 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4520 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1164 87),Z5822,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2225,Z6964,Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R Z7782 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4732 u62 62),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1385,Z6118,Z1385,Z1385⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7162 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3375⟩,⟨⟨(R u4 Z560 4),(R Z5189 u22 22),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1813 u103 103),(R Z6448 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2692,(R Z7306 u64 64),Z2692,Z2692⟩,Z3713⟩,⟨⟨Z908,Z5482,Z908,Z908⟩,⟨Z1984,(R Z6728 u47 47),Z1984,Z1984⟩,⟨Z2865,(R Z7511 u64 64),Z2865,Z2865⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4604,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 Z1202 32),(R (R Z5850 u62 62) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2244 42),(R (R Z7008 u31 31) u64 64),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3205 u110 110),(R Z7802 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5096 u22 22),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6214,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2504 u110 110),Z7191,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3460⟩,⟨⟨Z599,(R Z5357 u26 26),Z599,Z599⟩,⟨(R u68 Z1848 68),(R Z6529 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z7389 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3758⟩,⟨⟨(R u87 Z961 87),Z5675,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2067,Z6833,Z2067,Z2067⟩,⟨Z2898,(R Z7642 u64 64),Z2898,Z2898⟩,(R (R Z4182 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4656,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1276 121),Z5958,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R Z7033 u64 64) u110 110),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3256,(R Z7824 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5141 u22 22) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,(R Z6290 u64 64),Z1659,Z1659⟩,⟨Z2602,(R Z7247 u64 64),Z2602,Z2602⟩,Z3575⟩,⟨⟨(R u15 Z707 15),(R (R Z5387 u26 26) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1891 53),(R Z6618 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),Z7437,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3797⟩,⟨⟨(R u68 Z1006 68),(R Z5699 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R (R Z7684 u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4302 u26 26) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4480,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1124 u94 94),(R Z5800 u62 62),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u42 Z2161 42),Z6934,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7728 u110 110),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4702 u62 62),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1368,Z6074,Z1368,Z1368⟩,⟨Z2439,(R Z7124 u110 110),Z2439,Z2439⟩,⟨Z3331,(R (R Z7849 u47 47) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z535,(R (R Z5176 u22 22) u62 62),Z535,Z535⟩,⟨(R Z1764 u106 106),Z6374,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,(R Z7286 u64 64),Z2667,Z2667⟩,Z3677⟩,⟨⟨Z859,(R (R Z5410 u26 26) u62 62),Z859,Z859⟩,⟨Z1957,(R Z6686 u64 64),Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R Z7476 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4536 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1169 87),Z5828,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2232,(R Z6970 u64 64),Z2232,Z2232⟩,⟨(R u121 Z3038 121),(R (R Z7787 u31 31) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5079 u22 22) u26 26),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1389,Z6146,Z1389,Z1389⟩,⟨Z2486,(R (R Z7169 u64 64) u110 110),Z2486,Z2486⟩,Z3382⟩,⟨⟨(R u4 Z566 4),(R Z5315 u26 26),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1817 u103 103),Z6462,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2704,(R Z7352 u64 64),Z2704,Z2704⟩,Z3722⟩,⟨⟨Z915,(R Z5492 u62 62),Z915,Z915⟩,⟨(R Z2003 u47 47),(R Z6744 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2881 u64 64),(R Z7577 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4125 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4612 u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1212 87),(R Z5855 u62 62),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2254 42),(R Z7015 u64 64),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7806,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5127 u22 22) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6230 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7196,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨(R u78 Z634 78),(R (R Z5361 u26 26) u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1857 68),(R Z6578 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7396 u47 47) u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3762⟩,⟨⟨(R u4 Z976 4),Z5681,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2072,Z6858,Z2072,Z2072⟩,⟨Z2902,(R (R Z7656 u31 31) u110 110),Z2902,Z2902⟩,(R Z4266 u26 26)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4668 u62 62),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1328,Z5982,Z1328,Z1328⟩,⟨Z2332,(R Z7044 u31 31),Z2332,Z2332⟩,⟨Z3260,(R Z7830 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5146 u22 22) u62 62) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),Z6306,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R (R Z7262 u31 31) u47 47),Z2610,Z2610⟩,Z3591⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5393 u26 26),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u117 Z1914 117),Z6634,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,(R Z7454 u31 31),Z2753,Z2753⟩,Z3806⟩,⟨⟨(R u68 Z1013 68),Z5704,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2125 121),Z6904,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R Z7700 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4309 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),(R Z5809 u62 62),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2212 u47 47),Z6941,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7770 u31 31),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4716 u62 62),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1373,(R Z6090 u47 47),Z1373,Z1373⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7144 u31 31) u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3351⟩,⟨⟨(R Z544 u79 79),(R (R Z5180 u22 22) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1777,Z6394,Z1777,Z1777⟩,⟨Z2674,(R (R Z7291 u47 47) u64 64),Z2674,Z2674⟩,Z3686⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R (R (R Z5415 u26 26) u62 62) u124 124),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨Z1969,(R Z6702 u47 47),Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z7481,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4544 u103 103) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1176 87),(R Z5837 u62 62),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2236,Z6985,Z2236,Z2236⟩,⟨Z3072,(R (R (R Z7791 u31 31) u47 47) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5083 u22 22) u26 26),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1393,Z6170,Z1393,Z1393⟩,⟨Z2490,Z7177,Z2490,Z2490⟩,Z3413⟩,⟨⟨(R u68 Z581 68),(R Z5321 u26 26),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1827 4),Z6486,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,(R (R Z7366 u31 31) u110 110),Z2715,Z2715⟩,Z3732⟩,⟨⟨Z932,(R Z5497 u62 62),Z932,Z932⟩,⟨Z2034,Z6785,Z2034,Z2034⟩,⟨Z2890,(R Z7617 u64 64),Z2890,Z2890⟩,(R Z4143 u22 22)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4624,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1224,(R Z5862 u62 62),Z1224,Z1224⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7024 u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z7810,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z5132 u22 22),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z6250,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨Z2560,(R Z7201 u64 64),Z2560,Z2560⟩,Z3495⟩,⟨⟨(R u78 Z683 78),(R (R Z5367 u26 26) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u68 Z1863 68),(R (R Z6586 u31 31) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z7422 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩,⟨⟨(R u4 Z984 4),(R Z5691 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2078 u103 103),(R Z6868 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2906,(R Z7670 u47 47),Z2906,Z2906⟩,(R Z4282 u26 26)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4678,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1335 u94 94),(R Z6014 u110 110),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2342 u110 110),(R Z7052 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3293,(R Z7834 u47 47),Z3293,Z3293⟩⟩,⟨⟨Z440,(R Z5161 u22 22),Z440,Z440⟩,⟨Z1712,Z6322,Z1712,Z1712⟩,⟨Z2634,(R Z7269 u47 47),Z2634,Z2634⟩,Z3613⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5398 u26 26),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1925,(R Z6652 u64 64),Z1925,Z1925⟩,⟨(R u117 Z2780 117),(R (R Z7458 u31 31) u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3828⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),(R Z5725 u103 103),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u42 Z2137 42),Z6910,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2936 121),Z7707,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4328 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4356,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5741 u62 62) u103 103),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u42 Z2148 42),Z6920,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u121 Z2942 121),(R Z7719 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4686 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1340 u94 94),Z6046,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2349 42),(R Z7079 u47 47),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3314 u96 96),(R (R Z7841 u47 47) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z493,(R Z5168 u22 22),Z493,Z493⟩,⟨Z1735,(R Z6340 u47 47),Z1735,Z1735⟩,⟨Z2659,(R Z7277 u64 64),Z2659,Z2659⟩,Z3642⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5403 u26 26),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1939,(R Z6670 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2785 117),(R Z7465 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4508 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1161 87),Z5817,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2221,Z6960,Z2221,Z2221⟩,⟨(R u57 Z3010 57),(R Z7777 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4726 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1379,Z6106,Z1379,Z1379⟩,⟨Z2472,(R Z7151 u64 64),Z2472,Z2472⟩,Z3359⟩,⟨⟨(R u4 Z554 4),(R (R Z5185 u22 22) u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1793,(R Z6434 u110 110),Z1793,Z1793⟩,⟨Z2684,Z7301,Z2684,Z2684⟩,Z3707⟩,⟨⟨Z899,(R Z5478 u124 124),Z899,Z899⟩,⟨(R Z1975 u110 110),(R Z6712 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7487 u47 47) u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4599,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1181 87),Z5843,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2241,(R Z7004 u31 31),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7797,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5090 u22 22),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1418 u26 26),Z6202,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2501 u110 110),(R Z7187 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3424⟩,⟨⟨(R u68 Z590 68),(R Z5354 u26 26),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1836 4),Z6513,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z7386,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩,⟨⟨(R u87 Z954 87),(R Z5508 u62 62),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2053,(R Z6820 u31 31),Z2053,Z2053⟩,⟨Z2895,(R (R Z7631 u47 47) u64 64),Z2895,Z2895⟩,(R (R Z4178 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4644 u62 62),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1265 121),(R Z5871 u62 62),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7030 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3245,(R Z7817 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z392 1),(R Z5137 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6278 u110 110),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2599,(R Z7237 u64 64),Z2599,Z2599⟩,Z3550⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5372 u26 26) u103 103),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u53 Z1879 53),Z6606,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z7431 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩,⟨⟨(R u68 Z999 68),(R Z5696 u62 62),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,(R (R Z6882 u47 47) u64 64),Z2083,Z2083⟩,⟨Z2911,(R Z7677 u64 64),Z2911,Z2911⟩,(R Z4296 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4364 u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R (R (R Z5750 u62 62) u103 103) u124 124),Z1115,Z1115⟩,⟨(R u42 Z2157 42),(R Z6928 u110 110),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2946,(R Z7724 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z218 65),Z4696,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1364 u31 31),Z6058,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2428,(R Z7117 u64 64),Z2428,Z2428⟩,⟨Z3319,(R (R Z7845 u64 64) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z512 15),(R Z5172 u22 22),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1761,Z6350,Z1761,Z1761⟩,⟨Z2663,(R Z7282 u64 64),Z2663,Z2663⟩,Z3672⟩,⟨⟨(R u65 Z840 65),(R Z5407 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z6678 u47 47),Z1949,Z1949⟩,⟨(R u117 Z2789 117),(R Z7471 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4524 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1165 87),Z5823,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2226,Z6965,Z2226,Z2226⟩,⟨(R u57 Z3015 57),(R (R Z7783 u31 31) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z5073 u22 22) u26 26),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1386,Z6126,Z1386,Z1386⟩,⟨(R (R Z2479 u47 47) u64 64),Z7165,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3376⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5190 u22 22) u62 62) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1814 u103 103),Z6449,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2693,(R Z7334 u31 31),Z2693,Z2693⟩,Z3716⟩,⟨⟨Z911,Z5484,Z911,Z911⟩,⟨(R Z1998 u47 47),(R Z6730 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2866,(R (R Z7538 u31 31) u64 64),Z2866,Z2866⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4606,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z5851 u124 124),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R u42 Z2245 42),Z7010,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3206 u94 94),Z7803,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u68 Z365 68),(R Z5098 u22 22),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6218 u110 110),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2506 u110 110),(R Z7193 u31 31),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3462⟩,⟨⟨(R u15 Z612 15),(R Z5358 u26 26),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u68 Z1851 68),(R Z6530 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R Z7391 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3759⟩,⟨⟨Z967,Z5676,Z967,Z967⟩,⟨Z2068,(R Z6835 u110 110),Z2068,Z2068⟩,⟨Z2899,(R Z7652 u31 31),Z2899,Z2899⟩,(R (R Z4183 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4660,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),Z5962,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z7034 u47 47),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3257,(R Z7826 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5142 u22 22) u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z7259 u31 31),Z2607,Z2607⟩,Z3579⟩,⟨⟨(R u15 Z710 15),(R (R Z5388 u26 26) u62 62),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1903 117),Z6622,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),Z7438,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3799⟩,⟨⟨(R u68 Z1008 68),(R Z5700 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2100 57),(R Z6898 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4303 u26 26) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z5802,Z1125,Z1125⟩,⟨Z2189,Z6935,Z2189,Z2189⟩,⟨(R u121 Z2977 121),(R (R Z7729 u64 64) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4704 u62 62),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1369,Z6078,Z1369,Z1369⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7127 u64 64),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3337,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R Z540 u79 79),(R Z5177 u22 22),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨Z2668,(R (R Z7287 u47 47) u110 110),Z2668,Z2668⟩,Z3680⟩,⟨⟨Z864,(R (R Z5412 u26 26) u124 124),Z864,Z864⟩,⟨Z1962,(R (R Z6690 u47 47) u110 110),Z1962,Z1962⟩,⟨(R u53 Z2809 53),(R Z7478 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4538 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1172 87),(R Z5830 u62 62),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2233,(R Z6973 u31 31),Z2233,Z2233⟩,⟨(R u121 Z3039 121),(R (R Z7788 u31 31) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z334,(R (R Z5080 u22 22) u26 26),Z334,Z334⟩,⟨Z1390,Z6150,Z1390,Z1390⟩,⟨Z2487,(R (R Z7171 u47 47) u64 64),Z2487,Z2487⟩,Z3384⟩,⟨⟨(R u68 Z574 68),(R (R Z5316 u26 26) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1818,Z6466,Z1818,Z1818⟩,⟨Z2705,(R Z7363 u31 31),Z2705,Z2705⟩,Z3724⟩,⟨⟨Z916,Z5493,Z916,Z916⟩,⟨Z2030,(R Z6745 u47 47),Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R Z7587 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4126 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4614 u62 62),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1215 87),Z5856,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2267,(R Z7019 u47 47),Z2267,Z2267⟩,⟨Z3211,(R Z7807 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z372 68),(R Z5129 u22 22),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 (R u29 Z1452 29) 30),Z6234,(R u30 (R u29 Z1452 29) 30),(R u30 (R u29 Z1452 29) 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7198 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5362 u26 26),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u68 Z1859 68),(R Z6581 u31 31),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z7397 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩,⟨⟨(R u4 Z978 4),Z5682,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2073,(R Z6860 u47 47),Z2073,Z2073⟩,⟨Z2903,(R (R Z7657 u31 31) u47 47),Z2903,Z2903⟩,(R Z4268 u26 26)⟩⟩,⟨⟨⟨Z175,Z4672,Z175,Z175⟩,⟨Z1329,(R Z5994 u31 31),Z1329,Z1329⟩,⟨Z2334,Z7045,Z2334,Z2334⟩,⟨Z3261,(R (R Z7831 u47 47) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5147 u22 22) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),(R Z6314 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z7264 u31 31) u64 64),Z2611,Z2611⟩,Z3593⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5394 u26 26) u124 124),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u117 Z1917 117),(R Z6638 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),(R Z7455 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3823⟩,⟨⟨(R u68 Z1015 68),(R (R Z5705 u62 62) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2126 121),Z6905,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R (R Z7701 u31 31) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4310 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1156 87),(R Z5812 u62 62),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2215 u47 47),(R Z6942 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3000 57),(R (R Z7772 u31 31) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4721 u62 62) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1374,Z6094,Z1374,Z1374⟩,⟨Z2454,Z7145,Z2454,Z2454⟩,Z3352⟩,⟨⟨(R Z545 u79 79),(R (R Z5181 u22 22) u62 62),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1782,(R Z6398 u64 64),Z1782,Z1782⟩,⟨Z2675,(R Z7292 u64 64),Z2675,Z2675⟩,Z3689⟩,⟨⟨Z891,(R (R Z5416 u26 26) u124 124),Z891,Z891⟩,⟨(R Z1971 u110 110),(R (R Z6705 u47 47) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2833 117),(R Z7482 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4546 u62 62) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1177 87),Z5838,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2237,(R Z6988 u110 110),Z2237,Z2237⟩,⟨(R Z3073 u64 64),(R (R Z7792 u31 31) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5084 u22 22) u26 26),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z6174,Z1394,Z1394⟩,⟨Z2497,(R Z7179 u31 31),Z2497,Z2497⟩,Z3417⟩,⟨⟨(R u68 Z583 68),(R Z5323 u26 26),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1828 4),(R Z6492 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),(R (R Z7367 u31 31) u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3733⟩,⟨⟨(R Z938 u23 23),(R Z5500 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2038,Z6787,Z2038,Z2038⟩,⟨Z2891,(R Z7620 u47 47),Z2891,Z2891⟩,(R (R Z4148 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4634,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1234 u96 96),(R Z5864 u62 62),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2290 u106 106),Z7025,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R Z7811 u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z5133 u22 22),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u87 Z1597 87),(R Z6258 u31 31),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2576,Z7216,Z2576,Z2576⟩,Z3498⟩,⟨⟨(R u78 Z689 78),(R (R Z5368 u26 26) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u68 Z1864 68),(R Z6594 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z7425 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩,⟨⟨(R u4 Z986 4),Z5692,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2079 u103 103),(R Z6873 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2907,(R Z7672 u64 64),Z2907,Z2907⟩,(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4680,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1336 u94 94),(R Z6018 u47 47),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2344 u110 110),(R Z7067 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3298,(R Z7836 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5162 u22 22) u124 124),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u42 Z1720 42),Z6326,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2635,(R Z7271 u64 64),Z2635,Z2635⟩,Z3619⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5399 u26 26),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1935,Z6654,Z1935,Z1935⟩,⟨(R u117 Z2781 117),(R Z7459 u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3829⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5730 u62 62) u103 103),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u42 Z2138 42),Z6911,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2937 121),(R Z7708 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4358 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R Z5742 u103 103),Z1103,Z1103⟩,⟨(R u42 Z2149 42),Z6921,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2943 121),(R Z7720 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4688 u62 62),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨Z2350,(R Z7081 u64 64),Z2350,Z2350⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7842 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z5169 u22 22) u124 124),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1741,Z6342,Z1741,Z1741⟩,⟨Z2660,(R Z7279 u110 110),Z2660,Z2660⟩,Z3645⟩,⟨⟨Z811,(R Z5404 u26 26),Z811,Z811⟩,⟨Z1942,(R Z6673 u110 110),Z1942,Z1942⟩,⟨(R u117 Z2786 117),(R Z7467 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4512,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1162 87),Z5819,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2222,(R Z6962 u31 31),Z2222,Z2222⟩,⟨(R u57 Z3011 57),(R (R Z7779 u31 31) u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z277,(R Z4728 u124 124),Z277,Z277⟩,⟨Z1381,Z6110,Z1381,Z1381⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7157 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3372⟩,⟨⟨(R u4 Z555 4),(R (R Z5187 u22 22) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1799,Z6442,Z1799,Z1799⟩,⟨Z2689,(R Z7303 u110 110),Z2689,Z2689⟩,Z3710⟩,⟨⟨Z901,(R Z5479 u62 62),Z901,Z901⟩,⟨(R Z1976 u110 110),Z6716,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7488 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4600,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z5845 u62 62),Z1182,Z1182⟩,⟨Z2242,(R (R Z7005 u31 31) u110 110),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7800 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5094 u22 22),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1422,Z6206,Z1422,Z1422⟩,⟨(R Z2502 u110 110),Z7188,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3425⟩,⟨⟨(R u68 Z592 68),(R Z5355 u26 26),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1837 4),Z6514,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),(R Z7387 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩,⟨⟨(R u87 Z956 87),(R (R Z5661 u62 62) u103 103),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2055,(R Z6828 u64 64),Z2055,Z2055⟩,⟨Z2896,(R Z7634 u31 31),Z2896,Z2896⟩,(R (R Z4180 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4648,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),(R (R Z5872 u62 62) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R (R Z7031 u47 47) u110 110),Z2295,Z2295⟩,⟨Z3246,(R Z7820 u47 47),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5139 u22 22) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1623 32),(R Z6281 u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2600,Z7241,Z2600,Z2600⟩,Z3572⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5383 u26 26),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u53 Z1885 53),Z6610,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z7433 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3789⟩,⟨⟨(R u68 Z1002 68),Z5697,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6886,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2918 57),(R Z7678 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4298 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4366,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R (R Z5752 u62 62) u103 103),Z1118,Z1118⟩,⟨(R u42 Z2159 42),(R Z6929 u47 47),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z2948 57),(R Z7726 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4700 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1366 u31 31),(R Z6066 u31 31),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2430,Z7120,Z2430,Z2430⟩,⟨Z3321,(R (R Z7847 u47 47) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z517,(R Z5174 u22 22),Z517,Z517⟩,⟨(R Z1762 u106 106),Z6354,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R Z7283 u110 110),Z2665,Z2665⟩,Z3674⟩,⟨⟨(R u65 Z843 65),(R Z5408 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z6682,Z1951,Z1951⟩,⟨Z2806,(R Z7473 u64 64),Z2806,Z2806⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4528 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1166 87),Z5824,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2228,Z6966,Z2228,Z2228⟩,⟨(R u121 Z3036 121),(R (R Z7784 u31 31) u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z5076 u22 22) u26 26),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1387,Z6138,Z1387,Z1387⟩,⟨(R Z2480 u64 64),(R Z7166 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3378⟩,⟨⟨(R u4 Z563 4),(R (R Z5191 u22 22) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1815,Z6450,Z1815,Z1815⟩,⟨Z2698,(R Z7342 u64 64),Z2698,Z2698⟩,Z3719⟩,⟨⟨Z913,(R Z5486 u62 62),Z913,Z913⟩,⟨(R Z2001 u47 47),Z6740,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,(R Z7556 u64 64),Z2878,Z2878⟩,Z3958⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4608,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1209 87),(R Z5852 u62 62),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u42 Z2246 42),(R Z7012 u110 110),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7804 u110 110),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5100 u22 22) u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1444 u124 124),(R Z6222 u47 47),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7194,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3465⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R Z5359 u26 26),(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u68 Z1853 68),(R Z6570 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R (R Z7392 u47 47) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3760⟩,⟨⟨Z970,(R Z5677 u124 124),Z970,Z970⟩,⟨Z2070,(R Z6838 u64 64),Z2070,Z2070⟩,⟨Z2900,(R Z7654 u31 31),Z2900,Z2900⟩,(R (R Z4184 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4662 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1316,Z5970,Z1316,Z1316⟩,⟨(R Z2320 u61 61),(R (R Z7035 u47 47) u64 64),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3258,(R (R Z7827 u47 47) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5144 u22 22) u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),Z6298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7260 u31 31),Z2608,Z2608⟩,Z3581⟩,⟨⟨(R u15 Z716 15),(R Z5390 u26 26),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1905 117),(R Z6626 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),(R Z7441 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩,⟨⟨(R u68 Z1010 68),(R Z5702 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2121 121),(R Z6900 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7687 u64 64),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R (R Z4306 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4490,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),(R Z5804 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,(R Z6937 u31 31),Z2198,Z2198⟩,⟨(R u121 Z2979 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4708,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1370,Z6082,Z1370,Z1370⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7139 u31 31),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3339,(R (R Z7851 u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R Z541 u79 79),(R Z5178 u22 22),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1771,(R Z6386 u110 110),Z1771,Z1771⟩,⟨Z2670,(R (R Z7289 u64 64) u110 110),Z2670,Z2670⟩,Z3683⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5413 u26 26) u62 62),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1963,(R Z6694 u110 110),Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z7479 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4540 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1174 87),(R Z5833 u62 62),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2234,(R Z6979 u47 47),Z2234,Z2234⟩,⟨(R u121 Z3040 121),(R Z7789 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5081 u22 22) u26 26),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1391,(R Z6154 u110 110),Z1391,Z1391⟩,⟨Z2488,(R Z7172 u64 64),Z2488,Z2488⟩,Z3385⟩,⟨⟨(R u68 Z577 68),(R Z5319 u26 26),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1822 4),Z6474,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u124 124),(R Z7364 u31 31),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3727⟩,⟨⟨Z917,Z5494,Z917,Z917⟩,⟨Z2032,(R Z6761 u47 47),Z2032,Z2032⟩,⟨(R Z2884 u64 64),(R (R Z7604 u31 31) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R Z4128 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4616 u62 62),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1218 87),(R Z5858 u62 62),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2273,(R Z7021 u64 64),Z2273,Z2273⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7808 u110 110),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5130 u22 22),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 (R u29 Z1453 29) 30),Z6238,(R u30 (R u29 Z1453 29) 30),(R u30 (R u29 Z1453 29) 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7199 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩,⟨⟨(R u78 Z679 78),(R (R Z5364 u26 26) u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u68 Z1860 68),(R Z6582 u31 31),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z7412,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3775⟩,⟨⟨(R u4 Z980 4),(R Z5684 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2076,(R Z6862 u64 64),Z2076,Z2076⟩,⟨Z2904,(R (R Z7659 u31 31) u64 64),Z2904,Z2904⟩,(R (R Z4272 u26 26) u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4674,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1330,Z5998,Z1330,Z1330⟩,⟨Z2336,Z7047,Z2336,Z2336⟩,⟨Z3263,(R Z7832 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z431 65),(R Z5158 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),(R Z6316 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7266,Z2613,Z2613⟩,Z3595⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R Z5395 u26 26) u62 62),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1919 u103 103),(R Z6642 u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2756 53),(R Z7456 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3826⟩,⟨⟨(R u68 Z1016 68),(R Z5707 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2128 121),Z6906,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R (R Z7704 u31 31) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4311 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4504 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1157 87),(R (R Z5814 u62 62) u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2216,(R Z6943 u47 47),Z2216,Z2216⟩,⟨(R u57 Z3001 57),(R (R Z7773 u31 31) u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4722 u62 62) u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1375,(R Z6098 u64 64),Z1375,Z1375⟩,⟨Z2465,Z7147,Z2465,Z2465⟩,Z3353⟩,⟨⟨Z546,(R Z5182 u22 22),Z546,Z546⟩,⟨Z1787,Z6402,Z1787,Z1787⟩,⟨Z2677,Z7295,Z2677,Z2677⟩,Z3690⟩,⟨⟨Z892,(R (R Z5417 u26 26) u62 62),Z892,Z892⟩,⟨(R Z1972 u110 110),(R (R Z6706 u47 47) u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2834 117),(R (R Z7483 u47 47) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4548 u62 62) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1178 87),Z5839,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2238,(R Z6989 u47 47),Z2238,Z2238⟩,⟨(R Z3074 u64 64),(R (R (R Z7793 u31 31) u64 64) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5085 u22 22) u26 26) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1401 32),Z6182,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2498,Z7182,Z2498,Z2498⟩,Z3418⟩,⟨⟨(R u68 Z586 68),(R (R Z5325 u26 26) u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1831 4),(R Z6497 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),(R (R Z7369 u31 31) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3735⟩,⟨⟨(R Z942 u23 23),(R Z5501 u62 62),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2044,(R Z6789 u110 110),Z2044,Z2044⟩,⟨Z2892,(R Z7622 u64 64),Z2892,Z2892⟩,(R Z4164 u22 22)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4636,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5866 u62 62) u124 124),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7026 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z7812 u47 47) u110 110),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z384,(R Z5134 u22 22),Z384,Z384⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),Z6262,(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨Z2581,Z7221,Z2581,Z2581⟩,Z3500⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5369 u26 26) u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1865,(R (R Z6597 u31 31) u64 64),Z1865,Z1865⟩,⟨(R u117 Z2742 117),Z7428,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3782⟩,⟨⟨(R u4 Z987 4),Z5693,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2080 u103 103),(R Z6874 u110 110),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2908,Z7673,Z2908,Z2908⟩,(R Z4290 u26 26)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4682 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1337 u94 94),Z6030,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2345 u110 110),(R Z7073 u31 31),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3304,(R (R Z7837 u47 47) u110 110),Z3304,Z3304⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5163 u22 22) u62 62),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u42 Z1723 42),Z6330,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2639,Z7272,Z2639,Z2639⟩,Z3620⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5400 u26 26) u124 124),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1936,(R Z6658 u110 110),Z1936,Z1936⟩,⟨(R u117 Z2782 117),(R (R Z7460 u31 31) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3830⟩,⟨⟨(R u117 Z1056 117),(R Z5732 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u42 Z2140 42),(R Z6913 u110 110),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2938 121),(R Z7711 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4336⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29291 ok29291)
