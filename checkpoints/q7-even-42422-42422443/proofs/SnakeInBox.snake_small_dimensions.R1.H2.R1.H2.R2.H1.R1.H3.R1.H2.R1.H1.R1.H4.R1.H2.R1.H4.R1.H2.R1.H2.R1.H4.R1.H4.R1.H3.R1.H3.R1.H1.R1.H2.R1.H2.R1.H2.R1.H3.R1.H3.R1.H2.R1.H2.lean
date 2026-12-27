import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s37722 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 8117459187627968741398) (lf 155653)) (node (lf 3959808043) (lf 9297996778346138517550) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412365) (lf 1144031961552814166) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 7231979437793722482700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 131950455947318) (lf 846766900636844064) (lf 13624270987)) (node (lf 1387172460260261908) (lf 1008919572671742006) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 119311441649815) (lf 15234875406) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 7010483402019495477262) (lf 17114783959) (lf 17114783959))) (node (node (lf 10201768068) (lf 1080977169327194190) (lf 7231979450987862016036) (lf 10201768068)) (node (lf 12416589985) (lf 8265105217603160948794) (lf 12416589985) (lf 12416589985)) (node (lf 53332555735073) (lf 1022435873809694758) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277079) (lf 5903651739295679725588) (lf 3277079) (lf 3277079))) (node (node (lf 4228079631) (lf 1144037459715145824) (lf 118759604551736) (lf 4228079631)) (node (lf 1663051) (lf 9371981929517390020684) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465768) (lf 6124985642184786214924) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178833) (lf 107762072190996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 3506559) (lf 7305631313796454940698) (lf 1597587)) (node (lf 26941189316623) (lf 963865983540953134) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 9298240000213807661152) (lf 123709085556937) (lf 123709085556937)) (node (lf 974965) (lf 118756651761676) (lf 974965) (lf 974965))) (node (node (lf 113811198713999) (lf 1008908580038639674) (lf 7674638256163890004000) (lf 113811198713999)) (node (lf 16711622825) (lf 1117010363385823286) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297449857048) (lf 1022401787874983958) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933528) (lf 90169483231246) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5972893719) (lf 9060515924) (lf 846777896155938854) (lf 5972893719)) (node (lf 1613893) (lf 1144016568390025274) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 1022435875017654328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522861) (lf 7231844334202947633172) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 1080990361923141637) (lf 15570796648) (lf 11476967587)) (node (lf 51132458688525) (lf 8486511193479468286030) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941731) (lf 82472767504396) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 7010456384819777716246) (lf 3227993) (lf 3227993)))) (node (node (node (lf 581639) (lf 1008901983103090734) (lf 8117360110635189665818) (lf 581639)) (node (lf 131403384938639) (lf 9298167915131978907694) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9372026979807314968678) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 8559955861018387841038) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 112159112200268) (lf 104464342564896) (lf 5436088337)) (node (lf 855787295844221098) (lf 1144040757645852726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1663131) (lf 124807187480602) (lf 1663131) (lf 1663131)) (node (lf 139104664395965) (lf 7010591488410552565774) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14564139161) (lf 117654455762949) (lf 8117504232420335550502) (lf 14564139161)) (node (lf 98530627489893313900199942) (lf 8855365009061525962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1022438074980466758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473719) (lf 6789149498030877360148) (lf 3473719) (lf 3473719))) (node (node (lf 56628003266595) (lf 1135039056553410672) (lf 108864805060676) (lf 56628003266595)) (node (lf 121510062301325) (lf 1008923970718318676) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 7231844329804901122060) (lf 7315693645) (lf 7315693645)) (node (lf 3539301) (lf 7969714098252183502870) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646725) (lf 113258623778870) (lf 8117423161029972967450) (lf 1646725)) (node (lf 16174686353) (lf 1008908577555300406) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726246480931749908) (lf 1022421578413490188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16913465589) (lf 5903651735997144842254) (lf 16913465589) (lf 16913465589))) (node (node (lf 10403094675) (lf 1135019264605519877) (lf 127554087092256) (lf 10403094675)) (node (lf 8523341879) (lf 9371864826031473524794) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218701) (lf 1022438072430329888) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162371) (lf 8560181040999756775438) (lf 3162371) (lf 3162371))) (node (node (lf 6241394709) (lf 123154362826848) (lf 118759067680816) (lf 6241394709)) (node (lf 5436416069) (lf 9150548943038434689100) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 5534662810227242549260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 101165002326036) (lf 3293509) (lf 3293509))) (node (node (lf 3825606697) (lf 963865983540707374) (lf 120960238452816) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 1117019159478976596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927727) (lf 7231916387398939181068) (lf 7449927727) (lf 7449927727)) (node (lf 3441009) (lf 7010591492808599076886) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 114359276273686) (lf 1138821)) (node (lf 12550758563) (lf 7896125293534955274286) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 9372026971011221946454) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 8560145011103226118156) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1155085) (lf 138547391594550) (lf 7969732118148251156512) (lf 1155085)) (node (lf 34638441930775) (lf 1144027563506122806) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 747678910258659348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 8117288046444081840142) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 1135020364721520718) (lf 8117450188125295378468) (lf 5838921751)) (node (lf 104466222547104) (lf 9150548933142830039098) (lf 104466222547104) (lf 104466222547104)) (node (lf 1585320401323032608) (lf 1022418282294476848) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440925) (lf 846761402273316884) (lf 3440925) (lf 3440925))) (node (node (lf 1288063580436119566) (lf 131950321729636) (lf 990896384243367998) (lf 1288063580436119566)) (node (lf 5302214723) (lf 9298276018015710412876) (lf 5302214723) (lf 5302214723)) (node (lf 1117024664621220008) (lf 7010429357724455305228) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375445) (lf 108861583835156) (lf 3375445) (lf 3375445)))) (node (node (node (lf 106501) (lf 139647037456389) (lf 87971265249306) (lf 106501)) (node (lf 91277957943850287122169870) (lf 1080959575597416494) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579089) (lf 9372081019704308629600) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 5682263785514463297550) (lf 974931) (lf 974931))) (node (node (lf 7600842263877932630150) (lf 1035930177802911802) (lf 7674674284960909033504) (lf 7600842263877932630150)) (node (lf 11585104751532957909034) (lf 1035951066443415606) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 1022413882503069718) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531562716496056) (lf 7674593210272011567118) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3825475609) (lf 131950321729620) (lf 101166210285606) (lf 3825475609)) (node (lf 55531042086981) (lf 9371981919621785370682) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 124809335242844) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 8117288049742616723476) (lf 3457327) (lf 3457327))) (node (node (lf 12013887651) (lf 1117019160351539302) (lf 107764890763326) (lf 12013887651)) (node (lf 51132458639373) (lf 9371954909019137376334) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 846761401736445964) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 8117261029244364079126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 1080959577006932014) (lf 7674674281662374150170) (lf 1630343)) (node (lf 8781505959783715651726) (lf 8855473078959908634670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 9298276037806919712880) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 6051207674188580175886) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 112156897542149) (lf 7674737335355692335136) (lf 11879456911)) (node (lf 855786745484361882) (lf 1135043453861691446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057749) (lf 1022438072027676698) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104597278908) (lf 990895281644732430) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 221195) (lf 1035945570965700694) (lf 127554489745446) (lf 221195)) (node (lf 127008023044291) (lf 963882476215369804) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 846773496901402644) (lf 3309881) (lf 3309881))) (node (node (lf 8486285992611741450374) (lf 1144046255808168048) (lf 120959433146436) (lf 8486285992611741450374)) (node (lf 130305886822541) (lf 1144031961552699476) (lf 130305886822541) (lf 130305886822541)) (node (lf 893005) (lf 8117288045344570212364) (lf 893005) (lf 893005)) (node (lf 3457383) (lf 6125057705276382412822) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384601) (lf 9060384822) (lf 8117459189826991996954) (lf 1384601)) (node (lf 483379) (lf 1135009369000722486) (lf 483379) (lf 483379)) (node (lf 48934106587159) (lf 1022438071088152588) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 7010456380421731205134) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1144026464598868044) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 17114325167) (lf 8486430117691059191866) (lf 17114325167) (lf 17114325167)) (node (lf 2089185) (lf 1022413883442593828) (lf 2089185) (lf 2089185)) (node (lf 3482023) (lf 8117540248023215046670) (lf 3482023) (lf 3482023))) (node (node (lf 1279072873855795220) (lf 1080987064797626464) (lf 12617973816) (lf 1279072873855795220)) (node (lf 7047094345) (lf 8486511192379956658252) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 6124958620587021942796) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260743) (lf 972880883537870868) (lf 3260743) (lf 3260743))) (node (node (lf 11879653543) (lf 1080959575597170734) (lf 127557845188696) (lf 11879653543)) (node (lf 114912858300559) (lf 1135039055815114836) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 846777894411108364) (lf 16175194343) (lf 16175194343)) (node (lf 3359091) (lf 891816090379272214) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 127553416003606) (lf 1138823)) (node (lf 3288637453) (lf 8855355985369596788782) (lf 3288637453) (lf 3288637453)) (node (lf 101553901350691461298454544) (lf 1117015860944076896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057856689) (lf 7969885229540465754124) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 918813498284261508) (lf 139646432886791) (lf 6789149504627947126816) (lf 918813498284261508)) (node (lf 34638307581975) (lf 126450682986550) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1022425976996937748) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643491687329514818043960) (lf 6493992582353198022670) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 963853893275631750) (lf 117656670355540) (lf 114360215797796) (lf 963853893275631750)) (node (lf 4765294659) (lf 8486511182484352008250) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 936845486160740400) (lf 15101305041) (lf 15101305041)) (node (lf 3359007) (lf 8117261028144852451348) (lf 3359007) (lf 3359007))) (node (node (lf 270361) (lf 136348368306276) (lf 13154877508) (lf 270361)) (node (lf 1679563) (lf 1035941170838667342) (lf 1679563) (lf 1679563)) (node (lf 893003) (lf 81373255860236) (lf 893003) (lf 893003)) (node (lf 3490133) (lf 118757188632596) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155205) (lf 837765197262700590) (lf 6789149501329412243482) (lf 1155205)) (node (lf 97318524510351) (lf 8265105211006091182126) (lf 97318524510351) (lf 97318524510351)) (node (lf 8265082710607389065360) (lf 1117024657037197412) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111830139851395718072385586) (lf 6493920524759159963662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 1116994971095728186) (lf 936852087324147744) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 1144037459110920246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 1022435872735952918) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007675) (lf 91268994875406) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 136348368306260) (lf 7231979452087373643814) (lf 10805780631)) (node (lf 918844288368394372) (lf 9298276008120105762874) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 972881979761164350) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 7010501419716539875348) (lf 3309873) (lf 3309873))) (node (node (lf 827429) (lf 1135033558995271782) (lf 114361960628286) (lf 827429)) (node (lf 100344827939107644646129676) (lf 1144027563506303054) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 8117261023746805940236) (lf 1663147) (lf 1663147)) (node (lf 3473761) (lf 6125039690877872898070) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1106053) (lf 1135002771930857477) (lf 972880883940524058) (lf 1106053)) (node (lf 3288719377) (lf 9298239972726016966702) (lf 3288719377) (lf 3288719377)) (node (lf 51133264076869) (lf 1022395190134030348) (lf 51133264076869) (lf 51133264076869)) (node (lf 991349) (lf 7010438366023221690382) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 1035940073407561804) (lf 7969930276531855818784) (lf 14026940557)) (node (lf 34638576148527) (lf 918836584202731578) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389402717) (lf 1022408385615937568) (lf 8389402717) (lf 8389402717)) (node (lf 1720444884832141422) (lf 7969849201842958352398) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102264984453258) (lf 1117010363385823237) (lf 855787295105073200) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 1080976068271833164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 1022438076188426328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 8117360107336654782484) (lf 3473723) (lf 3473723))) (node (node (lf 1384489) (lf 1144050653720461432) (lf 114362497499206) (lf 1384489)) (node (lf 8707800064226900869260) (lf 1117015860944044116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 138554573168844) (lf 7231862344203410636812) (lf 138554573168844) (lf 138554573168844)) (node (lf 3359083) (lf 846767999477399574) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1006739467) (lf 123151745204231) (lf 114359544709146) (lf 1006739467)) (node (lf 12550824083) (lf 963882476215304246) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 1022399588314824718) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800631) (lf 7969687072256372719630) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 1008919575154917454) (lf 7010555471708161441828) (lf 7748434236364146507923)) (node (lf 12819341489) (lf 963872580610719802) (lf 12819341489) (lf 12819341489)) (node (lf 1761487) (lf 1022425978070679588) (lf 1761487) (lf 1761487)) (node (lf 3178761) (lf 5682272796012252938260) (lf 3178761) (lf 3178761))) (node (node (lf 2214813719) (lf 1117015860944044039) (lf 104465953177656) (lf 2214813719)) (node (lf 14564270279) (lf 9371954907919625748556) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803303) (lf 7305550241306580729868) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 7231979442191768993812) (lf 3457357) (lf 3457357))) (node (node (lf 12416524453) (lf 7600896323561772761134) (lf 12416524453) (lf 12416524453)) (node (lf 14027448463) (lf 1144052852273938516) (lf 14027448463) (lf 14027448463)) (node (lf 17114718439) (lf 8117396131735627300876) (lf 17114718439) (lf 17114718439)) (node (lf 3506547) (lf 7674701301061115166742) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 6789122479731647971354) (lf 1204363)) (node (lf 1351139264657915916) (lf 8265069182209072152622) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 132505178595529) (lf 9150621011627589025888) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587504) (lf 7969930265536739541004) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3154255887) (lf 927843786745823290) (lf 8117315077937450762272) (lf 3154255887)) (node (lf 1515577) (lf 1008923970718318646) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 1022438071625023508) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641238745) (lf 7231862345302922264590) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 123154362794068) (lf 846773498109362214) (lf 1253401)) (node (lf 14161584323) (lf 9371954898024021098554) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 15235153968) (lf 15101206689) (lf 15101206689)) (node (lf 3375405) (lf 6493974571253223391252) (lf 3375405) (lf 3375405))) (node (node (lf 15100813465) (lf 138547525812324) (lf 13960183888) (lf 15100813465)) (node (lf 1663115) (lf 8265105228598277226574) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 7010438364923710062604) (lf 811051) (lf 811051)) (node (lf 3473751) (lf 6125012669280108625942) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1105927) (lf 95666572001326) (lf 846773497304055834) (lf 1105927)) (node (lf 131403519221903) (lf 1008901980754280494) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 1144050653250650212) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007219) (lf 7305577264003856629774) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 1144016568860000314) (lf 7674701306558673305632) (lf 2214731789)) (node (lf 103916399648923) (lf 138546787418166) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 1022405086678351898) (lf 1810643) (lf 1810643)) (node (lf 1711436586065756252) (lf 7305703364793423233038) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12416393365) (lf 138547525812308) (lf 104464745218086) (lf 12416393365)) (node (lf 1630279) (lf 7896134317226884448332) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506485) (lf 7969732111551181389844) (lf 3506485) (lf 3506485))) (node (node (lf 11275640964) (lf 1117024657909678192) (lf 120959030493246) (lf 11275640964)) (node (lf 121509793849485) (lf 9150666037728258162766) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 6493974566855176880140) (lf 8389533805) (lf 8389533805)) (node (lf 3391845) (lf 7010483406417541988374) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646727) (lf 1144009971924451374) (lf 7231979445490303877146) (lf 1646727)) (node (lf 11879702697) (lf 918836583665713206) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632900) (lf 1022405085738827788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 7969669057857863204878) (lf 7852564565) (lf 7852564565))) (node (node (lf 7674638256168252850316) (lf 1080976069815566412) (lf 8560262115688654241824) (lf 7674638256168252850316)) (node (lf 69823216705583) (lf 8486421110491804434490) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369933) (lf 1022424878290599968) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 8117450176030667472910) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111373) (lf 1135024762902249558) (lf 7674728336952530599984) (lf 1812111373)) (node (lf 4899528773) (lf 8265105227498765598796) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 1044959922884509788) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 7231952420594004721684) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 1144052852877934716) (lf 120959567364166) (lf 7046766631)) (node (lf 1695823) (lf 131948912345172) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 846767998806310924) (lf 7584211023) (lf 7584211023)) (node (lf 3539307) (lf 846773497035620374) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11476770955) (lf 126452763508790) (lf 127553684439066) (lf 11476770955)) (node (lf 3825508373) (lf 1080976068271767606) (lf 3825508373) (lf 3825508373)) (node (lf 119311441748167) (lf 1022413881966198798) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114800375) (lf 6125039686479826386958) (lf 17114800375) (lf 17114800375))) (node (node (lf 696341) (lf 113258623959118) (lf 7010591500505180471332) (lf 696341)) (node (lf 12819243169) (lf 1080966172667183162) (lf 12819243169) (lf 12819243169)) (node (lf 139653010866382) (lf 1022418281623388198) (lf 139653010866382) (lf 139653010866382)) (node (lf 3293449) (lf 7010438369321756573716) (lf 3293449) (lf 3293449))) (node (node (lf 4228128791) (lf 1135030259721961479) (lf 7674737348549831868472) (lf 4228128791)) (node (lf 15638012101) (lf 1144026463994675276) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 78074720927756) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408207) (lf 8560145015501272629268) (lf 3408207) (lf 3408207))) (node (node (lf 15637881001) (lf 837765194913890350) (lf 15637881001) (lf 15637881001)) (node (lf 13893165199) (lf 9298167937122211463254) (lf 13893165199) (lf 13893165199)) (node (lf 17114718383) (lf 972880883000999948) (lf 17114718383) (lf 17114718383)) (node (lf 3408249) (lf 104463671476246) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 8560181045397803286550) (lf 548869)) (node (lf 11745452195) (lf 9371783754641110941742) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434573) (lf 8855473100950141190230) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 7674701295563557027852) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 136348368306230) (lf 7010501426313609642016) (lf 11476885643)) (node (lf 1387172460662915092) (lf 113256409186358) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 14430134423) (lf 1022401787740766228) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 7231844330904412749838) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1117005965339246597) (lf 7674701308757696561188) (lf 1237015)) (node (lf 855787295642878112) (lf 963872581550260282) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332287299617) (lf 1022438072832983078) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 6125012668180596998164) (lf 3326231) (lf 3326231))) (node (node (lf 4228046863) (lf 126450683117573) (lf 120958627840056) (lf 4228046863)) (node (lf 5302231115) (lf 9150666036628746534988) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110232232) (lf 6493920523659648335884) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244369) (lf 7674737328758622568468) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 3539327) (lf 7674566195271317061658) (lf 1597603)) (node (lf 34637904994319) (lf 1008901980485746734) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 120955675049996) (lf 958547) (lf 958547))) (node (node (lf 113811198697611) (lf 102261292744709) (lf 8117360113933724549152) (lf 113811198697611)) (node (lf 16711622809) (lf 1135024762163740726) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930391) (lf 1022405086409916438) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 846767998940528654) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214797333) (lf 126450682986501) (lf 7010591501604692099110) (lf 2214797333)) (node (lf 46734412128323) (lf 8855473085556978401338) (lf 46734412128323) (lf 46734412128323)) (node (lf 827491) (lf 15235219512) (lf 827491) (lf 827491)) (node (lf 3359023) (lf 7305631310497920057364) (lf 3359023) (lf 3359023))) (node (node (lf 12013838499) (lf 1080990363332509798) (lf 7674728344649111994430) (lf 12013838499)) (node (lf 51132727140421) (lf 8855446074954330406990) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 6125012663782550487052) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 7231817313704694988822) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1171591) (lf 95666437914670) (lf 96767358402586) (lf 1171591)) (node (lf 7010555477762724118670) (lf 9371954891426951331886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 9298276032309361573990) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 81373390077966) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 112159246417996) (lf 7969876233336327274528) (lf 5436219409)) (node (lf 855787295844221082) (lf 1117024657037197366) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120960373571738) (lf 1022425977399590938) (lf 120960373571738) (lf 120960373571738)) (node (lf 139104127525053) (lf 8560117990604973473806) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7969822190145161576596) (lf 117654455762951) (lf 114360350015526) (lf 7969822190145161576596)) (node (lf 98531217785703672605851654) (lf 9150512914241415659596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506487) (lf 7010510426915794632724) (lf 3506487) (lf 3506487))) (node (node (lf 56628540203047) (lf 1144046255204073477) (lf 8117504248913009967172) (lf 56628540203047)) (node (lf 130306155323533) (lf 117654455763028) (lf 130306155323533) (lf 130306155323533)) (node (lf 893029) (lf 7305631306099873546252) (lf 893029) (lf 893029)) (node (lf 3359079) (lf 8117288050842128351254) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253521) (lf 113258757996598) (lf 8560145018799807512602) (lf 1253521)) (node (lf 1080961229026295952) (lf 102261292744758) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400518164) (lf 1022425976460066828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 6125012664882062114830) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1135019265209892940) (lf 6789149506826970382372) (lf 12013707411)) (node (lf 8523341871) (lf 927843783457488954) (lf 8523341871) (lf 8523341871)) (node (lf 138553499295948) (lf 1044959918857977888) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195139) (lf 108861181181966) (lf 3195139) (lf 3195139))) (node (node (lf 6241394701) (lf 1035951066443415557) (lf 120958090969136) (lf 6241394701)) (node (lf 5973286981) (lf 9298122895628379537484) (lf 5973286981) (lf 5973286981)) (node (lf 66527500754985) (lf 5682236762817187397644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342661) (lf 855787293226024980) (lf 3342661) (lf 3342661))) (node (node (lf 7046832169) (lf 1008901980485500974) (lf 127557308317776) (lf 7046832169)) (node (lf 12322920481182758518798) (lf 1135033558256894036) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735119) (lf 7674638245168773726220) (lf 8523735119) (lf 8523735119)) (node (lf 3457393) (lf 7969822184643240591382) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 8117540252421261557782) (lf 1204357)) (node (lf 12550758539) (lf 8265060175009817395246) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 9372081014206750490710) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 104463000387596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5167521805) (lf 138547525812278) (lf 8117306070738196004896) (lf 5167521805)) (node (lf 31339772698647) (lf 117653516222518) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1022413882368851988) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 8560009904213916385294) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517546404981246148614) (lf 1135020364855738446) (lf 107763145932836) (lf 84023517546404981246148614)) (node (lf 104465954111648) (lf 9298122885732774887482) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401054597152) (lf 124807187660848) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473693) (lf 7010456383720266088468) (lf 3473693) (lf 3473693))) (node (node (lf 1288063580436086798) (lf 131948912345095) (lf 12752224318) (lf 1288063580436086798)) (node (lf 5302214667) (lf 9372062994310682837068) (lf 5302214667) (lf 5302214667)) (node (lf 909421) (lf 7674512144379207122956) (lf 909421) (lf 909421)) (node (lf 3391829) (lf 8117504222524730900500) (lf 3391829) (lf 3391829)))) (node (node (node (lf 172037) (lf 95666437537838) (lf 846766900234190874) (lf 172037)) (node (lf 91277957943850287122137102) (lf 1116988373153251374) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353737) (lf 1080990361923141732) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 5903624714399380570126) (lf 974899) (lf 974899))) (node (node (lf 927837190414786694) (lf 1080966174076698682) (lf 7969822190140798730272) (lf 927837190414786694)) (node (lf 11585104751532957909018) (lf 1080987063388209206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930329) (lf 1022418280549646358) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121530463204868280) (lf 7969741115451901263886) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5972959257) (lf 131948912214023) (lf 855787294433984550) (lf 5972959257)) (node (lf 97926090784102505085681668) (lf 9150666026733141884986) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 127558584074344) (lf 1859747) (lf 1859747)) (node (lf 3506479) (lf 8560009907512451268628) (lf 3506479) (lf 3506479))) (node (node (lf 8338730055520019054755) (lf 1117019160485757030) (lf 7969885257028256448574) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 1035941170838798414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 7010456379322219577356) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 8559982887014198624278) (lf 3375457) (lf 3375457)))) (node (node (node (lf 204817) (lf 1080959577141149742) (lf 8117396139432208695322) (lf 204817)) (node (lf 8781505959783715618958) (lf 9298194936729743179822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369429) (lf 9372063014101892137072) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389599349) (lf 6493929531958414721038) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940559) (lf 112159112331340) (lf 7969885240535582031904) (lf 14026940559)) (node (lf 16980091067) (lf 1144050653250650166) (lf 16980091067) (lf 16980091067)) (node (lf 6510321749) (lf 1044959918455324698) (lf 6510321749) (lf 6510321749)) (node (lf 139104060407996) (lf 1044938477173276686) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 483355) (lf 1035945571099918422) (lf 846777896827027504) (lf 483355)) (node (lf 127008023109831) (lf 1008918473160163404) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1022438075651555408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 7010555462912068419604) (lf 3359035) (lf 3359035))) (node (node (lf 1035920284480454790) (lf 1135043453861691397) (lf 127556503011396) (lf 1035920284480454790)) (node (lf 130306960629901) (lf 123152013983828) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 87970325725196) (lf 16980517101) (lf 16980517101)) (node (lf 3506535) (lf 6789140491931134230550) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1646745) (lf 117656670355510) (lf 108861986488346) (lf 1646745)) (node (lf 417827) (lf 1144016568389681206) (lf 417827) (lf 417827)) (node (lf 48934106488855) (lf 1044959917515800588) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7231817309306648477710) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 113258623828046) (lf 7969741127546529169444) (lf 14161207443)) (node (lf 140200551866543) (lf 8855364999165921312826) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101255887) (lf 1022418281489170468) (lf 15101255887) (lf 15101255887)) (node (lf 3514795) (lf 118756785979406) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873855795212) (lf 1080987064931844192) (lf 7231979461982978293816) (lf 1279072873855795212)) (node (lf 7047159881) (lf 8855446073854818779212) (lf 7047159881) (lf 7047159881)) (node (lf 108807751456828358694338600) (lf 6493893502061884063756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342663) (lf 990895282047385620) (lf 3342663) (lf 3342663))) (node (node (lf 12416524455) (lf 1135002771930923054) (lf 127558113624156) (lf 12416524455)) (node (lf 14027448519) (lf 1144046255204073556) (lf 14027448519) (lf 14027448519)) (node (lf 17114734831) (lf 7010591487311040937996) (lf 17114734831) (lf 17114734831)) (node (lf 3391859) (lf 990895282181603350) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 6051252716781923729434) (lf 1204359)) (node (lf 1351106279309082636) (lf 9298077843139431333934) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 101553901350691461164236816) (lf 1135030259721994336) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 8117459182130410602508) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112159649513604) (lf 139647037456438) (lf 7010510433512864399392) (lf 112159649513604)) (node (lf 93696104730989123407855654) (lf 131948912214070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1022431474555158548) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 6789140487533087719438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963853893275631750) (lf 117656804573268) (lf 8117540260117842952228) (lf 963853893275631750)) (node (lf 5033730115) (lf 8855446063959214129210) (lf 5033730115) (lf 5033730115)) (node (lf 15101304993) (lf 1022431476434206768) (lf 15101304993) (lf 15101304993)) (node (lf 3408159) (lf 84672327663636) (lf 3408159) (lf 3408159))) (node (node (lf 270353) (lf 136347495727111) (lf 990900782289879110) (lf 270353)) (node (lf 13758980235) (lf 1080977167783460942) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 5682272791614206427148) (lf 892971) (lf 892971)) (node (lf 3359063) (lf 120956211920916) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1220741) (lf 918829990421299246) (lf 846767999745835034) (lf 1220741)) (node (lf 105015240155303) (lf 8855401021365870575662) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855378520966094717072) (lf 1135039055815114852) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023669) (lf 6789068429939049660430) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 1116994971229945914) (lf 990895282852692000) (lf 2214731791)) (node (lf 105016045559987) (lf 126450683117622) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 1022438071759241238) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072701) (lf 6789194530728616263694) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 136348502523988) (lf 7969849215037097885734) (lf 12416393367)) (node (lf 109964384813188) (lf 9372062984415078187066) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598382910851810972958756) (lf 990896378270679102) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3375413) (lf 7231862348601457147924) (lf 3375413) (lf 3375413))) (node (node (lf 92370051022980) (lf 1144040757645852677) (lf 8117540274411494113342) (lf 92370051022980)) (node (lf 100344827939109294114897932) (lf 8855473096552094679118) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986468854513834) (lf 84671790792716) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3490145) (lf 6493974572352735019030) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187975) (lf 1135002772535476270) (lf 990895282450038810) (lf 1187975)) (node (lf 7583703087) (lf 9372026949020989390894) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076821) (lf 1022398488668962828) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 7231799294908138962958) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879587985) (lf 1035940073541779532) (lf 8117504229121800667168) (lf 11879587985)) (node (lf 4228341815) (lf 7896125300132025040954) (lf 4228341815) (lf 4228341815)) (node (lf 68725718556749) (lf 1022413883174158368) (lf 68725718556749) (lf 68725718556749)) (node (lf 14093884496544902529086) (lf 8117423154432903200782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813717) (lf 1117010364258517078) (lf 12617908272) (lf 2214813717)) (node (lf 8486466157489772093574) (lf 1117004865827668044) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 1044959922616074328) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 96766955749396) (lf 3506491) (lf 3506491))) (node (node (lf 2751782949) (lf 1144050653854679160) (lf 8117540278809540624454) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 1135030259721961556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674584201973245181964) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 7010510428015306260502) (lf 3391851) (lf 3391851)))) (node (node (node (lf 5033287691) (lf 123154362794038) (lf 8117540254620284813338) (lf 5033287691)) (node (lf 102266595197074) (lf 1008918473160097846) (lf 102266595197074) (lf 102266595197074)) (node (lf 12618104419557713690646) (lf 1022401787338113038) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986798679) (lf 8117261024846317568014) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1008919572671741959) (lf 8117360116132747804708) (lf 1220629)) (node (lf 12819341473) (lf 1008908577555513402) (lf 12819341473) (lf 12819341473)) (node (lf 2089175) (lf 1044959919126413348) (lf 2089175) (lf 2089175)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529))) (node (node (lf 2214813711) (lf 1117015861950873696) (lf 7674728341350577111096) (lf 2214813711)) (node (lf 15638012103) (lf 1035940071327170636) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 7674485122781442850828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 7674701299961603538964) (lf 3490125) (lf 3490125))) (node (node (lf 15637749925) (lf 837765193840148526) (lf 15637749925) (lf 15637749925)) (node (lf 13893198023) (lf 1008923970986836054) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 101164465455116) (lf 16040911055) (lf 16040911055)) (node (lf 3539315) (lf 7969849206241004863510) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 846764701210902554) (lf 1335435)) (node (lf 1351139265060569100) (lf 8486430111093989425198) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 132506252353743) (lf 9298194964217533874272) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 8117504218126684389388) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3154239499) (lf 102260219002885) (lf 91270202834976) (lf 3154239499)) (node (lf 8120639543) (lf 117654455762998) (lf 8120639543) (lf 8120639543)) (node (lf 103971162662587912732344344) (lf 1044959918052671508) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 7305649321597894688782) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677910037) (lf 6711574533) (lf 7010555472807673069606) (lf 1677910037)) (node (lf 13624729795) (lf 1035930175722520634) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 124807187726392) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 6789122476433113088020) (lf 3440941) (lf 3440941))) (node (node (lf 15100813457) (lf 139646433263621) (lf 990910677894529112) (lf 15100813457)) (node (lf 1679437) (lf 8855401038958056620110) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 7231799293808627335180) (lf 614443) (lf 614443)) (node (lf 3490135) (lf 6493947550754970746902) (lf 3490135) (lf 3490135)))) (node (node (node (lf 122887) (lf 963865986695086126) (lf 7010555466210603302938) (lf 122887)) (node (lf 105015105904807) (lf 8486511175887282241582) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 1144052852273938532) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7674512145478718750734) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 927853682350473292) (lf 7969849211738563002400) (lf 3288473613)) (node (lf 103916399583387) (lf 139646433263670) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810635) (lf 1022407285701640218) (lf 1810635) (lf 1810635)) (node (lf 1711436586065690716) (lf 8117360104038119899150) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14563877013) (lf 139646903238740) (lf 107763280150566) (lf 14563877013)) (node (lf 56630687899719) (lf 8265069198701746569292) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 15235317828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 8117306064141126238228) (lf 3522869) (lf 3522869))) (node (node (lf 1368103) (lf 1117024658043895920) (lf 127556100358206) (lf 1368103)) (node (lf 121510062301381) (lf 9298239990318203011150) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 6789122472035066576908) (lf 7584194637) (lf 7584194637)) (node (lf 3424613) (lf 7231844335302459260950) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1187973) (lf 102263507337270) (lf 7305766421785276301338) (lf 1187973)) (node (lf 11879702673) (lf 927843783054671926) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 1022407284762116108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958565) (lf 8117243010447808053262) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 1117004865827602437) (lf 118757993938976) (lf 1204243)) (node (lf 8523341883) (lf 8855355991966666555450) (lf 8523341883) (lf 8523341883)) (node (lf 15101305037) (lf 1022425977802244128) (lf 15101305037) (lf 15101305037)) (node (lf 17114783935) (lf 107761669537806) (lf 17114783935) (lf 17114783935))) (node (node (lf 6241345557) (lf 1144031962157006934) (lf 107763951239216) (lf 6241345557)) (node (lf 5436416071) (lf 963882477154910284) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 15235514460) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 7674674278363839266836) (lf 3178821) (lf 3178821))) (node (node (lf 3288670245) (lf 837765192095285294) (lf 127556637229126) (lf 3288670245)) (node (lf 44535523106831) (lf 136347495727188) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 7010510422517748121612) (lf 7584210991) (lf 7584210991)) (node (lf 3285391) (lf 7010555464011580047382) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624254603) (lf 131948911968261) (lf 6125057710773940551712) (lf 13624254603)) (node (lf 1387172460663029796) (lf 1135019264605519926) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 14564384967) (lf 124807187382286) (lf 14564384967) (lf 14564384967)) (node (lf 16712130791) (lf 6493974567954688507918) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572884127876) (lf 113258758176846) (lf 855787294299766820) (lf 83572884127876)) (node (lf 12685090993) (lf 1116994970223018042) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 124807187578918) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 7969669061156398088212) (lf 3326217) (lf 3326217))) (node (node (lf 4228128783) (lf 1135030260460388448) (lf 108863999754296) (lf 4228128783)) (node (lf 14564335817) (lf 8855473095452583051340) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803273) (lf 5682263784414951669772) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440975) (lf 104463537258516) (lf 3440975) (lf 3440975))) (node (node (lf 1400875) (lf 8486340039101441851438) (lf 1400875) (lf 1400875)) (node (lf 16040714383) (lf 9371954913417183887446) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 990895281510514700) (lf 16040714415) (lf 16040714415)) (node (lf 3424633) (lf 7674728322658879438870) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 108861718052886) (lf 548883)) (node (lf 12550791339) (lf 7600977388355065577518) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 9150666042126304673878) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 7969849200743446724620) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624369291) (lf 136348502523958) (lf 7231862355198526914592) (lf 13624369291)) (node (lf 31339772796967) (lf 1080977167783411766) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 1022405086275698708) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 7674566188674247294990) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1117005966212005966) (lf 8560145024297365651492) (lf 5838675991)) (node (lf 104466222612656) (lf 8486466146488078221370) (lf 104466222612656) (lf 104466222612656)) (node (lf 1585320401323098192) (lf 1044959919260631078) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375389) (lf 6493947549655459119124) (lf 3375389) (lf 3375389))) (node (node (lf 1288047087359016974) (lf 126452763508836) (lf 127555697705016) (lf 1288047087359016974)) (node (lf 5167996995) (lf 9298239989218691383372) (lf 5167996995) (lf 5167996995)) (node (lf 1117020816129196200) (lf 6789068428839538032652) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260753) (lf 8117459186528457113620) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 8925921287) (lf 7969714100451206758426) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 95664223191086) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353741) (lf 9298276029010826690656) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 127552744914956) (lf 958515) (lf 958515))) (node (node (lf 783705509597364358) (lf 102263507681338) (lf 96767761055776) (lf 783705509597364358)) (node (lf 136351858360472) (lf 1144031961552699446) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043081) (lf 1022407285433204758) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521802424) (lf 7010510423617259749390) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825410069) (lf 126452763508820) (lf 7231952430489609371686) (lf 3825410069)) (node (lf 46734412161093) (lf 9150620990736868098106) (lf 46734412161093) (lf 46734412161093)) (node (lf 843875) (lf 124807321976894) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 7674566191972782178324) (lf 3408175) (lf 3408175))) (node (node (lf 11476983971) (lf 1080990363466727526) (lf 7969876249829001691198) (lf 11476983971)) (node (lf 44535388872717) (lf 9150593980134220103758) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 6493947545257412608012) (lf 1941675) (lf 1941675)) (node (lf 3293529) (lf 7674539171474529533974) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1237127) (lf 1035923578652311557) (lf 846777895350632474) (lf 1237127)) (node (lf 8781505959783715651750) (lf 1135002771931299886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 9372063008604333998182) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 5682272792713718054926) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 8117450185926272122912) (lf 9731956877)) (node (lf 855787295844155546) (lf 1135039055815114806) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 1022431474957811738) (lf 1810525) (lf 1810525)) (node (lf 139104597410012) (lf 101164599672846) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1269787) (lf 117656804687958) (lf 118758396592166) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 9298086866831360507980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 1044943973456347206) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522871) (lf 7969741118750436147220) (lf 3522871) (lf 3522871))) (node (node (lf 127005338427555) (lf 1144046255673950320) (lf 114362363281476) (lf 127005338427555)) (node (lf 130306960629957) (lf 1080981565829988436) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 7674566187574735667212) (lf 8389501005) (lf 8389501005)) (node (lf 3408231) (lf 8560009908611962896406) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384593) (lf 8926167094) (lf 104463939911706) (lf 1384593)) (node (lf 1466419) (lf 1035930175722176566) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 6493947546356924235790) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 1135019265344110668) (lf 846768000416923684) (lf 14161191059)) (node (lf 12819325103) (lf 8265069188806141919290) (lf 12819325103) (lf 12819325103)) (node (lf 1843415) (lf 15235022880) (lf 1843415) (lf 1843415)) (node (lf 3416479) (lf 8117504219226196017166) (lf 3416479) (lf 3416479))) (node (node (lf 6241296397) (lf 1035951066443415559) (lf 127555160834096) (lf 6241296397)) (node (lf 7047028805) (lf 9371909871923351961676) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 5903597691702104670220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 882808890990297108) (lf 3162439) (lf 3162439))) (node (node (lf 7046897705) (lf 95664222945326) (lf 8560280160873489334360) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 1144040757645852756) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 8117360102938608271372) (lf 8523735087) (lf 8523735087)) (node (lf 3482023) (lf 101165136543766) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 118757322850326) (lf 1335429)) (node (lf 837765199679471754) (lf 918829988206706734) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553310987325458780586000) (lf 1035951066443448416) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507191877809) (lf 107761535320076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 630797) (lf 139646432886789) (lf 90170691190816) (lf 630797)) (node (lf 34638307680295) (lf 123151745450038) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 1022418280415428628) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164280) (lf 87970459942926) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 118207768879251) (lf 1144027563976278094) (lf 7674737337554715590692) (lf 118207768879251)) (node (lf 103366442483872) (lf 9371909862027747311674) (lf 103366442483872) (lf 103366442483872)) (node (lf 12986944727638820388896) (lf 1022424879364341808) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490077) (lf 7674539170375017906196) (lf 3490077) (lf 3490077))) (node (node (lf 1288063580033433614) (lf 131950455947364) (lf 972885284268736580) (lf 1288063580033433614)) (node (lf 13893214411) (lf 9372081008709192351820) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 7969660049559096819724) (lf 893027) (lf 893027)) (node (lf 3424597) (lf 114359142055956) (lf 3424597) (lf 3424597)))) (node (node (node (lf 303109) (lf 95666571755566) (lf 7010501423015074758682) (lf 303109)) (node (lf 91277957943849737030778894) (lf 1135002771931168814) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 1135033558256894052) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 6051198666989325418510) (lf 811059) (lf 811059))) (node (node (lf 927837190347636870) (lf 1080966174210916410) (lf 101165807632416) (lf 927837190347636870)) (node (lf 11585104751532957843482) (lf 1117015860944044086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454570696) (lf 124807187447830) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1024123) (lf 8117315068041846112270) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 131950455947348) (lf 990895283255345190) (lf 5973155865)) (node (lf 97926681079912863791333380) (lf 9298239979323086733370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1540195) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522863) (lf 87970862596116) (lf 3522863) (lf 3522863))) (node (node (lf 303139) (lf 1135033558256893957) (lf 108864402407486) (lf 303139)) (node (lf 100344237589254090412032012) (lf 1117005965339426894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 7674539165976971395084) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 84672461881366) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598033) (lf 1116988374025961518) (lf 101165404979226) (lf 598033)) (node (lf 8781505959233624260750) (lf 9371981913024715604014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 9372081028500401651824) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131109) (lf 6789077437138304417806) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715085) (lf 112159246549068) (lf 8560181050895361425440) (lf 10805715085)) (node (lf 16912982202) (lf 1144052852273938486) (lf 16912982202) (lf 16912982202)) (node (lf 68725987057741) (lf 15234973722) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139544861982818492) (lf 12617629710) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12550627475) (lf 1080981567239487574) (lf 8117396151526836600880) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 112156897607756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 1044959922079203408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 7305703368091958116372) (lf 3391803) (lf 3391803))) (node (node (lf 1035923583082487942) (lf 1135043454465704056) (lf 8117504250012521594950) (lf 1035923583082487942)) (node (lf 8707854109071898132676) (lf 1035951066443415636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 846766899294666764) (lf 16175177933) (lf 16175177933)) (node (lf 3539303) (lf 846766899965755414) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1646761) (lf 123151745204229) (lf 7969930273233320935450) (lf 1646761)) (node (lf 3959873587) (lf 927853678659469366) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 15234859020) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 7305604285601620901902) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 113258758045774) (lf 91270471270436) (lf 12013756563)) (node (lf 139650796044462) (lf 9150512904345811009594) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114603735) (lf 124807187562532) (lf 17114603735) (lf 17114603735)) (node (lf 3547567) (lf 120955809267726) (lf 3547567) (lf 3547567))) (node (node (lf 1279072873453092876) (lf 1117015860944044037) (lf 7969849224932702535736) (lf 1279072873453092876)) (node (lf 13490512069) (lf 9150593979034708475980) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 846754804666581004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375437) (lf 1044938477575929876) (lf 3375437) (lf 3375437))) (node (node (lf 15637749927) (lf 1144009971319881774) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 1135043453861691476) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 7231952416195958210572) (lf 16175194319) (lf 16175194319)) (node (lf 3424627) (lf 12617695254) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 6125039693076896153626) (lf 1335431)) (node (lf 1351139265060618276) (lf 9371864819434403758126) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 132505178595533) (lf 1144037459110953056) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 8560181039900245147660) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 112159850864772) (lf 918836583665713157) (lf 7305658338692754096160) (lf 112159850864772)) (node (lf 93696104730989123407855638) (lf 138546787287094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1022435872601735188) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456441) (lf 846766899428884494) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117657945956486) (lf 123151745449989) (lf 120957285662756) (lf 117657945956486)) (node (lf 13356277955) (lf 9150593969139103825978) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 1022435874480783408) (lf 15101272273) (lf 15101272273)) (node (lf 3490079) (lf 6051252713483388846100) (lf 3490079) (lf 3490079))) (node (node (lf 794657) (lf 138546787418117) (lf 13289095238) (lf 794657)) (node (lf 1695947) (lf 1135020364117213262) (lf 1695947) (lf 1695947)) (node (lf 909411) (lf 5903633720499123699724) (lf 909411) (lf 909411)) (node (lf 3408215) (lf 127553281785876) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1351813) (lf 927837189676056622) (lf 7010510430214329516058) (lf 1351813)) (node (lf 97318524477583) (lf 9150548926545760272430) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609906966672) (lf 1144046255204073572) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 846758103335731214) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 1135009369605242938) (lf 12617777184) (lf 3288473615)) (node (lf 105016045559979) (lf 131948912345142) (lf 105016045559979) (lf 105016045559979)) (node (lf 9150593986187843141784) (lf 1044959918186889238) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347548) (lf 846773496498749454) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563877015) (lf 138546787287045) (lf 8117423167627042734118) (lf 14563877015)) (node (lf 112163408068740) (lf 9372080998813587701818) (lf 112163408068740) (lf 112163408068740)) (node (lf 107598678076771388835266596) (lf 1044959920871243838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565))) (node (node (lf 92370051022980) (lf 1144040758115811430) (lf 8560262132181328658494) (lf 92370051022980)) (node (lf 114912724082829) (lf 9150621001731984375886) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 6051252709085342334988) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 6789122477532624715798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 1135002772669693998) (lf 1044938477978583066) (lf 1253511)) (node (lf 7583703081) (lf 9372062977818008420398) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 1022399588180606988) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 7305586271203111387150) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027071633) (lf 1080976068271767557) (lf 114359947362336) (lf 14027071633)) (node (lf 69823216705591) (lf 8265060181606887161914) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 1022418281220735008) (lf 6241820749) (lf 6241820749)) (node (lf 1720444884832141374) (lf 8560145012202737745934) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214813709) (lf 1135024762163740677) (lf 8117423173124600873008) (lf 2214813709)) (node (lf 8486466157489704943750) (lf 1135019264605585484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 14496325720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 846777894947979284) (lf 3522875) (lf 3522875))) (node (node (lf 3288670247) (lf 1144052852273938437) (lf 8560262136579375169606) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 1144037459110920276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 8117306059743079727116) (lf 7584211047) (lf 7584211047)) (node (lf 3457387) (lf 8560036930209727168534) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9597722763) (lf 6711328773) (lf 118757591285786) (lf 9597722763)) (node (lf 3825623077) (lf 112156897542198) (lf 3825623077) (lf 3825623077)) (node (lf 12618104419007622332438) (lf 1022405085873045518) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798647) (lf 84671925010446) (lf 7986798647) (lf 7986798647))) (node (node (lf 204821) (lf 1008919575289135182) (lf 96768029491236) (lf 204821)) (node (lf 12819308721) (lf 102261292957754) (lf 12819308721) (lf 12819308721)) (node (lf 2089167) (lf 15235055652) (lf 2089167) (lf 2089167)) (node (lf 3227913) (lf 6789077440436839301140) (lf 3227913) (lf 3227913))) (node (node (lf 4228128795) (lf 1135030259721961477) (lf 7969876246530466807864) (lf 4228128795)) (node (lf 14027399365) (lf 1080976068271964236) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 7969633027961332547596) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539277) (lf 7969849205141493235732) (lf 3539277) (lf 3539277))) (node (node (lf 12416589993) (lf 7896044228741662457902) (lf 12416589993) (lf 12416589993)) (node (lf 13893197967) (lf 8855446079352376918102) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 855787292689154060) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 8117423158830949711894) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 7010483408616565243930) (lf 1597579)) (node (lf 1433647) (lf 8855364992568851546158) (lf 1433647) (lf 1433647)) (node (lf 123709085573265) (lf 9371981940512506298464) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367650955440) (lf 114358605185036) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5301985295) (lf 102263507550266) (lf 6789194540624220913696) (lf 5301985295)) (node (lf 8120639513) (lf 1035945568885194806) (lf 8120639513) (lf 8120639513)) (node (lf 103972048106303450790821912) (lf 9932922900) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641107641) (lf 7674584203072756809742) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214797335) (lf 8926298196) (lf 8117360117232259432486) (lf 2214797335)) (node (lf 14161600707) (lf 1080966172667314234) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 1022421581366280248) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 846764700808249364) (lf 3457325) (lf 3457325))) (node (node (lf 123156108083344) (lf 139646903238756) (lf 14497054808) (lf 123156108083344)) (node (lf 51132458688581) (lf 9298122896727891165262) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133264657432618) (lf 7969669056758351577100) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178841) (lf 6789095455934860443670) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 963865986829303854) (lf 7305703371390492999706) (lf 188423)) (node (lf 105015105904783) (lf 8855446057362144362542) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 9150666050922397696102) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7969660050658608447502) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 927853682484691020) (lf 8117423164328507850784) (lf 5435957261)) (node (lf 105015911276699) (lf 1080990361923141686) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 1022413882771505178) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 8560081961807954444302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416458905) (lf 139646433132551) (lf 7969885243834116915238) (lf 12416458905)) (node (lf 56630687883331) (lf 927853680135880780) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 1022431477910601798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 90169885884436) (lf 3408183) (lf 3408183))) (node (node (lf 56628003282983) (lf 1135039055815114757) (lf 7674737355146901635140) (lf 56628003282983)) (node (lf 114912724033677) (lf 9372026966613175435342) (lf 114912724033677) (lf 114912724033677)) (node (lf 925805) (lf 846764700271378444) (lf 925805) (lf 925805)) (node (lf 3457381) (lf 7305631311597431685142) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253509) (lf 102263641554998) (lf 7674701303260138422298) (lf 1253509)) (node (lf 16174686383) (lf 102260219002934) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 1022408384273760268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 8559964868217642598414) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 1117004866700378188) (lf 8560280130087163756576) (lf 1543675923)) (node (lf 4228309039) (lf 9150503897146556252218) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 1022431475360464928) (lf 16980386013) (lf 16980386013)) (node (lf 17114718399) (lf 7674737325460087685134) (lf 17114718399) (lf 17114718399))) (node (node (lf 6241345549) (lf 123152013983749) (lf 108863462883376) (lf 6241345549)) (node (lf 5973286983) (lf 8486466156383682871372) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 15571116136) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195205) (lf 7969822183543728963604) (lf 3195205) (lf 3195205))) (node (node (lf 3825541157) (lf 918829986595913774) (lf 8560262142076933308496) (lf 3825541157)) (node (lf 43435743043599) (lf 139646433263700) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735143) (lf 846773496364531724) (lf 8523735143) (lf 8523735143)) (node (lf 3375473) (lf 96767089967126) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10403045515) (lf 131950321729590) (lf 6493992592248802672672) (lf 10403045515)) (node (lf 1387172460663029780) (lf 1144026463994478646) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16577667287) (lf 1022431474152505358) (lf 16577667287) (lf 16577667287)) (node (lf 16712130775) (lf 6789122473134578204686) (lf 16712130775) (lf 16712130775))) (node (node (lf 83572884127876) (lf 1035941170838618117) (lf 936852087592583204) (lf 83572884127876)) (node (lf 12685090977) (lf 1135009369000935482) (lf 12685090977) (lf 12685090977)) (node (lf 53332555800657) (lf 1022424878693253158) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162383) (lf 8117243013746342936596) (lf 3162383) (lf 3162383))) (node (node (lf 1812127759) (lf 1144037459580928096) (lf 114361557975096) (lf 1812127759)) (node (lf 15638077641) (lf 9150621000632472748108) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 5903624713299868942348) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 8117450179329202356244) (lf 3457359) (lf 3457359))) (node (node (lf 385067) (lf 8855274920576303972398) (lf 385067) (lf 385067)) (node (lf 8781587041621250719886) (lf 1035945568885309526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 1044938477039058956) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 8117450180428713984022) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8117504223624242528278) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 918829987132964910) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 9298239994716249522262) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 8117423153333391573004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7453250302387237781643) (lf 138546787041285) (lf 7674584212968361459744) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 1135020364117164086) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 1022408384810631188) (lf 16577650839) (lf 16577650839)) (node (lf 66528305946681) (lf 7969714093854136991758) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838659603) (lf 1135020364117164037) (lf 104464611000356) (lf 5838659603)) (node (lf 104466222612640) (lf 8855401027962940342330) (lf 104466222612640) (lf 104466222612640)) (node (lf 1585320401323098144) (lf 15235072038) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3391773) (lf 6789095454835348815892) (lf 3391773) (lf 3391773))) (node (node (lf 1288063580436119574) (lf 126452897726564) (lf 882809993186279486) (lf 1288063580436119574)) (node (lf 5167996939) (lf 9372026965513663807564) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579047833768) (lf 846758103201513484) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342673) (lf 8560181044298291658772) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 113258757996549) (lf 8117288053041151606810) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 1035923578652622894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 9372063005305799114848) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 5534689832924518449166) (lf 974947) (lf 974947))) (node (node (lf 927820697673220230) (lf 102261292744711) (lf 7010591498306157215776) (lf 927820697673220230)) (node (lf 1531963) (lf 123152013983798) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 1022408384944848918) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 7305658328797149446158) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5972893717) (lf 126452897726548) (lf 8560118003799113007142) (lf 5972893717)) (node (lf 55531042054213) (lf 9298194943326812946490) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 124807858847814) (lf 1892579) (lf 1892579)) (node (lf 3440943) (lf 7969714097152671875092) (lf 3440943) (lf 3440943))) (node (node (lf 12013854883) (lf 1117019159478976517) (lf 8117450202418946539582) (lf 12013854883)) (node (lf 51132727140365) (lf 9298167932724164952142) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958115) (lf 6789095450437302304780) (lf 1958115) (lf 1958115)) (node (lf 3342681) (lf 7969687076654419230742) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 1035923580733145134) (lf 7010591495007622332442) (lf 1368199)) (node (lf 8781442908838841073806) (lf 1144009971320258606) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076883) (lf 9372081023002843512934) (lf 51133264076883) (lf 51133264076883)) (node (lf 1108019663920054450) (lf 5903633721598635327502) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805715087) (lf 1008918475777507404) (lf 107762877497376) (lf 10805715087)) (node (lf 846779546229620890) (lf 1144046255204073526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555767885) (lf 1022435873004388378) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104597409980) (lf 891816089842401294) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 221203) (lf 1035945568885194757) (lf 120957419880486) (lf 221203)) (node (lf 127008023060679) (lf 9371873843126332932172) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 15235334214) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 8117315071340380995604) (lf 3277113) (lf 3277113))) (node (node (lf 783718705347707014) (lf 1144046255204073479) (lf 118760409858116) (lf 783718705347707014)) (node (lf 121509793800333) (lf 1135024762163740756) (lf 121509793800333) (lf 121509793800333)) (node (lf 1024109) (lf 7969714092754625363980) (lf 1024109) (lf 1024109)) (node (lf 3424615) (lf 87970996813846) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646737) (lf 5637586951) (lf 7674737332057157451802) (lf 1646737)) (node (lf 450611) (lf 1080966172666970166) (lf 450611) (lf 450611)) (node (lf 48934106587207) (lf 1022435872064864268) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 6789095451536813932558) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1144026464464650316) (lf 7010510435711887654948) (lf 10403111059)) (node (lf 17114325179) (lf 927843784531230778) (lf 17114325179) (lf 17114325179)) (node (lf 1843407) (lf 1022408385884373028) (lf 1843407) (lf 1843407)) (node (lf 3449251) (lf 114358739402766) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626674442252) (lf 1035951068658057312) (lf 855787295641944120) (lf 10478164982626674442252)) (node (lf 5973352521) (lf 1008918473428697164) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 6051171644292049518604) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211591) (lf 936852086518841364) (lf 3211591) (lf 3211591))) (node (node (lf 11342766245) (lf 1035923578652377134) (lf 120960775323736) (lf 11342766245)) (node (lf 14027448523) (lf 1117024657037197396) (lf 14027448523) (lf 14027448523)) (node (lf 7449731119) (lf 96766418878476) (lf 7449731119) (lf 7449731119)) (node (lf 3539313) (lf 855787293360242710) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 120956346138646) (lf 1597573)) (node (lf 2885984269) (lf 8486421103894734667822) (lf 2885984269) (lf 2885984269)) (node (lf 101553901283135817486237712) (lf 1080987063388242016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856721) (lf 7674737324360576057356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79174300680324) (lf 139646903238710) (lf 6494001599448057430048) (lf 79174300680324)) (node (lf 34638307680279) (lf 6711574582) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882133) (lf 124807187431444) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466033208) (lf 6125057700878335901710) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83573018345606) (lf 1144027564110495822) (lf 108862657576996) (lf 83573018345606)) (node (lf 1597507) (lf 1008908577824047162) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 1022425978875985968) (lf 15101305049) (lf 15101305049)) (node (lf 3522845) (lf 7969687075554907602964) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 136347495727109) (lf 990899682778251332) (lf 1318945)) (node (lf 13758980291) (lf 1008919572671791182) (lf 13758980291) (lf 13758980291)) (node (lf 1007725) (lf 8117234002149041668108) (lf 1007725) (lf 1007725)) (node (lf 3473749) (lf 8117540251321749930004) (lf 3473749) (lf 3473749)))) (node (node (node (lf 565253) (lf 837765197128482862) (lf 90170288537626) (lf 565253)) (node (lf 97318524510375) (lf 1144009971320127534) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906966728) (lf 1144040757645852772) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 679987) (lf 6124985643284297842702) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1116994970222804997) (lf 855787294031331360) (lf 1187857)) (node (lf 11585104749883086422042) (lf 1135030259721961526) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008925627905540248) (lf 1022431474689376278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 8560036925811680657422) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 136347495596037) (lf 12617826342) (lf 10268893333)) (node (lf 97926681115941660810297348) (lf 9372026955618059157562) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 1859772) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 846766899831537684) (lf 3244337) (lf 3244337))) (node (node (lf 335909) (lf 1135033558861054054) (lf 8560226103384309628990) (lf 335909)) (node (lf 100344827939109294114947084) (lf 1135020364117344334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 7969687071156861091852) (lf 1859755) (lf 1859755)) (node (lf 3440993) (lf 6051252714582900473878) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605869320014184452) (lf 1116988374160179246) (lf 855787293628678170) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 9150666020136072118318) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 9372081032898448162936) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 846759202847375374) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456909) (lf 1035940071326973957) (lf 108862389141536) (lf 11879456909)) (node (lf 1564735) (lf 7600977394952135344186) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1022407286104293408) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 7674701296663068655630) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 1080981567373705302) (lf 101166881374256) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 1035940071327039564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 15235416144) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 7969786154746709934100) (lf 3440955) (lf 3440955))) (node (node (lf 1035923583015338118) (lf 1144050653250650117) (lf 8560226107782356140102) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 1080987063388209236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 7010501415318493364236) (lf 16980484301) (lf 16980484301)) (node (lf 3309929) (lf 7010501420816051503126) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7379454317793767374980) (lf 123154228576310) (lf 8117504225823265783834) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 112155823800374) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 1022398488803180558) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800663) (lf 7674539167076483022862) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 963883579015348302) (lf 846773497975144484) (lf 14161240211)) (node (lf 12819341497) (lf 9298086856935755857978) (lf 12819341497) (lf 12819341497)) (node (lf 17114603727) (lf 1022421580024102948) (lf 17114603727) (lf 17114603727)) (node (lf 3383707) (lf 127552879132686) (lf 3383707) (lf 3383707))) (node (node (lf 1279072873855746060) (lf 1117015861816655968) (lf 8560145035292481929272) (lf 1279072873855746060)) (node (lf 14027399367) (lf 9298167931624653324364) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 7010402336126691033100) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440973) (lf 12617678868) (lf 3440973) (lf 3440973))) (node (node (lf 11879653541) (lf 7527109347266800336942) (lf 11879653541) (lf 11879653541)) (node (lf 16040730831) (lf 1144050653250650196) (lf 16040730831) (lf 16040730831)) (node (lf 16175194287) (lf 7674674273965792755724) (lf 16175194287) (lf 16175194287)) (node (lf 3473779) (lf 7305766419586253045782) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 6493974574551758274586) (lf 1597575)) (node (lf 1351139265060618252) (lf 927837186387722286) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 123709085573321) (lf 8855473106447699329120) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 108861046964236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 918836587491065914) (lf 7674593220167616217120) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 139646433132598) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 990873288526495764) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 7010501416418004992014) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117657878806662) (lf 123154228576340) (lf 127554355527716) (lf 117657878806662)) (node (lf 13624713411) (lf 9298167921729048674362) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 1044959919931719728) (lf 15101272225) (lf 15101272225)) (node (lf 3522847) (lf 6125039689778361270292) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 138547391594596) (lf 990906279848018000) (lf 6509830169)) (node (lf 1663171) (lf 1144027563506171982) (lf 1663171) (lf 1663171)) (node (lf 909355) (lf 6124994649384040972300) (lf 909355) (lf 909355)) (node (lf 3424599) (lf 5903651740395191353366) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1613957) (lf 95666437783598) (lf 91269800181786) (lf 1613957)) (node (lf 105015240155279) (lf 9298122879135705120814) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855446076609906933904) (lf 1135043453861691492) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007251) (lf 7010429358823966933006) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 1135009369739460666) (lf 7231979448788838760480) (lf 5435957263)) (node (lf 105016045559963) (lf 136347495727158) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454455960) (lf 15234940950) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1711436586065756268) (lf 7010555459613533536270) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780629) (lf 138547391594580) (lf 8560145025396877279270) (lf 10805780629)) (node (lf 112163609419908) (lf 927853679062138956) (lf 112163609419908) (lf 112163609419908)) (node (lf 1892455) (lf 15235268670) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7674584206371291693076) (lf 3473717) (lf 3473717))) (node (node (lf 11074289796) (lf 1144040758250029158) (lf 118760007204926) (lf 11074289796)) (node (lf 112713566560397) (lf 9298194954321929224270) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 6125039685380314759180) (lf 7584194661) (lf 7584194661)) (node (lf 3375461) (lf 846764700942467094) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384583) (lf 1144009971790233646) (lf 12617728026) (lf 1384583)) (node (lf 11216124826914795094032) (lf 9372080992216517935150) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995510293) (lf 1022401787203895308) (lf 51132995510293) (lf 51132995510293)) (node (lf 1024117) (lf 7674521152677973508110) (lf 1024117) (lf 1024117))) (node (node (lf 14027202705) (lf 1080976069681348684) (lf 8117540257918819696672) (lf 14027202705)) (node (lf 4228341807) (lf 918836585276473402) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 124807187529760) (lf 8389369941) (lf 8389369941)) (node (lf 1720444884832075838) (lf 104463134605326) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6241394715) (lf 1135024762768031830) (lf 104465416306736) (lf 6241394715)) (node (lf 1646665) (lf 1144026463994544204) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 15235481688) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7010591491709087449108) (lf 3350935) (lf 3350935))) (node (node (lf 3825541159) (lf 1144052852743716988) (lf 118760544075846) (lf 3825541159)) (node (lf 8707854109071898083468) (lf 126450683117652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 90169349013516) (lf 8523751535) (lf 8523751535)) (node (lf 3506539) (lf 91269531746326) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10403029131) (lf 8926298166) (lf 120956614574106) (lf 10403029131)) (node (lf 3422855189) (lf 1035940071326974006) (lf 3422855189) (lf 3422855189)) (node (lf 14564384979) (lf 1022407284896333838) (lf 14564384979) (lf 14564384979)) (node (lf 7986667575) (lf 6051252710184853962766) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704458261) (lf 113256409186309) (lf 846777896021721124) (lf 5704458261)) (node (lf 12819308705) (lf 1035930175722389562) (lf 12819308705) (lf 12819308705)) (node (lf 17114521807) (lf 1022413883576811558) (lf 17114521807) (lf 17114521807)) (node (lf 3260681) (lf 846759203250028564) (lf 3260681) (lf 3260681))) (node (node (lf 2214780943) (lf 1135030260326170720) (lf 8117450199120411656248) (lf 2214780943)) (node (lf 14564270277) (lf 1117004865827799116) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915977) (lf 8117206980551277395980) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359055) (lf 8117423157731438084116) (lf 3359055) (lf 3359055))) (node (node (lf 15637815465) (lf 8264979110216524578862) (lf 15637815465) (lf 15637815465)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 17114718415) (lf 936852085981970444) (lf 17114718415) (lf 17114718415)) (node (lf 3375481) (lf 8560145016600784257046) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 7231844337501482516506) (lf 1335443)) (node (lf 34637904994343) (lf 9298086850338686091310) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595473) (lf 9150666047623862812768) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085497268139327664) (lf 8117540246923703418892) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81605370723237347941498886) (lf 963872583764852794) (lf 7010555469509138186272) (lf 81605370723237347941498886)) (node (lf 11511308765289750265880) (lf 1080981565829988406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 15234924564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 8560027918612425900046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825410071) (lf 6711574535) (lf 96768163708966) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 1135009369001066554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 882806688678707256) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506477) (lf 7010483405318030360596) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 139647037456484) (lf 14765490268) (lf 11208532131)) (node (lf 42336231399437) (lf 1008919572940324942) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 8117243009348296425484) (lf 1958125) (lf 1958125)) (node (lf 3211609) (lf 846761402407534614) (lf 3211609) (lf 3211609)))) (node (node (node (lf 319495) (lf 1008901982968873006) (lf 7674638252865355120666) (lf 319495)) (node (lf 105015105872015) (lf 9150593962542034059310) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761491) (lf 9298240003512342544486) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 8117234003248553295886) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 112155823800325) (lf 8560145022098342395936) (lf 3288604689)) (node (lf 105015911211163) (lf 1117019159478976566) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 1022418280818081818) (lf 1728667) (lf 1728667)) (node (lf 1711436585663037532) (lf 96766553096206) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14563942553) (lf 139647037456468) (lf 108862791794726) (lf 14563942553)) (node (lf 56630687948871) (lf 8486430127586663841868) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 6494001592850987663380) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199971) (lf 1135039056419192944) (lf 8117459212916736180292) (lf 30239724199971)) (node (lf 130306960662733) (lf 9372081009808703979598) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 7010483400919983849484) (lf 8389501029) (lf 8389501029)) (node (lf 3506533) (lf 7674566193072293806102) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384581) (lf 112159112134710) (lf 7969849208440028119066) (lf 1384581)) (node (lf 16174686377) (lf 963872580610506806) (lf 16174686377) (lf 16174686377)) (node (lf 102762974708232082422267924) (lf 1022418279878557708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980582645) (lf 82472901722126) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 1117004866834595916) (lf 120957017227296) (lf 10134659219)) (node (lf 69823216672815) (lf 9298077849736501100602) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353229) (lf 1022435873407041568) (lf 16980353229) (lf 16980353229)) (node (lf 140204243271870) (lf 7969885230639977381902) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214764557) (lf 123154228609120) (lf 114361021104176) (lf 2214764557)) (node (lf 7047028807) (lf 8855401037858544992332) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 5460875833932270125068) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 8117396136133673811988) (lf 3260741) (lf 3260741))) (node (node (lf 7046766629) (lf 95663149203502) (lf 118761215164496) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 1080990361923141716) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 7010555458514021908492) (lf 7449927759) (lf 7449927759)) (node (lf 3408241) (lf 846777895082197014) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11476787339) (lf 131948911968263) (lf 6789140497428692369440) (lf 11476787339)) (node (lf 11363716797751540088852) (lf 113255335444534) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 14564384919) (lf 1044959917650018318) (lf 14564384919) (lf 14564384919)) (node (lf 17114783975) (lf 846764700405596174) (lf 17114783975) (lf 17114783975))) (node (node (lf 10000416900) (lf 1080977169192976462) (lf 12617809956) (lf 10000416900)) (node (lf 12685025441) (lf 1144016568389894202) (lf 12685025441) (lf 12685025441)) (node (lf 53332555800609) (lf 1022425978204897318) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 82473304375316) (lf 3244303) (lf 3244303))) (node (node (lf 4228079639) (lf 1144037459110920199) (lf 8117540271112959230008) (lf 4228079639)) (node (lf 15638143177) (lf 9298194953222417596492) (lf 15638143177) (lf 15638143177)) (node (lf 1117024664621465800) (lf 6051198665889813790732) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490127) (lf 8560172037099036901396) (lf 3490127) (lf 3490127))) (node (node (lf 483371) (lf 9150422825756193669166) (lf 483371) (lf 483371)) (node (lf 1712209) (lf 1080981565830103126) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 12617613324) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473785) (lf 7969885235038023893014) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p37722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d0e339846f252614ea9a0c13f267f034c037533d81aa01ba99dc18f06194ce63c4845c92bf257c4b0806ea66f487439e533585aa2a3a250c4a10def013c37b87a2a65f4cbc37a533388264cc63d0932f8fea1e0a996c2fb0c31267e4ce899f00dd4cae065806ea6530504037532784ba0c2a992c26104be01ba991c5ef04910c7621f831d06994c262689308a57309c413792b8a58717e496153218cfe17c436f531f8d620b543d952ff8cee4bfa975d2eb0dbd1e5e3fe8796a63b19bc21a531b8f6a1dfa98cc0d700dd4c5e3ac8754a62b1d04989c7e50f914a4635882d525214c46358826d05a60aa2369c8170e9618ae35786d30c560aa2987d23910114c3695a85b2a61720343d65309832a1422983c33f1a8d1dde40c8776a52b149494a53058cda177436853038192029a980c5ad0c82130a97fc109052d4bf619f853aa46748cc16052fb8b961b1a97cc4cf0b92023491a52f782ae058478552f58bca1b5a979c41507f94bc61c683cca57747bc16391f504de4aea916c6c90d9618e491652ef8dee013a8f7c5b10412082c8f747d38fa620343bc47498f521d22377c6ef0e314bb62e68616a5d718fc16052e98bae1b42973c5ef0c354b963ea859ca5970e5496552e38bde16ca970c44300491b96372880aa5bf100c30352dd840a0b9416252db840a16ca964d2c90f2d1b5e35786d6a5b3082c0a782c6a5af019c96ac06b03394b4e2f186d68f6719c436a46eb8dd61eca968c0e7022d4b3e2eb924aa543123423844b18b8e4a82256c4ad00d612c2966c5e50d5e19c416f86d2a59717b42d952c98ffa207235ac6af0d6a1cb4963c6af0cda177436952c58a4a14fa35fc6550d7d4b0e17586dea583149c29581c88fa31bbc3e8859ca57f1af42ce880910321f4295dc27107324aea95ec085029a4aee1cb8024a5730e4c1c78024a56f4a5c40e52b58a5214ac01252b38cde1b423b8c7e50ee14ac627092af8b9e1b2a956c5bd08060e0c04683aea5571bbc40b86d2a5531814953c80b101a1f7a952c5d725471abc36952a18d76202437788170da14a7e860929d9ef6057c705529b840a0922901c2530c0d1cb694188168e4b149490146e98a4a1d343a886e50dd21c943e287d5045a14fc1ee859c8ddb1bb439652998a7a1c9c94bc7fd0f8d4806900859ca52b0cfc29f52938f921f943cc529184da0aa2947c22d0b360f82946c253251707f41135289840209b41585287826a043a942c43d08dd1b4635786d0a507206440452818d5e1b6493e822aa4ff1f94394527d8e521f9440f4111815a02ac00c8063022149ee0e385f5039549e602381c70bea49823a3c29f009e1d1c37bc7db0ded06ce01a81e7036508ce02381e90466071a23ec0e501c6191a047c5ef012a023c2e6807b040e16ca080c033020111de23b847d0c8d434686490cb06b64342864c35d06ce432293bc033027201ba935c54906e649aa0d9c19f036549d6024831b071a0d321f9c3f323da0d4c1a883eb062a0f328f6c36d06de0f321f9c3f323d949ce0ea81db20f549ae023926a81f7038407d508b897a422a938c151057e13042d9526f81c204e407d526d872216ca935c1cb00460d42934c36f07d610da933d0e10c024352932c2f52149498e018808ea4bb011c92e526183ce011c0cf81caa4bf08cc92d525d83960034037525b808e07a40e64765900a1d9292cc67924a5495e210806ea4ab0ac40c687138e9a203438952538bf20ba436f525185ae02740c4524f83621b9a926c2a1054601ba925c6af0ce20b8436c5249a48e1af440486ef0e961fa415485990c61491e2c68593248b18c415492438fda1ff43a7524181be03fa21ac6af05b610d491146e789aa0ca432c808d0a4614d43dd86e707631c6c3b792190b360ec291fc063095d48f621e848d08dd48ee1cb834ea47320643a552378d5e09b433882b1086b487c369442f885e019c21a523588020e0c1d752338c721b1a918c4010a1148662e49218a45f1abc16c85e504021b5c90f82aca427148c32d85c3242548b62d282c0a457123428252298722130a913c5cf07221b34912c6370985488e35782db029607fc15652218362483e07c8f2ea3e347ec3d54bb3832a483c61e8c4123e22ecc61f865f0d8e268c2e78b7b216a02346ff80cd0129482e0848186a3f30b6c9104bb38d5e482c8fc88090dde205c5d951f98d5e47e290bc6570b8e1ada8f8cc412416310435791f11646485c3778809059630fc8fcc4d123f1485e40b92171881486e357921b0dde2024911874d0dca206c36a86d70c42162c35b52238556189490652218d5e052c268921b0dde202435c86210c4a1b54155921f90364876406874ca4371abc3a58817055618ac36a51f18d5e47c43a686e51036485a90cc08d0431485e3578bb38daa1b5c33785e3180613c45d9521584d20aa2907c6511882482c62086650d5e1b5440b86ef0fee483c347829b1579484e0d88534a3e3052c8f882aaa423131c2008504a41f125c5ef520d855a164c35b520b85c22af2904c3790b0d481e0ca8506a40b1abc2f281fd24071b4c2ce881b240320343e951ff84da0aba8fec31506da0cca8fdc819102d47e62e386baa3ef1bac41051f58986191416351f3811a05aa8f8c26d157947be2618443088a00928f6c31b06a916061c1833f07bd15fe2bf806d0b01) (ReplayFast.packedGroup 6 0x6c4298938f0f7620643fe874b0fd2203c8ff90e98c621af40a2843b098a130a83dc6530b8e4d642b885570bde496435682cf10de23e27e4c7b71032205c92548f98ca6148c2e388a9117206c42989305117747ec3db46d38bba1b4a437c1ff036209a4874938e8e5309742f7820505ca4974122453f8a4a178433a907a889b135c432405180a24e441ee844d0cae171c29f8843114a26740fe82d910dd14fe1ee844d00a24e440d8853f0e5220bc42b82d51f911ca639488ba8a7f0f74226805110564e4429f88bb806a1f260d891068e530b4416f88b88e4b4c2c405453f90b60b64447405180a2017c00683dd089a1c940e39031059e1ab42e3853f108622944c281fd242a14940e186750bc21d4437487e511f21ca43e485ed044e4e3429e453f87ba11343928267059e1ab40d8853f105e07fc154874b10324e4c41b453f87ba113439281b10a46003400485c70cae014402f81c720620b3c356805b0062003c01a803700c207f488d92150e9620643db871910124e3c29a82190d7a16a42f585ed098a0ea4054834f07aa234445d853f11cd446e0d89031006a4d8c454507b838614f2437c5e50da71ab436947bd824a1d1a377c6ef0e951c9622682cf0d5a195c42d8877105648542df874b1032202435e84d9098a41ec437444d80a2017c00681c720621c949c892ab00a2017c00681c7272a014402f800d038e00cc0188035089a210c4c282df0386439c8958ddb1e86084413c911b05f6448a226c5c70362099c32b867100a2017c00681c7006a3f2416f844d04f60a1c876444d8a461ab439b873b0fca1d643de88150fe614d435e8631089a20da9cac03510ae26744da81b103860b7487352ab90ee20ac2df81b103fa4aac10a882b00a2017c00681c7006a3f2410f90eca5571ab43908759102a485a83dd38510bd3f2601a91068e4b014402f800d038e40c4342872500be003402881c720620b9c83d82cf0d5a3f2442192170bca19c495588089f93017c006805100ba071c81882e720f6002c08786710012016c02880a5059e00d413381b11f924e5c42385e50d5a4e54492539784ce19c416785dd03864e5a9ccc5230f6e1ccc298827b0aae0a6435153978d5a20dc9cad2ab2727194c2df85230d5a1edc39988090a6a0a0422b86bc9d33194c2df86b78d5a1ada392c03505ce41ec005805d00a2043c004805b014a017c00681c70d5a00cc013800f006e018443b8825105621e42df86530bca07f40d8866d1f9206f49c985ed10c20d3c04e8e951d32392474d8e2d05e60bbc08d83590e4a1d1c7495393859e4aac9c7507b80160174028810f0012016c052805f001a071c01a8857133a223c4da81b103863f22818c52720613f268728fc91d1e0bcc0bb907aa72319e4892538f8a461edc38c8531042a4e362ab938b849e18627e6d0f71f9a0a2c87253898e6e1c763f2871ca70f43fc7b7827922d14e160188037084a0f5a9c1c15919714e0680b8f1902b236e2437c4d110dd1ae635686b8a42b080490a537fa02a36dc0ac8f16a06315c433d935a9e8340c47a0815321214df61278226a6f73cb49bccdcb26ef05648145375836243fa9b9c5ed0836186a9b5c571250717a430c46d38d6e4a0c369477d8fca1df294cd2991b7a056480d529982a6057c6d4513ba27614e48e043dd87ba15c44d78557132e4a642f7825d24b2275c0d885dd0cda1abc2e185230cb614c43db87bb0f7a20643fe87e50e961f0c38d873726d614f40dd824503f6081445a8269055e4dc610c815905014dbe358820105a20aa29b6c823258d4dae1728889116a4da60ff9290a6cf09ec9b2c7bd0fca1cda94cd29900be01441ee8571001a072442989af006a22249b1c1c321d94d8610a935f8f761ff438d52998362265a945c5ab0c35490e93f8750a2d73dc413c916aa24f490c318422b8bc219d40e1929904551c8e40c87229cef06c467643dd87ba00d467a83dd006e265c69d852d1ab9359e0e98d048e4b1c9401880351ace02e473b4725806200d439251258bd61b7a874c8190e960aa2392c0b3016236d21eec3dd111114fe0fe85c30e490f768748633132e148c02d800900a2003401a805f26b2214c0e3935b135e070c33a85e1014a0b7489289d70d5e1b6440f87e50e521f24945853f0c320ce42f681fd0b8606c41ee8908a24b00d42f586190dbe0bc40d890e4a1c700d401b90e3224e14b4892535b8bd21542874d0e913ae19e42f586a30c320bd436f50e9a1d224242f6861707fe106c20a897711c64d6c331867b0cfa26bc4ab85dd0da2205c40c87ab126e4d76263922aa5171774127935910a60b7c0e1928aa6b743a448485ed0c2e106c02e80610d4213c425750e9a1d24d662f7825d0c3143a64cb8051001a017c87489af0cf617a40e38550a1d3017c028800d0a6e0724030800f07b20d3c2e1885303fa002402d80a9006a2224392c1b107bb19b42f186af05be070c74790e907ba1c923e3c7c70ffa1dea9abd1a90a5a441a9aac7e50f791fd62ee853a8deb1fd437a804e88231044997d32f009d4d4e3dd87fd101d4d46099806ea67f4d0499f86a4a69f12ac037533f827a4cfa3f5c80d0fd618c29a6c4ab269710b4037473f8ffa1cfa9a4c65b0fdb1ff43f686308f431fd43d046fd900a1bf29a3c66d0bba0ff419c86d9256e14ea9a2d3130ea1)) (q (ReplayFast.packedGroup 6 0x48563589254a3ff1ab4924481980864ec2406c5252685201e215934c900b1794940408f8062023a2c7c58f248d1ff616e939a8457149411547fb8ce64bf21f9c04907e51b9e2e486e68feb0b5491b45818bbe16023f9c6af27911dfe292877e88831abc9c9410d821a11023f8c16125551fbe35892148fd314943fa47e58cfa47fa3edc5db2519044602281108f870b4494447b38d5e1eca3dcc2f724c90ab635882ac8a5f148c297453b8a4a14ea196c02f06590cae017832a865f00bc197410b807a042a04fc03b013d0d0e0208342868b01041a2434180820d0236ac6af0da914f6292853c8e0f2034383478b901a1e2a3dac80d0f711bee40c86fa8f2720643e1478590321e4a388c8190e211d7e3ed875e8ed31f6c3c247598fb61da23a2c7590e891cee3ac873a8e431d6439047178eb21c5a387c7590e1d1e6e3da879a8f231ed43c847738f6a1dca38ac7b50e291c363da870c8fc71f9497247cf8fca1f8a3ddc7fd0ff51cd63fe87348f1b1ff43c647638ffa1eea3abc7570ec51e9e3ab87a68f0f1d5c3c3476b8eae1daa3d4c7a90f9d1cc63d48730800f201c003475d900e1d72370c8050dc118c63f986308fb31fc431847d78fde18c237dc7e90c6116763ec859c8df31f5c2ce404f8df6013a379c6f9009d1bc6379804e8dc71bc402740078dc6001a3aac7550eb2208c95152d38d5e4b4a154c6b105510ac635882b085571ac415542af8d620aba35ec6ad0d791aee35686ba8a63148c29845338a4614ca29ac5230a69493e2e4924ea477012491d539f80864e7a9a7c529269d4a1e0229286a607010c981535b8a4e4d6a437c5cd10dd4e162e69384863b012418e527983ce49e293dc04724f54b460679262a583011496852b38bc64aca937c03324dd49ae0f6926a81f700cc07d524180ee498a0e3c047038d072602381c88397011c0e541cf808e073a1a8c04906a10d560248354869f01241a7434d80920d321a9c04906a5073602381cca44f137c91340938062024a0d5c52b03550c7e294831e81ff00cc07f40a9808602a2056c043015915562938554a3fb00cc9204113808a044a08bc045022d045602281148157010c05540a580860292053c043014d02460188090812b00c404a40fd806603f2087c045021d154e29385528aa3149c2a8454f8a4e153a0dcc035037106d601a81b4836f00d40db4331806e0cc219ac03706690cce01b8332866f00dc19b43e980860fa288dc0352235459602392c08e9b00dc8fe474b958a2af454f89e9279a1d342ab920d158613d41a98a8527760cfc032915d039a1d2c89f474da79a4ed43a684f527751d36032874d0b0e45929dad3b509ea4eec9e7c0650b051f4e3e9859c8e9b01943a653bd87f63b149de8e5ea79b2af44f48ac705c64b1c40bc8171032202490b53cb93d22a7c55e85f706a62a149dd833f00ca45740e686dd227e087c8d652178d5a485a3ead2c7103e1f943ea881710321edc29286ad0b7e194c29786b50b3a0c84262839d07020f3453c53bfa3c646148b293bf20214ed654f8abd276a0d4c542833f23b54f261719392a78f171453c53c595862a7c25a8aab092645829e1d3bb15862a7c27793b1096a2aac2498eeaa7830e541fe53bf81864ef60828746a77727a454f8abd06a62a14055809d27730cfc77153b7867e3ae2370c6e1000d10460618410a76b1aa427784aea75b11bc9d5c43d15254ea60618746a41b1aa427484ae9017202c9d94fd59fca3b1408b80190149202e0e193b48e972af429c8221043e202c344874b018e3bac28b84b48e971ab41859217101220643a58817242a4b1c53382e7158d202e76293a922f51d3608a81cd0b0e1d3461e8ac3149e30140848fd48e9b045435681cd0b0e192c9d68abd153e27a433390112292088410f8eef275646ec063848b21c21a2c0b887f920f2203418682b710161d349068a6688230d6c20853ad839a161c9d653b58212300a9d9c10914654ec6052807f275f02042d953ada2924614145901125a20454098811700c6438400c80a51dde05cc83c53aba02247a4777846b23b64ea61fc8352a74f124c8064fd583863f529d2cd951de605647cb51f78c8e03c48fb53a3a16a4664281919ca3ef16bc2d6808725693f6688c914b05163f623bfc5dd0a791b6635785e307c21b648fb877e87d3032c1f4939ea74318d431d86a0a73f0204053539d8086011c123539b8bca02749259397a4fa08b29cac5c3036208529c9c5e10cda1b629c7c38308020f828e5ced7044244e289dd13b23951aae82181551bcd1aa635486330d554e3634d869902854db69858520a6c7381c7bb815f2179110622091fea69f0dc41bb831ea61712a49a752ab82a6057c6d851ff894e122288dc057002a06d2874cdbf1e3e059485e507b9cc235940ac8e2a9f773a0c7dd817d203d23e68138fc302fa3a22437c5ed082a186a394c5ed083e186a20cc5ed0af6106430b46d38eaa1d649b643dd901220643a5931080a3018402f805b00ba01449ac85710e5249641ee85c710de229443b8985133a07fc32b82d50da521be02d805f00ba4d642b8806124ba09742f787290aae496483d824503f616c447c911b0ca6148c2e386ad036209a44378531271e0b543dd881910f21ff43a587e90cda203c87482aea237194c29185c70d5a223c4da82670cea) (q (ReplayFast.packedGroup 6 0x2b1c94484ed153e0d4c9dc5289819602aa1c3c38700e64ec494453b58b9e1b1a9d8c3f109e22aac5618115153e12d42498eeb201a05dc86d92ab81aa0672944cac313d22af421b8a8500ca032c04e81cd0b0e3b147588eef0d1214e47758ee308f612d2940c49701f206c479c438780e60ffc4f48abd25020e1c563939909ce2a12940c07327622aac4f48abd276a2b1432f84f1153e4aac56382e308822084375926525121b242e7843901aa035c94053bd8dd614129dac07327622aac1ff89e9157a13d456382e3088220843759308a457132491553b1955627a421b8a8501aa032c04e81951d194a06940830aa7330b8c220881f0efa178404e83e3067e139454f438780e627a455e84ed276a2a7c33983ff0bc2027419f83e30ef64a5c9cc853a80e701cc2798386a75b3a340bc8e5ea68707843a3523783de06e28c2c65f0d453f5626f8a7890ff0b3c1738a6710f71af4402d30f0fdd1ffe073810e8e9713249034387870e2b0c4f48ac705c62af43a58ac50afe2ad42ad91bb05da0b2c8d0474b870e2b0c4f48ac705c62af4220881b0dca192c3a58aab0fab1254549474b89ca01ca1c3c07313d22b1c1718abd0882207c9aa874b070d1ad62e386b48e972a4c33e85b50e962b1432f85cf156a29e432c83290d46155c297474b8b6a195435a84c909ca2aaa1c3ca930cfa27a456382e3157a110441086eb0e962b1432a83870d52128c5558ab5099216fc35a474b8cbe1b1435284c509ba122c9038aaa892b132435c43878aae27a456382e3157a178455a81fd0fa90e16194852e80e70e1c24a8ac500e64aac9068ac3153e045455e89e90bc24f248c287ff0c461a1c9de880c80e70e1c24a8ac524b62af454f811513d2178456382e30882207c40e882126261eec3758073158648347ea92890c924eb2039c9e9158e0b8c22088210dd620743cb881f24fe093c54f8673022a1784292887b10fe197c4029289038206f42cf85a30b6a173c55a8a7903fa48143a5822900e60e0c1c28099150a0ff491b83390aae15743549343091611ca24ac387092a4834561864b24b6045455e89e90bc222049d887ff278613d49e253c9957a48bc56153c586a62a149dd809d01923b8a9e1cac3153e0ce429c833f22522a1434484ef096a4d323ffcac3153e2af480887ff067e11ac54291e909de12d23ffcabd153e19cc8ed853b06a64c4c27787ff1556124c34553bd953e045480893bd08d613ec25a91e8a77f080415853bd95562a7c55e833f276b13bc54253b18c962af454f811513d2178456382e30882207c40e93130f764eb69179392a73707bc0da53938ce614ec345846b202148360fb8586892b0e1c54f8abd13d2220443e84950b3e4e4c33c920d0dbe07dc03780c905e213d41a98a85067e02747635393892a0e1c92d8abd153e19cc08a89e9158e0b8c220881f103a49fc98987972726155c354848b100a14e49d6539393d22b1c17185a30b3e19cc2f085250a761fec19c8a850e960ff224ac387272612529ccc55724194e4e90692fd83ee160a972c0c901551256342838724b62af454f8673022a27a42f08ac705c6110440f881d24fe1e5c24a85570d52122c4028539037a11cc08292fd06a6155c97286a8a5fb27a456382e310f621fc8e8917b235a0da417c874b219e1d1c0598ee2900b0b8c1279139100a3f5c17c8177213512564f48ac705c62af4220881f26260e1c54f86730bc21494440887d0a7a14ec3fd81c1037a0cec19e8a85092a4e4c03781f71aba206497e5393958e149406492fd872a48da24aca9f022a27a443d887f07f6125480891e31dde041408380b701364bf224ac685153e04544f4888110f621fc43e81f700de02bc97284e715564ef404d93431fca403424a8746a5cb139c257520183fa1f8a6a2c09925f91d2e127809703fa08a21c3c8810e960e1c9558ac3157a27a42f092e50b6a173c2bf8ab514f2156c0fe84f5153e2af42928353150a0cfc3fd83831a8a4802972c8810e960e1c9558ac3157a48bc972534da28a14e48eb5347862a0d42972c8810e960e1c955934706a64b94542534791021d2c1c3934725562b0c54f89e909de4f1455584b50926355c8f4858700ca07b49e1822122894d1e44093caa5cb2af454f833f15862a4c259848f0afe4752955c65f0cf21a943518557157a4aac4f45201a4021f12955c48b153e17849d5880d067e13d4542438791021d2c55e8a9f0ce627a456382e30882207c40e88210f761bac1c38ac31faa4a243248a9325562ad2917c55b15693f565619355157a16d42e78ab514f219342ad852f06522a4a1c3d2e513d22b1c1718a9f157a110441086eb11021d2c33981150a4a21ec43f86850cbe4a242d185b50b9e29e49028387070a0e0c5428fd50aae1a8c31e84e71556499436484c3028a48bc53382b7099e46e27eac1fd05c611044108715103e4c4c93f86730bc2149429e853b246e07040de833b012e4efc114858304a201949a18fd5031604a43a35343820a041c97ec6e10dc54b964f48ac705c62a7c55e844110421bac40e87bb11021d2c339859f2512192432f8a93156a2b0c955c55b251b123c3455289953e1b1426e926515554a0616582eca4cb13145499255891a481a924c2cb086a299a923c65b273148de35793468dd3179c374441180821042258c6ad0961) (ReplayFast.packedGroup 6 0x2ad49e68a79066e0ca426994271ffa1a9492693f504b6148406582489ffb12ac28b8115218a05e47fe5427897617442d953cd8cf65034272888110fa0e4426d93cd0d4a49349fa84270a414f3617189e90bea0b6c5338205059e19ec440887d095614549e593cd04921a7c92680c50a9e50741e754259526206c3728ab5284716fca10c655283f135c35e5417950a01cc99084f309d22a7c55594170c9221fc561866909262a4c55a843d0a460b3c2f8867f05d20b9c4f48a670bce027410086b104d21fb43ec87270f3608b423781bb0672155243fc6490cbe2a4c5628ab5099216fc174887f13d1507618a834ca83713349e48401277b4ef4409541789d213cca0b54198d6e4c3c1555417956a2a1454f8aab282e2b1432985bf1526123426486bd10261bac9035417a78629e42008383152650562e0848d0cb210f4263832908b20eac3b8878ea8271e6c3ec541189c24f62a07c5f10cfe15542a781ed0b11503625485770d414fe60b88ff8a727043c244522f85d24c82908d0d5219e0f6c7464abd83da071a3f4c1a7038d1d2e1958757009d01ce90884e7242201cc03587e9022a2a7c55e8a850bbe1d2c2749393158d1d2e55e8a850bbe48443f48a9f0ce61d2c56284e90cbe4fdc563521180e601ac3f48115153e2af4908922f09ea2b1c2ee9393a60a207c40e93130f764e4a917d21115562af43f48a9f0ce61d2c562865f09ea2b1c2ee930510421bac9fc521195561fa454f874b158a01cc55e8a8509f20cfc9178ac3092612b4908522f950a2aac32f8679278629e4217840123a20dc41b986a08fd31394278874b158a01cc3f48ac309e648bc54947e9950a2aac33e865f094a2a4c350837d06f22ad49e18a7908020ca48e2474b8e96139c55e940d153e1d2c542833f15262af42748ac7260a206c37286550fd2135c35e91d90b6a17141f98a78a81b13943a5540990320ff2917cac7155648bc55e474b8e962a4aa03d0db219e11ac7e3474ba80e2af45559409153e13d43a58ac6a80f2af45559409153e19cc542833f280e2a4c24684c90caa10f423786bd28171b943ca5409957a2a4c32a940709921af440491fb09e64c1456354078b7e2ad2a02c6af05b609a495187eb1035500e22886bca80301f405253ff8cbe46141bf86a4a7fb1b943fc53fb81ce4fce099810ea7c300841a7407380e60a6455e93e127f62b0c33384e9158e4c1440e87bb27e54fee9f08abd09ca2a7c33984e9158e1774982881b0dca485c562865f27ef13749fb53f5833649329f7c1f90b054f860398abd15564f8456385dd0cda4c1440d88210dca1bac9fa93ef153e485c562865f27f349949fbd2490d914fd655e9305103a1eec336829915864fce55a864d0ab61a329f7cabd260a206c37284f1150a2aac1509217158a197c9e1842f14f2100455a81b9036244429f0c4f327de13d49f053f183f2161a9f7c4f3153e01cc55e84f5150a0d4c19f8a850cf2220443e9253054649344f48115013a401477180c727be433c0b8906aa7db3ffc0c191aa84070924125820303954fae09c80fca7d3081416053e784e6006c0a853e58362491a9efc07d01594f5623e80fca777438486d868921591cc6379873104ad0e162e0838480e74eec2738072a2f73fe423591b680e74eec039806300d22af454293df1586161c2728a9f06a60cfc8bd91db0d12475c09f8135219e40140bb817127a94f7e9dd807309564f1e03493aaa7774f1c9dd93e109ea2b1c5558abd27be2b0a9f0ca9f15562b0c2498abd150a0d4c19f84ad23ad4eee9e38a9f15562af49dd8ac7260a208437593e1158a197c93293c314f22ad45498337098e4f8e19491c8a7c32af43a58a92a7bb11c40bc85068e974c1441086eb0e954eee27a93c700e6018c44084f924b24eea9e3cabd00e601a403193c71586161c9ee8aab158e4f7e549922fa60a20743dd8667245d4f7634084f724a62a1455e89e9039a02ac04e8eb11d8a3bbc29c86891dc611ec77553c780d2129c9d5c5830d511fa626284db278e1af2039c073157a149427284e909ce2a7c5638a8506a61774982833f103e45ec98987fb0fd22b0c34484b323ad1fa69d587e8a7b71374362539395862af455a857f0c9a156c9c953d98b9e1b129ebc07d26054f56771906b27a701f405353cd90fa22049e582cf05b60c2c533851703360814354806f03da09123f4c673103e1fa440e53cb84b6096403747e9a6261e5c3f4846f0aae122c354407395564f3454f8073158612d4249921195862af455a857f0ab647a2039d3cd153e48445558073157a4f4c562865f09ea4f0c5638a79260a208437592650d8a16d49e58ab4a3e706548f953d3a4b22b1c55e930510421bac9e8ca9f15562a4c3a5c48d0e954f362789210a7972a7c5558a93095e123421e84c70d52155c1948659277314bc22c87910f7d48465558abd150a4ee456384f90cda4c1440e881b10421eec37286eb24222b0c5558abd152648be24b864f245e1a2a9e4c4cd278b171435e52118cfa2a4c24a8ac50cbe1a949e1848b242229e224ac65509294f0e2e784df0d894ee65428aab00e62af49d88a9f06a60cfc9dc8ac3096a124c8eb53b9a4b201ca9d8c68124a516062008580870f08049d84073870e139c03953b18d7a4e6698782ac80e70e1c03983ff13d22af4542809d2732)))) (q (q (ReplayFast.packedGroup 6 0x17cc2d954bb818a0252a5cc5e52545202ea14880a9d0305f474054b18e6a09f2a37c5a5058d510607c827c901713a440553b3859209c408b532f88022d7a405c4f309ea12f42628073265e0654405532f98422e8c5fa82e70cee4c8460b85c7067e177c35d881126264b140e194b11479202e25e84f328de01cc262932f021219dc3c282e72642202c9d98bdf0c7e19e4249944105920814514532f89e651bc2628bc505ce19549d986b9092e4cbaa5bc6eb0a0d51be03984c5180e042433b941397d2502e246843d2542197407c946ea76712f403984f32642516c262880b0cf230145f394a90212502c950480b80e64c84a2d86ad25861b7c2d582c904ca195c40582dd145228cc9d98a49087a4a84292941290171b7c2d582c904e2045c13794a700e6202ca5b81091f7250b417e81b51fc209e47e754b781f22f123c2c48d0f0a4a82a5acc2328c62e8aa59c2eb29630814961863f059152be32586b8a95b2084a568bbb28c63132a56c813289d52ae21e9460a953195435c480ba64201cc31f827104de4b0c07f8117039e3be44058f42a94f0b0c162863f0b561b7aa52c48d0a0d51f62e0947ca9434bbca5054a38362303a36ac6650da952863d1849ca93f52745e2849718095276249848d17cd526e32f86a0a933039c08947858a0e1e143d5549784ce0a52a4ac1fd2895524e575840115b552462d582c8a91f018c07e548da90e01caa45d46500e50d2e2f986830696153aa44c1b10cb614c2a43c2e10f65521613387eca8570b8c36a52f585c64bd2a14c2e7059650a4a1586c6a907199c3f6548181a60672a3fc1b104f551f61948534a8f717c42aa54798572191aa3bc1c325fd51d604e8383045a1bb42ce54738d7a1cb436a478b8f16206aa38c6830c8d51be22e946d8f161e52a35c075004951a62ee9457103a492aa33c6710cd6312aa32d24b28c6179450e54638bc6492aa30c109091e11c2a2fc6770cd63012a2ec109067e11d2a2dc6750cee300aa2cc675038614fc98ad3150525515e29286750fd951561698b2ea403179c900545384160b12a28c5570aa1513e32b86b8a62307fc988544d8f761a3aa25c09d0bce08a2a24c17102ea3fcaa23c64b0caa2f9aa22c6fb1011510e13692fea883087416e81c3236e44e40e6943f80da01a425b543d838644e29c7c09d0bce4e3aa1dd41308e14cee1278299267550e60848677254310f4950543784da0aaaa1ac135022950ce06683d0a8631cec318542f83d60732a16c06500d20672a15c59f0b4a4baaa14c6330c721b7c2d582c0a61b04f40ce806505490afe0a7814d057e4c32a12c0630871507e0a582aaa82f04c408753f78bc64b4c20093f7271d50160ff82aca7ef05ec284532f8e4a141a207d32f081d4fa640d93dd8dca1af29e8c5bf0ca61af2903c07f01593ff603c92629fab204c4f4c70d02d521fe3258a850f5f124c903476d86320cc2039c76d09ce01cc3b687af0c6617cc555887f158a197c5618a93156a125c27a8ac70cca13c454f84ad099627a47ea91e690ff2aac039876d0f5e21fc7fe8ac290ff19245498ab5099216fc35e880f1012204c3cb91fb0dd621fc56384f1153e19bc21e848d27ba1b52964c2e527d121fe43f93208f5f1db427387ae9ffb1db42788a9f0926192c2688ffca4cb487c36a4ffd8eda13d456384f1153e19bc54292068f5f2aac039876d0be62a4c27884f5153e2b1c337843d091a3ff456184ad0c9e4b2456293c314f2131c8f384bd24ca41d43d787ab0f2e47ec238817f0da94b26246843d0cde132454291e70a0e12f483a817502e21b54924d2c908e13ff65498aab153e1234337867b1ffa2b149e18a79098e27a455a4ffd953e19bc5498aab0caa13249e88a858f5a1eac37291fb0d7a162c36849e98652170432c843d08b21e3c3c493550f0a14bc23788818aae0ce42a747d58972191a3b6c073150a505c56385e30faa18cc3248881158a197c5618a93156a199429186d1103a1e5c3dd876d1556139426e8a9f091e10f4345940508de155c53383390596153c2cf86ca8edb178c332876d14f2173c26f92490d9522064408aab09ca22045558a9f2566206c37285e3153e2a4c21e866f0c9218dc55a85230b7e501435e8a6709a63ff453c48819526178c26486490c722ad42df86bd1012204c8fd870d0dae0b3c16d82e314ce27a410282c9028a065407c81688fab2a14a0b8ac70bc6220456186650faa507c9fb8ac4a83f22045618a85282e2b1c2f186650da2206c54986e50c962ad42df941e8fab2a14a0b8ac70bc622045618073155613e434187d5158a4f0c53c942915691f562f186650da2206c372864b0fa922064408ac50eef4f0c53c87771569220644080730cf62a14a0b8ac70bc62aac27c8ab5284a2b149e18a7928531db4549542580e619ec293843f0c8e509454954278e5a1adaa12cab50ca616fc13284c90d7a203c39a81b1281b03e41404777a49e2a4a3b6c5c108020e0c263865906520eac3b7876d0ec61ddc297938f07be155c04e833913d217d42a741a3834606d29e6c0f908c21af43c888129ffb2a4c1c884db09860514960814d01fe135c07c8f6b1dfa1af415b88131eee1c340bc8168910301cc33d940d282e2b1c2728a9f0cde1acc54285e30a4e220443e8a93284a4a8c16782db05c6299c4f482050bea) (ReplayFast.packedGroup 6 0x31a40af8c98aae705840b18c52aacb35640ab9564aae3072c12254e981a253a2ab7c0d1086107c60f881b4aadb196c296827a88230f6c2085565999635640b08163193631ac935c0e100ee4ad276dc527128701ac0348582923f0df430a80d7086d1d7e2eb86652545120601e84811cbd1bde37b849a8e9b167c2d282488a9b09e407e8e428903010477184850901152e3af87a28903120403581148903153477580411dc600fc758926b1dde045c24080411dc6008400f80df06a2390c0208ee3007e3ac42a586330e9a559476d8ea108aa14b448f454d80823b8c01f8eb1090204d41b881130966037c34e8e431d8a06cc13c8ea0890300fc75880411dc632044a1813509020dc4089802129fa15341a8556ba9fa043a4a1c943008212147714943807e3ac40208ee3128615346408993a9fa045a4a1ceeb007e3ac40208ee310163b6cab5926124d63a84777852d123e250c2478992aad749acab581330d5155ae089926b003e1aa4ab4c1eb0395559e06f812f022544661129118aacb06d40d981f30aa1558e1378209058155862aa8abd0a9d557e8158dcd02b23cbaa29c14f28a5557609d80faaa231934a88552b8cf254aaaadc0d501ae0c22a19c0d5286555662e68429019a0f4aaabc5cd082a0ff4a7d83d2a3e3125c33291f10a0d55560639400aaa7184c30685b2aaa3187418086a8aa9f4934037857d0d51553633892a2aa9717a42b88616aa9317aca955547a84e1b42aa2d5450d5212a4255861fa64a187630f859f0c39551621685150856493435455438b9a109430b47fb8a4a1feaaa0c65f25f554fe249829b230154f632284b9097e47bc164553b8d7a4ff434555398cbe4f0aa9bc133022954d63c98808aa6720443e78602aa6312fc95d552f8aca1a2aa96c077058954ae17386deaa53543c2985527a546165c154444b8e6a1eec3f6827d08961a3aa92c6830a9d548e0f981b8aa430de419b551fa7d61a92310c6250c42188c324873f0f2e0a54238951d8532122c352551b867e2032a8cc5d70b76101c3015517849e1812905c2e1241554562dc950caa271c540c347df8b721aea3dac7b50fbd522ea45881caa231594297550f8f6a1fe23f3c7210fcd543632b86b6a3e347c4368550b887e191aa84c2d513bd541e26486be97672ecc60b47458a7e070c3e68745052d1fa62bc87e90aa9540ea819286aa0b15f4028806eaa0703a407595018d321a4c32354ff822653f607580e90c8d53ee03a80c524c553e62cf85a907a10f5e1eb85a3079d53de1e583b90b6553d61378209058d53ce09b80fca9e30df421c860f0c1216ca381c76b0e0553be22a8311065553b606b8438a9d7018c25a534da69a47a2a74c3c10871539e0688436a9cb0dcc1a954e38b3e16a41e954e1827e12d2a6fc06d00ca10daa6ec0e7250d4aa62dc92a8a9b70d7c37a54d98212531c80654d7876a0f0c2d954d583f20dfc34f8588a9a74c4c3eb54d181da191a0f3c1e7038d533e34f82a4a98b01dc04854c1862a0cca04fc6810dbd01c6038809ea96b01d406280a68c5747ec91c862a8c4f189c31694ada546487c15452a9a5521af2002d2ef009e1c043b5810b000a0d02a45c7bb0d191fde34786fb0fed51969a9852ea843030405b8e7aa81700ac017802d1e654f361b38d4c9a7f34fc68085391aa515be37987a90add4d1e2e394209d2b194432e8bee938f16fc1c3480b86da4d1a191c7bb10390ab619983cc85070b5c10092510e260ab20d7c1c30ff9051e1708072800f12f440584c5000e137426f8146835b04ec0804147859601cc96e81ad0ce206bc0a384f106460a0c5148bd9285607f40d8881f0e3a4862141c67105060c969278bfe86472d7c5a882838212502a135c13f095e019c0ce4147832a051a0d7cbcf16d6493c6074147a8ca206c383881f0ee2051c97c808d172603e40b7414794222d445a081fd0cba051a0d6cbeb170e493c61a4007897a202c74a84db09ce13942628007035a2fa45c2924f186506b635784c50cae171c35e880923f606b41728205059201cc132867128c6492c5cd8b930b2a10f437d41ada3f6522a0a4c08d02dd051e07c94ce800f31344e189c717d62e1c5de8c090caa10f42e283830d7a2044407881301f24f3404687710e3a1e3439a870d02da0c8c19283af08ba05bc0a48147018204ac0d680070de206bc10d81e1050506b613581ad0501504e13882c69d2b1314a628e95295a3084603866f00e60424a0954ada98a01cca43881b0dca1314a274e95a98a12f440584c509e23a54a5a8195295952d6610944f101247eca5a8072a95b1314a608bbb17d203e432e94d105ca0814164826504e201cc07f82e128c652b478f881d0e1a0bfc39a816f1e96084414054d197d2197407c8bbb14a207f403994cf813a0b8ca3182670ffa207441087350e2a09f4145818aa983195c35c948d901247eca464e9589e2531425e92dd00e6519440d86e51d2a065461084c529522f3a96cc5c728e53a56a6284bd09e24b7403984c5299e2eec5288be9013a530416392d9041202b474a8c32a98309c4a6054cfa8ca206c372944ea99b123407c94cb887a1172a64c0cd0129531e0988114a98b202c62684c50cae513c407873517d603e4039826729870a040d88c349d2b06dc0d88e94a98303e407f8e351e3a52fe06380aaa97b)) (q (ReplayFast.packedGroup 6 0x17f496a9393027a0bdcaed94e30dbd4e4e33c92590d4a18dc26193df1c853cce28584d709aa2dbc79a8e2d098a063c614939329822fe427c95571842175c79984432c6a130a799c4c50a163cd4716906d25ae50b41998f32ac6b0514557920bac6a482a799c4d7182606e407c81b11e72114479956358e2e208c9255633886a2c5ab17c3c300ee4c04aef54c1827a04c496b843f09e21f94261962f069e58c496a94c0ac6315c4354562f80c64b5c00e83152c2a498cae5539392f64b5ca16819d2bb60f3c06380d51e6e008422194e307fa13e433e9392879f4b5ca16819d2bb603541e7562d8212027472c43cf86660f3aa60d4c100ce033479b54c1833a01ac9208f37a9820f3a79ac4d709aa0e445b74e2d827e067403380cd01aa031c135942d098a135c26a8b6f20da0f3c278847b18260ccc5d38023036a03e40d88f371e6a0f6c716450b8996142a991d323031158ae09887feac5314a40358332ac4f031c9e95625826203ae07594990985142e268850aac43521c90593238e2a2082971c25d264541b609b80fd01f60394261450b898a063c2678b55072241b416782f92c422fc42858be90b9a21bc5ca85e32c46130c0a292e3254619943368bed26d62f8a971c86f172a0b3c40d8821243a1c540c4809d25c628b2b11c43f09f1588617382e9152a2bf451686b102961f0c3a9871509ea49445ca561d803a008422193ed82a2130a285d06d05e60b3c2678b55072213142eb86d7103e208493f86eb27da28b4285819d00ce031c06a80cd079e538ca6083fd04a607f4a258b948a17063c031813f0262587428584fd2339142e28591991fda13c41f58bc708d64652b0eca2d0bfa2e5496a80ab080a586a9f6d06d059e175c36b881b243a4b8e1729620a0db133c5aa8391098a063c83684c3028a4fb45f892e309fa58742788b95152a518c170881b1042487438a8189012e0274516962325aa46c2b11c5ef04ba09241029621a4462bf2b0ed61d178e05140c79620a5c74fb45f892e309e209acb118a2d05c646daaabc5cd0bda10548f6d557079a47b4a605623898a133c5aa839120da4b8c2788bc727da2fc426185fb2c462fa42e6841504ba186ab11c66f028a063c974962190421c549058a94a5c74fb45f884c5099e2d541c8906d0986063c27c8b9525c62fa4202850b0f5647ecb0ed48715294b8e5ca8391098a55642e6819d00d604fc09b81312c3a01dc041807d07a65884ac692e3145958765ca80a72c4228b412e85ef049216bcb0e5621813a0b8c768561d8b66587404e8a2d24c6081457e82db1eea0594702561d9c7a05949318d74a7db13142678b55072241b426184f309ea2f1c1358b952c3a588489295590bd6173431d867f0b662f8c1f992c11dbf020c19f80a727da3b7ab10cb9517d24b5420291deac3f0334920561d898a13d45ca84cf16aa0e4483684f3178e130c27e849317da49649c893df145a4b54b0dc09d1dcd41b649c89370c7a10fc5e3826b2c362fc427a9125172a2fa420284bf2a7a2bf40a592d520ba41b416b8493145a49645f652d581aa4b5421b561b927224dca9e8afd02960b6c25f9064ac33192caa3561789b2135c5a55615a4c60f5ab09d1fb2565584619f855b1019534697787a3093d03be07794d0ac1f0dc4037560d8cfa48fab05c3f9296956ce06895b2ac130fc4b03c0cb014d581609f84b68e07042c3818344ac0704fcaed56018032498aa67c54b093505060a094ceabff15240e555fd86f20ccaafdc37306a157e61e38090abef050434f837f096557d60668090abe7033493155f183f201baaf7c0ab05d213e2af6d25909f1536e02094daabd70024008806eabd3018c03384b6abcf0dec06a843087cf14641f3956eabcb1fac3e292c4abc70104188874aabc307e42c255df80f201ec2d94343862214e41a155dd826a5262aedc031019a01ba3b3c35906220d04195875d0ecd576632586b684630c6419a421b846208e42d942138426164c10d55d78a260672aeac06b01f9120e03380650666008c0da40eb890603ac08955d387ea4e7aae8c35306aa019c00e80a8ab9f04ec07e55cd87f20d3291fc067247d1d661fc93d280071d6497780030681572e21b84312b9317341ea55c7846a072400d80a8ab8b11ac65a55c380fa4ad2ae0ccc70a063312adfcc8f1a3556f60598c7c9acf32140938cde99e715845eb4b7d8ab22df20ecc1d91ace33caaddc12b02463252adcc0c500ea0292adbc52b273556d606180b518f933b606f80fc991f323c13c8cecab670f0404841d983be076467355b1991e054c66055af8172030463255ad878e0cd2ad5c01100a60242ad4c0750151345ead48d1703aa3412ad4c1e303b233daac0c3712b01569e64a85031925569630a93eeab4704dc08055a18556567e0b4959d8e1a1d4a5f0cbdb0ab22f82acdcb53169e156c5a6559981c203fa0f8c52b03e1565eaca8c0d0aca305aacac55b0ac2303aac9d2390e65564600c809099b314b466c558f803203f2ac6c63b0c82149c294848907d60d3aac5cd5d1aae1a2469155898a56561e0f981b4a773170419493b8ab0b34ec22a8d56ab0714a419946f38f521bcaac0c5270a5211ec1a8557f9aae353c2818ce4aafb0eecabdc375066155e61458ca2a4d700cc935557782720402abac52700b2015c2c15573aae6) (q (ReplayFast.packedGroup 6 0x1594b2653238bca027499192a2aa1f170c32d85652c9a543ca44565b811a3732a96c09300f254b2b2cc3230ebd595e0fe8253242e59569ca87211029509ea1392a2a69710ac9a54805900a5432b29c5590a7d5946134941eac9f09a40ff82a90ea21d3c38e87350cb606c49ca827b049e0a641824cf38aca33cab26c29b0cd61a32a3ac5e728e9579629295e4aa0b15eca8253e98b724fa2b25c5b92c7900061ae800086570d8c19555e386b2578a3f4c63f0fd1518633b9460a8d31abca3451f3899e47ca3aac6710ea9592603180fa8a970d742a556198cca58623a2c6750e8954c625c95308c4f165431354ab8cee52aab1fc5f12c7d591e2eb954c9e6f011479b562f878258ba1a1c36506855876268961687cf0e5cb0e43b5876a0f9aae3c0c92b8d53be1ae94eeac8b0ddc259564387e24a220a0c1f9028157fe1bc8330abcf07b4aff55118a3e579aa10c5b72a211fee2ef87fa80e302c403847c3818650823bfc66d0efd043633e810c818b1ac43e14003818a000ab20c13701f5120601d8480ab530314ad4541d86ee560a93cc36d2839067e0cf92788eab0b543aa9290ac7f19fcab053e9a7d25532b1ed4272a9958deb1b8bd4a4fb49f4a25563ba4720aa2b1cc5c3179558de3388a8c8b27137c365458b8b16164ca565635845a166c1f2563386fe12da994c63d098507d60fa9328ac5b07dc2c4454b82420c44235832f0a9612729d7c7eb0e7a0a4a799c4fd1e651c061b380c30dc5042e0688094800b0dbc1f58352800701d4a5a85fb01490006020846b000a000c000870102151bd601e81210de909061038241275d588e06583f127a5555e2fd83fca9d704b437a54cf819e4902a60c0c92801503ea07857ea76f005c1994085810a020c2d9539381ae07dc30a8262a67b035421c41e7833e079a99bc3f125d7032c21852d58bda0e348eac5cd0b653fa6ac9827c9e6f04c499e4f3584da0a5c99b82a89e670d8422883a30657533c1954edf8d024492736c21b1c73032440c43ab87060eaa716d2a70c0d1c5e32f94108a1718dc31e86a4863b0dbc1a7424b80ce53aa121c24b0b56090a114c5db04510626262850b1c5a2f4cb0b839120da0c745ea8e3914460b8c0c48717171e0f3c9ef809d29820594b0f8d6e8e2f142c7168bd31c72288c0c4831d17aa0b8c2629617072241b40c784f11782589454696210212056c77c4189863a2f542f296170722063c17c818910de2f3c2dc84f1178219bc32b954683132f542f282e3098a2e3c1e7809d028a062438b88230dad38e6716850b17a60c745ea9617072213147368b8f0bc60f3c0a28e39059e0b945468af32496206c763d21d286d38e62858e2d17a638e4b0b8391122e24642628edf0262142c7168bd3063a2f542629617072238e473683cf09f22a3433882e11d8e0bfc8c54ec79232245c76f813f00c61d349c98b8f0bc64b5c96a958d0bde16cc1028ec69dbf4b5ca16819d2bb64f2c06a874d07a539b61c8891712323b7c2618e6d02962bcc172953c9dbf05147364ec7886a2bca736c18f1d8d38e618e8bd52c2e0e4496b84c5031e031c71c80a31cda0514763c4f1178258845464e6d8722130c1f884430666585271cd3d3079f588c261431dac2e0e4426284f5063a130c1e78a232c4e17e417484f5171e0e44279962517824b5ca168d6d2c3a0d349908bcd151a080c19f810905fe3fa26b6c5f905d2081412482ff25d50f3e26284f5171e0e442799625178241b410e809d27be35b41e78e269adb13141c884f3178209acb1284f5171e08749ef8e39013a051448b8919031e05941418af3029e053495a8e6d2ab217342f585b30576498c6b64e6d85ce2e3c04e8bc1122e246496b8bcf25aa39b46b68e4f2ac6033423580252c2a0c547634e6d85ce2e3c5e082ff26422f341a98253276d38e604e8e59079f0424546431d898a585c27a8b8f072213cc1358bc120da246422184bf079e018c18e833f1dbe2f347998a230156027471e815b1ce10c7626296170722246422183cf00c64b5c27a831d097e18f45c7906d1c72494c5114e39843a02740558e6d02b638e276fc4c50722246422183cf00c612fc27a8b8f09e658945e0906d08d60cfc5e68f33144602ac04e8ede9e674b5c18e863d05d24964892940e9dbf389c0ad8e449c5b13142858f3509ae41b426a8b6f1c5a3ccc612864f1dbe30a433291d509e2555c5fc8c21091e175c7c886d102ca115c40e8e21238e1eec1de8f36a3ab135c61484d516de131427c843f0986475407c955927a605145d385e3184a19940c7962d059e4a8c41087150312027452082e52c6558b62f194c1148217bc12e8249040a58caa60c2e3013a38da9c9d24107a5475626b8c29174e178c61286650c9e4b5ca168c2125aa1b4440e87bb1e6e114c7c691d50b123e528eac6010d123d4c1808f609e6f477c3458601233a0bfc8b04edf984a4b5ca1684f309ea2fe42478edf25aa4754a07834d1e6e0074af951d598422e9c5fc8c2518360d4c2c3833f0ac2475276fc4f5174e13ccb128bf92ab217342f593930c7a18ec36d867f098616cc60d83531dbd4e4e5d38bf9224a494caf78a412c5a2aba799c4c50a163cd426b906d09aa2dbc4bd8e2d1e6613cc92c84f517f258945208ba7013a03e49c98c212ab202ac7138109155d4e4e33c92d7285a) (ReplayFast.packedGroup 6 0x2aba699d76d283e30a46998c1b2d4717743fac14b03fe1fd2699c26d0cd634cc610875f2e7a304a9a2c0c5268a14fa699caaf0bd2149cbb9977f16de138c69984f1174e178c95196a3103d5dfe2f4852724da07ec0a587f50bc613c45d35773887e1314b8784f1072249b45d3977309855dae136976aaefb193ca0f8ab12e56199440491fb2546178cbbcc4f11501507e327826d2e56202491c941eaedb193c58b84d72ef22c44bbe8b1909e65db2bbec6b5162d5de6530932116325de4bbdc80923f61ecabbcd347162d5dde9ac824303da080a0d7c1fd035d5dd63429774a7d3175c9f45775895a5ca2bb3c64f2ecd5dce2f1814503f61fd2a3ac1c328e95ca6b948a9888df17c433f84f308de2a62bb8c5611bde13cc54c576f8d0a2fe42569728aedb1a14256972916015b2632785652d915dae0ff9347261e0aa2bb4d59901fe09c416156a38d6207fc1c196a2aecf10f42478d310fd95d960f681ccaec7199497457618586558cacc97448df3170c37c575f84ba21babaec2d72ca15d6e16d9759a446487c3af57578a4e15fc6ae57559ede566482b57538b6e094ca44935fa6be4e52afac0772be95d460db9220ae9f06c4a44974da6ca0a02ba5c48f1ed15d269278ad4811f09742f793590c3657f4214808f07a95d1e13481ff03620abcac98280acdf023419485c326aa1dc438e83850766085c2ab83ff2cdd5d160db8f2f83623cbaba1c4df2e194b9e12e92e6ae83052c911959d02d95cfe0a98f90a95b0b642f282012959499616d926524454ce604281508a63193c21e848f0df64ce213ac5650b6e1994327881f103a5cf49aa87bb0a6209d434647698ed21032b9ec5650a461994357864f103e20749aa87bb2d921fb214ec26903fe199435785230b8606c43eb863126aa1c7439d931729124e5410c827b055215a42b380bb053a0b64398573b8b961b2ab9cd2390f6d5cde2f192a2ae6b206cb99d21d2ca15cc66989244ad771174b5d827cae5f0974121572d8ab637bab95c4d70d715ca624791b68933193c24c829d0d1d5c9e2f186d0ae4b156ca4453978bba4b12440d397254511be334848f087a1e5c3dd846f110237baa86c269288a5432ae3c1e92b8d5c8e16b8804ae43031c053571f83d2098ab8ec4d327895c6e40e87b2ae3346748d0868922d15c5e049967900f6130ab8ac4f315615c4e08596970c355c462e586c4ae1f585c26a8b6eae1b2dc49278c14ae1708342d957098bf2027a84fd6c50e9d3ade84f8fdb02ee3adab83c5e5284d5c16a90833706ea185ab81cf9323ce11548e456d18d624874b685701a1b640340b89074adfb1794b7e55278aca5084228868a8c4f1d3c40e95268b33166431356ff81f23e4ab7ec5e314314b6e2f792daadf746748c884551edd5be62fc92daadef053c0a692b4adeb437c7c9815f1c455216a428aaeade7521453056f18896203ab4ec26d2d395bbe2118332addb564cb28428382960a0ab75c09d1d995ba615d85b2ada35b443f556a98b9a1054b5456e79da63fd40bb90bcadcb10541c683d0adc70dd419b5687ad0e5582b59d63306fe5acab70c5f10a9d5b7e1bb8336adbb031c40c56db867e57928bac43d22e95b6621285cd09b65b5e1c883d2a9071494a4156d58e762052b69c08d1bf60adc70356ab87a65aac1ea51ff84da19548ff56d18b3218b415451ff887a47fa196c52d0659400e2ac9002ad9f03e47bb56cd8cf6153ab65c6390c7e1a9a8ffc67723fd5b26345844928415b1e02380490aa95b16335826708955b0e0e187da8a7b17542b086670a795b06015802f08c15afe2b086670d195af6031959088fb11f407f56bb8f221ce2b5cd3130ff55ade22a90d6ad13170c2974def8c9e37ba946c64f2d1137be334928c8fcf1f9c3034ded9bde0e8c6f656b580d65ace0348588ad633d24b4b8d86ad5f49fc3e782270c0a06eca2851778be219fc2a85175891e1172225c64f08953d668ba8f5922ed5ab600e802102a15aae2108332ad530e341e9526d8b9a49b2a42c66b29095a76292969c842f02342e48216ad4f3d2c81d81591bbd5a967b58dfb02be42cab51c5c90fc55a860b290b2a2eb45dc229845722e93d667ac84511eb94b7e2ec92dead3f08141624c438aca310a820cf51208205646f243c9876e0f242d9569d83864ebab4dd5df01211ed62db856528421ed430256998df61edab4bc0cf01295a2e2cf85a907994d8e1bb8332a097412cb45816126c55a562ed8604ad2719ec2a856919d9242cc0bb8fea862f0c5c198568f804203fab46d5df25a14d8eb45815b202d43a69b190e902c2058c6c4568b9e0a055c78c56898cd2123c347504ba1463d440a990409be33d7c82581591be15a1e024834900495a160f581c8ad07034492054098b5616bc2d89408a2ff15846175177a2fe3d7c22a9176ad03191415c84c2a5c30b2432380ef029e4b82b3fc24526060932b3ec5bd042d1f6633b8525067e57943ec82910f3611d2b3dd313258959e603b8092acef49fc3a0567585a62a5ab39c1731d9959c61c885cd057d59be127861cacdb16fc3298530924f149c49392b4a4af109c92b43dd87ba1adab35c56529161d7ab34c5c10a4606c40fe87d10e324862b33c6790dbd4c560e193152ccb156c29f563b9012165cb1d566386e60d32b30c6b72cbf1cb4a43565d8cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac04182cf0c9e135ca3945998b324b66609866b0106193c16784d725b14916100826d0cd6193c21e92448b33148c14685992ed50a361468b16a8eb09b40a585bf28314c3e3279526a51b03a408b4d339a660aa28d2d3111a674c3c35e480381060b3c4018d32a2eb168c2614d33a9562fe2401c7972e3511be2eb964a84eb1cd413d40839006020c2378aaf04ea137c16591a501fe03e4539952d101b02346c342758106200c2378aaf059650a455886652e762aac55385d704ea1b42237cd331006135c07c944f101e1e343dd846f101a2aa454c97710d0244945554d3390062ac433288030c9e135c07c86b9101e20243c691fb101a2a64b939778901b193c8ba4803810634cca14880d0536193c13380f904fa1cec401928d09e62fe2406d76b0c9e2032a38c5b90d794ebe16e852528e934ce9d780831a660b2cbb480f91ec60b7452192c90c724ed4b86544580c6098a9d7cd3301064ebc16597692b2a020cab181b7288a51c4a878a38a8e30b7ca38559581060b2c1709594abc303e414d827cab2b020c96e959928e303e47b15445a442303a9d7c2cb0b964bec9198639040a4ebc16f918aa75f28e407c9760a36b148ca2293d0a353081c3af8a3ca34b09c40a682c29aab171ca1346b58d6a1aea699cd551a6545b688a82111c4543e62eb85e317453556170829b22e255dc6aa509f827a06726aac2e101f23dea313c66b101e20243cb91fb040e52ac51843498cd6193c1a48d550c4d0d26335864f06923556103881d101b0a6c133880c9a67193c698cc2917f7135c14d8267289e03e435ad4b1101d189e5208a3b05c21ad22ccc6ad05365b121a4c4d71481081e16f94b8810716641a48ab109e62a6421e808315564c8455485610cce149410386b10c9e09a43f587c50ff613d4540459997f6081c136866b06921ac43278599182a2fcc990843d053603e4606827d0a4a50c22ccc599040e09b4327862697f71664103826d0692193c2798c150c4f16dc2b284468b330d2404182070d0a308c99084f30afe305c2568bf52b2a123c16991b48693020c10383492eb62aaa298c43f28e1111e07c974e8693081c146c29b05aa09b433286b10c4e1664b62408f903648749b44083888e020c14682070d62193c047834914e62aa4b8a84d504d214943338a9901f214c2436c80d0e9d0d26103866b05a60d22047d3c3011e18cc89244478106081c3278447155209a407c8aa70ab6170cba74349840e1a141a4828c901b1cd4a204447851a081c33282d50d0a0d260418349053609b42238c0d147218c6b2881c30e9e1cfc149444785361ac4291909f2ca10d262e5825d0bde4d6430d837d0b0a5784a16830a853b47ec9514083851a4c8414e8ab10cd617a42e582070c9e1a1404184ad17f610f4247808f16e209b43588c152e0a148c19486fb234a1edc16883851486155c9ac408f8722137c9e18637182a130c0a280f92e8d020e990808f01065c3214ec207051a0d243278447153210f443688710bfa0a74553444784d21994342808f295a278a041c43f01050d2622385e90a4e0a342e58349072a16cc0fd86310d0a12b410382d504da199414685cb0d625c14698874f2ece2032698d291040d20365ac8bf3065246a2318c4df10de5aa41308ffc8693111c14685cb040e2034342834904ba0b5413686650c6210f4a568a308c631a14256826d0d62193c3188bf31472123c10097308c6309b4318480d8d0a111c256820705aa09b433285e90a4e1ac493681fb25221d3c98b976710465cdc5cc46318d62148c31893172ca1111e21f8447040e0b5414685cb0d0a13c4041834904be06e43fc8b9f0536593c0d882fb21f11fe616a973528c50d262f486190c3615cc2ba83490861020e2f485270722137c93684c301060834224c01f02a1111e1468685011f172c12e85e90c364d642ba83490b964d642b985e904ba186c278808f08610d2603180d5054a0c2a047c5270b960e4426f83e7011d081e103932116220d2458984f31602123c21e85d50ac2203419f84f515c90d26146820714c2193c8928edf0c662c04b88843d091e0a6c13384c501f25aea103ca6116320b8458c820716261d7c40e86af0c9e0d24b9e8b0e869318bc31696f2840f2c641468a610c9e0d24588844713ee099c1038b01087a51a2223ca6104ce0a6c3359315161d081e2e5825d0bde4d6430d855709e22b94a31881f26261dfc0dd82450486081cb03434994c20a342e5826705361abc335864f0d0a17a41a484ad160210f42478d3122da1fac9d787f903761a442ab86190aa20bec31992fa86931abc1a48a6109e2518c57243498d0617a4530828d04ce0a6c335864f103e20749aa873f0f760a4c0dd855526b60d242ab95fd0d222c3c29183852de62b54224844709be469a146cd33051a5ca46aa82d3153210f4247932109ea2aa454085df2c222a9a3ecc5df0fb13556b3d86852e5212b4358864f0cd609b416a8c2917f610f42478d550fda5dae4079346ae5313cc169967b85b62ac2146cd33162e0a34b945461882a4bb2146c6ad09e62c0421e8a610cd6193c99084f516222b942ef833f0fb25184146967b0f315ca65308d3305c22c629e2d3c50e5a4aca699c6852eda34cc27984ad2e5213ccbb54d33aeda34ccbba976baed65dbaa0fc4d727d134cebb68d332efa) (ReplayFast.packedGroup 6 0x5cac5938af709aa2b6438b8b250cca5d8c40f881d26aa1eec9878b1a898f5cac59387ab0cbe4f0c26347aba6ba2ca457b8b250f562c8c2eb8a65032a47c2532c4cb15ed1eae57b84cb098e4d745948af7032a47c487c85e515d25d7c4fd44c7832a2b649ae8b2914ca2bdc3d5848d160a131c41086eb24611eae57b84c726ba2ca428397370f554d762798b0515ee13a4588848d2e562c9c9ae84ad2e622b6426f84cb23cd5cc62798b0515ee13a458884f515d20e0c200941516354d762748b1109e62c14b958b2715ee54e433c8ad909ea2ba49ae87b10efa4e3c92989faae575cf4594972b09e62c12b95d73115ee5cac58884c90caa52943d686e50d715cf657b972b162212544049737a3f62992b9ac17b1dd95cc6b95819516215cae2748b2909ca2c1457b84e715d21b849594a65a90e2992918c4f124622ba2b94c73103c2078c346572787b64022af8c37d2be14d76200935cae4b48fcaa1571d8cde4ba2b8dc4050b72141439286bcae2b1994368570f84ce19743f5570d8f7647fc58d570586fa4fba117c1e9034a08bc0e356fd8efa0f92b79c115021e19f4a7e56ed8cbe1b12b72d0c721b6115479656e184e20b22b64c093012a59e4b4b94c90032018c07e904a876302342e483b0ad8b0e3420a83ccad43024cb3c820b058d5a1e0ca8dbcacfb0064a47567b819e0f5ab38d44f036209d613a880eaccb59b49a993d0aa4f1734a93565d8b865c92196c3650659593e0af96a0ac9b19bcb9b547d8cb251f29cbc66d272d592e32a971cac0f1734b7243858cb20e12a44c5c329114d9e2e1948903624d9aaf0c5cd0c3156762ad8c34ab2b28dc525833f143d18c6136863086970df499b43478d0617a41a586190c2e153c13083470861550e1bd8430aa5f19fcb70552d884a0f4c1eb94e3071e57f4aa14713832a052c062871324a1549e212861aaa4b135c26a8b62a963065428654ab82b238824bdc2d312f546962e391a487570ca41d5549788a23e02a4ac14b26225216ace91f28ddf1bbc90c547580c610c21d5c401075551ce2ec84050c0551862f885512dc206ec19c822d0e570f8c98d872aa73342ec0bb8ed0a6df09b49b7531f84020aa296fc5bb25bd4b662f683fca4cb175c3014b85880a2e12922c3ff0a094816326826d053606c4b2882750e9d47fe326952ea35310142038b3ca1f3178c8f84803884a200a7f4c403172934c69638bb297eb17b4a3049e9811e4c7a4e3c5cb26b11d560ff875492f75bb4327826d2bc10d2613682d50b161adc1a4853092ef21b418647558bae1d524bac5a30b52186243dc9e90ea521b603280630549200e2e692e684670c3411983068ebf109430e45538bd2154a313c52529a614fa06dc2532929020e3278083059e036c313875f05962984b2880f904d21d3c39a828103622a9a3c0c14b02d91d7e06d8aaf01060b3c327875f05d20b9c4f18a610b8e18b23afc0db155e020c3278ab10cca1d7c9328a608ebf0b3c17289e30bca3552313c62701b6164c553924f14e51d0e0fe8253042d189e06d80830c4e0b9c53082e913c6080455782cf0c9e5cac0a593988c4f036c5578ab10cca020c167862705ca278c2f292a30dc3206c37293468c4f036c3428627095a2a64247919c8c5b135c43d462781b6298406d8aaf01060b3cbbe45938b9e164a2ccc29b292d0e2e3dd864f0a460e2a2cbc201011a094c15486ef2cf914c62c59426869320242cb923925210afe26082be81b7036c04185990692173c29882e72e19166606d8083069214c417382cb2e861b2a298c0830b320bb404182cf0c9e14c43358083059e0a6c13384f31602042414a87430f3652aa2ccc0db01060b3c32782e9163214c6136829b01f214c21a4c0db0106193c1a482e71a6114c67f4965087175b243f6434981060d2417484f30716135c04182e9059e193c298814b23fe2fcc4e38a308a632c04bb5879729550e2e04182cf18262c5c5208bf90a461ac4922434981b6020c167864f16323054a3a8c2884a3099c32795e081b7036c133825101f20a6c04182e5059e193c1a494b11039081e293853081b7036c12882cb2e76137c133825101060b94335838b040e282c9278a388717193c40e87352bc10946128826d0c9e0e2c14d886c8717020c1679650869319ac8d4425181060b3c1288b130ebe20743dd965d161d0a36ba48b0e84a3036c2e586cf01060bb49ac8557059e1ecc327881d0f76593206dc6af01060b3c32780db0b320b941288c210ebe207439a95e10c5e18b4a4242518cd6020c167828d103a1e5c1288083059e193c26b93e929562fd2128c66b01060b3c327825110361b94b95428dac8e081c51e4251a54613c487c40db8106094417280db2e1e19ac327828d0d722dbc52088030bca081c40f93550efa4c4c2788ba7013a0e0c1f283391826193cb3283851836155c2f49524851b19ac04182cf1012189c8fd92a309e25bf2128c28d01b6020c167864f2e1e06febbd86b881b74b64041859905ca036c15a83490a4e17a493640db8a460e6c2fe866b01060b3c327947312f225d44bd89771482200c2f28207103e4d5493f877d2626599460d85270bd21a0c278967124da2e9ca7a81fb041602743fe944b0b864814ab09687037606fc128838907160ce406d935b0dc20f8c2ab87812d120c9c20954738b7e)) (q (ReplayFast.packedGroup 6 0x61c6138099162a594490f87ec830f061c51f83e3183e094c04c8b1504021fbc3a8927f1f9d061e7f78099162a052c1d9874f0e7e1d4438e82a90e2a13cc5568bf704da19dc084829505322db40c34c1186de0d425b6cc11184a063c1749253061618cc12793c3042e2db27f7c09903fe2c521d9c09907662c521f1c099162a0ecc04c8b150ea21d3c7f78a3f04020f8a7f7c73f09e62fdc556867701322c5413682a90e2a052c0848295030e0a640c78ba585d24c9a1f1d27f182230942f584f317ee172c25682a926361c5404c8b15043a3f3c127861b07fe13d40a58ba52512179c04e8eeb031a11ac1f14fcf89ea512c5d24c198cde4a8a608c5c701322c540ff8aad2f060f725e8c1091e6925c6339929492db48e49b746318cea18c21d9d31115590eb61d985910759220629385848fdb026458a82db2f091f66b25935328f91be616a96468de74f0c1c884df24490aa6379875301322c540ff82a901325e0458a46f381322c541368aac8adb16e435b431b8a461ac40ff86f8852f15542a8831b2cc5027e168936f0386490c113409997a2026461382e72f15026604f8bd1155a099c96e8a3f013230640e194f5039e19c42f281fd0fb215b439f82971f9e207c93f822d02fa40ca2b6c09f17a24b7451f85e5103a3f3a06dc1f90549026604f8bd125ba28fc2f28fcf103e49fc9aa881d1822148c55686710d5e099c32d94890fda155c04c80db0d065e245fb40db813e2f4496e8a3f0fb24d6c2a88c1f0be6036c5d240999822196c2e1809f17a24b7451f85e51f9e207c9aa81b10a6a52241b28aad04ce207439f927f0a6e19c4a7a87d912e225b40dd81c711021f6c14b829303a202642b6811f0de5220604f8bd1155a19c496e8a3f0bca07f43ec81bb11013f56137820905913f3e9258aac97a30b2c6129217101247ec5e882e705ca5cdc6134bd18596309490b880923f6203c39f88112626195c356809f0fb22f4431f86630592081451f94b9184e1a0433f8aad17ee306413381c30bc24b14a2b846d052d2f461658c25242e20248fd881117a228fc93f87d92e62309caa49321183e2ab4b618c1897a30b2c6129217101247ec04f87d929665e1461349739bd60554853409f813e0adc5e880f9028a5d52237cfd5289d027e556809f0596558c5e895992ea1027e612809f16da136425e96d2813f309404f8c270fb2462c1c8896f12e605340a792b50fb20aec32b846f183e173493692d525b617a45d28a3f035e306204fc96f12e605340a792b50fb23f3c2f5809f17ee2ab496081092852309425e8ff51fce136415d926d16d93f3e2798aad1f9e307c51f82530fb22fdc96081091fb6530427a8e51013a2e927e7d7090bf208147f78249048a53ec0d98bf70fb22ab496081091b323f6c1088fce9fdf5c245fb85f9040a053c3ec8259264213d460c8ba52cfe2ab4960833f039604247f7802306a95e367f681771d995b4e3ec8b6d2cf25b4abc5cc112ac61f640db81b121f533be0d88ceeaf0b1ecc55652958bbe4a523ecc7d92f095e1e33695469bab02340d88dd48fb31f6427a8ba48fb35e1c6128aad05ba28fc13386570d5a4b0c340867f17ee30643ec9789887a2f42bc3d4292f0b309c1708aacaea35d44608540d8cba5032a09c0ff2b32504ab1dc4d90b8a1aea2c5c077004914c62c585312c761adabc1c65517a15e061698aac8f0b04243c2518d9ed2115c8c6577f9d0e060c7e0525589964952b08c5df2c2158d62f3809d2c69159e7628fe502ee42b2193c3270ace14ba976c5eb25d934ce2688d32a42b052c90a577582125dd2bbec5e92ac15dee1b9834ea963132ca5857798722173430d83d100f301e4968442789b60e44b3783d5084e4902a5bc14b055d2006a5b8800ae7b1734212966f87225cf2aecc1fd2cdd4ff69fe95d8aeeb027472f5773942a0b7453e577185c22772b2cc6652cb247fabb7c4c527a15db657989e915195dae10c80bb04295da60468e22aecf125c0415761965a27a45624fe99fd22d52bafc5e30bca27c2badc5d70bca28a2191c6652ec60c8c8ff574989a24f42ba1c5e90bea294236bc72d0dad532e24694caacdf134c9a3966f10215cf626d83ccae6f28fcb98d2cd15595cae28984c2ae1b135c26c8b52aa6b11547b155078aaa161222cc43d08b1529640f92f488b3123422c51278d5e09b48939290a9170b54556543b8bae1b5aa0ac72529494f6e21e848d278d48ae20295070e4a48aa9e3c6b104da042433b943aa72f042490a535d81ae10ca316c2d70c590e16269838526a61af2987c26306150d2633883488e57176c04e80db080a1caa918c5ef24d947c62dc9506a1f317342714cf38c2216ca61bc041007e4e5a5f0c02b005e118a594c1c3225d2c9e16f8a62964b173496d4b238bf21b7a58dc4db24512c4639684948a7b16e429e95350d792c16332948b2ec52bde5ec8be70ab62f7a574ccf317c12b662b08559186d299603593c693f710041c194148f57197c9ed44c7ae562c9c2638b1109ba5cac59387ab098e2c442e58b1b26ba2ca457b924f0362170c56c88032a5a27ec04492f503fa207c38e82188f572c8c5328ad90f56131c588972b164e2bdc26e83e716360cd49f14a65a6ba2ca42638b112e562c9c57b8717164a1994bb1881d09ca2c14247970c8f57131c588935d1652) (q (ReplayFast.packedGroup 6 0xac4ace8c4086d34f341b583691a914f369e68d52aafb14a4abe558599a214e467155698a4e14acab453078a4e14a493bc35109e20d3a69ccd3917aa135c6144d3989a2132c5f84d0d88d65342678cd390a5a33c2680c5272da62f7267ac893136e070c42c4ca78cb2561264fcd0d1a2907e62938d2f2f121a7c0fc93ef06fa33d417e8edb0202148425e8ce5193e054c66641f9af121a7c2d0863503f2569465382a304c25d4cbc74ca78c76169c2d686410a4e01140218049136e0ff4244890f260e256a643cbe503862a5a0fcd7890af633d434f85270a5607e40e585a70b42186c9b996472e0a321c2938045112626dc42c958d0386256c6808ca708d633fa643d7892e0a15ec67a85a70b42186c21685270a5607e40e59277249a223c4da88571276070c07c8c86ae0b33d42d385a12f12186c21685270a5607e40e585af0c6a4e7412282a305de5e3a67accf5156230542ab829904ce4d9e32d9366ab4b149cad24cf5ae0a33d2ad2c37d2b495c16bc4869f0a4e14ac0fc81cb0b4e16bc2d0863505465c1417a82ef05ee4e7412386c72afe032c1be950527dd5c16293852b03f2072c2d385af048a5e2c12e9704af23087c68c578f8d8e541267ad5892f1e5624293852b03f2072cbc88d0719ea070cbc9c1b1148d5e4655d95892b855e3e29395c3185d5d460fc863b0a4e18d49f7933f2ea15e2ebc4869f2afe0bf469757898a4e07e42c2806b05495e163908218af075224b9c9650abd757ac9315383a7065e060af815519055dee0fc9396aeab07dc44057538b4e168417d861aa65b169c2d0932caea3169c2d0861aab0b16fc1c253fdab0a327a650cc5919a60844667468da7fa1a32639cca118e605dc65c5383a7063212b9bc37f11015cc66848ceb0422317ab8ac5270a56097c12e81c8ae13169c2d08618adab18ec31a86a499fb339c2968cfcada72f942ad8bee99b333646674d0d99161154686567f99ea348c13c8c9eacef07b48b256638a4e4f3e03393ceac8f149c294977aa2ff149c8bf85650ab231128bfc52722fe30e2b07c6011a31570e0d88cf4a97316b42d0852906ea526e1e98334a917156cbab54678d4a0dfc97e53a983c24ea2a2fc0e72b85511e1bf8582a88b57a4a21c37b086d4c8e9918098a80b03e45f553d983fa5d4a9cbc37d11014d6e251949aa65703e45f8532797d62fbc2b28bdca647020c5ea52f3a5e640a40ae8dcaa5e7055c0b18db2a5234a4479681631b214a460b09290a56b0dec9955295a11a372c10890a48553020c154529182ca372a8d3cf77236611548d35243a1be479c28191e0a42b03e40d88f3ca223457c88882111c39463e34e8476a14f31b464f815f19c931266248e22a11700cc01880351e7a375c0af908ca067020c48b4fefa16a058c6ff4fcf8a0213fc8ef4e4f8b021f1c3fd4c4b8af615f40374c49a1be057c0aa8f9301f641da61ec7fb098d30c602a8059095d309e2f6804900860e349794c259c3a41c40ac8f8c980b178cb8a4be790361b94ba44bb98be219fcb634b838cbe4f62595c3db1cb52b0e2b896cc955b513cb6a82809203240447f8024949f01a4a2249b98a7e131a43dc3291ef920662cd82188fdb086c40c47e785c64c8a3d9c0492c1d0ac63f6819505622cac00389b917ce1ecc17384f517721f9c52793df013a3b4c16e8ac28fcf1ecc27a82b116560b9c0038be71372053c2fc82052cfe06cc61881b12116589c6b647b398961f9c60282b116562f9c43d8b83155a293c10287b305964ed431c82c097cf1fb42658be6955b312c1588b2b000e26e40a28aac980b312c1588b2b000e26e40a282cf05ca293c556cac30bca519c9059323180a13c45dc49b9937226ec1588b2b10f62e0c3f6922925762f9ca9e82cb09960b3c17387b38f66312243dc2b116561fb443d82e705ca312c5278ac30bca519c003924b103a1e5c0ca8c2509e2301408492a117cd21ee43d87ed05622cac0038195184a13d45564c25811a1fb4267839b09f62ee421784011c365324869487b85622cac4dc89bb2a7a0e6c43d967901260e6400384c290f702343f684cf05622cac0038e068767023443d940485630ac462582db0766206c90e9222983f4bfcb3b822c97ef09b49cb42b189ea13cc6028ac304da0b4c5dc82b103764bfc3a0931312e230f4613932085632ee461280970296307c52785f909e63014561945f04da0b4c6139321049a30f40fd833f17ee0ac2613cc1f05d2293a612c1ff09e63014561810904da0b4c90a4bf78e9e1e5c5fb4c1f89ea2ee43f6871315852fde3f68be7293a4a125b6c133293109ee8c78f6b08aa466a10ac81b243a207439a881f0e3a4d542e181ff04d2196c0d894892522085413d976b050214d41b281e30f791ece62583b30e5a1eca3f6c7ed0131027e2f0809e8fdb1fb426e8c4909b62e0c2e29447098a2db459586bd101248e49888ac296db001c3f64aad8fce312a3f6c7ed189213a462584e5180a19bc2738bb90bc610d459589bb13720b2c91692bb029e2ab258ac14b24352ab65dc8c05056e0b9456192c1149e02b451fc109013a393a3f6c4e91896139c5dc85e309ca301433794470b8e551a3f3c2e115851ecea2386b88b770b4ca2143e3a98e0c2a1d9c7b31585061e2dd85db04a61f9c10b409981322c54bc081868553026458a948b030f) (ReplayFast.packedGroup 6 0x162c9208e771992054c64c4e7782ae05846414d519aa2058464a4d359a6a03ec9804d5d8a4e15942b089869a6b58a469d4d2b8cb65d3a693c367081a4cc424d4d2388d61bda67fc041007e33fa5d6cbad1a8134860948d209a3b0304ade4d1b979a156c5e54cb39aa657146a1438599f20e1468e47a187360cd22c5c58b19ca34ec3d08d3b1a36144c64094fb0b4216b46594ca19942026268dccbb1a7533b66a683db1a85333e2938cce99d70d74a754ccf8c2a4bf2659c3d3199d2eb66a8846b1965118621e84608b1734ec2d686410b1633b46758bac9a0314a4ad64bad997200ec04b863b0b4e16b4294863518b200a49c1815d016250746708cdf2afa0db4abb90c919ba0ff466d83352bfa335435383db0736338c0968689175933b62c58cec99f7562c1588cef9aba583c6a74ced9a764c04ac1806700d6575a675cccf078e130a674c6a519cf169c2d085270afe5d5430d4ccf8a520cd2660c1312931162e69d858b19770dd4ac14c85990a33840b28c58973b145406a8783827e06722c5cd3b19ca162c1b6c36d260d162e3c1858b0f434b5cac1458b8a26560c02c94b90b16039c65b47838b5a169c04b83fd0c76190429481032b060cd4a0e806700d60d5c96b839b0912575c27d95851a8e353c05b83db081a1e0c3d08d57024211ac6ad849b09ae2e725dac0cd03392eb62938bb5175a15642af840e995b0384aea9582995718ec320804500921222652c04328d52c262638b09067e2bb2650c5272b2d31c62d08c70991f563c9314c7b8782042a63bc01929e531c631a86c49823149c2948c10988b031c0ce4b3389365d9c24f458b8a5614a4018858a959707a411a9164958308dca004aa5814a00640874a8980ea4b420fcc5a70b425c540fc96770c3107e60fc85a126b24b9c52ac1ed272d07e631d86352ad207e2448c55b0ab20ac2446cc4502e205cc63841f996661a8a097c043008e093206fc1f91a4604bc06f82870a4e14acb8280df059e07e452a8d5d0b4e16bc2938b33048a097463b857e870b0a44655412f957604bc2e18891070a093c2d086350d8e0b2c6508a6b291207fc9b0412f825e27b41c28acd03fa093c2938ac1157607e431d863503624e5438d87632cda59742ab888c825f0e1412e838503f231dc09748918a4e2b0455d81f90c7618d42ab855b111b1a8c565438581be0b3c293852b070a073cad289ec870b07e406f82cf0c76169c2d785a10c6a091459986a30c3204ba06fc0df157607e431d863518f6323c3518557194a0e14165978314d50e1606f8c7b191e07e431d86350d4a1a8c2938ac1111e224c55d85a70b422b342df8653111a186c2be880715620e1453e88910f8a1b9454b84c90d790e1631d863503f21a8c55d8acd0ca616fc2ab8385152d22462ab8893082a10a454495050ff6129c552488d81be2aec32985bf18f6323c31d863503f21a8c352837f0aae1a14293888d112216842948ac70b0607446568cbb19822ac454b95fd070a59bc53e4cc19a32348c6728d4f017e04a420487469977149c56085d5157616fc2ab83ff2a663a62656c0df18f6323c65282f31a6d329631d863503f21a8c352837f11262aec2d085270d8e0c3409f8cad194a160a656c5a70b42186c06a9504994b07cc73b4c8f8a4e037c5608abb1596156cbab80df18f6169c2d097090c364e5c0f98c8e994306c455d4c8fab862aea63dcc7b1a5d04be2938ac11576522c56540df81be04bc63dc2f11a6d31de31d85270c6a519c3514c2f8a4e14ac0f481ca949b31dc66a412f949a30bc52682e5025e0b3406f4c45994605f463a4c2f94aa169c2d78245166634d252ac1f90c76168431a855726b21a8c8bf4a4d988a04bc52b8a470ca6295452184d10d7220449aa85a70b4252242ab86191499295661785270a56073c62281f90c7618d4bc98ceb19ce0a6c1458a550d4a329409a84a3022930be29581b6825f04bc0fc8d22825f34dc2d086350d8a037c16580df04ce0a6c17882f30a5606dc2d385af05da04bc2ab8b33048e53ec6508c2f1642196c2e181b12e9e057c62d4c2faf06065426e8c149667149c295823f83da072a097c1f90c76168431a86a326b22ccc61c917f2f05037e6178d2503f2149c29580df19f6072c0e7823f24c201a463d95bf19da32b40be80fb1981037e0fc8d1b0a560a2c65680df021e01a409781b5191d037e0fc8d1b0a4e14ac29480df191e56240da8d2b00da14e493b8d2698ef55e46684c2f8a4e30bc29581b71ced3116293852b043a073c6838c451a02149c29581c3185e33bc98f82b705e606dc0d88ce9199e32ec110815518ee53ec62d531f843a07e42d78643061a0b1caaa8d0b044231ea622cd01043a07e431d85af0c86149c31a931f038633bc17882c71a360a2c14d8c450d4a5374656531f8a4e14acb824d019a02149c295821d039e56746834cef8a4e30bc29581b719dd3406680826d263e1d44989853f2ea5591e3299646aea7149cbc18c2eae0b073c68356478b7e34ca680c5270a5608740e78d070c7618d40fc85570d4608742938c4512f63402acec4c70386280a0fccd2f03f23574ab4959d05de0bec0fc932d149a569668397911a6d29362938a4d14a615645234c45988a2b2c0e18a54ab3b169c2d782fb05de0912ac2c5290c6a504419a53cdab0a336a8bfd17f0a4e)))) (q (q (ReplayFast.packedGroup 6 0xa946404c8385ca0c2a640c03301f23d8263ec455222531e6124927b048531d60d8966498df55b49094c6b8ac22612346c64b04f21a32633c5232691318e0d8965a98c33c9c6e38159204922e680e8e811f71072e0e592591171317e2dc922a98bb4314b5b8f2898b7052c1d94c55927603e44ce8033006a06c492788e70e2e25f42658c1189be3cea565cd8f04223cea45cc93b00ba016c019803500be018490a899e8d6b0ca40468de08397072c35a88b892a70174019803700c25c0c23b84b2922f361c78e81551e1124160948f5c8d6b072c35a800b0012054235ac1cb0d6a2274274891700ba018425b886505a624149d88910920b0174005810f10ca24c4249810905d23fca35ac6b5120a13a404c49058d6a0174030808309da12cc4a9897b1209254e02e800b022600cc018885b113e123c0848efb1b3a05647d34905806600c4435848f115341d4a558f908d6b0174007806109f612dc35a84f5120a11941a688a912f621844a9922f10f1254e24b8952915301840078465069a125c44c82e9264222a44a9c33f23ad241648293b1113d24164bd84f310d51ad6441805d00b6002c007805f00c20ba492993210d0249744d483510226254c24684f5120a0cfc89e8fff052246aa327c33f25090bae444897b1169072e327805f0bf20bac102800d0d6a093499081ca957f222414d89cc8d6b016c00484f5014d193e44789d112760a6c133805f00ba0a9432780f9157e131435a80331ea92afe01980f9157e3d5235ac2cb0d6a275a55fc0330596275c07c84d71ebd1ad62e386b49173223c49d89d112f622e2550c5230fa21c649ca4a4d8cb24ee2369c08d01f25ac2313d35f2911126e3699650870b0324b8f436d80ca01a4647408b8cea189a025c04b0116042c057831da4c6169cb17408b863a012c057836d01160e141b483210b4252ecb37909e86db02bc1b483210b5a19042d083cd298a130a045c31d009653241b483210b4259bc18e80af033a022c617804b063a02bc2d385af0b4201ac034813f15120be41b6824d0c2e098a045c49b00961904321808b009a12f4078449b863a53cc07080af0b5a04dc320972b03390e16180808bab6a31e405b8d12809b00c429585291949012e63680bb0096126c0268acb18220e146878ca901763454235807519a602bc62880bb016231e405783690642322c64f8159011632f43b383d927a50e16026849b1596304403a83690642149c5608385185e0c046518cdf19c64f3466d846b17fa07c466c4385809a126c03a8385185e18ec56086350d4e2b2c60895b72b16149c55b8abf1542317c6594385985e29341c28cb70516341a1c2cc2f05f20e12565c63b0c823154244404d809a31b224dc04b015e1e0c18ec07519c9012e636804b0a2a013605e8d4e809731b405e863b0c82012c24484eb063a353a025cc6d00ea316c62e804d0936012c28c8ca28937146466f404d86d20c842d685a107aa1474672404b89f602ec0588075009601341b485270a3231d46698cdb15822b2c188846b279a0d145ae8bfd0eca0ca43ce849a98bb316c63680bd00ea0da419085ad0b420f4466e8caf1a7a352423585131a920da46a583a908a22d2262dcc6d016202f4293852918220d541fc8c7c98ab0dbcac64c51826e06723d0c1372bad01d605c80b300ea56bc62887a118aa588c0b88c568f4302e403a87a12b5e2b0463580b318a22b2c62e8c6718c614e462d804328be318262dc3690a4e00d44c2852d18b5318605c80750f4202cc62895af18ae05d463082372c8501d669a80b300ea3202633c3ed063901d6b11807498bf0da41908cf10a7233f203ac0750b5a1904ad984c2863b149c294831c95830df4667434186220d023d0c0bf1a310da669d941d1a7614a4afe836886db18ec31a8ce886d30da41b68c5e83b314ac68b939b03b1162e0648ac086db0db4295939b2ad2345a1b6d56903b10da662f858b06d20db409c80fb198e05c48fe8cb086db0da469d8c990a52325419a83c72192319a1b4c3691a7614a41b683351a763264abe858b0a060f1c8648c6486db162c1b4850318be34ec64c957d0a52569cad68139198a055463243699a7614a43d08d3b193255f42c58c9b193234ecabe836918be32341b68cbf195a162c0958299199633fc65d8c6d009e1e1c0aa8c6f192249bc6614c6faafa31bc09c80fb199931be1ec8c931906104c1ed860118de4f5c6454cff9a0234ea665cc991a7614a486495ad18d932fe656858b02560a6469d957d0a52560c19a806b078e56bc65d804f0f0e1034632815502be331265dc02d005239da656d56919fd326e0578d1d2b5e01d4afc436d86da34ea646cc8d193631aa646cd3b1a02326262fcd3b193214a46468c5f2b5a31aa62fcd3b1932323431d86350d4e162cabe8529066a0f1c6338c6518be1a2428184db013132366468c9b8b1634ec0af8155193632b46654c8d8b1634ec65d815f02aa32346568cbe997732ec2c5863b0c6a1a9c69d8c992192459464a958300d603ec0aa8cc6a2cb34ec34480990a52136c19a4cc5992603ec6624cbb8b1634ec64c957d1976569c864c15f0b1532ee2c58d3b193255f4ac1806b01f60554ae04c999a7632ec64c4e7798b607c462f4c999a7614a42d08c990b5a526a69ac0c1017e34745448d12993334ec69a958300ce) (q (ReplayFast.packedGroup 6 0xe741d0c5cb0f550e7635982770e2e09d402d800f00be01841ce893b118224a433c84ef074223ac2198925069e160c201855926b6473c19f8910873b09d401384e910ae271435982770e2e239c02d805f04c6094c1ce43a189de009c006800f00c217c41d0427784ee1ace13a805f00ba016c03084e9133d09de13a827709d227421cec031006e1ad213bc27504ee13a449d427784ea13a41ce8277249e239a1cec275006600dc02f80610b1227142b28c11073a03e47bf459d8aca156c4d1456b8b9617ac30c444f8be219fc1d0c4ed069a55821cec27511ce0ca449d438b83621bbcb28427789c24e1213ac38b04ee09d41d081b107390e8602d802700be098c0198031006a262412990f51ea6379c13c9153229e0bf40af90a484eb09d41d08277004e016c01a805f04c643d213ac27504ee26fc129838a874309d413b89bf0716094c1d0444d82b2410a1d0c275006611347a9915304f2453c1d08936889b016c13b802700be098a223c2791bd109de13a8033006209dc223844d042224dc07c8d90889b111c13a8033006a3cf407c8936888f09dc1c5803300620e741088dff1b220b2c0d88279114a37cc16c82ef1c150e7601a90ff059600d40198f3d0716422c179910705b203e444e427784ea09dc1ce8996874300cc07c82fb1ea50e761c5803503620e7487a82f105c6441a1cec03521fd09de0198035006e0e74aa092fb1a5a43fc7b791910c9206c43578991123a09e413b866508aa113c3fb439d871617940fe82cb073a229416c965104d21d44a56927f0cca19b41138991093226121cec6af071617940fe82cb006200d401b85c318220e740d88aa11bae0e7c885439d871607f42f28897272a0b6431587188717009c41b8027088e210a13ac027071620dc32b82748717009c32a82751056099c26b80f9155a06c4421427584ea15b440491fb10221c7496681fd04a64e5443b432d8caa507a189c5c50a4606c419692130716513c408871d06261f8a1c5c39d07525e142ce432d8b8a1edc3e087630fa21c8440782190742513a189c39f04310bae337954684fb17a4561427584ea09f40139217101247ec966883684fb219413ac27504fa0bac35980510b9a1954013882b10ee576442f42eb804e20ac44185e50cca0bac951921710221c74189885f004e20ac0fe805f001a071c019803101f2023410b821f1b010c4e175838b11050bae4418031006e206c41086e50dd6592c42f85cd2e7a0e441549767089a49141e8427d90fa09d6013827510924b3440d86e52846262213ac6710d5e09d41758027109a195402e803700be0a9490b829b101e09f4a2642eb804e1acc42180510b9a20cc26983290fb109d637092cc841f40c44c241cb84ce319a047c5a507a1009e01380f905d5009e37c808f05d6009c0d8820f09a652a4409870d04ea072c0c7814884eb00cc018880c841f262404786b304ea01442e688ca8397023c17584d32952204c38686b3059a0b940198031011a36246be817502d9009e37c81cb011e175c2e382eb0caa09d434286af006600c401380371b223e0464e8211041e3dbc2b68f5310220bec17f93130f9e1f8c7b08f2d19020c4c1cf81dd025202e42968365065a1d843ae87a90de230dc2b546f9806600d479e408f811e265c1758447806600d490a408f811e0bac13a865f05961b1c2e78447104a232a223c08f05d60b2c01980352441023e175808f114a22d49278c11112d023e0478889011e0bac43b924f19210c9e32e85c3088d023e04781cb05aa09d49b4931710461be44cb8989064e4b1c4c246f983964da43a8935505d609d437c89bf00a21734471832919251be61758c112912155c4e3924f11ad023e0e586f9011e072a649d3692e72484a640c5d70c0923762db860490c3172cb764825806600c407c808d1b211f66a27935324251f2616592dc893306ec81842eb85d62472225c15502a63642193c571138d0bae0e58865290e219440d921d03960b849118035113a0b943e4427585d62374325844b064e219490b81b10536099c13a432788960bac2e381cb11ba192c10e8027190220943ec885b268e204440793550e3a0c9a1c5c031006e581c6028860864f0c9c3dd81ff0cca1abc13481b1272a12641c5976b2e511f66640844b05d623741029217036220443ec935510be5974a4488790aca149c2fa926d10f9320646e844b05d6072c35786650a46485c14d82672de1112e0e582eb11ba192c33286af00ba00dc02f8c81101e1eec152891d10ee0a6c347827d8e6a0a6c133844b04fa115468f4c8185d623744e6c64b0d6f171c35b48dd85d6171c44181cb05d624c432a966085d723744e68c8111c624dc02e8031006a017c17588b5040a0a9455f8c930bde0974b98926c992722244df950f132d0bae15382ea991b19c489348dd990200c401b88dd1196173c1c884df07a9237664988dd006600d479780f91919324e1658033006a324c90a889c9927072c4f48c9190be30462e784df006200dc1c883d491bb00cc01880351262237432c81b119220b2c45880f92e8e35fc0ae8c10992324c40198035241d32066408c91249e3204648805d00be264443b82a5053600cc018808d01f23612648c931191b21940e589e9113a247416592c92a1e18e497d892899170ca40d89108990324dc55f805f00ba) (ReplayFast.packedGroup 6 0x9e2b98616801f5324b4b8308801b364c0bb8d628017016c7774009873e09d413b8027006600d401b800b26420144007800910a620cc42385b9006221343338f950d1a445a004c051001a017c013827500164c840e4805b0011014613a800b2642014402f80610b05016e8dd82252291003e13a800b264200dc1cf80510d66003c01889a90ab22642018c00b04ea1d840288030801f23442ac88ca8013002c004805b004e1d840548ed5001a017c013827500164c840e4800900b61d840548033006a3abc74f8e41043e09e475e8ecb05f63b0a005c44f04ce09d402e800b021e0b9c16780370012016c01387610152014413b806104a210dc0078853106a20fc41786570b721014804941902fa3b9a007c00f09e609d2007c0610ec209d4227805d0016043c17382cf006e009c006800f069a58fc1ce4251889e09d402e800b021e0b9c16780370ec20944276839d0ec20184007834f00a2009c02f8835108e20ec19f81091086160c801439d8ec20184007834f04ce0e74263892512921ac43f7843d0cee1d3c6338984873b002402d80270ec202a413b839d1212255c04e833f021239521cec1c30cea176c13387610d5a195c1ce8899113a227c21e96da889f09d4173803704ee009c444882b089e216a01bc051006e1ba443e403780a21ea44c482750aae1bbc2ce82b1073e235c3b0803180b600c401b80612cce167c2d494f907aa144421b46e9804e014442482750f52155c37789a3038619d413b89bf131216fc356800d0012002c3b0800f12020b3c17388ab04021ba43f747a980a209dc4df89890b7e0034004800b0ec2003c480827500be01843d48251069e160c4d187e309ca25323f1c657006600c43fd833f0f8a38547c386e502ca1af23d4c05113121d8402d8061086e00dc018839f00a2235c1eb84c504ee31d44df439f8ec21ea402888ff073e101c47884e904e90e7e3b080270f5220d402888ff0bb609dc48485c50cae1ab402d8061073610cc018803700be07f412982631bc6456468883a9073e4afa3d4c05b00c201443b0839b0866009c018803500be1ea4424840304c644423d4c27500a21ea43f1840109d225a23f1c05100b601843b0839b0866002401380a92c351ea602d806100a21d841cd84330012009c054803508061ea404e8e9c8f5300cc7c6827922fa466401882fd1c3a057c86a42758ec2014413b8275004e016c030885713ae271448685db0cae16e43d4897d086e10143fb88e70fc64f223fbc27704ea275c2dc802710ae176c018803707ae1314a3887e390221f563e792028f5716c41e847a984ea09dc4eb893b09ae09d402889c50ec224343d488110f9e1f543d58275004e1f8c42b47d584ea01444e28761121a1ea440887cf0faa017402d8035006e017c030899f239214b488a47d584ee09d44eb85b9004e215c2ed8031006e180c3ea83ff08060f5c47347e384a64b7a3eac27704ea275c2dc802710ae176c30184030f57136c47347a984ea01444e282772a2a275a3b0c27500a213d44e2827704ea275c01388572cae2672227c5b92e450e762dc82d110090c4e0bd81831f650946013800d001e0184227420faca206c491c924680a3094413b80510b9a167c1078275004e017402d800d00be01840e39031059a54ac42b89d7133e239c18989b484a309dc13a825113ae27444478e9517f624ea128c39d00be01741528027001a071c13b80610bd60b9caa48edf264218cc31f863b09d21d843d587a9098a138c2e6926d03f6161430c824f04a2214c4448abf132e26bc0e190e284a3513c408880f0e3a1cd49ca899104a221da3d5c06100ba12cc49888652a7e24423d4c06100ba12cc02f82a504ee00cc01b8f59157e13244a9439d841e09dc166420f873a09dc02885cd004e003402f81c72062083c444882b10ee217c43c83138d5a07f42f08312841f017c013800d038e09dc028859f04ea017402d8031006a01843d4899f041e210ca9581c3114a37648728211013d1ea601a9374873b00d4013805d0016003402f839d038e0a9444189910362043c7e6439d80be01741ce82a500c21ea427684b30faa0a6c3d547d58066219443580f92e951eae005805d022600cc7aa8fdf01f2219408489108f53017c02e82a500c212dc8b4829b10ca5d9c8ce439d84ea017402d803500be018444782a5053643dc0d8899e84ef09dc02e803500be0e743d490ff04f20a948b447a984ee00cc7b7439d873a50a4005867904ee197c36386c90b42003413987d48ec340cc4b746f982be054c6d246ef804e003402f81c722ed027e100809e8d67167463544778cb651fa13bc39d00160024a1486b30cbe19e423b82cf05de0bc417981510d46155c02e800b021e0024013805b014a09dc0198031006a1bbc45288a1032a06c483d93a502fa404a377c05f004e00340e3800900b6029413b805d006600c403097831086257c0ca814b20f6405c110901488ef0e7433c865f285209dc02e800b001a017c030939126421b7c2c185a70d4209cc23b84ae8d6709dc02e8061096e0e74a148033006a1acc45288a1113a4a0445846b3873a50a400580090296054435946b58aca4f62359c033006200d48178f131b6609e40af904d05fa40a21cec275073a274413b897d00ba00cc030893b096e125c07c8f90873b09d462a427784ee))) (q (ReplayFast.packedGroup 6 0x12d21a0c35906810e1611a8384906719fca30482f810a49c2414c5cd2a59209635691b4901b1694a0447f78cea4c523f9c46529b11fbe13494408f8f1974a2046258cb65d1a25ac6652cd50006090800088b300bcaf1444180120dfc0fb934083df07bc182433d8bda10542e6839109be47b219dc65d29990ab600496f72601070690580728073010c02482ad0fc600e419d839507fa555c2f685f3067a25ac425894f17660b8c220881d10361e3439f87bb243a1b9422c89c103825d7416588ac8383070449689bb2e5a263222cc2e309a21164312947700e511669e488d9079a0c8422c892c867b0ab401c804900860e541fe85f32aae0cf442089670fe6207c98989612ca621ca19ec33d00720cec3e3930510421bac25a88c524aa230a3e3c039055a0124021833b072a0ff42f9894b2e3a2084375833d11a612d620384cf10690cf6156804900860e543f187c707a50cee27882ac8383197c36641bda01e3bb40bb90de820f403c0be8eec820b05cc72d409baec622eca104039855a13c44c0803913b213444c082ad0fde17ec0ca85f300aa014c023819d19ea426201cc04900860ab43f785a90fc600e447483cd0be617b404d96ed12b626dc4e4898100aa015c02c89d3241212d42b0849323c9026e04d87ef0b52010c02482ad0fc600e447483cd0be626dc2f689c913020154029805700b213f4280810513a6482425a8561033a4362082c04900860ab43f196ec81371fbc2d4804300920ab43f1803911d20f342f685f32dda256c4db89c91302015402b805913a6482425a85610926477201cc2ad0fde17cc4db85ed139217ec42c88291302101c278895b099e01240238039008601148039141239a3b940828107038206f419d833d013635123f7c04300924f0415647e38b3e168c1fe46ef8bde4b9c12e85a527390ab61568981121e1f8c4ec805500a606740ca84d10ddd1f8e156890f13021f8c4e48405101a20bc26788e88fc70ab402980110b961f8c3f788e88fc70ab4487883313010ab641280490fc6211c15687f707b6433a3fbc0431d191bbe02187f6855b1bbc41287e3080a20dc4178391108e20fc00b80590a0205e4969881b0dca210c2e682ac908727049e8898c907f20fc2808842908f0154029819c9087012402180451c8e0f6c7de483f8092010c0228b2b200120de41b86ef104a01540298043033a065446184cb0fef1fdc744483b82f6060c7df47e3907601540298045033a1f8c804483b80863b9a41bc6ef104a20ce00b805907360cc4200880d073656ac70e83a923892036021880c904b1bbc00b805911f62094485882f066220ca41ac043008a401c77281770a1120ce45e805500a60674ad58195099e372486983a5218920be00b8059072220ae2e782ac904b2f9ca438862901b3b943fbc04923c20f6c8ec47efa4c65b5a3f1c17721a91bbe47a86ef12311ea633e84888ddf005c02c86ef06661ea23e3c0530022498a3d4c05300225852377c01700b20cc4463805500a6015c37747619b360e9c7fd46ef92be0ca426a80490086470c76c83db237d1ba65fa8415071a17b4294852706d257ec19083fd29f6581a359c3fb07ea16ca353c47f28691a36099810f022a121ca7e46678cce38641ae8e0e8ccf0d6c1b38e10845f4b941fd8e388063173413e90310a4e4dacaa58031045e49d4aa945758aea4a0a311c009249916761f480ab014e10dc218807f0bde4752286c0092be111e62db85b915710cbe1888359065d11b601480b10dc5118e36193a288b7019c0328586889f14ec3e383de877f0024b7b950a873f0e0c2ec83de873b088c110913484ef3aec756821f1da507d65ee81b10cb6170c13481ff03ea5224ba782758f6e09463e092390e420abc0ac821883eb07d45ee8bf10427485c0ff82690362196c2e18811101e202438e8735247208641408159055d07d62ab81ff04d22f740d8865b01be07d499396d30b9617a430c824f04be4e540dc871b0e321cd491c968d05020abc0ac8dd683eb155c0ff82690d622f740d885c30cbe2a5c0fa82130cc619f433d8bc917ca15645f589c7145e4dbc1688c870bc21d443a78f352626319c23692c4842709a4358865b0a46037c92386a10c8e48e421d936f0df628bc33a867717ca2f242fa84790a9d07d654b826917ba06c42e1863f03ea491c4b68a2e83eb155c5ee81b10b8618fc132863903ea271c9939247247259d4b2841f5854e07d45ab8bdd17e2084c5f78a972cea4812109c5570cb618fc13286390d460a6426c967083eb2f740fa8bf104264c5c40a921684272bfc0ff8265055e2fc40d8865b0b86485c408880f0e3a1cd49b841f58c724f0a0e4c4c5152e09bc31f82650c7207242e785cd09b60f2c1df8bf117ba06dc5f58bd50cae513c0d896711022204c55682990536599438e86eb17de155c353848b03ea1804109815f0a0d07d66e9815f0a190726262826f03922fc4a27880f0e6a20449aa8657152e18fc132863917ba59c4a4480a90532155c3518bee83932d5c26e85cb0d862f545ee81b717d602340d884071b9a042c87e40a984ce0a6c23b40619ede057c6ff405f880e100c572405d8cbe155c2ac86a100b719ec263405188c6188c22d4037801201bc0fa81f70d4500d6004804526a100ce0198f3b08a23ce2019c45718f900c62e685e90846) (q (ReplayFast.packedGroup 6 0x110418241ed8cf64d5493f948928a21ad40f5c1eb03da1a8a35ac1bb038e1f6c16795628d1f1b24365863928dd082616592ae83930b2c0e4973b2852164c364922d0d9618e432f82e50b4a5a84a0982090d1e225450a468f912a2de45c386b5171508265ab868f145d0726a1482cb09ba137c1048b5717aa2f740e48a2f0d1e4bec31c96a111450726a1482cb040a0b9496481c924651a3e5f58bdd0e864f6438d85570ab24c9c39a8be50cbe19ec3518a970532099c23b418783fa061a104c4df285208245bc80f90412137c26e942905961a3c60a8c392a82197c3638c350b4a101c04694131b0e042c7b3468f841250a455d84dd01065d9c32e84c5053619ac0ca88010d1d082626f84dd2852037c16580f9249e2dc410486390c7e09bc23e9744841306c40ca88af041206dc79795a3210122be25e82c691570b2c2c948a3836213ec046965b037250b4b43489b8b9e37fc0859198912b023407c84d51b1d221e035942490ef47ecb8e4875ad8e26aa3bfc55703761dfa18cc37906320cca439c02901764bba3acc0c70eb12146090835d08d62cca422c1092541205610282e504910fb61b783ed25d5200ea448b1c8fa3096c31184418cbe46143528441060d1f26aa085cb0cf615c49b582fb23091e263c487330cba03e43f7951d08b91e3e16592b08f03172c30d443986fa10e2348c64d2a521a42387d5a329923632384c2532d290e3e1c7831e8763024cb3e809485030b9c9c8416782ce0ec4016802b05021c244438267132a23ec32d974c8e13170c4ca42818b8e1c2432b86bb101e0a0448a47098e121c3c40a86ba8e1300a401588fe87630b2ca9c870907611dd6017921312b90ec6016802f117e0ec42e4876311f6246a384c02d005e1c2444a865d05020ec2384c65d050200ac01487090f011dce88b910f0a7243b2373c6790d4914ce6d08e2108d6385a1d6c07702a10a06016802b050109fe3fd92b72565059e0b383ad0a6609fc4ca446182124924925445f819e098a13fc53304fe13a44cd427f8a661b9c230853302ce1dcc43a9463103a246c336865508be1774336802d00561cd494b853b0aae1aa414c827e8ee70cfc272894088bf00bc015848b0946250421e928528da117a29ac2df10ed118623084e512a111860b383ad139600bc015892f0caa139c48184e9139e4acc40e878d08c114ce29981670a6a17044758763101e58ea29ac3ad110e14d432c89348a6b1704017802d0a6a1edc8fd84e913aa1c2e2ee924a8a67059c1d6870b11e223841d68773100626f492c89d50cda16dc29987b723f6177495182e1110d1dce42884e913aa13944aa82e309ce241c43981c3110d118626b846084ff099c13f471f85460a8445588d90a411c2e0b383ad139616fc4758763101e0eb490b89ca875b00a4016802f075a263c38588db25620b2c90988af0b861f040ff97848e170eb44c7924f125d0eb638b865f0056137427488612dda1b242da82cb075a2254464871f11a90eb6015870b075a270c4cd871f8ab209a441f470b8bba1abc292802d075a07fc90c871b0e321d8c3e8838311f61b9e27388f68a6700b401785590a650eb6451924f1135059e01688f5135a059c4b183ad134e1c5c46789830dce248a1d6c8f5135a1c2c46783ad0b251c2e0b3896313061c2c27289468e171934017802d0b8214d43df8791124613542478be0875b23d44d6802b0596131c4c1833d829618920b3c1670996248a0b3c775136623d44d683ad119e173c26f833d11fa059c38291fb180a5bb44d3416782ce251c385892282cf23d44d683ad119e137c014802b087e059c914470b867a23f43ba89b3005e00ac24680512c261e2219ec8f5135a0eb44678775136600bc01584f1128e19bc491848d00a21e248fd92e9067a26820b3c145032a059a1d6c71f0e160eb238fc02d26aa248ca3e8982875b00a4016802f005605bc0b6814507621e343c792190e3e1dcc1d6850300a2248a3c7c8f5135a07fc0fe84c70f9221123bac8f5135a00a4017802b09d2258c3c789a72a72233c27a84cf11fa10041d687750e1e23fe0ca816e8f1f260c2748963005a00bc015864d09e6248c4a384cb29961e3c9aa85c30a6923ee016802f0cb614d210cd389043123d6478898285031e3439a96c10c5e0a02478c5bf1d324d4c475c02d005e194c29a400980124ad2473c0092ea1238e0048c4a8f6700243d9461f8012187a15fc009057d2366004925691af002497048d18012249a465c0092695231e0048f3691870024aa748c18012559245dc0092a7922d6004954491630024a9848ad80124f2a455c00927e9229600491f6914300249b6489f80124c2a44ec009267d22660049340900f0024403489780124ae2447c00923dd222600493249107002495d487d80124af2012c009004901be004806e90f304846914877838621ce4b892b72c9921ae0e6942f03da1aa2432c5230cb6099c3f548638c8218f431b899290bf00241bd931890b74eb40c1817b1f8d215e090846b07b6349a429c2d317ed21362d5977890970b74a3b438b83fe0e2a424c04119d5210e041976c9083195cb3848258ca62092316c6550c5920fe2e18d2a8677132c19d439f88060e7a313c1ff0c4d20de098819c906b04c4aeb42978b520a5a29ec64b0a7918c616886308fdf19743f744b58c9a) (ReplayFast.packedGroup 6 0x462c2cf82e5141a094c0fe96ae8a3719ec04f8293a3f6197c39142278ce20a4a04fc2270a36072404f872b0cf6197c134965124721c8c27a8b78813f146c113879304d2027a3c9c1c90e5713d4570409f8a36089c04f84f51701027eb28874f0e7e146c113808b013e2e1c92c84f714222d7c4258a78813f027c28d822709ea16f4b28874f0f1a1e4c5b2867d0e551f562ac97828f270cec5ab472baca248e432f872a8c532d6c4258a0c813f146c0e4808b16d62b545b885bd04d2594492c923914161e4c1298b69013e29ca28dc2270116146c1349651247218a45b585bd0f264b1c5b447938cbe19ec9f28b668e47170c9f24629aca248e4045865f0e465c7495286290cc61e4c26587888f2713c45a44723aca21d3c39a8b5104d250340d88b748a37089c045865f0a360b2c36486c70b4a504ca1d8b7516a203e44578f2f04de06da28dcadb2e3a13c45694227844e2cec28d946314e5146e0458b6b03922dc456a925903fe5944505875104a649fca2542278116197c11382692ca248e428d8b410b7a1c8c5a3867927ca2cf2391c08b1682175c3fa8a6c8a37022c113851b01161c8c5c3808b24b228443898a788e47594491c82690cbe16f4391867d27ca13cc5bc47238b7a59443a78797247209a432f872314fa2d9433b87d50f262e023eac33f247a2d5a3c9c67b0e574f945bc4723880a1764b28874f0f2e49643918a0913ba19dc4228a068e4716f4b2887d50ea1089e04582270e46072456d8ae124b219e44f784f315a61a4c52c81fd0bb21cac04e8339067e307c26381bb28f51c8e045851b8bc650ec951867114f1089e0458b41159e50ec0e4408b8a36089c04587db0e45106620c82fb0e52188a391c2692f0659442ab87510e9e1aa49aa8735053231ba28dc7db0116089c28d85572f051c667f0904702fa3b0228dc7930a36089c12f81b92a825a5c17882ff0fb65b7c0d688c9220d146e3e495410b9621843ed82270f261c648c2867d0c3a146c91f87228e335b7c0d68685098a059c2fe82a102820bf417782fb03724d6430e942f0216146c39180af01961c6446188c9919e232485f852d216d233e7bc852d1ee12326464852d02be3802464c15f1c11230e01f910521063cc487891011d2e0d940f1812304421cc245fc01d004608323c9c4df10c11c1e1ae94d0893700840118272866f01b403484ae844f089c04587db10c2197c9e1833709ba126c60a8bdd2ca21d443a787710f1a4be42b7c33b176213c4600449b90c2137432f93c32a8219e49c885eb09e613d417782f10d4a5c943c0433796f2496427a8a75141a2cf438984e916cd089e3e487db0116089c24d8bd6844f022c3ed88610f92197c26e8227181a4f0cb288b730ea21d3c3b8878d25f20cec5d584f117f9089e3ed849b0117089caa082cb066e022c07c857d0f92131c3ed8861098a197c26e8b0f032a15bc59092590cf24e440e688a705e6334423e8f168adf0654963881b0e0e05249e18ad6866f22fc13382270aae0c9c04542278b964d64045954105961f2426387db0ade0cdc45382272aee0bbc0d888c2844f550416587c9098e197c2e593590116089c2b78337114e4f0c43084dd0fb64614354867d035a48fc39182f10f26230e07c8f308f271e4c296916a914f298c0e189f88f273de413c916e8e47187430c85ed2a8515be43084dd223606e4036806500d20a8446184af0cfa461219bc5cb0cbe022c11393c326b21f6c34295410f9221842628167059617f419b969705f60bfc178925b2246439c84991371bb644c40f280b9025214b41b288a70add0cde113865f2786218426e85cb26b21f6c34295410f9213140b385fd0c3a18642f683370862019403180af019603540e681010e320bbc8c2960d0d511c668739093226e44c47a18ea503be14b41b28123007615ba19bc06b00da0dec08081cd0d520bbc899913108aa3d0a113c65f27865504b6f83370d520dd417d861c81175504165808b0f262bfc04585cb26b2550416587c9098e1f6c43086af0bba297457a89f30386089c26f8ad0844f07f40d8966924320e0c38c8ae30e4617b49c582268f2755042b582f127211a4e1338a5888d3099c52e429d84ce29aa045c08b04ce55041658a5c8117155caa082cb0f92131c3ed865f053a1a4c04586a5053211a4a2c936714c511a69b389f881170a743e4869310d6550416584c70fb619e433e95230aae2bfc52e8af513e62bc4357865b03621d140e1808b08d243aa349c5572a820b2c3e484c724b22bfc52e8af50bba3f24a44429d8f264964349954105961f2426387db0cbe2bfc57a866d0bba170c0d8829d248d1e4eaa082cb0d26155c3e484c70cbe297457a89f30a7e170c0d88793248d228e17189f28fb71f6c16d95410596197c4518a5d278629649278a62917f55041658a5d10c2298c92784df14b1228e17087da9003155c41f47db859e4e44aa082cb10c21f6c57f8b21249e137c57047db859e4e4443082d3152e2aec92784df14f91d0e87d916704f23d8a392c2db24351c6e0cd81990e36238c254851f0c3d1c6e0cd81991186238c21595508d9710b421586230d52185418546b580ca071a345c5090e4a1aea13acc150aae072458c81ff04d2170c0d8948904ea20fa29dc5592911119e33492970f76520c29d84670d1507ae0f581c68883)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c340b6808d013e0b6c2798b708c0f099c5304605a43e50ea2ffc1ad0b0755dc352446381f2197432f91850d420a6424596ba842f06540a5959f296d05bea18940c801f197c36484dd001e4ed40b78217013e118c1c581de88c7022c007816f042e197c36484dd276a027c32f86c707160234927846315f115be8c896e32331118e203889a883b5254039421782de197c36486c70b4a4ed425e841c83eb19ec8c2416f8cbe1b2426e800f0d8e16949da816f282607d404f82170da62f2a10bc16f0392022c32f86c9001e1b1c9da85b509ba07d400385d7013e101c30387dd23f650ea0fac65f0d8e1b2426e816f049e085c231800f276a022c04f81f5000d118e2d2859f05ca4b749ce83090e9a589c05092d70c4507d612981f51472042c2039198842f093c0b7865f0d924ed40458305061a0b94a64800703eb094c475416f8cbe1b2400784c5276a022c0fa8b1d16ea2f640ff9651011a03e43a8874f0ea61c7439a870d042e1fbc99d816e83eb197c36484dd001e4ed436381f508c6027a0fac1f50cbe1b2426e800f098a4ed404f8407161e2f2c07c8477811a5d020fac65f0d92137400793b5013e160c0fa8407182a496451c41f58cbe1b2426e800f0d8e168426293b50116027c2c1847724b22c840fa8c152ca21d443a787710f1a4ab42b74583801e197c36484dd276a027c36385a104a6160c57a8b21011a03e433c847d2d61160e007865f0d9213749da809f0a9f09a42cb4477944a291c07c867909ea11f42178f6688c7023444d441da9ea0b1c0db863f04e210740d6951e888311f4abb81010cf6299220ec1b11e5e40acaaf81532992420220bc1b92a460a84354434383921ee214ac2a10371083e134820e84a3107420b806e83df027436c41df851a2bca0c3c2db0c5104be23b93652425003e32f86c909ba061c12881ef059e197c9da800f011643fc6ff91a1005a077c09794ed085e23541bd836f06ea0d5c1ec821d0d5246748ca91910602010485a80b90256536c02786ff0ed601c41a18ecd046a44ba097c18723420b3c32f93b5001e37fc0f790ff025e0944363859f2cce022c8cc844123225b7c35082950cf6528c3ed85590bfe30543fa8aa688830e94296837396f20b5453a42958cbe1b1c36486a90602118a0c3c12f054e094432f86c70b3e0b3cb3393b5011607dc0c394ed0b0619ecb6387d1113a1104a6a93a305a1061e16781870d2a4b5c1834187859e09441bc837d06fe01642ab8441060204bc1538251049e0b3c32f93b5001e4e8c8cc8dff23220e9414a412f84a20b3c32f86c70b4a168c0c3812f0a9e558c160863f0c8a09c43e8866306e60de418f86048cc7558c350934f0c0b514c012454f84a20b3c0c3825b0cbe1b1c09781ef276a003c04588990c46153c21c837521fe37fc32f93b523224684296808d15ad153e8cc8251059e061c12d865f0d8e04bc44c862306020a8c12c824f03de4ed42cf96670b421b2404588af1006181434b96df0f66153c3f184bd098e08d489d87732de6198c2968b0f15ae101c58e4663a1c241e40b890108c0b022c32f86c70b3e0b3cb338251049e22640c3825b025e188c401830105321b2435088c30cc619ec26388db0bba0b3c128824f0cbe1b1c2cf96670b6a022c368881f0c0a15643c948db88c62c3a401c2990cbe1b1c2da855729aa15dc46184c70bba19b4368881f0c0b4d543e786051005226612882cf030e096432f86c7025e022c18384410cf6226435492d725f9226696b8898830f022c32f93b50d8e167c1679667001e07bc46d81c911c223ac16f8aa7156a29d4203818691d728340468dfe91c307bc9ba48db91b62b846318b2091b74dd446ccb2713f1233e03388ce91ab556ca7688cf80da098a464c51d0339230e5978b21053a017602e936684a3197c36484bd059e197c36385a5058a0942457c05f29262c4a02fc05f15aa101456742518cbe1b1c167830505460c240f7859f2cce1b24289819d018e1d3412890fe9097410c83888458c0241e20f7c2cf03720a840f747db95520b5460e47b983ea2bfa3c9c07305c20b4c395c1c9165d18a655882d3163104be2d2859f025d146e017802d00523742168c51b16322ac41688a428a37146c4fb82df14c1146e16c82d513c50a5632f93b515aa189c5b3425184a20a4e16e82d705c629aa128c22905a606c44f2422994060b844ed422783fe06c4923948904a220fa02dc5bd0362491c29d805a83db06cc0dc82590489027e04f881b2e66027c40f822704ca099c52c93550116197c16592c90d8e29e44ee859f14ea07b429d8a76844f146c04f82270526207439f881f24fe4d5431484c714ee0724165867123162dcc1729489141e155c12981fd230a08a43dc829902ee0a52314c09f044e0a4c40f927f26aa14ec31482cb14ea5b0c8c582e5141918a604f881f26aa089c149853b15ad146e04f8227052620743c6867d0a362b54569833b15a1146e33e86630c7e027c40e87970e7e207c9aa82cb2592146c29d862914e9146e5b48b5d14ee21145a74293903a1cfc0458adb16f60b2c53c82930c7e19f49648b5f10962842149c29316e9089e04f881d0e7e207c9aa808b0cbe19ec28d8adb16ea072416594890d8e29e42ab859f230a154414c81bb044d146e2de867b013e207c32f851b15ae072416585d70d8e) (ReplayFast.packedGroup 6 0x4bc52f82670f8e1ccc8fd92ce825f03e40f5839b0066003cabb8299059604bc04684dd0cc6181a0f5c00f05960a3414c81eb161a0a7457087c70e2e1ce458c8791067507ae146800f0596197c0f593c315a507ae007957705320b2c32f812f27861a4a097c66f087a1abc07c865d0f8e1ccc64e86fa806704bc00782ef0cbe1b142cf9667054206e42e79577059607ac01986d304a208c41b9425195ae08c607c81b11e7500ce0f5812f0cbe1b142e78033046218f421d800f05de167cb3382a1037216d4abb82fb051a0b2c16c850d0a5a094424d452da7c614b446c450d8f72322c59042d983d6197c36285cf006608c431e843b001e0bbc2cf96672aee0a3416582d90f724f8c32e82690d62300455d80f90f1219dc64b86fa85b307ac097865f0d8a173c01982310c7a10ec00782ef0b3e599c2da957705f60b5416c850d27c62794296c89529761d32286c2d50d620a3432f849b1516148c337865b04d21bec9f241eb825e003c177865f0d8a167cb3385cf059607ac24d84d516f20b6c56b449b801e0b2c1a18273a66a2bd20f5c12f006618f421d800f05de197c362859f2cce16d414682cb03d613541a182db04a31abc291846915e24f9432d866f0df507ae32f86c50b9e003c177859f2cce04bc36981a7aaee0a840dc9214825f0a8400781b92aee197c36285cf006608c4a05863d05de167cb3382fd05f60a34165808b0d0a43a4a5d96790126042cb64874d003607ac02e812f04a2135426783430bfe5d6c34f85510a5a19b40d392a31256085457c42518116003c165865f0d8a173c14682ef05f60bf4abb82a10372167c019843b0c7a08c487496c929761d34b3c805d025e024c00d81eb02160a6404f85210d3e154429687e30d62069c5a8865d14f228445bd945b2d39069e422815724cd04be0978a0d04a62dd2097c4d515ea28942a78bd880bb42f47bb815320c100ce007865f0d8a0b2c2d080330d2e168c323805d025e4fb202ec01b0d8d00ce00782ef0cbe1b142e785a32aee0bf401990e92cf2130a019c08b051a0a84151800f05de0bec17e865f0d8a00cc2d086950c8e0b2c24d805d0b9e167cb3385a504a209cc9e78095118609140d3823e84e7022c00782cb051a0a8415182ef05f60bf432f86c50b3e599c01986950b42191c24d805d0b9e168c2bb96c70c4609cc3f4834d098657341f5967901b109ce3a680a109f1094632f86c50b42191c2d285a30b3e0b4412281a704e604be07784c280bb1a542cf852106fa4fbcb63850d04a2032c1a6874d0fd100ce00782ef0cbe1b142cf96670b9e0a64165808b0d4219ec44d803300ba04bc3f187b304d22e045c3862b16f11f8e2638adb0d2618ac56b47b385320b5453b8a7914ea156413493668da7003c165834315a20b54537412f80ba197c350867b001e0bbc362859f2cce173cabb82fd05f60a8414c82cb011604bc1a1808d0ed61b4c10194bb2522388a3b5c4c708d22bd457c862b8ab24d9a097c4d52e05017632f800f05de1b142e7957705fa0bec165808b00ba04bc87485ffa976042c3a68521055e2bca097c4d5234d017632f86c50b9e003cabb82fd05de027c290810b21d100ce44d800f05de00cc02e84cb2371017627d800f05de197c362859f2cce0a840dc85cf05320b2c0458343013e04bc2348af500ba2be2097c76b0c5617fa019c00f05de197c362859f2cce173c165808b006604bc1a18ad114de1d545a8412f8996226cabb970280670a8432f86a10cf61b142cf800f05f60bbc01985cf040652ec26797688067003c32f86c50b9e55dc17e80331186133cb3c810b21be1ecc8f34033801e0bbc32f86c50b3e599c15081b90b9e55dc16587e3025e06c4019889c9187003c177865f0d8a167cb3385cf05fa0a8c1658c490996133c44ec3430da62b4244dc00f0cbe1b142e782cb07ce0cd2097c00f05de197c362859f2cce173c14c82cb0fc604bc13486929133040c47c817102ee39ca401ce85212e0884850452da35e440c29691a28feb0a2c000466d8ce219b43378a9c8c0f09a430347e395ae2de416c8a0c8fbb05640aa8f1e8fb7032403747d19e5a3c4c0b88efe8f67140c3d8d0710ee7054c7c64645a15a4604281917c8c5318a45468705179518a61cd876b080e17fc0468629036219140a9908c8c57175c9ab862a8ed72a4c5ec870585aa0e2a315d5190fba07fc31542af979e153c511422784d2089a146c76b051a003c16582af011a17240458af909ca2bcc2678195080e14243d88771246a13c457142af83fe1dac0a5877323e61c1491c8269055d1dce3b5828d01161dcc2728bcf17aa09a492c8a230f270b5c2cb47738ed60a3416d84e507162f2a1d9c4cf029606541d9476b89ca54e4146800f0596027c56882db09e62d5a37fc0c701920c2a36cc5f307f91b4e16c9508835306a410686c7803209ca314c26903fe0abc91c87230bff1d5454742958372548c1509184851b0a34265829504d207fc07c8216852b19f432f85ff051a54e400782cb01160a5404686c6852b03e4a9c867d001e0b2c56b8693107e155c8c282950c511b1e07c924f163a198e20386459b22042c7c64629a42a2b5a146d539001e0b2c31484e5051918a627280f92a72197c31484c509aa13cc27886c516ce168c3128145079d18a607c826903fe54e40a594b70ea6)) (q (ReplayFast.packedGroup 6 0x35ac71881591cc90a7674d8eb9042235c214ac295053a388c1d18e0c853b0e941d391c8852b471470e83a923c10a366bc83db1c2d09d672183db1f1108660ee81e121e9085e2268de6825f070c19f812e842b04247e9420f8fc251ca0fad0df02b63cb20d4c6cb085610b4403862304be0c2a097c09d0bce4bfc60f87410b365bf2004c0430011049e0d081b481bf049c095812d1e35027e2d685a707f9022e6e082112109016e09f84ae80671ab4a86400f8cbe022c00782cb051a016c92c867900661a948c293ff025e0b3c06f81ad278613a491f84af012a250c2f881a9112a027a0efc523087a4f1a0d3ce65202e05dc7cd40df81be016c019867927fe461432f86a524b20a3400782cb0116069c0d440df80b613a432f812f059e016c33c86c50b9e037c01986a5230a4964146808b247e027c04a8439055e133c20e8407011a386a0d4c6790cbe1b0c28784af1db612e425d8647035216ca0d3c05b0dba04be019805b0cf24ffc32f86a524b20a3404596670b3e5bb4287923f095e01a409f930e81bf00cc02d8679230a155c92c800f0596022c06f8af913e64f6457a40df8066016c33c800f0cbe1a940d6828d0596022c07c93c309d213d40ef923f04d610bc45784cb012a3e2c7928d8b02aa12f4786405b801e0b2c02d80df2a7204bc570924f164104bea9c805b03ea10f406f865d025e00cc00782cb0d5e19bc0d384d515ae08542918274834f022c00782cb006604bc02d80df03ea10f4a9c820f042e1dbc32f84dd0d8a16840d3866f0d5e03e432e8c970432085413ac7b70d261bea10cc0f909ba0f9c19a865f0d8a16840d38f7d255a0ca42738ae6842f197c26e86c50b42069c07c865d0ec61e3410a84d508ba225424594c90216148210ac21515ad083e097805b0cba03e40fa833b2a72037c00782cb03bd07d632f93c3001e0b2c06f828d00b62b4c9278b0281bf016c07c812f051a197c1348217282216f40ff81f509aa037c5ad81b10c4a50340ae821881bf04bc10780de83eb04bc06f85d7263a016c06f80f908ee197c146805b042e504407c808b09ba1b142d085a3034e2d6c3128231028a4ca414a40df8cbe085ca08805b025e00cc045827503ea037c32f941101f2069c5bc84d509ba3e4a0fac43d04d203e432e924f107e0b542ab81f5170109d632f82172822016c1468c01249e2d9210bc05b051a197c16c829d05b2016c0978033042e09d41a18c1c84eb19ec13a9184868710f432e82d51829085e0ff805b04d203e426582168677132cb8e878b29950b6609785d7263a09a402d80f9025e00cc14682d9036220fca0685570ab21ccc8c292390cf64da454e42d9825e0a343aa8a9a85ab148c13486b10ce65a6429d42278916155c526420f8bae4c720d3c1ad0881016e0d38343025e083c00782cb0bae197c52e846900b6492a10ad4890a76155c0fa84c680b7207c8fd935500b5083e32f93c3006604bc0d38343041e19ec0ff81b1042a14ec3ea87c10da61c8490c421595221c145a7420f8b6e197c8c28557044d069e00782cb15ea003c16587b9025e175c146931d178504be097808b0cbe1dda097c033051a003c165808b04ce04bc3958af9160e1abc33880f90cba10f40d384c70a4a1bec399940d03622c720d3c67b230a200458e412f8116099c146812f034e126c3a78735281a06c45ff41a7811600cc133812f034e50141078c410cf646144008c34841f10f432e86b128ae0b620d3c6770116099c097843d0cba0b54b68881b034e1c2c21e81ff191a148c61541a78cee197421e82d50b1e19ec16a843d0cbe4da410792390f1213549e18b74825f197c5f59369262e48e4411870b17be19ec3918bd880670a34007808b05320bbc019812f042a10ec231833b025e022c007828d053200cc10a82ef0876118c5f5936905aa4c5c41184dd034e34c219dc7ef0e661ce491c87910936137419d449ba6d2302219dd23906764da4611446395262a7c3f787390f220cec26e8aaa88774964990807328b610ec5ef8a490fde564c9b7443b84da1ac42928631145228cc3f7843d0cba50c21b9c43d0cee517210ac12f03fe085414c87ef04d21ccc91c94b685b31d3c988429d9802493c9e18b6484a30cfc3f587952509085632f93c3006613740978215001e1314165826904a2027cb2885970ea21dc495687b924b213d450b4251825e085432f93c305a62a5c53792590f26277a10ac12f001e00cc262828d0d0a1b3c1288167053a0b5454588672e3a085424d429d851a0944336812f2ca24c5c41192a484a304bc16d81a683d73c2c80e815f1b55069e150800f006606e433d812f2aee0bf4045865f09ba4f0c314809e825f003c177828d0596022c0978af9034e2bfc0f5867b15ea16f457884690cbe21dc9f241eb85321daa0d3c29926421daa097c033098a003cabb82fb05de0a6414682cb011604bc92c86792cce4c84a1785d30bee197426380f9034e299c583826713fa516c57581c3087a09420d3c0f9098e069c52f89f50386094c79f41a781f2131c0d3825303d5094619f8c892bc907ae2638f4b1e7e08940e18e3114b6574419f8f4c834f10f44ed89f104ce1f1c23187370aae5ae2097c1a7001e0b2c04581eb025e2c720f5c03305320a3400782cb161a0a743e387390f220cec26e8b18825f0a64146800f0596) (q (ReplayFast.packedGroup 6 0x1d44300895080bf017c2fe923f09ea510a4aac1771d25254e1459004929b2e74185405f914a017c91f924080bf229425e805f06fe016c4a4d2912de920ee137802480bf229425e883b05ce48fc02f8953114920ee91f8c3100be09ac33c88a50dbe12f44a6968b06ee188c363d4cf0615017e33c88a5097a017c4a483d705ce20ea02fd25909ea2294a6e923f280212f425f826b09165b7c4aa82e712ae192402f82f1100d017e48688eb00be1b1a4abc6790d460bd467780ef12ae191a4aad25909ea2294a6e826b12a9255e17393e692ab4f7c385412f85ba04ba4a9c077104620eeb56936283bf01dc15c815080bf017c14a883b0a02077c5ac49518d8e43524a6d23f2989252636f84bd29c5251e53d8a87152a2ae44fd8aa292872a0404e89e2926f42b47e3828b21351bf699086fc83eb24dc0fa8f9302ae3c4a452c4e9114923c60d281c6914b09ac256943524b248fc27a80ab122d1be637c93808af32434425857902a623c2446c6350c86190445247f1911a31ca3b9cd5b19ca055c66646078fe21dcc0ab81631af502fe05f8606921307d4484919e926f07d40a9816120ed07d60fa90288fa31f4449b9378928305946d4493b82b237fa49bc7d102a624d60af8db2926340447ee8601201124be148828b22e124b67fc8fd7050e3f9247cc2870e8d18a647c892d02e618a2496ce6f02e2395a46dcee720e205f48044107820e41da11bc23725c907ce0f988da913b227485a492b913a42ca01bc0cf006d24a6486884b02e2196c3a086012021249e49190291f8e05fc86049259bce38943008e1c9247248c83281791f59248e0ba93f89237246c7a947ed87ea1fb248dcf950c023e3243bc1731dad1ece42587b310ee05d430091b083bf29cc0ef8b4a91d747848b1860123d51dae7dd876b02e605c472941f383e623ac79249178da6245c48d491d8bfa149ca238cee91b3003c27141f391b2236a0d1c1f30345246e73a81771f59245e0b981711cbd069e0d3891702e605c472549179cf605f47d94915a5221dca47ccfbf1d0a05f481148f19ea618047ca47418e82410a46dd06f1f16054c86948d982c2055c78647b18f62435244cc9152149041646d8899020a23e23b9c8d921bd15e6425877312190e762bc806e84ef0e7413b88f122a924567a98153208524467c58e1b02b241ba486d267214924260b081571e11241e7e181831d1121de43b906302e23fda482d0b91f7e05fc81147ab8b4a1eaa481d41d11ed2406124874d0f55021e1c98086913b22746fd815520a523ee0b18df68fd71fac46ac8fb02c605846c146f991aa1be40aa8d8291ff41547b681591bf923f60a9815f1b591fbe3f78e3e91f737940af8f5091ef16842d683cc91eb16842d683d4912f082c012408f8586225c04782c491e3089488e48eb82b6408a312c03d0c49238603380630965236e44c8fa88edf1dbc86948d98fe23c440aa8d8e91ab1be478248c39b4e057c78348b9a7063164bc08c5302a6315a44ec16302ae36a244dcd9f02be3bf243ccdc502ca434a43bc17502f23eaa1cec39d04ed219eac0809e90b7362c0b18f8a8fd7428c3f58f18908b0a243a3483ba3522e7c8d4840316cd208eb0a8090900f201cb52816102c6361a403cdbd2c9e3c72391c5650ac22dca2cbc5970e450d4e1b88352900305646e247ef82be05846bb4081810202b23f5c1651b7106860d081b68b6f16dc326952923fd1fa6877914b04f23d2203fc01b00fe55c23f1c27100491f6e7ef91670522448221cc43901311e4e3c98f248fab2b646218c2c8f2742a413c90868df71bec3c947b782f205dc767462580821892391c7231de6047c78d47b38f6605d40b88fda8f6740ec0bc8f9a8df702fc37d47938df6030c05d8dc48f1700ac01680291afd1e267458fc5030642fa19dcef31e3e060c71542d986760b623bbc1e103aa42423b7d0a30c0243723b5ce6b02ee3e8a3b1ce5710763fc237ec5f904050b6645c82d91cc2060c7cb446d88da3c922cbc1230b2d076e0ed81e120fd11b678c86011e5501c623686fd00e11d5675f904302fa3f723a8d0a51d7e05dc7ee4741a14a05c47ee470b90b63b5c86081771ff118ae385862a8e7302f40588ee68e6f037c48247339f4e05e482f472b9b5a380c0c08d728e470494091811b1f691c8602187da8e171c2c0b981711c4d1c2e779817d1c550cee16c833b02f605e4722470585a627b237dc6fb017203046f146fb9b7202f485046938d2639ec0588db88d971b2c74246d3a0523a340be8fc68d9720ec85c46c79dce05dc80445978252047477a454f8b2e153c7134693817202cc6b5466d9d32194ca3246639e4a3c340b98e3a8cb741c486a8171201118ae7148f0102ee3bc21dec3bd2bfd18a60bb8fa48c4b00ec72a4607816a02ec6b245ff807a21e22cdd01102ee3bba2cbc17702f63be22c7c1791cb915460bb817b1fed153e0bc8e368a77087c1118e2e8a5b121408b450d8b9a5b12257c02f0e95126e2d085ad07a111de01f803b1cf1118e020803f2129118689481d5229d07a60f481c6889b19bc230444185c60b844ef443b85c65dc2154c2a9179d10e61588407080a2d0a20ec68309110e9673f901b02fa3eda1a1d299122d0cee7d0901d02ee39a216cc2d9030205d40bf8e4685b322e40b981711ca108f611e920685ab) (ReplayFast.packedGroup 6 0x267c30e83ff001e34e42458655268e203c409878d0e6a1bac526845d81f206c422e862f28192936a588c14933f129c4ce800f0d2621ec33e86990d3e267c52688e30f06320c42c4a4d8b9a34e4214861b25ce293452383210fb1267e4ce886f094a129ca91857d0b9a4dac10e81cd14a6238c055899f121e33d404e81b11d1d294e245899d0d26003c69c887b0d3e1a642e6867d0852186c5268321268e203c3c68050949b16a4a19830b0566542a028c0f900a121ee69c81ad26562934271887a949b30a40d684a710de2efc21f8391164a295c0ca809d149a187495592891c5529362ab95011876099441f44498036112250acb71194e305243dcb8d17e25b7c43d8c3a941f532471149c1859e0eca4cec04d133a1a4c0d689c1141e2aac5e784d7289e099c407873529465032507ca0f15262846268965f289d283ea4684948f8f099c3e349c1801e01346108be9099603e44e082f313be0b8456249df800e3dda4e0c00f17d203e461084cb032a001c794499d801e01342458d39189a2fac32a9405289e203c3c6873508ba18bca61499785c627f2491d3b711c5223659782d714a51f469b1968a89374e7c10d423984724b921dfc9df138210145a3419785123d82026c4f1009a0bc417f82fb032e1bfc23f93d3260652d400c95cf1246273c9bb89d0832f11fc02682f105fe1c2a077c5b91c5a1f7a026c197097a11fc2fe80ef009a33bc4cb84f1133a1fc2026c5fd01de18d4293857f2aea18ec321800f009a0efc166404d8bfa065c07785270afe003c27185fd01de50741bf8edb2cc655d4037804d191e1f4424d404d832e03bca0e85fd2cc61e0c23f86410c8603c4446849b009a1fc2446c37f2aea18eca7489971119277e20389c09397472c10f82231d6103be0cb84bd01dd1e267bd8e0b02b2419210bc2171ea51b4e82e8e0302b23dca077c6d301de04fcb19878908fe1f8e17987ab8f561f8c0bf81811cbd1f8e73a81831f591eae76b8ff902fa4192043c0530f560c7c04387e2936f02640418b4a9353029c48b40ef8da603bc2fe96b292d345e47c1827922190d16188835906891f4627894de81df1b4c34c89a90da619f434c87d101de1f56a7d891681df01dc07747d1832e1f4425e89168fa319f43698699035a1f4403e80ef81de054415c950a8da717f43ea86d31395255e0ac884a8da7129c36992ab0fab1b4c3ea89d712491f560cb81ad1236056425e884a8f13129c62246d388fe1b4c25e81968da717f43c4890d132e1b4a3c4c5fd12d21e240b88177132e39d23c4c5fd1f5a05cc4cb8e5e832f17f43c4819719de598c1b4832111ee31c46ad9301298a55740c48948832f1e241b483210bfa0dec4db819713ae23d499e419798e20da429385fd1a32356c672975703c601d465087d5032e1324266845908f6351a3c4c78912ae277c1bf960493db38740b28f8c93bf277c3c489ed2bd249024f6c9570f1258cc09d81f493bf255c3c49633027625224ebc0cd0f0527568fe894893a336cc6d0817f1c15273e7bd8f1302fe3bfa4cbc3f1132d255e3c495e90f0611fc4e78957139e1e24af48783124a23ac0b1890c939f1e242fe89cb89e251124e4c64b284d1ece21f92288f131e243d9869913511e263c487b30d3e0c2c00784a70312067406389ada372403c0c18eec8f6726dc4758789001e19f40c4830b121a10fc34e89ad0c8e1ecc15c89c892d311fc494478985e619f421f81ad12d21a64a8189cb0f1225224e5c91729f625224b4c2f3136e25a24e4c0ef27cd1cde0b0854e8c0f063c303412382461cda336c5bf0cd9059e34281668e1316f438449c5826231124b5c0cd12d5077e07681de938704dc5da48338bce20ca227c5df089d27065d4840316e126de27889b6937f36cc108902e937b3bb486f817320ed26ee15b830a936f12942fe94e7133a26ca4dad09b1fae05dc758494dad020adc8c7894c936706b44a443139d6e0c4c72581791cf5181616d8604935f0b8c16d8228935b1a744d449ab82ae055463447898c8e03bc0ef458f8f1215442c749a9894e5bca302c60505551d9e8678767218d269e2e785b29347453413c90f293433e1483481591c2526761bd899b81aa10da421c09910864c8a4cbc0cb288526566ca81651de5264e6b281651c5526466ca82111f5d263e1108dda931338c475982791d2125b61298a4283b7076c83e81dd21391c8e391896c92b737b41d383a922e523ee2cf85a5048923068cb88fb216121e6a67880687870f0c42dd5df24c51fae4608ce28edf1dbc43c8f2488db1fac4ad860108da1dbe42d815f02c2386a236c7eb12b618043b7846d02ca37123f1c2cd1faa1f8a3dec02b0f79261671f8d7702b239ca4a0c15b1281260e7fe82c4801b058c006497da5e6437c711815520ed25be6e583a9218d25b65be8b7692d75644a794957a9f6255a4b4c90d1236058447549679ede058485a4963924a246c0b288ea926b02ec05e915e80c3018485a444ba6f6112c49a8f1292c336840af8efe92a7254c89f495f83862ae2349c00f059902fe05f869291fb0b3418648c3918605540a98d84914b41dc7c981591c4520064008f0d11fa408a400c80111fa05546c5480190023c9202fc05f2aba22924aed78d2169166e2cd90e080bf13a402f84ac92b74a448f5405f89d2017a4abc90d0b36)))) (q (q (ReplayFast.packedGroup 6 0x417c0b98ed0855305d40bd8e708183030431a85a10d9a4c0415682a9060628bc6944303828a0da419086350b421b3447a926b04f61c92154c83f018109ee516827a8183107c060864d0392003c04c80832e760aa4b1c8bcb0aca0c0ca8782e527b2278a326c41f0ed20302181c64d0aca175cbb18b05103e0a643e7951706051fbe52193d918291da60078842818303043b48a3529f624aa3b4c0c1146a1fbc222811702090306960841f14be28d427c83f907b253ecb11919b21663fac8cb8dfb23260d9c06088510f4602343b44a5fa58228d40de490784b2241cb734a35946a107c5179229088a220c42189090a160a8c07e4a35946a3fba529c163216929363259660830f061c58c82e114c128d6920964912cd28beb0b8b6f09aa2f4a516d18d08a2114c7b2472597a62bcc3928bd49457115c7c843c381ae0f0a50ac28900012236090888c933f03441e1488d825a3ed208ec129023a3f8a1e1c3c302151b268f3900f08d6476220fc88d133e107c3c6895f098618dc364499f8f1a2234441841f12be130c31b863d12124f540358063110e10dc1f7899d125634e426884cb127a175c57e931d178d2676b179262932f2db4385498f8b9e5b5a446c78d2d0621ea0a3c1471119257e1c88395085d253626884cb145924f626884cb17d1167606894c4877f0efc2ce488da8aa01ca2aec55d111924e62e7833307a9248e0bc817b1cb11c161298a2e84531c141144895823e3f0240cc819092e123451a48199456124c510441f8f1a225420f88191105225e10282e525c5107e3c6841f112b105427c441f89f2107c1ca84c3088a03fc484441f89f2107ca6285ed100e49bc070830d0c264ce243dd599100d20fe6ad8d5709fe339240cd5992cf2201a3f7c4c3072a13e23ecc3bf18451f062678b628f1b1e3492147bf8852108c037479180d651d23c6cfcf21b613f486a474b8af6248a39dc5a30b52186a118c5ed082a08c443747218852036238ec7ef1d111a0ea6b861a8cb33ddc83081591c0d18be341977c8b3b2e1c2008bbc8abb0b6c4cb453b8bda1e0223dc47b0a76087c1118d688a77263c6b7447b88f6056429d821f0446398a29dce69044240d223dc53b1e86088471b445d85362aba078c0f11faa225c16443a986d20ea41d18c6487fb169c2d08ce70c2d0ebe065859c8713401480885391fad0d960c081831f510c9e2f7977685673e74733817720310996614866d1829096612c817902ee3b4a12ccff502f6396a0fcce5f04423f5a07ac37f06f6187201ac36906ca0d646a14009801e096425280352b0616b431a84a70cfa0994351857d01ea0a0423f84f100120ab402980392bd6572a004c5a70b5e190c2d084bd05920bc4179861b00121fc207ac2590cfa00d431a82650d4615f40fc85a70b5e168425384a509e603d430d8009048e4aac176830a84cb1a7c9964259859a00d42d3952b04b20ab42788053288600e212cc04d000e0b32118ce6d07f9052617882d881eb0bfc1788889008a010c3854035806a129c25282ff05e203d412c88ad0e42011438540f5806a0bfc178847f09e24b94385408789a2513a028c5dd2f0d00d6279800f133a1a4c01a84e3010e18744ba843f129a130a01ac693133a021c30e89750292267404395e10ba618742e6935901ea1a4c01a805126d621bc253867d098a10fc95592890462192434e86b90616202416791fb258e4a8c3388a90846351e4b798916810f1a4c34c869f094e19f421f950b28f25bcc159830b0f06031c3d540518b9a4dac437800f17c62e540289359145a003c0d78a9480a3003c4378b950b9a4dac5f18939094e238c2148a9525ce06bc5164035933a1a4c028861d12ea05244ce80512bc2174c30e842907fe17349ac808726d621bc34980f50cfa129c252848b098a10fc9559289268e20248fd838904620c2c34e82a1006a51e416c4231859e4b1c9518671155101463498087133a4d1c407878d091619f434c869f0b9a135c1c8950b05660c2c3c1943306420142043c99d0b9a4dac43780f5001e021c60d8ba701f208c49ac8a41001e06bc5574231801e155c609883f04ce2aba0a4c94d0f65021e253899d0d2621bc2e6808726b2187433e81ad087e4aac94482310d3a0c2c15b847f029108c635194792de60bbc16c4087933a173434981ad094e15f404384cb046217bc17292e700124a6a118d5230b9a4dac2be81cd001e099407c82311e8e257c5224265846230b2043c6930d321a7c4ce85570b9a4dac43780f50cfa003c253848b098a10fc1c8950b28f22c9413282b3061611ec9558783019a031c0438321064e0ebc5d78a45035e2ae21d7c6592d121efc3e087910e761172193c32718590e269de8494829303e431540f5933a06b4007848b1a721a4c43d80f509c6052430e83ff02160e245ab8bdd0b8e513c04681b110221dc438e8819075d0e2632a9347101e1e3439a889508ba2de20a4c00f09c634e40a4944f26a6267a0a4d5230aae28549a388130e1a03e4118819502922de207ac00f133a1a4c43d86ad1a7206b425384a507361734437936b02ce18bc49f8be5127a2f545cb85c7289e149440893550e3a267c30e9359085228bc03781fd240207441c48bdd03621f64a44976b0aba4aac944874b032a027407a8e2a933f155ca448bdc8c5f2674007869310f6) (q (ReplayFast.packedGroup 6 0x173c19992f0905702fc415844a912b31bc6e1482b887e20ac1f7888d81a22674085482b905602fc18682cd111a07d2415c43f10561054085482b887e17b43c088fc8a370b34484443f817e10fc25e851b12911ddeb778a868a3710fcb41843f097a1304b56830d24820b34b3c8067105510fe05f844b0eee13e421f851b12be10bc1e084c28a371ddc27c843f017e23f428d888d89be025403380652bd216242bc82b117861ec461893ba8ecf5b9490887668eef02fc3bb844a9097121cab5477789f21ddc068809518f61eca3bbc30d09f210fc39d84c3059a172c26f8ae48e634b9c1764625961a0b6c451451b8f665c5a05fd5992b4602fa070c2ed0f5502fe64880e123fa223407f8101035a008400f801900d601a419881b5017e221c0d384f12d6a212c158832517864eeca4e8bf6834f04048fe80ff0032018c4d440bf8232018c034806b061617f42e58c1f0b0a17a430d93370f2202fc64583eb041a087411d8843034e0654312851b0eee324c398488d99220384271897c823b223408e88952155324e3b5835906c6432a648d5a304a60c34646c4df0599081e3308206874b06541d24c8b8a4e0e54a5e40e181c2270c8fe87d49913119427c40e181c20eb2643c04d00bd320e0698c5098fb3894870815520f131ce17c82f1068531be0ac8f2298d731ac6d78163204931ae0ab815d1b8d31a618489090dba21b47fe8095152253da633cffd2bc222041e44c65819a427a09cc1390549248e2ae892290a321447444b7187de267a3ecc7d916e130e661c91de98c70d9c9998b7898c30f6c2064c55a332454c629c6012341312e1489128988b42b482681551be5310e8c18f6102ca37ca620d641187b467c6ff81651edd2fd682b8f6f02b6467a3edcbf50fb63f9c145912a987318048f44bb19762318261bcc7b03e930c6281973f20e930b67a990a502c2458a615c15b1cc1307e30e86190bda10c24e5c9cb22ae447c1128ebe983b12f44a44c158cfa142c2444575a2da458a0e3c575038d30462d2928a9803186c30e85e92ec915d62ba81ce97ff055470f4bfd9f5a05546d04bfb86ba0d8c8e04bf7a0ea05547104bf58fb60a241438fd097df040407f8be780c658025f2c16302c2357a3ecc21f0fb12eae0f08baa83a749cc84781d320f92f86111873097af16b45164baf975e4dfa5b7cdfb16de414a5e4cdf1179205740ad8d849793369c0b28f069787020c5e74bbda03a056c78f4bb586ce0d6c8e94bb39fd6058477b4543805600b478a445b8a86116a5d8cbb11b1a05547874bb182be054c6d74baf975e36040aa8f02975f057c0a98da2975707547a0412386ce0d8486140df8246037c5d5488d82562232480d4f912012eae8558125824a04a47934b8b9aea2e2c7434ba986ba0d8c8de44a783ce067c94d440d86ce10349988b78894b129c252806e8aef42bc82781531ec50e762bb839c9717057c71e4b878cae4fa25c2d0511bf205647b447d984463a8a223c4470422557a1dfc3bf0fb12e0604c808314452df68969189044a3b225bcc367093d2dc688c8eb490b7033c42d4b6f82b23daa5b5cf61209a05646f94b47968e415a5b3cf491bba056481c4b4792763dba5a1c4d109962a523e0c4d10f812d0626884cf14f5193e0ac8f8e8b2319cc327420fa52e1644107432596be0c945e24b3d899e132c5a44407967a2ce42038b9a967b10149974b3ba3ce3e4471084bd02b241d2595cad113d229ba593cdc702ca3c9a590c0f91e9d11167c790d702be387a129d59901fe111491440ef84a603ba200c40117092c363828bea960b53241d881f495ff568c4524ae5812a042cb4b971300ce0194570c61d0bd2161256dc915056e43a256cc677039505be32e816e87a710942e683d295874e4c35445f58bea09222dbc557187915962b285b682df148c0d8816e957f5664b3c8948955b42d46ff815520ad2a8e8fe844a9543382c8dc81651ef504ce09994fe8e5b301439694ae88cf01bc4448574838b17d40e28554850b5afc1428466953b18fc352423f847e1a82227c33f089d09fe2ab827e952f0fb430e4a8b887a534a019c6570065230e4618a8a810b0214b8543c9812a498c4cf94f707921734549c07b07992a46ad88cd694a73dbc85a815320ad1aae35590a48fbb37fc529919e8d2f1a5c18541eb83d61f746df81531b112a2e78d8dbb02b240624b3c967233d2a1e1c895c894fb033caf549258cde2a62425c84b121a05544924a79807601c22d1c5a30b52185a535c2671555299e30091da94cb18dc31e86a29247248c8a84a5fa09e3d8c0ac8df4946b37a47aa815920890dee1bd805a92af025442dc3cb10b5246e48d8957124911ee23d96a6945b168c2d483912d3524ae0eb81e1223d24164958f1e8d9b22ec26144978d9a125a21bc06b00c610da223cd87088e373220fc41f1209125e5a4849716c10d961b28ed31fea05f4830436586ca39cc0bf8e5a925738ac0c08f0086070c0c81290bb02fe3f02434c86912563fcc0be8ed0925705fc0c08e58924743ec1088df485530aa485d82a9204a060474348699ce2417c0c18fa690a305ec0c090268e67248cbbf472590d20424489469584ba5302323c69b0d2a191a366c493091a2d4a326d0291d1a0604860441f883e05d40b88ff0883f41740bc8fa48607512439942a98552) (ReplayFast.packedGroup 6 0x2cca0e2c8c70759037625e824b05fe50b496b807b056e0b2c06e954926421a04a63823b29c2588c0c48d6d039a1bca06ec24b05fa0bfca1692d72c8201ec15b82b905760b2c10380432c46031c3ac89c52aaa589c03e83fb07ea1acc11d861d0f06067412285b50a6e151c0e28557023201ec25f814d09e2235c0128649061e0c7c19080dd034a1b0431e826517f2598454c40dd9542310c0d2900f1f2647848ec80dd05122ed42358702840f01ec12582ff0596062429d84c1097e50b496b807b056e0ae433094790d8608ec30e82070a8a330436c46c3a85a4b5c46389ac8c7b14cc0b28f8908d63bfa223c21b21d205ec0c18995120d086e38e8be51325021689c892f1ff101ee03d844704362fbc0428c831559086e03d91fd010a0bec17882ff17de111c166810101fe06b403480630c7a098c3f4888712fa3114b8084bb0d865ad463e8689013255fc10d82d88fd3137c129463d8032018c17f82f104ba029416c4447ab3201ea106ced50aa242fa03dc085088e01ec0698837041a53ec17c87aa888f021403d82ff168e083604294cf04190e968cf919d09fa4662106c4bd010a01ec17f8c3c80f701ec529807b017f12f44b3407b810a0b3405f94cf25a25a5c03d8446817f30742254085810a02fc6329577017e0214106886d29f60254931801927e618f463483a5108518f61c8863c8e6301ac03682a48dfb489436242afa1823dec0a99064841b02fc04281b990da4902070d577089502fe042930d010a55dc225808524de12f405f82fd187902fe042926f1839021615780e1037202fc27992d729c2021427a95f32992007400d807b069a0834182863d859a111e26f92252785083696b899b285a0bcc174963f0b0e1cc2070c0e1098a02fc27a82af25ae06e44cd84f329c250b4042820d2642161cad1891b10322cea106c2af010a0bccad18b4681c302fc27a82af25ae06e44cd84f329c250b404280e1060a4c8416685872b46083448d86df24a620642d494bf2c4a21a2106c6330c7a45d436240e1817e13cc15792d709ea0f9c1a681b91336538404282f32b46503c5e4891b01c106e615792d7285a02fc2f581b9019a319c04a41b9817e0abc04284f5041a06e418287e9255632343c841b9817e021415792d7041a17ac17981b918221e041fe926d09c506e6a1692ab026e06e4223420d89ea083418291250fd218f495592290f21083617986db2e7620ac09b820d25561cea157c30b061a0abc64680bf061a1b7427a82af0dfa52d404284f3059a025404986c300c6577c08a87f090330ac4a4f8bc28dfb021405f84f506160ba4225851b887247f448b4439815a59f405542af810a4c0437e80bf09ea13cc18582cf0dba0ba436d897d296a0abc5168063022a245a157d301133e130c10684ad0c6e146c0f9878d278610e44578083055e26da3bbcc6b20e62ffc86b46fd817e0c3437e856b05991bf605f830d0fd20c2c36d82e90bd6021427a84f306fa1bf425d8777078255ba37ed301133e1bf23f4c5eb0f020b323bbc60f08965a3c3bb806902011dde1be834d110216cc47895068dfb245410683910e761e44080420da602130c31b847c810b08340429641064b12f4b0f8c3c8477161430e4085817e13ccb5684f5041a4b5cb139641285a12f426082f3264202142c3961f25ae266ca70823b12c60ac41928bc309260692042d42d05e61bf42249321039e330496b94e10bd602140c486f384ee2e0440c91b31dd2060c805420d861a112425e84c1017e092c03b830b0dba0ba41668093041a31c44d34589ab3225221eac0fb129102162e58c710109092eacc8c1c81c30ac45c2868911fd02fe2c483d501c2092c96b942d017e2fd425d84b90de62d1c06688370f0653ec3988ce70b0e1b642a08ffd29ee5322398cc550e611bce5fa94e9168d16261ea80e1049602fc3bb82cd0b121bcca6445898a764b5ca1688a3098a2dac59d85890fd11b6620e86d909f1228e5e485890fd20692425c0cd106e53ec3d547e992360ac43448e2520f205647ca4777a5ae50b4463899b07e21f8a1eac24b2c3e0f52398d71905610fbe1f7899a87ab12f405f8c3d049650b422480bf07aa06d425e96ad25ae0b344c783310a760a540d289b70aea1b0627e89ec8a7757a43c143d5897a1304b5680e104964b5c05f933d187a08ee49c82cc834b479c71081651f21038612583d501c2069411d94c90b9a1cc418243b59c7a08847a2423b819a20dca7d87e2834b033496b83b518f60f3c20a809481c30f5412592d7285a228c2e580e12e76489c97d8305097618cc31a81a515c21e020d2d42d25ae4aac06a8791183e17b41f594f10b0a155411d81a5038d111e22387e881c3228c2e583d504964b5c17987770a761cec1fe92e709f20f3ca5f86c101c204c442540e1a5ce03823bbc8a307aa092c96b942d118e4aac3bb84df266e1eaa3bbc3e72e2218dc3bb84c3072a1e4247ec9411b0e057478448a3859a0f5405f8b46905706245b7443f8f224aaa1eac24b2c3e0f5425e80bf18790f56b56824b25ae50b417982cd0b960ccc1ea8ae10c350f5626084bd07aa4b5ca1688c72c4603545ce95cb09e2210c4d684cf09962cf424b87f314dd0eb60c489ac8497092c41584bd017e2522125c82b097a5ab421f84f1075a004c92096832cf2019c12580c1059a))) (q (ReplayFast.packedGroup 6 0x59041b483210b4e16bc2d0861b05ee3494124827b0c4a342a343c5af0c860bf417b82c08d0716b4320972a8cc313d41a6464f8132020c68d45878026161a326c539129518f60148db48c33016402b88808ba326ac664816318ad161e02a80fc8af3061c69b4575897a2a82193c74d064d151e70591070422455a2a2d4c70f5511de2f585cd07ea481c04044618e764b621fac3f50bda0fc4736861a88bb46c428191b6879700fc01d84771d52140c75543c18c1633ca144c92d0512312a1dcc2dd05ae29821b6c367175108ee3df8c10825304a411d42af8032045a117c4bd089504e670f864f20e5000609c80011a5d08661b483212cf25a0c47b4001827200042d7864300f6086416482ef17de14ac0db967e84330adca67961f08ba490209cc07b0002095c09c80390d1e086431c93b506d90866b5082c70b56082c7fe885b2be625da09cc039059601ea01cc00117de04e412b807b25ba00e400094fb055e0f041dc8a53285a033441b819d0432236cb5a822e8773000409c825700f60ee4067898305f2294a1dcc03900020abc1e583c10272095c60886830c3a17a452992d7285a16121c6c92b08c10db6a6480952d2e25da157c4e3007108be0038c530ea904e61178039000201ec17382af13860ec41b683b907965be42a3845f02720c2a157c25700f608bc173800129f60e3403d8001045e0b9c12b85450a8e00e49908c7b055e0c2c39893f10af2001a157c07b000208bc17382570a8a151ca5994fb25a2293c00c810f05b108be000825729f608bc157838d819a20dc3d542af845e00045f78257000253ec15782b38c9a05ec0ba8e74845f01ec000822f05e60ad4178857517de00e400083c104ae01ec003857904ae0004a7d891700720f2c1e083c707360acc1c684f9022a322c03580690b0d15d601c822f00020f2c1e083c70736095ca7d821d17de0acc1c6c465122e065435384850ecd08be000825729f6532404a809300c600640878916807300e412b807b045e15d401c8257000201ec1e2838d0ba2033c7fe91f48ba3095c01c800117ea270cabb830c8aeb000412b803900f656ac441403980f600e41738257000252cc2a285470aea4b4417f8a4f003203f40fa457580f6000401c82e704ae53ec2ba80cd106e06240834575861621b4931801927d607d22a3c5eb0b9a267cb46861a8a8b532404a969708bb21b4185403980f6000412b8b05078a2dc401c838d0d9a0bcc20ecbef03e90f163d984f884af0004b0f82568567026404193232c722a345268bd2850f533c1844257800253ec12b86c727f61c2a12bc07b056e01c6acc80be80030004321807100f616bc16382c905e6085e6368ce502aa33320e2c1c505120a1c6cb8f9902aa3ec20e2c1c50516376c84981552069000610b95a3000201c45564001842e47f403f807100f6000417382d905ce52cc21c85f707e20fe436f863f0592203443686fe800301ec8fe807112fa001c493807123fa06b4b8092f3122e01ec16582cf05ca0bbc1788439188a1aac1ec83f107f2078437d892904962af412b81951f8e433c49b80008497006c00f948f014908be17394a6842f085c159421981a6098a10bc07b049650b403882f31faa06d417f807f042e086410282c904e2505c4e789d102b226fa10cc2fd00e201ec5b5942d05e63f540da82ff04324b5c1178575000e1074a0b83c504e2524220ec7890f56273c4e880c7297e0fc41fc8159126a1e0c1ec8fad20ea285483543c5918e531c2438485123655842c3422f80f60b2c0c440ad878a1742040c5b30d66020203fc07f0bd601c403d954905ce18fc33f94a70592169405692d7285a0bfc2c28618815b01ec03f807129660b9caa4863f0592169410580ad049647f416c40ad815a08bc39480a484af0264343845d0d7220248fd86d505362ac203fc2572b4601fc159c071168d095e038807f155908ee08f812d1f81087696584f8838b3ee46cc81551f4103864b9904680ff01c403d82b31faa038496b942d05fe0bf40da841d0a8a1e2c5b582190f56010c06395d30f060874a5f9721075e13e42f78205048a01fc30e88bb038908760218071042e01ec7ea85fd07e20fe46088c2504760b24061863f2efa08743668257098a1cbc59d884906ce1bd48024545826e03f495582710a891076463813118225b8408741c5abce1072070c07101c207122a2cc1105910716159830b04ba01c403d82cb038a151487c822e8a8b112c1d6d1fd0e150ace03d82cb00e20b9417982f1038a092c8fe82b30872245a159c86f09c5099615982651cfa05f47da426582e605c4726424b80e2112a0e2c97d00e3071403886430b5e01ec16082cb097a092c0c48d5a84975664103d5731909071625e807b056e0696620887a80e312f403840dd81aa49a2038c07118821f74038c4bd04960bfc03d82b700e2589c1fd9555057609140d983d9018e1e0c4e287592c460bf4b2082cb1542310c0d282190312388c80791e123b202f450a407181ba092c17e82ff285a4b5cb20807b056e0b2c03893210b0e0714103818911d60ac462181a50d1247aa103d2d709ea266a0e2d2d709e65382038c24b05fa0bfca1692d72c8201ec15b82cb1542310c29d81a5038a062409684811f26388c8b18eed23c200ac39c81e104460d9c977807117c21e8c1ec84051912) (q (ReplayFast.packedGroup 6 0x1584142853c8433175c36b87de842f4b9401780c90935081e15b870a83e318a411b841e83db1b3c4d741d98432245a0d3c1d909ce12f40d341d583aa112a0ecc1d9045d07a631c8a9c83b3139425e81d5a976245c0e3c1152d7a045a0d4c2cf056506860f481c6827f1c6c0d4412b8a320fba092c12d0249027e26f898e80eb06840f6404b816e215a01bc35d0bfd00d643c8908805f04fc1b08035005e31c40c44035806a00bc09f8369064223dc28f8425049900d61b0802f06d2169c2d080370a3e00d430b8583055900de09f802f0b5a4c0483695f50a3207c461e4035806e149c2bf802f0a3e0dfc1fe402f806e0da419085270a5600d402b80470092186401793cd19c6261c0da8cd8805f00d42c3803500aa0164017813f006e12dc1d482c104f613fc48c4035806a04fc1b4832111ee23d4068831c806b00bc1b08035006e149c32784cf009500d61b08035005e00dc25695e9287e01d4671809f1a9a13c4aa1409f806e0da41d18501136d01d601b97368097132c2bc4035827e00bc01b8527006a20fc3274035806a04fc3f54035827e00bc01b83690642149c294857f006a0e6c47b84230a1a2b04bbd8a55069e20fc09581d50132020c5e68b8f1a8e0c4422c833f00ea0cac66f4035827e00bc638883f145e0d82017c207013e145401b86190092011427d813f06d218d465583a9005e10942ce8249196600d426983292e22266201ac013002200dc46889330ab62482017c3a9006e18640248047008a0da431d85a708be076401782171aba114469f8874805f00d40258369005e354c65a837b1a850ea665580370c3201240238045027e149c6ac8d031a822eb4326409f840e04fc1b4832111ee0d8404f85af2b560ea22d7c0370a4e237c469855b119916760248045006e186465582491966011c29388df11a615e42478d3e813f010c024809f027e0da419088f7006e18646a68c7f074633b445e4207827e31c410342ad806e1674bab4207840e1454156459d806e149c3918b7511222dea103c2ad027e0da419088f7006e4c0427288e12aba081a2bcc0370a4e566a126c36906c215e401b824c86c304fc6ad42ad827e0ab42d7813f0a421094216813f2602081ea628206855b0ab41b0813f0b3a49bc98045afab324c022cec13f006e149c2bf8d5b2b1616721b0c13f0b5a168429483612d551676b868b8909aa2fb222fccab006e186402480450a4e253c4c689a5112232ca09fc13f006e0002209c2c9059907560ea8cf703c233e2163c3f12bdd04fe288850f027d0ab601b836906424ff4126d757042f00dc2938ae9042d04fe26e8513027d07c617e82ff03e1086611b8926827f04fc6974217806e149c57b413f897a085c01b85a70b5e04fcabb81f11512033c6478c2f00d601a41fe845f05e209320f8c0370b4e1684293861b0afe33ea09fc59d097a16bc32182c7073604fc10c84fb006e0da419085a70b42149c30d857f19de0ac4ac581f12ad20764156803f131633f468242ad806e149c2d385a10c3615fc67782ad06d200bc02787870826353a2cec0370b4e168429396972976186c25e84e50afe33bc158958b2a6e1fc22c1c3a31a9d15e62288d5686f711442ff42c185820da21b0d26b260100262518008858f0b3417882c883ab075c0ea8d088583114422b8c94855b01d466e80c319a509261b488c512260ca44a2412b8256348466f421986d20d841b18d48827f56ec6b3403784920ab401b813f25560ab401b813f0492520412482ad006e275c10c85a70b42186c01b82ad049218ec2d786430a4e14ac31a81b7285a1e0ca23891d018e1a8c17b82030582599c4914219855a00dc124800906f6169c01b85a105fe186c01b82ad049218ec2938635285a0bf4a2386a2806f0ab40d68219058e31ec2bc82ad049200dc00480bf152100de853863b0c6a00dc35182ad04920da4190858300ee12f491f88228b072a44a7d88670c76169c2c184f8806f00dc2bcc1ad055900de85382ad2b020924320857908fe00243f28a91006e12f44814037855a0dfc31d85a70b4218d4ad594bb006e186cb3194c50122006494387f08af30ab412483690642169c2d08527066e511c30d857911ee59e498045798c76169cb4b86e909f212f436f82f115210ab6b6a95770c7618d435282ad0af2019c02980d511ce4e822bcc2490c7618d484f86a4855b0ab410cc20704324c02156c2ad18f60b1a156c4bd152255fc31a863b0d4a1a8412485af0c860ab427982ef059215e2156ca91117218ec2d382ad0b070bbc36f42ad8a4e14a4afd824909f253ec04f412b825a04ac66a427b9aa2337a124c249055a09ea163c4bd11710ab62c1836906420b1c287851511ee56ac15642c78b3a16bc2c18643058e18d431d86a505de0b222cec2490b3a01dcad986350c761a842d385a1299e186cb3192408b0718d4312863b0a1e1a94abb86350c4a18ec28786a50ba2092454882fb0ba20924548863b0c6a189428786a10a22160c2d385a10c360b34b318717012918962e882490ee517462c184bd0431167631d85a70a4e18d435085210d4a0df4560859d2a4e4fba2c1c24904f709ec2e8850f117218d431d85828ba3174462c8ce102ba32e213dc249097a081c31d86352aba49bc35242498a2e18d431d86a50d0e144c28c82fd0d06139c27496270602) (ReplayFast.packedGroup 6 0x5a4c13e963104660dc425280230cc101ee17a82f105d20b9c17c80d700f6131c14b84f309ea0a1214bc23309e6007c08b84f508920762142c67f0bd645dc2aa82970ae60d340f8c8bf078101ee274853724be0bc417482e700f62ca44ff407b89e614dc92f82f505e20ba417382f903e2070c2f0909b225207f403d8727252e14fc3449145286a26d47eb858b0a6107c64fb89f5092612b431440d789e60b9c0f882f905d20bc417a828524be233c274920d149e045406b858b2b722ab206bc4c709da035c25944ed936a24dc4a881c313fe27dc4fe89f50a0208ba259c4c7096613b42778515000a159c26389ff16122bb40e1809d1d4d159e2b3859b0d124d32259d2690ace26d42cd853912a50a1617c82e705d20bc417a85f10cfe0a14259952f22ee08cc00f852d0892245a259c2e9119e58b20f8c6db03e1020e041809883e307c436e91fd071308ac27992c084570bc417c890918e61684b4b41f185e20ba417382f903e22cc42e184f3096600020f8c2f905ce0ba4178822b071213cc259859309ea22bc21781f1097a12b43c68083810601d2259c4ef034e4ac44678a4f09664d742904389965a13cc274805f16162c5c08493a684570be417382e905e20bd411584c70be20a141c485c309e613d4585977515dd170eb9d81a700010e264ff89f9246e06c414d907f12aa3f2a142d2e5019202941fc801b2ac108ae17882e905ce0be429b8675045628044ff89f90ab60a144fe857f0b36162c97284f709de27d402f89f709265c02142c9f92e76069c2e189f303620a6cbb386908457070c29b925f05d20be412782cf050a025c2c592e50456155c1fc909b071214c60b89036882b213c4bd883887c3011417c82f10086257203dc307061a0b3c9be407587c22f5403d8af3285200e61f08bd500f62bcc03a8bcf050200e203ac07514462f4cb2b8bca842b0b7410a43e585965cea1f0c64117a6193c03d8af307c222ac5e9807514460b8c2f2963907ca08c45c78a8d00ea288c0fe87fd035e14c21f2c0990cca2722118c415075217341c8954b04622134278880a87c301d451182e30bca0f843208bd3145e13c45e08c1910361b949e88bca87c32d2c03a8a230bca2e3c04e838307ca2f3c20183e10efa52921f2cb4b171e0e0c03a8a23013a0b8c2f286af2c7219345e9866b103e1df41f283390d062f3429292008d0709f4000466b80ea288c171942b258e19945e687c9013119365a5838300ea288c2f296172c761cb4408880901321df48fd83e5258e0ce413e8bcc80eb191c5ea864d17a619ac5a5963b101247ec03a8b8f28c62a3203ac64d17a619ac5a5963b101247ec51784e30c8e2f5403d8af30bf613c45e0971d179e0b9444b94bb179601d46ea466b8c9a2f4c3238bd500f62bcc102853d0c9f2f3ca8a880923f64b3c546464d80f62bcc165864717aa01ec5798a8d05c2003c9648099179618e414d84b525f62f3a323d259000114c624c8bcc80f714c45e9807b054e1da2298c64700f62f5416d82690cae14c2323d63700f758e403d800f24b22f4c511880500f6496416b8a2280f70a9c03d40ef969229c43238b61053603bc59c854716ca518c40e87350f8d191e196800f16c503be27380ee865b0cb45b2854789d203ba203c1a70a410cb6538832d15a60d2432a8b48865b0cb45af8407049e097450480ef14e207f42a384e71671151e170927d28c5101e2038a090bca2d6c32985c714e20b84b1e4407865a2d7c203859f14e20b84172889700ea52ec2a34407865a2d7c2038a0908bf225c97383e908bd101e53880ef065a2d7c9b98b390bc6171c0fe81af0ffa2d740dd90312c322d82196ca7105c20cb45a440ef96b219043e08b63289e20248fd92390c862b4c0778b65290e29c2077c64100722d6432087c116c6496414084f514122d7c20380ee8c8709a40ff94b68c83003c00042df85be19c4b83463b85b62c52270c5cb09c2549c25b88288c6b232c444861a8c6714943398a8b0ff508b63e687450dda05f411645118b96494c97386330a225c421a5c2010ce6070c5e843278b9609744e382e925ce0d2c1934629821240343f984f52582044486d90750c4b05cc77546198f2a11d22b2c1b10ac917fe325953a85270c1c2c5830c84531874afb830c83db07b414982288b3319ac2cc40ef8bb603ba28dc51b0d491756561830c8ba309a407c95a08b670adc2a7444f8ce6113a0f7c2e303dd16be9fd83f593760c32017c02f07e90f0601783c080ff00bc03f4039805e00e210ec02f043911de0178476810300bc04045ad805e5b722d3c02f2dd11686017885a826700bc099459d805e4f522c1c02f12ad0f2601783c88af300bc323453d805e48c21e1c02f078508c601782308a5700bc99c4529805e51e2293c02f0fd9146e017868c8a1b00bc35944ff805e2c921d7c02f075d12de017968c893700bcb79447d805e11f222fc02f25b50ff60178e3887df00bc9364241805e09021d4c02f25a90dee01795de86e700bca7b4369805e54021b0c02f105d0cae01785b2834f136c0d3431d86e64a4c3fd42c185ba50f2159c51b2dca0f1c22542ad897a40a2142c1c3136909ee2d285ab0c2d093608b81150032018c05341c7a976071a124c2db071508de960870a838f071c16c412f84ce04ba117c64b28e2203c3dd86ad0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc0248043008a0a5c4d691b723623fe48d684d709b2012a13bc203038a0a942a0818f0086011441e87ab028a588441641c5838a080c2a08859042a011c021851305ae09dc17f8b7c85af071403f84d7127d0a962728215908e080e11984bd042a0a94273807f09ae23b415284e709ca080c212854c840701fc26c8203065a22f433785e30da2206c372807f09b23a6446642a580fe0a942688470854b08cc123c4bd042b010c02281bc840708cc0e2807f00a60044101898109a2085404888e9032a12f40468dc8842b0714613890f00fe080c4c084d10466004c008804302a20e440ca84ff10b2027425e8e8884070154029805700b2080c2e6842509b657acb6b4203838a010c119807f11d213640228203097a241a101c1c50466004c008815100fe23a426c8043008a0adc25e9690838b01540298043008a13a40ce891709d20154029819d00024e44009801102a20adc25e92630b0e201a0d7c5eb065501fe0298011038a06bc00783e524c6137403f41af8086071444b8855008e01140d78bb92a920b9c2c5888b0d0208544ac41af93b2010c0e2889710aa0b8c2f28049008e00540d785530c5e155c4cc89591832207c9aa9488835f222c029801124c6215402a8047008601144d8858b035e242c61388e5011a35a46cb81771b6e139c0ce41c5838a003c10141c5838a080e029801124c622dc02a801301fa0b340a8834311fa052c0ce851320a50716101805700aa0a94009801102a203f40298047002a010c0229263036a091c0e2882d05ae15ac3a182d905fe11ea0e2c0530022498c123805700aa0a94009815101fa011c02180450ad61f6c0e282ff05a611ec20a41c5808e01140e288c28ad7014c008926300ae004c0a8805501fa016463982ed177216142b5424780ae015415280130022054407e8043008a20c442e88b305ba0a6c2258a3505e61c62101c05500a6004c008805704ba17bc9318151040622dc42e8781001e22cc07e82a50536112c4648bc88407080c12389d91126003c4e9897b127d091e02482470d0a003c13e85932d4626c2123c0010086097402385ef048e16c42d28013002205442d084dd0df9170e7eb913f08d645122d0c88b13d222da2cdc049008a1b222c5c58b10a9164e442800f1115162e4d881c3111515ce20291e28acf010c14b8049008a5c9c802454d808601249088297008a25440bb83db2009150602380432e5d08ce0218232840717ac5dc804300ae0974174820281b715e406d40ed81da20ec0a84531a71e0b5c3bc921d277d14be1a994e50d4114ae27d80008a0326cc29044ef8d961edc3b144ed8bf62052270c5e909c1117622e90c089d7430443b90648967031c62844a98b4e14aa251c4f300bd11c626b807487c349640414311840a14f217ac23109f10a5e17a82971d8a011476682ef0e150bd614b8ec505fa3b3214bc01500ae0a5c0da8ea0852f0154009854c84af0bd485283111fba095c821817f22ae0bcc8a9425785ea429425e9163052e0624007825687830064aea43b78a820fdca7243898c6e48a21b8c3f1075d0c460988297033a454c17991572c56410c06381811d7d0a5e1888fdd052e0c648b1815b20860e241b843198a26069a188c3710a2614641c491630a2e45841e08f5307c20c448ad915f20860c6425180ef08e20edc83644a387360e9c4b58de68623457c090904302063ccc188875522ba582c23843e1a0860f84238c15d1bcd0f86235915d0206582c3aa43d380da07441a6830f095d0f061c4904302b6458a1c4d6411ea6144c8b181652c3e379a1b8c2f521490c6618c82f5214a5904081875509d631dcb904319a3fa3f7217ac18f06321d043a894fb1bce058c17a4319831e47f461684bd11310bd625e9162852f47f47a942938c2a1482142c105056e5a42114cbf1258e2f8a0f8d68f069d077e2e685ed096e21ba067c4db0b9a1094067966f2db2148406681f103321d2a067d6d903e210942e684a309560e44b3784db06321d2caac84c306d2033c0ef82288467011448b40d78cf2035c89241f183e21c6c3af84250b46136c1e9805500ae016453e41f18ebe109426d85210952168c1e985cd079a0ccc00e92d083b3218c26141cb8cfe15520d8c1090b31035e17a82f105d20be427981b10396051414980d6839713d40ec41b189e6045c08a801900c6029485a967301af415c960895c80f713a4000403985e20ba4173803909d201ec3208a6880f7276c12781fd00f613145319655289d01ee2748a61233e132452e403985ea0bc417482e705f201ec00780d7149e00e427781a725ca072c25181b1022a2c1c4fe8a3f15d5072e2ea8520807313d497281cb09e600e20e5c9fd2dd62baa01cc679049e00e20d8c4a300bd00e602f86a50d5219242ab81b10aae093c57e89f30072176c95484c50f1a13d448f41b1839627d45858b010bb606c20e5c677021210f40f88b17161e1ab42dc82670a46072c43287d7101e1e549aa852f280611c20f8d4390f321e543e786e523e2280458f85db11b906c626492a881af0f8403d923705ce0be417482f105ea035c263925f04be098411986a90af60a148fe81b109ee305491d81f1069d0a16130807b07c20bd435488e30cf21a9417c938d0bd60e22119c4a5286a06c67e681b1114e2c0c0848fd081af097c13085eb0ae2) (ReplayFast.packedGroup 6 0x33c10a89f5034e27bc21e84d30062106c2038349044e27e2018c9f304fa27f427289f5087a00c4501975f13b61134176848b027d09f60078a010062280ca8a880923f64b3c4ed413f842a04fc203425193fe27dc4ed89f30062280c0078a0100732c44a43403184a227f44fc827d0dba13a44fb84f513e213cc01c89f313b627d44fd943913de1e6401895e1262616da128c4f309d227dc27a825113e109f627a89f109d227dc9c889fd09e609464fa800f1402317c4f94247a3e21324a0a406ba3fa06b408080ff091201ac9f0422f887a1494339825080bb017497b8bbc83ab1e5c2c8402784fa2d5c01381c989e6151a013c02703aa2d542dc81c9140e29bc16e822f100a2b42117c27d16ae009c0e48a0708ca0a5c03a81d516aa0c9c59b85f714de0b9c1239321169e599c1178b52864f17f41ec809d080a10bc16f429784fa0a5a16fcee7297e04449ef865a83ab09f45ab82f904fa2d5c2328a6f0392003c013805f092e18a20e4c1d503922d220eac27d27622d5a0e4c27d16ae0ba423282df03922b44537810905a63fe48fe94c72582075216fc2df04fa13d45ab42df84fa2d5c16f82f989d201d216fc027166e09f45ab925916a62d54325846509f6125c123971a84fb29bc13e8b53004e0a6c17084b5169909f6007827d16a9091eb0e8b54804f03b40078b5316a2009c5a7824716ae07245688a6f05360b7c3188a0685bf1444193424794de03b40078b5316a2172c0138b4f13d20b84133829b15a2117c5a687f7140d084e27280ee81db084c14b8a6f01da2d4c5aa8027169e177417082f881db2d441098027169e08540d3824715a20a045ab8a6f0bba492c40f931305be281c172813f01d90b7e5a884e51692009c5a7853f0a6a155c59b841b0691091e1098247052f13a45ab424794de009cb518b4e8427084c5aa824716a20a045ab827d94de205ca43424795a2084c5aa8027169e091c5a4863b16ae496427a8a6f140e04bc59b424780ea2d5427991f916ad084e0138b4f16aa2d4c10984f316ae4c1440d86e51399084e03a8b5316a22d24256849704262d5c53781090fe6403486d8117022a54dc960801900c62e9483a80a50c49084e3258027169e4c140fec81b01531b9435b402796a2009c05484e500e902a60548b5703fa281c1098b4c83fb091c0fe8b530ca216d42e58b552cc229ba123c45f1655084e0548b5709f64bd440f935504264bd440d86e5010e2d52109c0270b960d1c2ab9488815313cc013c02716ae19fc5a481fd16a629bc8929549059e2b4408485992e661cf2013c02716aa07f45a98b4d242e203c39a80a914dd009e5a481fd0bd2172c00080270332084c3c08617049e2d342ab83190c4e0f94568421388362cdc2f1931d15a2069c1f24027804e17a41238065052d009e2f4842b004d07f63e48b55169a07f41098ad083fb07f41408b5683fb0cb456887c916aa09f4818857114de2d342df8653037607f416f8a0704ba2a5c44b41fd94de08540d38343140e07f41a4841b0ffa2cda1a4c2150c3a1484130825f00a50d0e172825d027e1872196c7c916aa2d34329834914dd0be632886651aa90b5e16482c305fe304215fc26103890a9609a820281db0974973861d0efe23ea008c01101d90a5e00886348477004411d427780220e7213ac0110949091e00884668467004436640c180220302078c01101e1023e008808e8443004420c413f802204fa10ac0110e35081e008871e8407004442f41f98022580a0e2c01111c506d6008861e82a3004415f40fd8022232a048c0112bb501fe00888ba80df004445a4059802222c202bc0111159015600888a080a7004444f404b8022223a024c0111111011600888828087004443e40258022009201bc01100dd005e0088622802b40347e385032011004e268868a80230154029805700b257ac02a8053002a06740098043008a004416c84bd01fa00da008c017002a014c0088055033a12f4023c2b70fb9004602a8053002a0674009801100860114023401780aa014c00a819d0465005600a80130022010c0228017008f054448b4017802e143c00a8043008a011c48b955d12cd011e00a8043008a081c02340378026004448a803702a1005e00b80150092004c0088043008a245ca0382970e1605440bb82b71fd9005e00a8043008a245c00a8017048d011e00a8232802f005c272895909ae244a01bc043008a245440382b7088d005e2628017006e005402a805300ae01642c395eb122900de00a803700a6004c0088043008a054427284e711de253c0238091118a100c27782b71181011e00980110f1e054200bc4c5006e014c00b805909ce10cc02385cf0666109a023c03700a6016421983892821005628c85130a2e13942738015008e166c02584d711da1c942b3404b9216222c0848566808f161c0298011002e01641999263013e012402180450b360a5429989ed117a059413a40158b0e005402b8913036a48544a24037842a080c02480470086011402582f705f2145c2898519052e095c1c680b5006e47848f3914723b2403c8c183db0fe900de025820305f2011c17b838d04ae010c02482150a321cec96c86ef0a2e13ec03f84d71072010c14b80b50092011c022809d03f20884413913f006e4512025c277042a080c28c85130a2e0714171821509f6)) (q (ReplayFast.packedGroup 6 0x46740728f6f2df6114c22a919f077615ba066c0b91d9a01c48ce80bf1fda03947b7817d20ae03342298130819b02e405f8071233a3fb41f5919508d60f640728f6f019a257406a815309f6046c01e80f7017646441a087650f3a0556113849c81ef00ac11394a0819b01c48ce835d07d6465205dc375019902e60a980710172465405d83a5097a415ca7d81551bfd03360e880f7027a00da05dc071233a02fc7f684fb01ca0fc4a5a83711bfe0dd41be96fb017502e60a98071017e3fb406690b52746588c05c415581ca05647b7415380e2467407280bf1fda054c235919502e60554066c0e51ede582c3ac80cc82e702fc0b88ecd1fda03940be832520ad05c605f895c82a702fc7f6817302e23b344ae818302a505c6072817129f6031c61e8513213d05ce0708071233a02fc7f680e51ede046c015803d01ee1bdca6884532ece0c648cf40e180e24674072836706c60dac070919923224684aff83bd077630f20a9c2f7231501c60388517017e054c4ae817181ca0556a7d806082a702fc7f687830a76031c0078ecd031205f4090919e826312f48cf40e580e202fc7f6813120ae0394063817d1d99039607287a100e103960728dff233e04c40ae905681cb04c403889c312d653cc0728b1a827314749554131ac8201c6038812da0ae42d405f81711fd902e60b89056816702e40598dfe819b24ec82b40bf819a58ac05f40cd817e47f47b7905717ea24ec066883481ef45a40ee80f721fd048625e9056822f0064b0440bfa3fa02fc52940bb824211ac8c891a106be00a401e80bb22a604b4197854b0eb61d5c3b28345068214dc29c856307b244bc08b804e825b00f48d0919108d6048405d915309160d7c014812d0eca1e7424e97190ad21b8c05c8301216904b605d915306be00a41a283410a6e14e42ad855f07b244bca508117ab8e02c476640bb86be00a405d81e30de21b8ca50875d0eca0cbc2ad8344816702cca7d8ecc81ef45a40eb81b3225d03861ae8363232a0c548c840c3898616a41ca966709f102467b18161215d023e11a94c08077566400fc01f2b46030c01d8fa1003e4b5ca1680831e160244a7d80cd18ca07e48238869011e2f5c070905b08d62a641458279206a40b40f3819f111a555caf640e1819a53ec04792d7285a07e46328bd70d52142c1db858309850246061803b1f423c2c08d802b007a007c96b80830d0a36ac0b2904f20c20bf417f90472076078405d8091018e1e0c82f86a901c2416c07b903505161d1c1b3836320ba41641dd83ec81ef579c2a4802307f20d3a070c11b005600f41ae8d0c81231eac01dc01f25ae50b48fe94c70262067404880f6803f030c0418685203a064c0c880e123fa3c2c0f5805d005653ec734803b011e1a9c0e39537022a045c15483c700d2018c00f801920b2160c968845506c649ec81d8bab0941038680e819103261a1416c8fa129f636ac0f580292aee038409c812d06ae0dc40d6841f06ce0c0a09cc1dd03ae40b40d99034825b00f43a3810929a206b418140c3818604b40f591fd218205c40aa8d98823318fc2ce40c3825a020c06191fd298e04c40ce80f7818e03da061d2d70d0a1eac0638c51033a427c3c1811906e21b4c09c803d02e636246f58e0500560d9c52f82ff1bbe078406181530f7905ce01e802902b202f452f8f751eae0bfc1b38f4b268607840a9c10929a104e677c81591b3104b642594fb025a0b64047811517ce045a096d1fd13860b62047c08f05b211fc15480f7000204b4007813902ea05ec71481611ce601d42718455078e39aa09cc00f05b211fc154890500ea1154229885109c60f1c80f81811d0504b604790c1025a054c0b98e36825b023c02e800101ee0b6423f82a9090e3c2c096865f0a3504b603a84e308aa0f1c82c40f7811e112a069c0d305c20b7452140d393c60b8c558408fa85a4b5c0008685001e023c00482fd05fe06243d58485106e231c06680d30cb241044c289a1027224445e48bb5044606041ed81e1025a29e46d840d389e61194271839b115201d406980f7025a3c1c71981811ead034e05780d305aa5a9c0c0903d18c240fa069c0af0f12034c3958187093e0d7483381811db9061e01480af04fa061c1b6835d090625a213ed04902b23d6a0c3c7a50e921e8c0f0829f25de0b844bf40d386ce2de420687a3051a12045b581e110e5023e000800f25ae50b427980750312023c1b284e301a603340fc83c7130621a40c39535230d034e27980d3213e1e0c52f818703d20b0a069d42d09e6034c52f8187058a4b7447887d914860b844f1408f8002003c0c492d7285a13cc41b88c7019a034c5b784e3068e12ec047890107a2173452f8b670aba25b416d82e304f90d1e96b83330042505a196d5b908950c9e2eb85d9177d01560d38054864714740d341d589ea49645778b2d0bd600c41918adf019e2c5c27983ef161607ec57e85e70cf24494167848d087a07542ab85712a36131a0eac09d0bd65784976824f07fe512c419872703aa131a191c4f3163e13a45858aef162e27ec57e4297899e13a404142518c96124ca0d403184a213a42738a0313e227cc018829714021b846024297806209f44fa848f087a27e4191961113fa131c270924f13dd09f627282518062089e3428000806327fc0078a0104a227cc13e89fd09ca) (q (ReplayFast.packedGroup 6 0x186c04e80d518a2297407c8e3480b717ac02195e100b50316140800f0bfa03040ea9259006202e410a857101ee131c3e287cb0f9a17840e186e526361bb40628ad72e922b52062c281001e17f406081d524b200c405c821527220b3c2f5804310de173430d83ff031203149e88ae6818b027494740c1817208549c8818f059e17ac021800f0182035c070886f0b9a57849b58557031203b40a580c50ea61c5492885d1172103b6136820101d9038606b80c1017208549c882cf001e016c2ab857101c103b62f081c30a7e08b49a240e184da08040a5934516fe2da4b238b7281af030405c821527220b3c00780d714f629d453986530b7e052c5a0838680b702e410a939105ee010c30e86a901ea544427b805a81af02e410a939105ee063c16785eb0086003c43785cd0c3603543c186e7031219240a580d70ba22a5206bc14b070e0a0c2df8a82818303040e480c101ae09b405c821527220bcc17b818f059e17ac92c8043001e1734af0861b26d615f42bd9765118e052c0c482ab1fb21d4c386816b2a4608447e640d7a4b213cc4f040c1817208549c882cf0bd6496400780c113ba27ac4f289e30b9a0e4432985bf065607ec1348d32818302e423294c7042a4e44179800f0212052c0c48f9f097a3faa05cd259001e17f406084e909e6035c05c80ef01c2284c4ee8a0d1416194c29193db01d9038607080d7018213cc05c80ef026219e42749391059e003c08a8a7b14ea29dc5398673067e046c9e8880f0f2e48f4013411b817213a40608a73001e2d0208ac20126de046c084874f16fe2dcc31085bf07b90386060925909e602e4077813101ae13d45028a6d02362cfa05cc13101ae496427984f509d202e40908b9914322e8408d8a80817302e409880d724b213cc27a84e90182003c09581150aae01d46538bf901c2290408d8c1a822b04c409580b924b213cc27a84e901824e44021861d2c861e4408a96e302a6019c03a813d065253143b54153aade04f63c897250d520bbc0808060826b110c18f4131a4b213cc27a84e9018217ac02185712d9a40c430e836f069a10c401186b48257035c05c85c10a4604ac1c1925909e6003c0988a371496177c2c0931b063504c606b80b90b82148c095925909e6194c26686bd102220243b8877d24720eac0988581144104c606b92592622279a095c3830d6208049c785e70fa502e606b86b124b213cc2749391059e07fc2e48121154e2fcc51c93af021202e424c8c0c8243035c4e0939081af0a0492c84f30cf213d42749391059e003c2fe803103aa048406b85c514c62c3c5818ae7099a04249c7877b0ef218849ee40d781ae04861409259006213cc27a84e901824e44167804314b22b3c07781210ae203dc26387cb0f9a070c19f931b0dda58d2090ca5901de04240188acf013a1874b218791022a397a06bc281001e17f40ea84f309ea13a406b85570ae2329c263807515c6393c57840d78502003c2fe81d524b213cc27a84e901824e44021861d2c865b8c3c881152e4a1aa414c82ef024201d423480d68243134c1949691097a1daa07bc5570ae226e206bc4cd1081030602185eb0b9a186c21495e10af6005c14086930619010e06b804280a7010401f913e8087010c06080bb04c2097c07b805311b1010e07b80430176098412f805305e9046e16e834a8233032c163409181224622089cadb100d030e1fd80c2821b18e408c40dd818e1e82036c51901b90156033806d00a903a618280bb060d030e0648526818301c4060804304be003c17880c3054a577409a82bf022609ec0748412818704342f680bb05e21c2c178826104be02ec07b805300860974a0083fd0c22030a086c26104be02ec07b8053008613e2060c0bb04c2097c07b80530086097406086a905e2182c30a86110f1a043416884b7007643a2086c0bb01ee1aa430a878d0c22182c130825f00a6010c06082f104ba12dc069803b15b5014e02981a705261aa2021c04301ef0bec038404384be098413a825d01761aa4b18860b0c2203dc08683070d525d940f4841702360aec2d381ab0085046e3498306821b097c13082750d52182cb18850b0cfa02fc27880bb00d6112a07bc25f04c209d43548611038a182c07b810d06c2098412f82750d52071428580f70fca47f4305822a81ef097c13082750d520714b18857b017612140a184f103e103962e683cc81c3251c55740c394ca030a042c289010903360cb8efe817f3ff41e440bb85fe01c205cc6771e6902cea7d80b2816f04ecb2240b3914a02cc4be40b58cfa002435240b3818e3144273939f20d902c622481b680e301c405880b3216902c603880b91d9a02dc05880b5233237fc8a985190176223496b812a817718341e140b9a9f601c46ff80bd23320fc428c92d7075d01c6038815301760e9405c8ecd017e3fb40be8120817702e405f895d02a613ec0668131017646541b78071233a02fc7f680e51ede046c01e80d508620e6c0708465092249e41a69191061e0f4c2578037027a45a40f293872a464682070c15309f602ec8ca80dd01aa04c4038919d017e3fb40728f6f023600f407080f7213e45a40f081e522a618548d040bb819a02e40a984fb00e2467405f8fed01ca3dbc08d803d06ba11ac09880f702e2035405d9191087e0e6ca77875d0f3e0552098c3ff00e2) (ReplayFast.packedGroup 6 0x566415880bb0a323cbca91896280271904009800f02b22b72009c013001e023426e814b0c86521404c4013801e009c5bb80f9067900360548abb00262ad400681710172298c0aa8aa7015247e455d40a9815213cc54d40b982aa2a9c0548a9b00262ad454784c9092a204440488130efa47ec37584f315764bd405c89e5062229d205cc0a915364fdc05c40a982e62ae40b580a91576134433780c110fe2ada060c013156a05ac0b98ab901522aec01a84d10cde12c432b85dd150a2acc0609308815305cc55c8013156a016c55b864b0302155c0bb83ff02fa02a43d6418182e62ae42e3816b092619a426885fe82fb05ac0098ab500b62adc249817315721344282417780262ad402d8ab702e62ae40b592ed14ea09440be4173801e14ac0b5caa702ab004c55a800d02d5004e0aa8abb0946055455d801305d20b9c4f28a6302e6003c0bb417382aa2aec55b817302fb13d45414177957211e4b91417382aa2aec00982e913ca05cc55383d9080a02742798a9b05be124c9448eea802705cc5538155157617f49908ab300262adc2bf856123d2124c54d84f727622a0c4f2809d0ae64a24777401382e62a9c0aa8abb001e599c55c84790bee2a0c2028195002505ce0aa816b89d22aea0aac15514c609a40a5860482ab0554553816b02e3190455c416b832a175c2dc865709a20bac3458a9b080a02e20aac15510361b940b59515157105ae3c78a7502b313740464155ae3a139454d40b989e22a0a006c00d156e13940678a7507422ae40ac82cf05b60b8c53189e5042a048405c8342801b055455c84dd2e76139c54185e30cca003421a8a750f1e298a0aac1550c96139453a8a9b09b2139c9e28a8282b32a6c2738a832c9a206c372964b151d05560678ab70c96139c54181fd1809054e0e2861c829306a4275414387ae01ba09fd1fd03e904f62fe8436826313f4229807481fb05740ad8d9081cf146495540038486000c12240e385fa01c2024ca7f17262e545c38b96808749bc9f580e3058500d602181ad006a04c405d8948806b09847fe969724c60e4c2e681af006a0bc4a6781310176010c024805d04ba08cc0f640498276323a01ac0430262097c05d803502760124101837706fe168c07380e52d2d039e02180bb026200d4aae889c808704c412f8043017600042908613084a042c30680fd027a02ec01a891505f6050c07384c1095104f605d8043000204c429091fd04ba590c212810b2b32052444e4131808604ae18c80008243010c18540b18242023409582572b46009c61e82cb2dfe0234013813108ae36440ae8f130162084479e41319f020594706412bad2e02ec2c4897c82435324af985cf1525046e0909702822b479c7c8816502b63884b0f9074813f504431b82090b9e48a421383e701ee027c199406f852a009a008c4c5002215c40218117022a58c2008c011098a2184037811b09d22fc208dc4e7098a2184008806f17c613945e38b9504fe13141a4811b098a2184272801100de2f1c5f18673019e009c1ff841b172a0e0c19f85df09d2113c1ef85570ef61df43548797252e207c2458971045211cc1488a948237131408b406f819e01f2008c4c510c2033c2728215022e01bc2ab85710022148420d811b2a49045e10a84e505460a8408b80fd2bee101a090c453292d046e26b84d514f62d1418e8b7e822f0a8c07e834881b34e647f9407d89b2135c01340118022010c08a4011808612ac0e2842d0e7615c408084e5019e548428784e70a2e539409a81f5097e59e41b480d900fa004208ac5150c39027e2e780670842498c00e809f06f503deb5683912d55027e3e880e080ef02340138253013e252404680270b9e1b1431b92292d06023401385cf0d8a18dc9148077013e2e0c00084e501c22384931409f811a009c5c185cf0d8a18dc91481152c3e027a070c521000102361cd808d031e0384046818f129202340c7959912f903d63ee967917de2422070d67908390036165808d032a063c1cd800f01060f9c19a80e10a42042c07a91fd2b3203fc08b800c81eb063c4a440e1831e0e6c0d680ed0c0e038427295dd09ce14549e9876f043605dc44d83a30ec103b604a80e189ca2382006c18f020a055c006408d8736023416580452cf20692046c0ed001e0a5c04684d50f72038424580f50cca03dc13982db0aca2be207bc0f715ea5d645ec40f7acb20e2c57c40f595f609245ed40e181da03841cd94c909aa0f9c19a84cf01ea01d2070c0ed09aa0f9c267807507360384290408d801e03b41cd85cb07ca2b941f3833512de03b426a84cf00ea14642e580ed2b46003cb9d82f305fa02ec1f2839b15ca0a5c1f3833525ce18744ad952303da02346c482791b9d03b607690df01ee022457f41158a32000207bd0df2c8203b404480f7059630f207bd0df07365ab419a80ed0112190407ac519052903b61cd8a0f21bd0386085957b12dd035ea9096e30c3903565fd91c706b2475a062c2cd00e103061ff85710c3902e634f813e80b70a0402d8571001e49649c882cf0172063c17982150aae030406285fd03aa0e6ca6484d9011a138c6fd40c5818a136462d40c581aa03141d98aae81ab0ecc52040c5829609b40768c1b0a6213d45db40c18172016c14080c124b200c410a939105e617ac02180c514b221bc23b85cd14b6)))) (q (q (ReplayFast.packedGroup 6 0xd4c40580210d524fac0094031800a13cc33c86df0bee2c8c9c8932109d200c48dc80330aae055419f91d92ba20d541a98eed00461aa41129685228d00ce8f594e523b20cfc5d1803302cb4a5c3f08708806313a403a843d006219cc9c884e9181e29ac412403189d219e436f84f300ea00c42ab80050b56017c3508639097a0b241dc801e82ab2e8c2ac8b9e8063195400286790dbe17dc9c884e900622e8ca388811262600ce29f8a80806319543fd87c50dca4f44a388c0e800b19e436f85f716464c842748155000a071c51d8a190b7200c43fd87c50dca00cc35f8074806713cc0aa867909d2001459186df0b3e071c9908a3b0bee286401887fb0f8a1b9419f87cb26360e7c50585d30b724a5c3f0860307fe00cca7291ad0f3619cc35684c529c601d4ad4843d0caa18cc7718475051e250a019c1c723b628e4bb783f28063156451c400582aa19e45919321000a00cc018855902ca317c51240338412317c5134031880a113c10787fa800b19e459180050062055436f85f7264200cc50d40c3a2f646b2019c6730a4a07142dc8033087a285a002c15509e619e436f85f70b562c8c99080050452071420280c3097a09140d7400582aa19e436f85f7164613440028405142e0654123400582aa19e4279805f0dbe17dc2d485ab16464e4499084e9000a12f4061c2c9251a030a002d1e1086e001407586c8818709cca5f80c2835f476400291e082ab13cc33c86df0bee2c8c9c884e9147a06240aa8031000e012c9ef84d104f633044d641558cf22c8c36f85f7272228749908a4909d228f451481890d5a123432a8269045d047eb4f80e90086038c1438060819354dc1f140c3a5124f7c20f40bd80120bf496b942d2755023e4c88fb2810b0064052405192ca25fc02881f8808b18e418581e9016a09aa014c029008a0bec17880bb017a021411980c8810b030c2d28085124e0b2435381e900010216a7d808f2c4612f44ea89b3010a1e3455840c9829212f413d40bd800200a4022823301760bc40228029017a052c17d8121019206540f28c230b721aec404923926222ac2064c2ad21bd02f60d78b1909a2065486f84bd124e07d40a44029805205ca029d43b0daa0ac2014c0350002011417d82f101760324102868502aa065485690c105c200a400481e904ba0b2425e90de805313e411b83f907e20e14a7d90cf00a6435484d8dcb06b602f40eb80290f7a1d1c796811f2ace3f1a0aac24f042e0b840f680730cae171c2eb81f702a9085e860801f0076533c94e40c38186085a0fbc5b9001202d435486490aae15b49538c808193293c06440458c8e0bc40228edf04c202ec11b8695014a0abc493404580020bc499082fb03ee321c353925b0089098e38594dd029107de35481f7279e098a144c26b0a2e002429d426b8a2e09aa142c2f300e107c60c184d503e1096e07480e30611028612d80a109d900b6016863c81230bec0484027899e132c01340c9819205243ff870a8193293ca6080c9154a249a140c2f104ad09fe02b830a80bb0174b41811284fb4fecb7093f284f7437cb9a91b884eb042414d8fe4825f06940398189032e04bc0bb4237846e0522139c545029101de03b93df059109b633c807a83eb53ec55140f581ea53240fa40f581ea229203bc205240d004e0098074801f003c03b40c5801e0312024c00f0091097e0078326815b003c056425d801e2d0a129c00f08010946007893c8493003c5174245801e253211ac00f265508ce0078d38845b003c7f4422b801e5d0a114c00f2b29088e00795248437003c6094213801e30ea104c00f1495080e0078a3683ff003c5c441fb801e30820fcc00f12f107c60078bf083db003c55741e7801e306a0f2c00f1851078e00789ea83bb003c56641d5801e2b220e8c00f189d07260078ba6838f003c52041c5801e287a0e1c00f14ad06ce0078c0a835f003c59a41ab801e311a0d2c00f180d067e0078ac4833b003c6194197801e2eea0c4c00f14a1061e0078bbe8307003c5c64181801e31320bec00f165905de0078c3e82e7003c1664171801e138a0b5c00f14f505960078a4482c7003c54a415d801e2fa20acc00f178d012e0258fd504660b241cb8399004b09c40124155924a551a037c01300dd01e603c8c1082870a1448340af815e02ac3e14115822a0584615410da96a02ac9ef9207122a018c08682c8820b4a24a5f8520816702cc082411bac46589c29041159c56055c7144107ac4602ca07ecb2702c2058c6c640f78166041a07ac0fd1e2605946d940ef8dd61eba076c189001f003c32040e18f1a01d2060c6770f0902e63a9810902960654a8940b18e164f7c49340a981f201d204fc0130285023606888e10a41004e08d97031456471a007c09f09ba004c046800f0152566401380b92dbe147c05840b9822a123c10940a989ba023427280272b4603bc28b80f9091e3c3c7c7815d0e1d003e26e808d0026003c0138abf09ca03bc24780a9122a06b43bb40a981da042c070409f915613742e783910dfa13945c180f72d064904b0f88e1080d026604c8c5d2186114c790409998ba114422b8f2680ef5d846264059a3fa1e22022c08500e5004e00988ab001e173c9e184df0c6e48a400080f72c3e027a009c641001e004c16580590632023402283e500ee03d4b8b80f916ee) (q (ReplayFast.packedGroup 6 0x4560a08052805700ac0b0815b022a104481041b586e20f04b0441b18fc601c205ec0bd09f106be01e8844834b038c07441a193463d420cfd0df201e05e48dc419d80fa07c20ccc14702e1039625e88d4817b17f405e400581ca0012018c031000901e603c80048047008c00240118022001208bc11700090486090800482a7054c00240498bfa012206bc0d70009016e02d8004832f5b64002418f85ae0012007c00f000906361a180048317117c002418983be0012067c0cf00090606118800482fb11840024035806a0012036c5fd00d900be017800482ef08ec00240ad8bfa02b20b7c21d00090596600800482bb068400241578bfa116a05fc0bf0009055644b800482971c8400241478a7a001209ac73b000904ce2fe933c825f17f452741118442001207ec975000903be27f8004819706d400240c7a5ce0012061d6a9000903061d48004817321bc002409d8ae20012043c60f00090216304800481071734002407b884a0012039c42d0009017e211800480a71874002403b94ce4742012c26f0049009e01382488073163c106403780c60212010c02100f500ce07e8444806300d49b54023842a069a007c0350ebd001e1cb8134800b001c011800f000a0ac4325807309d22fac0fe94868047001c01c8bc5000a01d4158800f0066204c26880ee800b01cc003800500422fac011803700e9008e0398007000a00e45e2802117d60b84084800f0cae008c18c8007001e139c0258b9305ca5934514881b1042027437287150d72062c0ab818c8047001c002807300722f140108beb05c204240a292c12b32008c0d3811329f6050c2738b930bc607045d981610b65008e003802117d6063c28b819b0332038c0e086a904ee008a002c00715f200ec92c8007145200ec00382f9007613d401c800500622e6a002c073007600141678052807700ec2738073000e2be45f587f9172500ee039800f00762cbc5088b12807701cc0a3803900763024611805381724c4201dc147162a003a01cc07309e61394003807517d600dea43881b0dca00ce043800e8063065414140238bba2f7a003c033000e00c40078023099219548d28ac6800f01cc01d8031000e00e401b94868073003c01184c91812065406040078062003c0118039280a008c0188195001e132427d86550d72204c375870d261205a40a284f1000e0f141df403b8062003c01184c90caa2cbc0a381be8063003c01186ad00620ac400282e700e613d4279803b160e10f4a1c86770f2a219458e403b801e008c01d925914661c4c5cd403b89921954a1c93db0f2a163437286be8063008c27d82268047008c0188033a91a00ca01bc81b0dca00ce9a3800e804713a4011403180623024039800f087a099c33b86ad02de30d2018c4e50047008c0079347101248e40188a3d07c2308c9118b1305ca03e455582e10076277a018c00f0b8e18b45899347101247ec0418aab259a0084611402389ae003a010c2e70009003e01084f1032e008c0c085e300e6492c007803305c2051440d921d006100ce0118181004213c40cb807305c219c4007814509ca07ec0ca87e70312003c25e802109ca07ec172815d2b320944b67400f804213c40cb84e503f6008c0c0800f000e012c1e787b30702094c039867103de0b940c4400f8046003a018d43702f9008e2798021833e00cc0c0802104da008c17393210dbe17dc097402189d207ec0be802100620ac2019c037034a057413382e10d5e042433b843d0cba51a401981770456014c0dd92ff0e7a1cfcb87881d0b2a5532029c67b0cee15540ce833910ca186201bc2e1034a0ac40d8873f103a014a019c6af0cee50ac40e8ad9033900c603982a7034a124c007814b021219dc0188473006606241008853013a13d40cb403386720b4c2fc94370e9e1cfc27a85bb032e06ec19f81cb02ed00c61698ec70f29008e13692c280430014174807302fa062427a819709d21c4c0fd4015acf65852009c2f100e100162749321272219e459184f3000a005402f8a3318062a7c00982c0802b19e45919321002a21ac00284f30dbe17dc27480c9016252fc4e58273040628c425e89ad0992288200ac679017613cc36f85f7047208da009c3370399002e074802906150016279800504d619e436f85f7164613a491f80ab04c50016010800509e619e436f85f716464c84009800b04ae21ac4e594bf06161a6c00a8133043e030a00ac69b026621ac2e1400b8cf2002c27986df0bee13a448f80bb00521174074869b0266501c0bc801480271aa433c93210016001436f85f716460a8c150886b0026095c4e58023006e031c065845d043e45148a185032135008e03380aa802713a40094021800a13cc33c86df0bee2c8c99084e92ba20d54a7280230d525a144e58013805201c2005c4f30cf21b7c2fb9391264213a400581e7182e1ab401094e50a5e004c3248c0d00ea131421e9471101e2b64554402189d24c840058005006200848d6403189e613a499093910016305c02f86790dbe17dc5d080051646027401091b71dae11ac0888ff880430b74554400b800a19e436f85f7272213a401081fb03920cfc00580310aae05943fd4031a3b6156410d400b89e64e4427481fb00be19e436f85f716464c84ae8835529ca008c354968504361564005402189d211c4018401386aa) (ReplayFast.packedGroup 6 0xa240718085059e08140b0802500021aa42ab832100060084336800d05c2033407c8bdc804b02140008055000e038c167820502c2021402282c901da009425e96231359009602a8007040a0b3c07180450592587c14484bd013d001e042805500060084000804f000e13e40048025008205540c5808301ae01f40b88099020e0382020c02500aa02140008021000e13e433e800908ca0b3c03f804f0d0a000c10280510c7209bc13882b90d42012c0d184c50a86028404d810304fa121408780df03b64344034806318f2029c3ef809729f6202437d80330df220044618711030a028c11f82410a6e02b404580411129022e2a194a10e021d94045834508aa3c8a051c46311f22eba04dc2cf05b253ec04d40a1859e04f4087892680a3000401084f90012081416484bd029a0144b119683027a043c2234051840a014413e830a80a30364a7d8050804b02140008021000e13e433e82cf040a0094acc82c8804b18e423e4007809e01540428001040a0b3c05084ed07f20fc428680a329f6021c05e815b00960b240038024817b01fc000809b8016243422582b90af1021e09082a302a50146948819e809f02140008003040a0b3c010817502f6195c04391fd04fa048435b881110124d548fd805129f6026c12a804f09e24b049d9404f800247f43538033032a06440c9868509f2119424280bd009e0d5c1b3835d06e2057c7c1404f893e1e9c3ba804e817b23cc4bf946310e1026e07286f880672ec425e803280a3195c102827d0d6e204c386800102421a9c8fe85c7032a06440c986850042090c27685f5094e262427c805104aa1194242809b053a2e2c3c587068137065404480a900ea135c0b6408782f205ec167808704860c4c25382d91c9212f410882591ac22fbc39b408782f20b3ca7d892702b62582042c31900aa139404282cf06160324043886d09ce012c9e9815b2482111a043c2cf0616139408b82a300fe012c15c80fb029e15e404d8996810b0b3c18c805789ce012cb1380fc80ab0b3c12d4007815a001a001c2cf00fe008400180eb017a047c06d831909ca012c0a782b9015602142038055010e063425580570136265c13f40db859e02f4102800b04fa249c010800301d60b3c05e800b0546047c0148101040a09f403f814f097a0ae406d810d02aa5824029410d859e026c38540bd8042038c00180eb0176081416781a50512011435482c92c82587c25e9523017a139c07681a1159603e411a82e102c502f610280e301760114164814f00425c840aa85f501fa02f2075c1d105c2075204dd4fb2c1211b2001c00300e7008401fc1310291005600a94bf09ce000200ac00109ce0c6408640038d0a0b3c000831909ce012c0a781470d0a00041678319009602ac260814f09ca081403980fd002a498c968800300c64a6c0758157007d00563428073059e0054000815105c20c6402580ab07ae0c8404d800c82a30b3c00080fd0632012c27296792b320b3c960844681fb0c6402580ab033603f200ac68500020c6402580ab029e0084273825f09ca06cc0c38151002a038c660827503b900560258015030659e420184ef23fa1dba00ac04b029e0564127801506421ed410941598366012c260814f040a1a1494d874d048617d4a7181ab07e6498c2b0833f00c6055c77090cd01d615420a8c00109ce0c640a3d4fb2e424f4c03183d480e71a14167814702aa0004272831909ce01cc0254147828e00840a4c1c305ba07720a3c2e305c2078c102814702d600349278162823717cc33d956081fb03f401d4105846e09344938319097e4f4c9eb811b0dfe0c2434b869d0a5103f692094e301764a6a00bc01707e902ae055807101630adc06240abac46146418c9683075a2522043d55d0a4102161b4852080df0314023c4e509ce011c07a808505ca0c6408280ab00de2382042c03509ca139c1858319027e045c039c1590235011e0aa803509ca139c01d804701620c2a023c03b09ca0524203832300e600d404280fd012a011c0ec8916810b0c8c01d8087010a054409f4149806a14540a4805280df00ec00884e509ce12ac03794b51891056647093d2829350d40a083f5122d02c60588b6d029101be0de9499137900ee27284e909ce146428b851301ea00ecb139641198257d40ac806f24f206c405d85bd12c6155c0ce89ad056e30f20cec19d037627b403e822c8377175c11185330cde1b4440f881d0f9e1eec9328def074e5c340ff41b1807657d4b2080f50a26145c28c81b10d520c044b141b18a32145c289803b2bea5904a90806e82b300ecafa964101ea144c28b851900de02ecb56833106f2258a01dc19b007606ec28985170a32139427381b0807703d428985170a32139427380670176095ca6381b124f20de44758931187200ec235822300fa05620d8d4c7036253249cf906d00dd06ee3b683172e5503d60dd85190a2603d483680bb026906ee28b85190a265904afa803501ae01ba098c2e305c2078a06cc0d9028606ec09884ee827f04fc3ea897c839713a402d800082bf43440af866683930b242d285ab040a16b20e2d4fb089507061f481348027002c00983f4837f008406240d98e6603620ddc54f067502a60ca80a882c358acb70941682b749bcb2083f4805703cc015403f89de0c4c01cc601007100f601f803d1fad))) (q (ReplayFast.packedGroup 6 0x3401994fb00ce018c06880cb00221a642038021012605c40138019021e050a010d4fb005a0034019800f00b6018c068801100ce032c34c8407018a001c177800500ca009404e81cd006a548c2ab8189078a131400f8663003b007401f81950f2500760548802802300b4062800705de003c006805b002e02d40088083019e05ba008c00d00c6003c24d802d018a001c17780b500ce0344065809d00b600d4a7d8093003a0d440be84f900460044014400d801a00cc016400d805a00140078035001a53ec010800109f6014c203812b03e6412c27286a70c560b6405982ef04ca165c0f0802b076e023405f4021801a001461b40178b56003c00b888d00f1005e00a800d88960016018800d23fa249c002800f002e008411e819908710086002800f002e00bc0418170802f47f448b800d801a001409b813901ba47f400787ab0396003c176801702e100160078005026e02ec073813520d90016010800f006e47f405984e5002200e40078035026a101c05b8005076100e6007807b021500de0df80372ace000400780b309f206040134037a3fa02cc3d980268043003c01080c3006e003c0cb4037801e072c1e240218042009c8fe80f68053003c07a80b2804301bc007c02100520c6401b800f080e00e44b3894929f602c41314039804200a400784072aba00da007c0372c8200dcb0f8021006e0c64014800d01765ab44b1800f007500de01080318632005409f4029804214640108323015604fa010c00100e2008401c8033027d00860388033018a01c40148039006247f426286850042002c01281ad05de0ad4354811d006e13e45f7891702320fe41fd808104961bec08d80ad2b0e073c0b380d5007a0e3494a82812e02311432d93a925de2ff40ca81090f462de201bc1ad09721ea401b8916806300e42258c7b00621ec2020c00b018900e603880c5056e002a01bc3f9087100ce0068172806305c400fc01f097a00540d686a7038a245a00fc4bd002a04b41ff8015003e000401a81bf030213e402984bd018a548c005867d08ca155c04180c7015e0594018868509720e6c262816700d60bbc06f8037186201d4631803329f600fc01c8b20807f071c63a8a38807303e41da403781be1194342839b03a600dc63190891e4e09e4855403787360ffc22583c729f6048c48b83cb090a4844207401f898a06fc01c8001003e0314012800300160bbc3548557006e08643f74037838e4f6410d401f818a10142058195007200a425e8015037e0ffc012800300160ad417782570c8a007c0f0803f008247f408080ff006e245a020c39b08960f1c1b996e5218e0fdc22c90ce807f13141598048807312f4016c01502590096172800a803f04a48fe8124802f020c0634015801a0312007d5fd07ad0036142800b800e002cb0f80bb02b6000c2ba400b80160c2400580070b5e001c007800d0006005425e95990226017406c9241009a48fa00ac0070016056ca7d8003253d003e006800f0016001c001812127f649bc00a81c1002e53ec07781710225005eadc93df022602e40b84015897a017406c869f00a5002e00680070006002c93784bd0121003e000800d801a0c6400384e52582003c01a80bb298204bca6780fb088d003e00384e5258202ac18c8003002a018c0cd80fb022653ecb3c84ef0626005c01c800e802f59e40cd80670d8e21b40a08206802b001c27292c1001a0c64a009241002a056c2234015800e490418c80032c822a82006c31900ae001c18c84e52582000c006806301f6044ca7d89070e6e4302006c00706320094001924102b643a2003c0070632012a003c04b0002003401a800701c650b496b80e9008a07240c788c70f55001e00680350002000c00f80070242045422e400d8006003405d802925ba15dc0978100801b0004001800d000e038ca1692d725562e740368133118e04dc28581e907760e3c078400d8006007c0ca8001001a038c07480450592072410587ab2be60162006c00b08ba0504486400798f607ac8fe81b505b1000e0068003002e001cadc81a8800f001c0108015000601c4069803f032a13442e386bb10261bac00680170a12102c2048507091600041678fd50e1a00a4021827100821a14b6581a3157a00b407991fd02d205fc047402d83b600b446180df0df206bc051852d1321010e0108015000601c4069800d002e065401482cf0592082c0d480a500ca049c94a40178042000c01f801501a6171c26886bb10261c340ca800d028a11bc0b4808901e63072003c021000601c401f85c7002a034c26886bb10261c340ca8029001a0b3c021814505720aec23791f30112001c060807702960054014800d059e0004043805f002d010e0108015000601c4014800d059e000400582a10546010413882c90b4a16c40bb811102e20f3a020d3eb27e60cb416c400d802a000c167802101c603a414480010d52034c01f855709a231d400682e105ba291a00ac0430082000c16784e5002a08da021c2cf0082139427381048083139428982cf0096587c0208197008d0106167804b1982000caaa80bb004201cc12b89ad09ae1104382400788765dca001c003059e001c18c804b004b02eca6780ab0a01001e00180bb059e00a400592dd059e533c0218060800708141678085000e0584001964109661eaa001c055000e) (q (ReplayFast.packedGroup 2 0x5a0c02984bf0af1000e0d38003000a03ec09d80ab080d000e0628005001e00d400183f50226045c0dc4005808200b417980050896005c016800d006653ec002800f006a016c0628007004a0bbc0089263012a006c04180cf031205740b783c50012131463d801f036e1aa433185570039004601680c5001e) (ReplayFast.packedGroup 0 0x62801500060004007800500160af41678003002600d40ad84bd0226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37722 : (runProg 6 (evenMask 217) (s37722,get4 s37722 0) p37722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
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
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h26 h64 h78 h86 h90 h91 h96 h106 h109 h111 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u30 := (R u26 (R u22 (R u14 Z1517 14) 22) 26)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37722 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7274,(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),Z5233,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2032,(R Z5806 u114 114),Z2032,Z2032⟩,⟨Z2878,Z6848,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z214 65),(R Z4356 u91 91),(R Z7401 u30 30),(R u65 Z214 65)⟩,⟨(R (R u26 Z1313 26) u30 30),(R Z5457 u91 91),(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨Z2224,(R (R Z6098 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z6937,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4540,Z7531,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1649 96),Z5552,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2469,Z6430,Z2469,Z2469⟩,⟨Z3427,Z7053,Z3427,Z3427⟩⟩,⟨⟨(R u15 Z719 15),Z4672,(R (R Z7726 u64 64) u128 128),(R u15 Z719 15)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R Z2714 u114 114),Z6735,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3689,(R (R Z7151 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7300,(R u65 Z32 65)⟩,⟨Z1135,(R Z5268 u106 106),Z1135,Z1135⟩,⟨Z2067,Z5848,Z2067,Z2067⟩,⟨(R u57 Z2914 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z317,Z4394,Z7428,Z317⟩,⟨(R u96 Z1438 96),(R Z5478 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2268,Z6170,Z2268,Z2268⟩,⟨(R Z3099 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4568 u106 106) u114 114),(R Z7578 u30 30),(R u4 Z555 4)⟩,⟨Z1712,(R Z5576 u114 114),Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6514,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3534,Z7074,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),Z4693,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1933,Z5733,Z1933,Z1933⟩,⟨(R u117 Z2738 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,Z7179,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4228,Z7339,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1174,Z5296,Z1174,Z1174⟩,⟨(R u121 Z2125 121),Z5865,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6899,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4474 u106 106),(R (R Z7460 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1495 u125 125),(R Z5502 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z6254 u30 30),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3203,Z6983,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z592 68),(R Z4597 u114 114),Z7619,(R u68 Z592 68)⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨Z2645,Z6638,Z2645,Z2645⟩,⟨Z3577,Z7096,Z3577,Z3577⟩⟩,⟨⟨Z930,Z4716,(R (R Z7802 u64 64) u128 128),Z930⟩,⟨Z1965,(R Z5754 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2759 53),Z6785,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3783,Z7197,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4326 u91 91),Z7366,(R u68 Z167 68)⟩,⟨(R u96 Z1228 96),(R Z5424 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2161,Z5994,Z2161,Z2161⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6917,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z418 65),Z4505,(R (R Z7488 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u15 Z1572 15),Z5531,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2388,Z6334,Z2388,Z2388⟩,⟨Z3317,Z7020,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z665 14),(R Z4652 u114 114),(R (R Z7681 u64 64) u128 128),(R u14 Z665 14)⟩,⟨(R u4 Z1831 4),Z5677,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,Z6714,Z2671,Z2671⟩,⟨Z3639,(R (R Z7127 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z987 4),(R Z5213 u91 91),(R (R Z7839 u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),(R Z5780 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2819 53),Z6821,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3828,Z7239,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R (R Z7282 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z5249,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,Z5813,Z2047,Z2047⟩,⟨Z2891,Z6854,Z2891,Z2891⟩⟩,⟨⟨Z228,(R Z4362 u91 91),Z7406,Z228⟩,⟨Z1347,(R Z5463 u91 91),Z1347,Z1347⟩,⟨Z2239,Z6119,Z2239,Z2239⟩,⟨Z3072,Z6942,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z512 15),Z4546,Z7542,(R u15 Z512 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5556,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6450,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3454,(R Z7058 u30 30),Z3454,Z3454⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4678 u114 114),(R Z7737 u30 30),(R (R u15 Z729 15) u47 47)⟩,⟨(R u53 Z1883 53),Z5705,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2718 u114 114),Z6739,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3707,(R (R Z7157 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3970,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,(R Z5273 u106 106),Z1153,Z1153⟩,⟨Z2072,Z5852,Z2072,Z2072⟩,⟨(R u57 Z2921 57),Z6885,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z330,Z4402,Z7438,Z330⟩,⟨(R Z1469 u30 30),(R Z5489 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,Z6186,Z2285,Z2285⟩,⟨(R Z3103 u128 128),Z6965,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4574 u106 106),(R (R Z7587 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1729,Z5580,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,Z7078,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z854 65),Z4698,(R (R Z7775 u64 64) u128 128),(R u65 Z854 65)⟩,⟨Z1942,Z5737,Z1942,Z1942⟩,⟨(R u117 Z2744 117),(R Z6769 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,Z7184,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4238,Z7347,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,Z5303,Z1179,Z1179⟩,⟨Z2138,Z5869,Z2138,Z2138⟩,⟨Z2946,Z6903,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),(R Z4489 u114 114),Z7468,(R u68 Z366 68)⟩,⟨(R Z1499 u125 125),(R Z5506 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2360,Z6278,Z2360,Z2360⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z6997 u30 30),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4602,(R (R Z7632 u64 64) u128 128),(R u15 (R u14 Z601 14) 15)⟩,⟨Z1805,(R Z5663 u106 106),Z1805,Z1805⟩,⟨Z2649,Z6654,Z2649,Z2649⟩,⟨Z3586,(R Z7108 u30 30),Z3586,Z3586⟩⟩,⟨⟨Z966,Z4720,(R (R Z7814 u64 64) u128 128),Z966⟩,⟨Z1969,(R Z5760 u106 106),Z1969,Z1969⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6789,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨Z3789,Z7202,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4332 u91 91) u106 106),Z7379,(R u68 Z171 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5429 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2193,Z6014,Z2193,Z2193⟩,⟨(R u57 Z3002 57),Z6923,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4512,Z7494,(R u65 Z427 65)⟩,⟨(R u96 Z1588 96),Z5537,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6354,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3335,Z7027,Z3335,Z3335⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4658,(R (R (R Z7696 u30 30) u64 64) u128 128),(R (R u14 Z675 14) u30 30)⟩,⟨(R u4 Z1837 4),Z5688,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,Z6718,Z2681,Z2681⟩,⟨Z3647,(R Z7132 u30 30),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5218 u91 91),(R (R Z7848 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z2007,(R Z5784 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2833 117),(R Z6829 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3833,(R Z7250 u30 30),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R (R Z7292 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u22 Z1088 22),Z5254,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2055,(R Z5840 u114 114),Z2055,Z2055⟩,⟨Z2898,Z6864,Z2898,Z2898⟩⟩,⟨⟨(R Z277 u86 86),(R Z4367 u91 91),Z7412,(R Z277 u86 86)⟩,⟨Z1358,(R (R Z5468 u91 91) u106 106),Z1358,Z1358⟩,⟨Z2247,Z6142,Z2247,Z2247⟩,⟨Z3076,Z6947,Z3076,Z3076⟩⟩,⟨⟨(R Z541 u79 79),(R Z4554 u106 106),(R (R Z7556 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u1 Z1663 1),Z5567,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2482 111),Z6469,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3460,Z7064,Z3460,Z3460⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4682 u114 114),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5712 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2724 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3713,(R (R Z7166 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4200,Z7321,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,Z5278,Z1158,Z1158⟩,⟨Z2078,(R Z5857 u114 114),Z2078,Z2078⟩,⟨(R u57 Z2929 57),Z6889,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4410,(R Z7447 u30 30),(R u4 Z335 4)⟩,⟨Z1473,(R Z5493 u91 91),Z1473,Z1473⟩,⟨(R Z2291 u106 106),Z6214,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4578 u106 106),Z7597,(R u68 Z577 68)⟩,⟨(R Z1760 u106 106),Z5584,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z6581,Z2582,Z2582⟩,⟨Z3550,Z7086,Z3550,Z3550⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z4704,(R (R Z7786 u64 64) u128 128),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1949,(R Z5742 u114 114),Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6775,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3761,Z7189,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4245,(R Z7357 u30 30),(R u68 Z159 68)⟩,⟨(R u22 Z1185 22),Z5308,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2147,Z5954,Z2147,Z2147⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6908,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4494,Z7474,(R u68 Z373 68)⟩,⟨Z1564,(R Z5522 u106 106),Z1564,Z1564⟩,⟨(R u14 Z2364 14),Z6298,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7004,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4609,(R Z7643 u30 30),(R (R Z646 u78 78) u79 79)⟩,⟨Z1815,(R Z5668 u106 106),Z1815,Z1815⟩,⟨Z2661,Z6674,Z2661,Z2661⟩,⟨Z3594,Z7114,Z3594,Z3594⟩⟩,⟨⟨Z970,Z4726,(R (R Z7822 u64 64) u128 128),Z970⟩,⟨Z1973,(R Z5771 u106 106),Z1973,Z1973⟩,⟨(R (R Z2805 u86 86) u114 114),Z6798,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3801,(R Z7217 u30 30),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4343 u91 91),(R (R Z7387 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z5445 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),Z6034,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3012 57),Z6927,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z436,Z4526,Z7503,Z436⟩,⟨(R u96 Z1634 96),(R Z5542 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6374,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3351,Z7037,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z706 15),Z4663,(R (R Z7704 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u68 Z1853 68),Z5692,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2697,Z6724,Z2697,Z2697⟩,⟨Z3675,Z7137,Z3675,Z3675⟩⟩,⟨⟨(R u68 Z1010 68),Z5224,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u111 Z2012 111),(R Z5788 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2843 117),Z6835,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3840,Z7259,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,Z7296,(R u65 Z28 65)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5261,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2062,Z5844,Z2062,Z2062⟩,⟨(R Z2907 u128 128),Z6869,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z289 15),Z4378,Z7419,(R u15 Z289 15)⟩,⟨Z1394,(R Z5474 u91 91),Z1394,Z1394⟩,⟨Z2258,Z6154,Z2258,Z2258⟩,⟨Z3092,Z6951,Z3092,Z3092⟩⟩,⟨⟨Z546,(R Z4564 u106 106),(R Z7568 u30 30),Z546⟩,⟨(R u65 Z1694 65),Z5571,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2489 111),(R (R Z6490 u64 64) u128 128),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3527,Z7070,Z3527,Z3527⟩⟩,⟨⟨(R u96 Z803 96),(R Z4688 u114 114),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5718,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2732 53),Z6755,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3721,Z7175,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z88,(R Z4216 u106 106),(R Z7333 u30 30),Z88⟩,⟨Z1165,(R Z5292 u114 114),Z1165,Z1165⟩,⟨Z2082,(R Z5861 u114 114),Z2082,Z2082⟩,⟨(R u121 Z2934 121),Z6894,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4418,Z7455,(R u4 Z345 4)⟩,⟨Z1479,(R (R Z5497 u91 91) u114 114),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6234,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6975,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4584 u106 106),(R (R Z7604 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨Z2623,Z6602,Z2623,Z2623⟩,⟨Z3569,Z7090,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z4710,(R (R Z7793 u64 64) u128 128),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1959,Z5747,Z1959,Z1959⟩,⟨(R u53 Z2755 53),Z6781,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3776,Z7193,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4252,Z7362,(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),(R Z5419 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2157,Z5970,Z2157,Z2157⟩,⟨(R u57 Z2954 57),Z6912,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z384,Z4500,Z7481,Z384⟩,⟨Z1568,Z5527,Z1568,Z1568⟩,⟨(R u14 Z2368 14),Z6318,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3237 u47 47),Z7012,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u14 Z657 14),Z4616,Z7661,(R u14 Z657 14)⟩,⟨(R u4 Z1822 4),Z5673,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6694,Z2667,Z2667⟩,⟨Z3620,Z7120,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z980 4),Z4732,(R (R Z7829 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1977,(R (R Z5775 u106 106) u114 114),Z1977,Z1977⟩,⟨(R u53 Z2809 53),(R Z6808 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3809,(R Z7228 u30 30),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4350 u91 91),(R (R Z7397 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u26 Z1302 26),(R Z5450 u91 91),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2217,Z6054,Z2217,Z2217⟩,⟨(R u121 Z3026 121),Z6933,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4530 u114 114),Z7513,(R u26 (R u14 Z459 14) 26)⟩,⟨(R u96 Z1640 96),(R Z5547 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6406,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3357,Z7044,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z711 15),Z4667,Z7712,(R u15 Z711 15)⟩,⟨(R u68 Z1860 68),(R Z5697 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2701,(R (R Z6730 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3682,Z7143,Z3682,Z3682⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5229 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u111 Z2021 111),Z5800,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2847 117),(R Z6843 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3859,(R (R Z7264 u64 64) u128 128),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z7276,(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),Z5234,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2033,Z5807,Z2033,Z2033⟩,⟨(R Z2880 u64 64),Z6850,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4358 u91 91),Z7402,(R u65 Z218 65)⟩,⟨(R (R u26 Z1314 26) u30 30),(R (R Z5458 u91 91) u114 114),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u111 Z2228 111),Z6106,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3039 121),Z6938,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,Z4541,Z7533,Z493⟩,⟨(R u96 Z1653 96),(R Z5553 u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2472,Z6434,Z2472,Z2472⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z722 15),(R Z4673 u114 114),(R (R Z7729 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u53 Z1874 53),Z5702,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2715 u114 114),Z6736,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3691,Z7152,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,Z7301,(R u65 Z33 65)⟩,⟨Z1137,(R Z5270 u106 106),Z1137,Z1137⟩,⟨Z2068,Z5849,Z2068,Z2068⟩,⟨(R u57 Z2917 57),(R (R Z6880 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z323,(R Z4397 u114 114),Z7430,Z323⟩,⟨(R u96 Z1439 96),(R Z5479 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2274,Z6174,Z2274,Z2274⟩,⟨(R Z3100 u128 128),(R Z6961 u30 30),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4569 u106 106),Z7579,(R u4 Z557 4)⟩,⟨Z1717,Z5577,Z1717,Z1717⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3536,Z7075,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z845 65),Z4694,Z7770,(R u65 Z845 65)⟩,⟨Z1935,Z5734,Z1935,Z1935⟩,⟨(R u117 Z2740 117),Z6766,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,Z7180,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4230 u114 114),(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,Z5297,Z1176,Z1176⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5866,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2943 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4476 u106 106),Z7463,(R u4 Z353 4)⟩,⟨(R Z1496 u125 125),(R Z5503 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6266,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3204,Z6990,Z3204,Z3204⟩⟩,⟨⟨Z595,(R Z4599 u114 114),(R (R Z7622 u64 64) u128 128),Z595⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨Z2646,Z6646,Z2646,Z2646⟩,⟨Z3578,Z7098,Z3578,Z3578⟩⟩,⟨⟨Z935,Z4717,Z7804,Z935⟩,⟨Z1966,(R (R Z5755 u106 106) u114 114),Z1966,Z1966⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6786,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨Z3784,Z7198,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4328 u91 91),Z7368,(R u68 Z168 68)⟩,⟨(R Z1231 u86 86),(R (R Z5425 u91 91) u114 114),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2162,Z6002,Z2162,Z2162⟩,⟨Z2999,Z6919,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z421 65),Z4506,Z7490,(R u65 Z421 65)⟩,⟨(R u15 Z1573 15),(R Z5532 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6342,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3319,(R (R Z7021 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z667 14),Z4653,(R (R Z7684 u64 64) u128 128),(R u14 Z667 14)⟩,⟨(R u4 Z1833 4),Z5678,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2675,Z6715,Z2675,Z2675⟩,⟨Z3641,(R Z7128 u30 30),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z989 4),(R Z5215 u91 91),(R (R Z7842 u64 64) u128 128),(R u4 Z989 4)⟩,⟨(R Z2002 u47 47),(R Z5781 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2820 53),Z6823,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3829,Z7243,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7283,(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),Z5251,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2050,Z5816,Z2050,Z2050⟩,⟨Z2892,(R (R Z6855 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u14 Z243 14),(R Z4364 u91 91),Z7407,(R u14 Z243 14)⟩,⟨Z1349,(R (R Z5464 u91 91) u106 106),Z1349,Z1349⟩,⟨Z2242,Z6122,Z2242,Z2242⟩,⟨(R Z3073 u64 64),Z6944,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z517,Z4548,(R (R Z7545 u64 64) u128 128),Z517⟩,⟨(R (R u96 Z1657 96) u128 128),Z5557,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6454 u30 30),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3455,Z7059,Z3455,Z3455⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4679 u114 114),(R (R (R Z7740 u30 30) u64 64) u128 128),(R (R u15 Z730 15) u47 47)⟩,⟨(R u53 Z1887 53),Z5706,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2721 53),Z6742,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3708,Z7159,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4194 u91 91),(R Z7310 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1154,(R Z5274 u106 106),Z1154,Z1154⟩,⟨Z2073,(R Z5853 u114 114),Z2073,Z2073⟩,⟨(R u57 Z2922 57),Z6886,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4406,Z7439,(R Z332 u79 79)⟩,⟨(R Z1470 u30 30),(R Z5490 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2287,Z6190,Z2287,Z2287⟩,⟨(R Z3104 u128 128),Z6966,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4575 u106 106),(R Z7588 u30 30),(R u4 Z564 4)⟩,⟨Z1734,Z5581,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6562 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3542,Z7080,Z3542,Z3542⟩⟩,⟨⟨Z859,Z4700,Z7777,Z859⟩,⟨Z1945,(R Z5738 u114 114),Z1945,Z1945⟩,⟨(R u117 Z2745 117),Z6770,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,Z7186,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4240,Z7349,(R u4 Z152 4)⟩,⟨Z1180,Z5305,Z1180,Z1180⟩,⟨Z2140,Z5870,Z2140,Z2140⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4490 u114 114),Z7469,(R u68 Z367 68)⟩,⟨(R u96 Z1530 96),(R Z5507 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2361 14),Z6286,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z6999 u30 30),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4604,(R Z7633 u30 30),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1808,(R Z5665 u106 106),Z1808,Z1808⟩,⟨Z2658,Z6658,Z2658,Z2658⟩,⟨Z3589,Z7109,Z3589,Z3589⟩⟩,⟨⟨(R Z967 u91 91),Z4721,(R (R Z7817 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1970,(R (R Z5768 u106 106) u114 114),Z1970,Z1970⟩,⟨(R u117 Z2781 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3791,Z7204,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4334 u91 91),(R (R Z7382 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5430 u91 91),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z6924,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4514 u106 106),Z7496,(R u65 Z428 65)⟩,⟨Z1594,Z5538,Z1594,Z1594⟩,⟨(R u111 Z2432 111),Z6358,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3337,(R (R Z7030 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4660,Z7697,(R (R u14 Z676 14) u30 30)⟩,⟨(R u4 Z1838 4),Z5689,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2690,Z6719,Z2690,Z2690⟩,⟨Z3651,(R Z7133 u30 30),Z3651,Z3651⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5220 u91 91),(R (R Z7851 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R u111 Z2008 111),(R Z5785 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2834 117),Z6830,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3835,(R Z7253 u30 30),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,Z7293,(R u65 Z25 65)⟩,⟨(R (R u22 Z1097 22) u30 30),Z5256,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2056,(R Z5841 u114 114),Z2056,Z2056⟩,⟨Z2901,Z6865,Z2901,Z2901⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4368 u91 91),Z7414,(R (R Z279 u78 78) u86 86)⟩,⟨Z1363,(R (R Z5469 u91 91) u106 106),Z1363,Z1363⟩,⟨Z2248,Z6146,Z2248,Z2248⟩,⟨Z3086,Z6948,Z3086,Z3086⟩⟩,⟨⟨(R Z543 u91 91),(R Z4556 u106 106),Z7557,(R Z543 u91 91)⟩,⟨(R u1 Z1666 1),Z5568,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2484 111),Z6470,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3462,(R (R Z7067 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4683 u114 114),(R Z7750 u30 30),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u117 Z1907 117),(R Z5713 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6748,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3716,(R (R Z7169 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4206,(R Z7322 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1160,Z5281,Z1160,Z1160⟩,⟨Z2079,(R Z5858 u114 114),Z2079,Z2079⟩,⟨(R u121 Z2930 121),Z6890,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4412,(R Z7449 u30 30),(R u4 Z339 4)⟩,⟨Z1474,(R (R Z5494 u91 91) u114 114),Z1474,Z1474⟩,⟨(R Z2292 u106 106),Z6218,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3158,Z6971,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),(R Z4580 u106 106),Z7600,(R u68 Z580 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5585,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2583,Z6585,Z2583,Z2583⟩,⟨Z3563,Z7087,Z3563,Z3563⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4705,Z7787,(R (R Z913 u86 86) u114 114)⟩,⟨Z1950,Z5743,Z1950,Z1950⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6778 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3762,Z7190,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4246,(R Z7358 u30 30),(R u68 Z160 68)⟩,⟨(R u22 Z1186 22),Z5309,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2149,Z5958,Z2149,Z2149⟩,⟨(R u57 Z2951 57),Z6909,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4496,Z7475,(R u68 Z377 68)⟩,⟨(R u15 Z1565 15),Z5523,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2365,Z6302,Z2365,Z2365⟩,⟨(R Z3233 u64 64),Z7005,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),Z4610,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u14 Z653 14)⟩,⟨Z1816,(R Z5669 u106 106),Z1816,Z1816⟩,⟨Z2662,Z6682,Z2662,Z2662⟩,⟨Z3595,(R (R Z7117 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z973 4),Z4728,Z7823,(R u4 Z973 4)⟩,⟨Z1974,(R Z5772 u106 106),Z1974,Z1974⟩,⟨Z2806,Z6800,Z2806,Z2806⟩,⟨Z3803,Z7218,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4344 u91 91),Z7388,(R u1 Z188 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5447 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2214 u47 47),Z6038,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3013 57),Z6928,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,Z4527,Z7508,Z440⟩,⟨(R u96 Z1635 96),(R Z5544 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6394,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z707 15),Z4664,Z7706,(R u15 Z707 15)⟩,⟨(R u68 Z1854 68),(R Z5693 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6725,Z2698,Z2698⟩,⟨Z3677,Z7139,Z3677,Z3677⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5225 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u111 Z2014 111),(R Z5796 u114 114),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2844 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3841,Z7260,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7297 u30 30),(R u65 Z29 65)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5263,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2064,Z5845,Z2064,Z2064⟩,⟨(R Z2909 u128 128),Z6870,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4381 u106 106),(R (R Z7422 u64 64) u128 128),(R u15 Z295 15)⟩,⟨(R u26 Z1398 26),(R (R Z5475 u91 91) u114 114),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2264,Z6162,Z2264,Z2264⟩,⟨Z3093,Z6952,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4565 u106 106) u114 114),Z7569,(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),(R Z5572 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,(R Z6494 u30 30),Z2491,Z2491⟩,⟨Z3530,Z7071,Z3530,Z3530⟩⟩,⟨⟨(R u96 Z804 96),(R Z4689 u114 114),(R Z7759 u30 30),(R u96 Z804 96)⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z6756,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3722,Z7176,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4218,Z7334,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1166,Z5293,Z1166,Z1166⟩,⟨Z2083,(R Z5862 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6895,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4470,Z7456,(R u4 Z346 4)⟩,⟨Z1481,(R (R Z5498 u91 91) u114 114),Z1481,Z1481⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6238,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6978,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4586 u106 106),(R (R Z7611 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1773,Z5656,Z1773,Z1773⟩,⟨Z2634,(R (R Z6626 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3570,Z7091,Z3570,Z3570⟩⟩,⟨⟨Z917,Z4712,(R (R Z7796 u64 64) u128 128),Z917⟩,⟨Z1961,Z5748,Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z6782,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3778,Z7194,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4314 u91 91),Z7363,(R u68 Z164 68)⟩,⟨(R u96 Z1216 96),(R Z5420 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2158,Z5974,Z2158,Z2158⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6913,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨Z387,Z4501,(R (R Z7482 u64 64) u128 128),Z387⟩,⟨(R u15 Z1569 15),Z5528,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u109 Z2376 109),Z6322,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u111 Z3256 111),(R (R Z7015 u64 64) u128 128),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u14 Z659 14),Z4620,(R (R Z7666 u64 64) u128 128),(R u14 Z659 14)⟩,⟨(R u4 Z1825 4),(R Z5674 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R (R Z6698 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3632,Z7122,Z3632,Z3632⟩⟩,⟨⟨(R u4 Z982 4),(R Z5208 u91 91),(R (R Z7832 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1984,(R (R Z5776 u106 106) u114 114),Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z6809,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3823,Z7229,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4353 u91 91),Z7398,(R u65 Z208 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5452 u91 91),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u111 Z2220 111),(R Z6062 u30 30),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3027 121),Z6934,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4532 u114 114),(R Z7522 u30 30),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1643 96),(R Z5548 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,(R Z6410 u30 30),Z2454,Z2454⟩,⟨Z3359,Z7048,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z713 15),Z4668,(R (R Z7717 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u68 Z1862 68),Z5698,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2709,Z6732,Z2709,Z2709⟩,⟨Z3683,(R (R Z7144 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨Z1023,Z5230,Z1023,Z1023⟩,⟨(R u111 Z2023 111),Z5801,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2848 117),(R Z6844 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3860,Z7266,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R (R Z7277 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),Z5247,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2038,Z5811,Z2038,Z2038⟩,⟨(R Z2881 u64 64),Z6851,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4360 u91 91),Z7403,(R u65 Z219 65)⟩,⟨Z1343,(R Z5460 u91 91),Z1343,Z1343⟩,⟨(R u111 Z2233 111),Z6110,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3052,Z6940,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z500 15),Z4542,Z7537,(R u15 Z500 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5554,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6442,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3451,Z7056,Z3451,Z3451⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z4674 u114 114),(R (R Z7732 u64 64) u128 128),(R (R u15 Z727 15) u47 47)⟩,⟨(R u53 Z1877 53),Z5703,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2716 u114 114),Z6737,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3692,Z7154,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3915 u91 91),Z7302,(R u65 Z34 65)⟩,⟨Z1146,(R (R Z5271 u106 106) u114 114),Z1146,Z1146⟩,⟨Z2070,Z5850,Z2070,Z2070⟩,⟨(R u57 Z2918 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4398 u114 114),(R (R Z7433 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5480 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2276,Z6178,Z2276,Z2276⟩,⟨(R Z3101 u128 128),Z6962,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4570 u106 106),Z7580,(R u4 Z560 4)⟩,⟨Z1723,Z5578,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6534 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,Z7076,Z3538,Z3538⟩⟩,⟨⟨(R u65 Z849 65),Z4696,Z7771,(R u65 Z849 65)⟩,⟨Z1937,Z5735,Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z6767,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3730,Z7182,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4233,(R Z7343 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,(R Z5301 u114 114),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5867,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2944 121),Z6901,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4480,Z7464,(R u68 Z361 68)⟩,⟨(R Z1497 u125 125),(R Z5504 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,Z6270,Z2348,Z2348⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4600 u114 114),(R (R Z7626 u64 64) u128 128),Z599⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨Z2647,Z6647,Z2647,Z2647⟩,⟨Z3579,Z7102,Z3579,Z3579⟩⟩,⟨⟨Z956,Z4718,(R (R Z7807 u64 64) u128 128),Z956⟩,⟨Z1967,(R Z5757 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2761 53),Z6787,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3786,Z7200,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4330 u91 91) u106 106),(R (R Z7369 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1235,(R Z5426 u91 91),Z1235,Z1235⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6920,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4508,(R Z7491 u30 30),(R u65 Z422 65)⟩,⟨(R u96 Z1581 96),Z5535,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z6346 u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3331,Z7023,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z670 14),Z4655,(R (R Z7687 u64 64) u128 128),(R u14 Z670 14)⟩,⟨(R u4 Z1834 4),Z5679,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,Z6716,Z2677,Z2677⟩,⟨Z3642,(R Z7129 u30 30),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5216 u91 91) u114 114),Z7844,(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),(R Z5782 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2821 53),Z6825,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3830,(R (R Z7247 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7286 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z5252 u114 114),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2052,(R Z5838 u114 114),Z2052,Z2052⟩,⟨Z2895,(R (R Z6862 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u22 (R u14 Z248 14) 22),(R Z4365 u91 91),(R (R Z7410 u64 64) u128 128),(R u22 (R u14 Z248 14) 22)⟩,⟨Z1352,(R (R Z5466 u91 91) u106 106),Z1352,Z1352⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,⟨(R Z3074 u64 64),(R (R Z6945 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z523,Z4550,Z7546,Z523⟩,⟨(R (R u96 Z1658 96) u128 128),Z5558,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2480 u64 64),Z6462,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3456,Z7062,Z3456,Z3456⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4680 u114 114),(R Z7743 u30 30),(R (R u15 Z731 15) u47 47)⟩,⟨(R u117 Z1900 117),Z5707,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),Z6743,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3710,(R (R Z7162 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4196 u91 91),Z7311,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,(R Z5275 u106 106),Z1155,Z1155⟩,⟨Z2076,(R Z5855 u114 114),Z2076,Z2076⟩,⟨(R u57 Z2927 57),Z6887,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4408,(R (R Z7443 u64 64) u128 128),(R Z333 u79 79)⟩,⟨(R Z1471 u30 30),(R Z5491 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2289 u106 106),(R Z6194 u30 30),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6967,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4576 u106 106),(R Z7593 u30 30),(R u4 Z566 4)⟩,⟨Z1735,Z5582,Z1735,Z1735⟩,⟨Z2576,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2576,Z2576⟩,⟨Z3543,(R (R Z7081 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u26 (R u22 Z869 22) 26),Z4701,(R (R Z7781 u64 64) u128 128),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1946,(R Z5740 u114 114),Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z6773,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,(R (R Z7187 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4242,(R (R Z7352 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1181,Z5306,Z1181,Z1181⟩,⟨Z2141,Z5871,Z2141,Z2141⟩,⟨(R u57 Z2948 57),Z6906,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4492 u114 114),Z7472,(R u68 Z371 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5508 u91 91),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2362,(R (R Z6290 u64 64) u128 128),Z2362,Z2362⟩,⟨(R Z3209 u125 125),(R (R (R Z7000 u30 30) u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),Z4606,Z7639,(R u109 Z644 109)⟩,⟨Z1813,(R (R Z5666 u106 106) u114 114),Z1813,Z1813⟩,⟨Z2659,Z6666,Z2659,Z2659⟩,⟨Z3591,Z7111,Z3591,Z3591⟩⟩,⟨⟨(R Z968 u91 91),Z4722,Z7819,(R Z968 u91 91)⟩,⟨Z1971,(R Z5769 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2782 117),(R Z6796 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3792,(R Z7205 u30 30),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4341 u91 91),Z7383,(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R Z5443 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R (R Z6026 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u57 Z3010 57),Z6925,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4516 u106 106),(R (R Z7500 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5539,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 Z2433 111),(R Z6362 u30 30),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3339,(R (R Z7033 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4661,Z7700,(R (R u14 Z677 14) u30 30)⟩,⟨(R u68 Z1848 68),Z5690,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,(R Z6721 u30 30),Z2691,Z2691⟩,⟨Z3671,(R Z7135 u30 30),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5221 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R Z5786 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2835 117),Z6831,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3837,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z7294,(R u65 Z26 65)⟩,⟨(R (R u22 Z1098 22) u30 30),Z5257,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2059,(R Z5842 u114 114),Z2059,Z2059⟩,⟨Z2904,Z6867,Z2904,Z2904⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4373,Z7416,(R (R Z280 u78 78) u86 86)⟩,⟨Z1364,(R (R Z5471 u91 91) u106 106),Z1364,Z1364⟩,⟨Z2249,Z6150,Z2249,Z2249⟩,⟨Z3087,(R Z6949 u30 30),Z3087,Z3087⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4561 u106 106),(R (R Z7563 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),Z5569,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2485 111),Z6474,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3465,Z7068,Z3465,Z3465⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4685 u114 114),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5715 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2726 53),Z6749,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3718,(R (R Z7172 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4210,Z7323,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,Z5282,Z1161,Z1161⟩,⟨Z2080,(R Z5859 u114 114),Z2080,Z2080⟩,⟨(R u121 Z2932 121),(R Z6891 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4414,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1475,(R (R Z5495 u91 91) u114 114),Z1475,Z1475⟩,⟨Z2293,Z6226,Z2293,Z2293⟩,⟨(R Z3179 u64 64),(R Z6972 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4581 u106 106),Z7601,(R u68 Z581 68)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5586,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2585,Z6594,Z2585,Z2585⟩,⟨Z3566,Z7088,Z3566,Z3566⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4706,Z7789,(R (R Z914 u90 90) u114 114)⟩,⟨Z1954,Z5744,Z1954,Z1954⟩,⟨Z2753,Z6779,Z2753,Z2753⟩,⟨Z3763,Z7191,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4248,(R Z7360 u30 30),(R u68 Z161 68)⟩,⟨(R u22 Z1195 22),Z5311,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z6910,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4497,(R (R Z7478 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1566,Z5525,Z1566,Z1566⟩,⟨(R u14 Z2366 14),Z6306,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7007,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4613,Z7656,(R u14 Z654 14)⟩,⟨Z1817,(R Z5670 u106 106),Z1817,Z1817⟩,⟨Z2665,(R (R Z6685 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3596,(R Z7118 u30 30),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z976 4),Z4729,Z7825,(R u4 Z976 4)⟩,⟨Z1975,(R Z5773 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2807 53),Z6802,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3806,Z7225,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4345 u91 91) u114 114),(R (R Z7391 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u26 Z1290 26),(R (R Z5448 u91 91) u114 114),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2215 u47 47),Z6042,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3014 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4528,(R (R Z7511 u64 64) u128 128),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u96 Z1637 96),(R (R Z5545 u106 106) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z6398 u64 64) u128 128),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3353,Z7042,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z708 15),Z4665,Z7707,(R u15 Z708 15)⟩,⟨(R u68 Z1857 68),(R Z5694 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,Z6726,Z2699,Z2699⟩,⟨Z3679,Z7140,Z3679,Z3679⟩⟩,⟨⟨(R u68 Z1013 68),Z5226,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u111 Z2018 111),Z5798,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2845 117),(R Z6839 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3854,Z7261,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,Z7298,(R u65 Z30 65)⟩,⟨Z1129,Z5264,Z1129,Z1129⟩,⟨Z2065,Z5846,Z2065,Z2065⟩,⟨(R Z2910 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4382 u106 106),Z7423,(R u15 Z301 15)⟩,⟨(R u26 Z1410 26),(R Z5476 u91 91),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2266,(R (R Z6165 u64 64) u128 128),Z2266,Z2266⟩,⟨Z3094,Z6953,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4566 u106 106) u114 114),Z7574,(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),(R Z5573 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z6498,Z2495,Z2495⟩,⟨Z3531,(R Z7072 u30 30),Z3531,Z3531⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4690 u114 114),(R (R (R Z7762 u30 30) u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1929,Z5723,Z1929,Z1929⟩,⟨(R u53 Z2736 53),Z6759,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3725,Z7177,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4220,Z7336,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1169,Z5294,Z1169,Z1169⟩,⟨(R u57 Z2086 57),Z5863,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z6896,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4472,Z7457,(R u4 Z347 4)⟩,⟨Z1485,(R Z5499 u91 91),Z1485,Z1485⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6246,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3183 u30 30),Z6980,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4587 u106 106),Z7613,(R u68 Z589 68)⟩,⟨Z1779,(R Z5657 u114 114),Z1779,Z1779⟩,⟨Z2635,Z6630,Z2635,Z2635⟩,⟨Z3574,(R (R Z7094 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z924,Z4713,Z7797,Z924⟩,⟨Z1963,Z5749,Z1963,Z1963⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z6783 u30 30),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,⟨Z3780,Z7195,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4316 u91 91),Z7364,(R u68 Z165 68)⟩,⟨(R u96 Z1217 96),(R (R Z5421 u91 91) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2159,Z5978,Z2159,Z2159⟩,⟨(R u57 (R u26 Z2956 26) 57),Z6915,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4502,Z7484,(R u1 Z389 1)⟩,⟨(R u15 Z1570 15),Z5529,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u109 Z2377 109),Z6326,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u111 Z3257 111),Z7016,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4649 u114 114),(R (R Z7672 u64 64) u128 128),(R u14 Z661 14)⟩,⟨(R u4 Z1827 4),Z5675,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,(R (R Z6710 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3633,Z7123,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z984 4),(R Z5210 u91 91),Z7835,(R u4 Z984 4)⟩,⟨Z1990,(R (R Z5778 u106 106) u114 114),Z1990,Z1990⟩,⟨(R u53 Z2817 53),(R Z6819 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3826,(R (R Z7237 u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4354 u91 91),Z7399,(R u65 Z212 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5453 u91 91),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u111 Z2221 111),Z6078,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3028 121),Z6935,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4533,(R Z7525 u30 30),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1644 96),(R Z5549 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2465,Z6418,Z2465,Z2465⟩,⟨Z3382,Z7049,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z716 15),Z4670,(R (R Z7722 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u68 Z1863 68),Z5699,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2710,Z6733,Z2710,Z2710⟩,⟨Z3684,Z7148,Z3684,Z3684⟩⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z5231,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2026,(R Z5802 u114 114),Z2026,Z2026⟩,⟨Z2859,(R Z6846 u30 30),Z2859,Z2859⟩,⟨Z3861,Z7268,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7279,(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),(R Z5248 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2044,Z5812,Z2044,Z2044⟩,⟨(R Z2883 u64 64),Z6852,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z225,(R Z4361 u91 91),Z7405,Z225⟩,⟨Z1346,(R Z5462 u91 91),Z1346,Z1346⟩,⟨(R u111 Z2234 111),Z6118,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3068,Z6941,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z506 15),Z4545,(R (R Z7538 u64 64) u128 128),(R u15 Z506 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5555,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3452,Z7057,Z3452,Z3452⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4676 u114 114),(R Z7733 u30 30),(R (R u15 Z728 15) u47 47)⟩,⟨(R u53 Z1881 53),Z5704,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2717,(R Z6738 u30 30),Z2717,Z2717⟩,⟨Z3696,Z7156,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,Z3930,Z7303,Z35⟩,⟨Z1151,(R Z5272 u106 106),Z1151,Z1151⟩,⟨Z2071,Z5851,Z2071,Z2071⟩,⟨(R u57 Z2920 57),Z6884,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4399 u114 114),Z7435,(R Z329 u79 79)⟩,⟨Z1447,(R (R Z5488 u91 91) u114 114),Z1447,Z1447⟩,⟨Z2278,Z6182,Z2278,Z2278⟩,⟨Z3102,Z6964,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z561 4),(R Z4572 u106 106),Z7586,(R u4 Z561 4)⟩,⟨Z1726,Z5579,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6542 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3539,Z7077,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z851 65),Z4697,Z7772,(R u65 Z851 65)⟩,⟨Z1939,Z5736,Z1939,Z1939⟩,⟨(R u117 Z2742 117),Z6768,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3732,Z7183,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4234,Z7344,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,(R Z5302 u114 114),Z1178,Z1178⟩,⟨Z2137,Z5868,Z2137,Z2137⟩,⟨(R (R u121 Z2945 121) u125 125),Z6902,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),Z4488,(R (R Z7467 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1498 u125 125),(R Z5505 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2359,Z6274,Z2359,Z2359⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z6994 u30 30),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4601,(R (R Z7629 u64 64) u128 128),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1799,Z5662,Z1799,Z1799⟩,⟨Z2648,(R (R Z6650 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3585,Z7103,Z3585,Z3585⟩⟩,⟨⟨(R Z964 u91 91),Z4719,(R (R Z7811 u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1968,(R Z5759 u106 106),Z1968,Z1968⟩,⟨(R u53 (R u22 Z2762 22) 53),Z6788,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,⟨Z3787,(R (R Z7201 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4331 u91 91) u106 106),Z7377,(R u68 Z170 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5427 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2191,Z6010,Z2191,Z2191⟩,⟨(R u57 Z3001 57),Z6921,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4510,Z7492,(R u65 Z424 65)⟩,⟨(R u96 Z1583 96),(R Z5536 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6350,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3333,(R (R Z7026 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z674 14),Z4656,(R Z7688 u30 30),(R u14 Z674 14)⟩,⟨(R u4 Z1836 4),(R Z5687 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,Z6717,Z2680,Z2680⟩,⟨Z3644,(R Z7131 u30 30),Z3644,Z3644⟩⟩,⟨⟨(R u68 Z999 68),(R Z5217 u91 91),(R (R Z7845 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R u111 Z2005 111),(R Z5783 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2822 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3832,(R Z7248 u30 30),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R (R Z7289 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u22 Z1082 22),Z5253,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2053,(R Z5839 u114 114),Z2053,Z2053⟩,⟨Z2897,Z6863,Z2897,Z2897⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4366 u91 91),Z7411,(R (R Z275 u78 78) u86 86)⟩,⟨Z1353,(R (R (R Z5467 u91 91) u106 106) u114 114),Z1353,Z1353⟩,⟨Z2245,(R Z6130 u30 30),Z2245,Z2245⟩,⟨(R Z3075 u64 64),Z6946,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4552,(R (R Z7551 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1659,(R Z5566 u114 114),Z1659,Z1659⟩,⟨(R u111 Z2481 111),Z6466,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3458,Z7063,Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z4681 u114 114),(R Z7744 u30 30),Z758⟩,⟨(R u117 Z1903 117),(R Z5710 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2723 53),Z6744,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3712,Z7163,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4198,(R (R Z7319 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1156,(R Z5276 u106 106),Z1156,Z1156⟩,⟨Z2077,(R Z5856 u114 114),Z2077,Z2077⟩,⟨(R u57 Z2928 57),Z6888,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,Z4409,(R Z7444 u30 30),Z334⟩,⟨(R Z1472 u30 30),(R Z5492 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2290 u106 106),Z6210,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6969,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4577 u106 106),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1736,Z5583,Z1736,Z1736⟩,⟨Z2581,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2581,Z2581⟩,⟨Z3547,(R Z7085 u30 30),Z3547,Z3547⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z4702,Z7785,(R u26 (R u22 Z875 22) 26)⟩,⟨Z1948,(R Z5741 u114 114),Z1948,Z1948⟩,⟨(R u117 Z2748 117),Z6774,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3760,Z7188,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4244,(R Z7353 u30 30),(R u4 Z158 4)⟩,⟨Z1182,Z5307,Z1182,Z1182⟩,⟨Z2145,Z5872,Z2145,Z2145⟩,⟨(R u57 Z2949 57),(R Z6907 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4493,(R (R Z7473 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u14 Z2363 14),Z6294,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z645 109),Z4608,(R (R Z7642 u64 64) u128 128),(R u109 Z645 109)⟩,⟨Z1814,(R Z5667 u106 106),Z1814,Z1814⟩,⟨Z2660,(R (R Z6670 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3593,Z7113,Z3593,Z3593⟩⟩,⟨⟨(R Z969 u91 91),Z4725,Z7821,(R Z969 u91 91)⟩,⟨Z1972,(R Z5770 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2787 117),Z6797,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3799,Z7206,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4342 u91 91),Z7384,(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),(R (R Z5444 u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z6030,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3011 57),Z6926,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4520,(R Z7502 u30 30),(R u65 Z431 65)⟩,⟨(R u96 Z1633 96),Z5540,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 Z2435 111),Z6366,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3341,(R (R Z7036 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4662,Z7703,(R (R u14 Z678 14) u30 30)⟩,⟨(R u68 Z1851 68),Z5691,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,Z6722,Z2692,Z2692⟩,⟨Z3674,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨(R u68 Z1008 68),Z5223,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u111 Z2011 111),(R Z5787 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2836 117),Z6833,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3839,Z7258,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,Z7295,(R u65 Z27 65)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5258 u106 106),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2061,Z5843,Z2061,Z2061⟩,⟨(R Z2906 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z281,Z4374,Z7417,Z281⟩,⟨Z1367,(R (R Z5472 u91 91) u106 106),Z1367,Z1367⟩,⟨Z2254,Z6153,Z2254,Z2254⟩,⟨Z3088,Z6950,Z3088,Z3088⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4562 u106 106),(R (R Z7566 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),Z5570,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2487 111),Z6486,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3467,Z7069,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),(R Z4686 u114 114),(R Z7755 u30 30),(R u15 Z765 15)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5716 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2729 53),Z6751,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3719,Z7173,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4214 u106 106),(R (R Z7331 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,Z5283,Z1163,Z1163⟩,⟨Z2081,(R Z5860 u114 114),Z2081,Z2081⟩,⟨(R u121 Z2933 121),Z6892,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4416,Z7453,(R u4 Z341 4)⟩,⟨Z1476,(R (R Z5496 u91 91) u114 114),Z1476,Z1476⟩,⟨(R Z2294 u106 106),(R (R Z6230 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6973,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4582 u106 106),Z7603,(R u68 Z583 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5653 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2613,(R (R Z6598 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3568,Z7089,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z4708,(R (R Z7790 u64 64) u128 128),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R u53 Z2754 53),Z6780,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3775,(R Z7192 u30 30),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4250,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1207 u32 32),Z5312,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2154,Z5966,Z2154,Z2154⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6911,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4498,Z7479,(R u68 Z379 68)⟩,⟨(R u15 Z1567 15),(R Z5526 u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u14 Z2367 14),(R Z6310 u30 30),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7008 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z656 14),Z4614,(R (R Z7659 u64 64) u128 128),(R u14 Z656 14)⟩,⟨Z1818,(R Z5671 u106 106),Z1818,Z1818⟩,⟨Z2666,(R (R Z6686 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3613,Z7119,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z978 4),Z4730,(R (R Z7826 u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z1976,(R (R Z5774 u106 106) u114 114),Z1976,Z1976⟩,⟨(R u53 Z2808 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3808,(R (R Z7226 u64 64) u128 128),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4346 u91 91) u114 114),(R (R Z7394 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u26 Z1296 26),(R Z5449 u91 91),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u111 Z2216 111),Z6046,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3015 57),Z6932,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4529 u114 114),(R Z7512 u30 30),(R u14 Z453 14)⟩,⟨(R u96 Z1638 96),(R Z5546 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2444 111),Z6402,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3355,(R Z7043 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z710 15),Z4666,Z7708,(R u15 Z710 15)⟩,⟨(R u68 Z1859 68),(R Z5695 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2700,Z6727,Z2700,Z2700⟩,⟨Z3680,Z7141,Z3680,Z3680⟩⟩,⟨⟨(R u68 Z1015 68),Z5228,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u111 Z2020 111),Z5799,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2846 117),(R Z6842 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3858,Z7263,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,Z7299,(R u65 Z31 65)⟩,⟨Z1134,Z5266,Z1134,Z1134⟩,⟨Z2066,Z5847,Z2066,Z2066⟩,⟨(R Z2911 u128 128),Z6874,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z304,Z4386,Z7425,Z304⟩,⟨(R Z1419 u32 32),(R Z5477 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,(R (R Z6166 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3098,Z6957,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4567 u106 106) u114 114),(R (R Z7577 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1706,(R Z5575 u114 114),Z1706,Z1706⟩,⟨Z2498,Z6501,Z2498,Z2498⟩,⟨Z3533,Z7073,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),(R Z4692 u114 114),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1931,(R Z5732 u114 114),Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z6760,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3726,(R Z7178 u30 30),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4226,Z7337,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,Z5295,Z1172,Z1172⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5864,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2938 121),Z6897,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4473 u106 106),Z7459,(R u4 Z351 4)⟩,⟨Z1487,(R Z5500 u91 91),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6250,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4588 u106 106),(R (R Z7617 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1782,Z5658,Z1782,Z1782⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,⟨Z3575,Z7095,Z3575,Z3575⟩⟩,⟨⟨Z928,Z4714,Z7799,Z928⟩,⟨Z1964,Z5752,Z1964,Z1964⟩,⟨(R u53 Z2758 53),Z6784,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3782,Z7196,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4322 u91 91),Z7365,(R u68 Z166 68)⟩,⟨(R u96 Z1226 96),(R Z5422 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨(R u121 Z2973 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4504,(R (R Z7485 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1571,Z5530,Z1571,Z1571⟩,⟨(R u109 Z2382 109),Z6330,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7017,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4650 u114 114),(R (R Z7677 u64 64) u128 128),(R u14 Z663 14)⟩,⟨(R u4 Z1828 4),Z5676,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,Z6713,Z2670,Z2670⟩,⟨Z3637,Z7124,Z3637,Z3637⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5212 u91 91) u106 106),(R (R Z7836 u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),(R Z5779 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),Z6820,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3827,(R Z7238 u30 30),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4355 u91 91),Z7400,(R u65 Z213 65)⟩,⟨(R u26 Z1312 26),(R (R Z5454 u91 91) u106 106),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u111 Z2222 111),Z6094,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3036 121),(R Z6936 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4538,(R (R (R Z7530 u30 30) u64 64) u128 128),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1646 96),(R Z5550 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2467,Z6422,Z2467,Z2467⟩,⟨Z3385,(R (R Z7052 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u15 Z717 15),Z4671,Z7723,(R u15 Z717 15)⟩,⟨(R u68 Z1864 68),Z5700,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2713 u114 114),Z6734,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3686,Z7150,Z3686,Z3686⟩⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z5232,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2030,(R Z5803 u114 114),Z2030,Z2030⟩,⟨Z2865,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2865,Z2865⟩,⟨Z3862,Z7273,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37722 ok37722)
