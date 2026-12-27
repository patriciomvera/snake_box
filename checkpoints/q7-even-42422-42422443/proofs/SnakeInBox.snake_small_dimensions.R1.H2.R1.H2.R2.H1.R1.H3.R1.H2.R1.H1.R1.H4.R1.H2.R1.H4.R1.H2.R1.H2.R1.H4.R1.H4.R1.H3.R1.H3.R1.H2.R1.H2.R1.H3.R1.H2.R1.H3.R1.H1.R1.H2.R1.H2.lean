import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s22844 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035940071326973957) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1022418280415428628) (lf 11476967587) (lf 11476967587)) (node (lf 122609573945543) (lf 846766900636844064) (lf 122609573945543) (lf 122609573945543)) (lf 2023639)) (node (node (lf 1812045835) (lf 837765192095219756) (lf 1812045835) (lf 1812045835)) (node (lf 11068532859376786292748) (lf 1022425978204897318) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9076798002144061472918) (lf 140750106263600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 14161191059) (lf 927840484519755828) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 16846143580) (lf 101716906541208) (lf 101716906541208)) (lf 1062977070778040484) (lf 3473755)) (node (node (lf 14698111123) (lf 9298185936127558189114) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 999913476015652878) (lf 127008023109831) (lf 127008023109831)) (lf 7449927759) (lf 113258757996588))) (node (node (node (lf 1335431) (lf 1144031962022789206) (lf 1335431) (lf 1335431)) (node (lf 1026919682362613892) (lf 1022431474689376278) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436465229) (lf 891800693324169248) (lf 5436465229) (lf 5436465229)) (lf 140753998905528)) (node (node (lf 13758472331) (lf 139646432886828) (lf 13758472331) (lf 13758472331)) (node (lf 1071953480082866318) (lf 140752723509296) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 120410684874907) (lf 140750643232836) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 12147925139) (lf 9371981916323250487348) (lf 12147925139) (lf 12147925139)) (node (lf 1040443) (lf 6493974566855176880140) (lf 1040443) (lf 1040443)) (lf 13282128667113555558440) (lf 3211625)) (node (node (lf 10805747853) (lf 9372081014206750490710) (lf 10805747853) (lf 10805747853)) (node (lf 7047159881) (lf 1153035863748902932) (lf 7047159881) (lf 7047159881)) (lf 17248936145) (lf 1035923580733145134))) (node (node (node (lf 1105927) (lf 1135033558256893957) (lf 1105927) (lf 1105927)) (node (lf 3288670247) (lf 140752723329050) (lf 3288670247) (lf 3288670247)) (node (lf 1794259) (lf 828752497564123172) (lf 1794259) (lf 1794259)) (lf 1711436586065690716)) (node (node (lf 7600770206283894702214) (lf 1144052852273938476) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 15235252316) (lf 12550824083) (lf 12550824083)) (node (lf 122609976598687) (lf 999913479639531588) (lf 122609976598687) (lf 122609976598687)) (lf 3424565)) (node (node (lf 1253401) (lf 981897974504865846) (lf 1253401) (lf 1253401)) (node (lf 3825606689) (lf 140746884349964) (lf 3825606689) (lf 3825606689)) (lf 892971) (lf 3416479)) (node (node (lf 2214846479) (lf 1022418279878557708) (lf 2214846479) (lf 2214846479)) (node (lf 13758980291) (lf 846767999477399574) (lf 13758980291) (lf 13758980291)) (lf 1153052362061512880) (lf 1144013270459334708))) (node (node (node (lf 1253511) (lf 981871586225602590) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 140754333990944) (lf 12416589993) (lf 12416589993)) (node (lf 48934106488855) (lf 8560118003799113007142) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 10805715087) (lf 8412553062806469427246) (lf 10805715087) (lf 10805715087)) (node (lf 846777897163571348) (lf 140752723689542) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1585317652275527712) (lf 122060286951512) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3260743)) (node (node (lf 12416393365) (lf 1144040757645852726) (lf 12416393365) (lf 12416393365)) (node (lf 15369543875) (lf 8560009904213916385294) (lf 15369543875) (lf 15369543875)) (lf 2056395) (lf 86870478733342)) (node (node (lf 8191075032088930599054) (lf 1022425976594284558) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344827939109294114947084) (lf 122055857766422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1859795) (lf 138547525812278)))) (node (node (node (node (lf 155659) (lf 1144026464598868044) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1022431474555158548) (lf 12013887651) (lf 12013887651)) (node (lf 113813078204559) (lf 999895885037305888) (lf 113813078204559) (lf 113813078204559)) (lf 17249001705)) (node (node (lf 10403029131) (lf 1135002771930857516) (lf 10403029131) (lf 10403029131)) (node (lf 3288719399) (lf 124809469280294) (lf 3288719399) (lf 3288719399)) (node (lf 1549287205854838808) (lf 1153040263674527792) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3326223)) (node (node (lf 12013756563) (lf 1144013269854765108) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450858) (lf 127558584352872) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 57731273252903) (lf 3375457)) (node (node (lf 102815008776339) (lf 9372080998813587701818) (lf 102815008776339) (lf 102815008776339)) (node (lf 8486466157489772093574) (lf 122055320895502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449731119) (lf 139647037456428))) (node (node (node (lf 1335443) (lf 1035947767908483077) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 138003608682518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448525) (lf 936836689597956128) (lf 14027448525) (lf 14027448525)) (lf 1024123)) (node (node (lf 81604190059559036492267526) (lf 981896874993221676) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719405) (lf 1022425979412856888) (lf 3288719405) (lf 3288719405)) (node (lf 1126020317460381850) (lf 122059750867024) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277083)) (node (node (lf 1482901) (lf 963872580610506806) (lf 1482901) (lf 1482901)) (node (lf 385055) (lf 7674584201973245181964) (lf 385055) (lf 385055)) (lf 15638257893) (lf 3457387)) (node (node (lf 846764701211852940) (lf 9298194966416557129828) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15638012103) (lf 7305604289999667413014) (lf 15638012103) (lf 15638012103)) (lf 15906709681) (lf 1144009971924451374))) (node (node (node (lf 581639) (lf 1144052852877934716) (lf 581639) (lf 581639)) (node (lf 3825541157) (lf 1022418281220735008) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 140750106165284) (lf 14430134467) (lf 14430134467)) (lf 140754468946108)) (node (node (lf 1187857) (lf 918829986595913774) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 17181728956) (lf 31339638464533) (lf 31339638464533)) (node (lf 1004422578034032798) (lf 140750642446404) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211577)) (node (node (lf 5972893719) (lf 981902372551442486) (lf 5972893719) (lf 5972893719)) (node (lf 13356277955) (lf 675618015605342222) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 3539325)) (node (node (lf 2080563215) (lf 124803965747212) (lf 2080563215) (lf 2080563215)) (node (lf 14698537163) (lf 1153018271696814102) (lf 14698537163) (lf 14698537163)) (lf 958547) (lf 112159246352438))) (node (node (node (lf 1253509) (lf 1144001175226859550) (lf 1253509) (lf 1253509)) (node (lf 1400875) (lf 124807187562532) (lf 1400875) (lf 1400875)) (node (lf 122610110881991) (lf 936839988132839462) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 11879456909) (lf 8043699246124900122670) (lf 11879456909) (lf 11879456909)) (node (lf 3825655859) (lf 124809469624400) (lf 3825655859) (lf 3825655859)) (lf 1892579) (lf 3440975)) (node (node (lf 14564139161) (lf 9371864826031473524794) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 1153012773601722382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501029) (lf 981871589111578654)) (node (node (lf 999886538786652302) (lf 124809469083662) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130306155323533) (lf 7305631313796454940698) (lf 130306155323533) (lf 130306155323533)) (lf 8389566565) (lf 927843786880041018)))) (node (node (node (node (lf 548883) (lf 1035941173053407310) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1044959918052671508) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125297862) (lf 1153022670414479392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577798329)) (node (node (lf 11476787339) (lf 102258474139692) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 1022418282294476848) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777817) (lf 103366441795640) (lf 1777817) (lf 1777817)) (lf 3277077)) (node (node (lf 10182836929063844724740) (lf 9298077846437966217268) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 140753059471464) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 128108608413863) (lf 3375461)) (node (node (lf 120409073901723) (lf 9371927886321861476428) (lf 120409073901723) (lf 120409073901723)) (node (lf 5436416071) (lf 846764700808249364) (lf 5436416071) (lf 5436416071)) (lf 1958063) (lf 95666571755566))) (node (node (node (lf 106501) (lf 1144034161180262490) (lf 106501) (lf 106501)) (node (lf 127005338427555) (lf 1022405086678351898) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027432137) (lf 1153040262600785952) (lf 14027432137) (lf 14027432137)) (lf 2089211)) (node (node (lf 81605370723245044522893318) (lf 1144027563506122796) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318457376912) (lf 124809469427768) (lf 97318457376912) (lf 97318457376912)) (node (lf 68725718605901) (lf 140751985410136) (lf 68725718605901) (lf 68725718605901)) (lf 3162407)) (node (node (lf 84023517438318590189256710) (lf 1135009369000722486) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523309111) (lf 122058408296460) (lf 8523309111) (lf 8523309111)) (lf 15638257833) (lf 3506547)) (node (node (lf 103364428988556) (lf 1022395190134030348) (lf 103364428988556) (lf 103364428988556)) (node (lf 14564335817) (lf 6789122477532624715798) (lf 14564335817) (lf 14564335817)) (lf 17248886993) (lf 918833288956182580))) (node (node (node (lf 1630343) (lf 6862972508620426952734) (lf 1630343) (lf 1630343)) (node (lf 7046897705) (lf 1022425977802244128) (lf 7046897705) (lf 7046897705)) (node (lf 14564352149) (lf 140752387866660) (lf 14564352149) (lf 14564352149)) (lf 9445881521099734106334)) (node (node (lf 5435957263) (lf 1026916379263418414) (lf 5435957263) (lf 5435957263)) (node (lf 11363716796102272647188) (lf 140752723673156) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241853521) (lf 122059078991942) (lf 6241853521) (lf 6241853521)) (lf 3547567)) (node (node (lf 3825475609) (lf 1144031961552699446) (lf 3825475609) (lf 3825475609)) (node (lf 14161633475) (lf 999883789201260558) (lf 14161633475) (lf 14161633475)) (lf 1941707) (lf 3441023)) (node (node (lf 88521357582479) (lf 140754333827084) (lf 88521357582479) (lf 88521357582479)) (node (lf 8043708269824413548682) (lf 122058408378390) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 111830139851395718072385586) (lf 117656804573238))) (node (node (node (lf 1384593) (lf 9298077834343338311710) (lf 1384593) (lf 1384593)) (node (lf 12550791339) (lf 124805576359972) (lf 12550791339) (lf 12550791339)) (node (lf 122609976631447) (lf 140752387883046) (lf 122609976631447) (lf 122609976631447)) (lf 3293449)) (node (node (lf 14027202705) (lf 8486430111093989425198) (lf 14027202705) (lf 14027202705)) (node (lf 3691307031) (lf 140754334384208) (lf 3691307031) (lf 3691307031)) (lf 57731139018789) (lf 3424599)) (node (node (lf 50031738707979) (lf 8486466146488078221370) (lf 50031738707979) (lf 50031738707979)) (node (lf 98530627489893313900199942) (lf 103363623223310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389500973) (lf 1134993976576671774)) (node (node (lf 270361) (lf 140752723230734) (lf 270361) (lf 270361)) (node (lf 1062963875027697804) (lf 999895884634652698) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523800679) (lf 1026922978682372154)))) (node (node (node (node (lf 1335429) (lf 981902375571374166) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 1022407285433204758) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8781650092566125265038) (lf 103364831182880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17248755897)) (node (node (lf 9887652990688889487364) (lf 119852807667756) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 1022435874480783408) (lf 131403384938639) (lf 131403384938639)) (node (lf 12765696388745191309338) (lf 1044936275599786040) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3211543)) (node (node (lf 1243022086067363844) (lf 9371909858729212428340) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 138551150198964) (lf 1152999579327774732) (lf 138551150198964) (lf 138551150198964)) (lf 8781695141208057757862) (lf 3539301)) (node (node (lf 12684894363) (lf 8412697195586731589710) (lf 12684894363) (lf 12684894363)) (node (lf 5973286981) (lf 999895884231999508) (lf 5973286981) (lf 5973286981)) (lf 17114718415) (lf 963865986829303854))) (node (node (node (lf 1155205) (lf 1144039658134208517) (lf 1155205) (lf 1155205)) (node (lf 1035923583082487942) (lf 124804905271322) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107619411) (lf 6789149506826970382372) (lf 6107619411) (lf 6107619411)) (lf 68727329366109)) (node (node (lf 96217938911371) (lf 1135032458745249836) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550840499) (lf 140754334187576) (lf 12550840499) (lf 12550840499)) (node (lf 140202699612367) (lf 127558248530024) (lf 140202699612367) (lf 140202699612367)) (lf 3309863)) (node (node (lf 7895918115861830975622) (lf 1026932871938015286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523276319) (lf 999913475881435148) (lf 8523276319) (lf 8523276319)) (lf 1908937) (lf 3187075)) (node (node (lf 18144022454287) (lf 1022405085738827788) (lf 18144022454287) (lf 18144022454287)) (node (lf 5302231115) (lf 999887088273063958) (lf 5302231115) (lf 5302231115)) (lf 1153052362330144976) (lf 1035926877187244037))) (node (node (node (lf 598033) (lf 837756396002263070) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 124809469231136) (lf 15637749927) (lf 15637749927)) (node (lf 118761350267028) (lf 8560081975002093977638) (lf 118761350267028) (lf 118761350267028)) (lf 2105599)) (node (node (lf 3288604689) (lf 7527109347266800336942) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447573) (lf 124807858061382) (lf 103916265447573) (lf 103916265447573)) (node (lf 193520221225040) (lf 1153040265822011472) (lf 193520221225040) (lf 193520221225040)) (lf 3293509)) (node (node (lf 10805780631) (lf 1035953265466703926) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 846764700405596174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958091) (lf 86870344433694)) (node (node (lf 122606218076311) (lf 1022407284896333838) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535388872717) (lf 1153030366324899862) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 126450682740741))) (node (node (node (lf 1646761) (lf 8486529181489698734110) (lf 1646761) (lf 1646761)) (node (lf 837765199679471754) (lf 140754334023716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798002144061571270) (lf 1153022671488221232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 1812127763) (lf 9371927869829187059758) (lf 1812127763) (lf 1812127763)) (node (lf 3825639449) (lf 1044959922616074328) (lf 3825639449) (lf 3825639449)) (lf 130307766132933) (lf 3342681)) (node (node (lf 10671579275) (lf 8486484160886587736122) (lf 10671579275) (lf 10671579275)) (node (lf 118211393167559) (lf 1153029266276384782) (lf 118211393167559) (lf 118211393167559)) (lf 16980484325) (lf 95666571690028)) (node (node (lf 88521290481808) (lf 1022405086275698708) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535523106831) (lf 1153035864151556122) (lf 44535523106831) (lf 44535523106831)) (lf 7986798647) (lf 1144016568994218042))))) (node (node (node (node (node (lf 548869) (lf 1035940073541779532) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 124807187431444) (lf 12013838499) (lf 12013838499)) (node (lf 114912858267791) (lf 1153011675298037792) (lf 114912858267791) (lf 114912858267791)) (lf 17114783975)) (node (node (lf 1812062219) (lf 927837185984806956) (lf 1812062219) (lf 1812062219)) (node (lf 11068532857727317475340) (lf 1022431475763118118) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9076798001593970114710) (lf 1153029268558086192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 10403111059) (lf 981883680853508148) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 127558583386204) (lf 1531963) (lf 1531963)) (lf 1044961022799544484) (lf 3490139)) (node (node (lf 12550627467) (lf 9371972912422530613306) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 1153035863346249742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449927727) (lf 117656804573228))) (node (node (node (lf 1597575) (lf 1144031962157006934) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1022435872735952918) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 999907979665391648) (lf 5436465169) (lf 5436465169)) (lf 135255501242552)) (node (node (lf 13758505101) (lf 1035930175722176556) (lf 13758505101) (lf 13758505101)) (node (lf 1071953480082833550) (lf 140754334122032) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1126021967331868874) (lf 140750777450566) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162395)) (node (node (lf 12147957909) (lf 9372080995515052818484) (lf 12147957909) (lf 12147957909)) (node (lf 450607) (lf 846764700271378444) (lf 450607) (lf 450607)) (lf 13282128667113555558440) (lf 3228009)) (node (node (lf 12684894357) (lf 8486529214475047567450) (lf 12684894357) (lf 12684894357)) (node (lf 13490512069) (lf 1153040261795479572) (lf 13490512069) (lf 13490512069)) (lf 17248936113) (lf 1035923580867362862))) (node (node (node (lf 122887) (lf 1135033558995271782) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 1022407286104293408) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 1153022670682914852) (lf 1728707) (lf 1728707)) (lf 14020088513050675347548)) (node (node (lf 7600842263877932630150) (lf 810743594062610478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 15235530940) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 140202699579551) (lf 1153035866970128452) (lf 140202699579551) (lf 140202699579551)) (lf 3473717)) (node (node (lf 1677910037) (lf 1026933971449659446) (lf 1677910037) (lf 1677910037)) (node (lf 175925618933792) (lf 140752387670028) (lf 175925618933792) (lf 175925618933792)) (lf 909387) (lf 3441021)) (node (node (lf 17044242358287) (lf 1022425976460066828) (lf 17044242358287) (lf 17044242358287)) (node (lf 14698520779) (lf 747680007689912342) (lf 14698520779) (lf 14698520779)) (lf 1153051262549885104) (lf 102263507337270))) (node (node (node (lf 1384583) (lf 1026907583170396190) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 1022408385884373028) (lf 15637815465) (lf 15637815465)) (node (lf 47834326425623) (lf 140750106181670) (lf 47834326425623) (lf 47834326425623)) (lf 3514795)) (node (node (lf 11879456911) (lf 9297996778346138517550) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 140754334302278) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 827491) (lf 140751984623704) (lf 827491) (lf 827491)) (lf 3342663)) (node (node (lf 14563877013) (lf 1144052852273938486) (lf 14563877013) (lf 14563877013)) (node (lf 13758963909) (lf 1153009475066789902) (lf 13758963909) (lf 13758963909)) (lf 2056363) (lf 837756401169678366)) (node (node (lf 999887088878043286) (lf 1022431474152505358) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 114912724082829) (lf 140747555438614) (lf 114912724082829) (lf 114912724082829)) (lf 1859763) (lf 139646903238710)))) (node (node (node (node (lf 286731) (lf 963883579015348302) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 124804502618132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122609439694991) (lf 1153018272367902752) (lf 122609439694991) (lf 122609439694991)) (lf 17249001689)) (node (node (lf 11476770955) (lf 1144009971319816236) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1044959919260631078) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384969) (lf 140749300269104) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 14161240211) (lf 9297996781644673400884) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 138004280361064) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 108203214782563847118798918) (lf 3408225)) (node (node (lf 120407194820755) (lf 8043708269816829296716) (lf 120407194820755) (lf 120407194820755)) (node (lf 8486466157489704943750) (lf 140747018567694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958119) (lf 810743599364210734))) (node (node (node (lf 1597587) (lf 1035947770123173978) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1044959918186889238) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912858316945) (lf 999913477223612448) (lf 114912858316945) (lf 114912858316945)) (lf 1040507)) (node (node (lf 81605370651179753903570950) (lf 1135019264605519916) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288703017) (lf 1022431476971077688) (lf 3288703017) (lf 3288703017)) (node (lf 9224371956382669815962) (lf 140751448539216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195173)) (node (node (lf 1237015) (lf 981886979388424246) (lf 1237015) (lf 1237015)) (node (lf 1040431) (lf 792710506405560332) (lf 1040431) (lf 1040431)) (lf 15638257893) (lf 3285391)) (node (node (lf 87971266199692) (lf 9371981942711529554020) (lf 87971266199692) (lf 87971266199692)) (node (lf 14027399365) (lf 999883789738131478) (lf 14027399365) (lf 14027399365)) (lf 17248919761) (lf 98964972421172))) (node (node (node (lf 1171591) (lf 86865042833438) (lf 1171591) (lf 1171591)) (node (lf 7046766629) (lf 124807187529760) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 122056797290532) (lf 14430134419) (lf 14430134419)) (lf 139105000063164)) (node (node (lf 1140973581) (lf 927837185984872494) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864357) (lf 17181925564) (lf 64325255864357) (lf 64325255864357)) (node (lf 1144036915530088606) (lf 936857580318883910) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3309881)) (node (node (lf 2214797333) (lf 1026938369496236086) (lf 2214797333) (lf 2214797333)) (node (lf 13624713411) (lf 999881590177972238) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 3359103)) (node (node (lf 88521357615255) (lf 124809469067276) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893197963) (lf 846777895082197014) (lf 13893197963) (lf 13893197963)) (lf 974931) (lf 113258623778870))) (node (node (node (lf 1384581) (lf 8486340030305348829214) (lf 1384581) (lf 1384581)) (node (lf 3154485291) (lf 1022425978070679588) (lf 3154485291) (lf 3154485291)) (node (lf 135804653084887) (lf 1153035864956862502) (lf 135804653084887) (lf 135804653084887)) (lf 3211529)) (node (node (lf 14026940557) (lf 8486421103894734667822) (lf 14026940557) (lf 14026940557)) (node (lf 3825655847) (lf 138003609157712) (lf 3825655847) (lf 3825655847)) (lf 1859779) (lf 3457359)) (node (node (lf 1269787) (lf 8486430117691059191866) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 792711605917188110) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 981871589245796382)) (node (node (lf 1318945) (lf 138003608616974) (lf 1318945) (lf 1318945)) (node (lf 1062963875027697860) (lf 999887088541499418) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8389566517) (lf 963872583899070522)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135020364855738446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 140752723279892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8191291231262545068174) (lf 891816091050360864) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577667257)) (node (node (lf 13624270987) (lf 112155286749228) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 124807187660848) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794139) (lf 140750106329144) (lf 1794139) (lf 1794139)) (lf 3293461)) (node (node (lf 1243006692703223812) (lf 9371864822732938641460) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685107381) (lf 140754334580840) (lf 12685107381) (lf 12685107381)) (lf 135805189808295) (lf 3391845)) (node (node (lf 8043618172539877081226) (lf 9371972922318135263308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5973286983) (lf 1153009475469443092) (lf 5973286983) (lf 5973286983)) (lf 17114718439) (lf 918829990421299246))) (node (node (node (lf 172037) (lf 1035953265466703877) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 124807187480602) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027432081) (lf 122056528855072) (lf 14027432081) (lf 14027432081)) (lf 2056411)) (node (node (lf 96217938927759) (lf 1144031961552699436) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 138003608961080) (lf 1466419) (lf 1466419)) (node (lf 8389369933) (lf 14899707996) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 84023517546404981246148614) (lf 1144016568389681206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523309103) (lf 140750105968652) (lf 8523309103) (lf 8523309103)) (lf 15638257865) (lf 3539315)) (node (node (lf 103364831641740) (lf 1022398488668962828) (lf 103364831641740) (lf 103364831641740)) (node (lf 15638077641) (lf 846764700942467094) (lf 15638077641) (lf 15638077641)) (lf 17248886961) (lf 918833289090400308))) (node (node (node (lf 139271) (lf 9371729702649489375262) (lf 139271) (lf 139271)) (node (lf 11342766245) (lf 1022431475360464928) (lf 11342766245) (lf 11342766245)) (node (lf 14564237461) (lf 6789194543922755797030) (lf 14564237461) (lf 14564237461)) (lf 1153061709118619886)) (node (node (lf 2214731789) (lf 1035923578652377134) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447603) (lf 140754334285892) (lf 103916265447603) (lf 103916265447603)) (node (lf 6241853473) (lf 140750776664134) (lf 6241853473) (lf 6241853473)) (lf 3195205)) (node (node (lf 5972959257) (lf 1026940568519524406) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 1153006176531857422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941675) (lf 3473791)) (node (node (lf 122606352326807) (lf 1022398488803180558) (lf 122606352326807) (lf 122606352326807)) (node (lf 1679437) (lf 140750106050582) (lf 1679437) (lf 1679437)) (lf 2056439) (lf 119855693643830))) (node (node (node (lf 1646737) (lf 9371864810638310735902) (lf 1646737) (lf 1646737)) (node (lf 11745452171) (lf 124809469263908) (lf 11745452171) (lf 11745452171)) (node (lf 118211661586583) (lf 846777896827027504) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 1204243) (lf 9371873826633658515502) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 124809066020952) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 107598678076773038304280644) (lf 3211609)) (node (node (lf 10404224882845061103626) (lf 9298122885732774887482) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 98531217785703672605851654) (lf 122058408312846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941733) (lf 1144001175697211422)) (node (node (lf 270353) (lf 140747018821646) (lf 270353) (lf 270353)) (node (lf 1062962225558880396) (lf 1153018271965249562) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523800663) (lf 1035930177937129530)))) (node (node (node (node (lf 1597573) (lf 1026938371845161046) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 1022408384944848918) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092016033906830) (lf 122058408460320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 15638143161)) (node (node (lf 9887797105876965343236) (lf 125351036895276) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 792729753094504590) (lf 124806381666352) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12765696388194831515674) (lf 140752388030520) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227927)) (node (node (lf 10268876947) (lf 9371927873127721943092) (lf 10268876947) (lf 10268876947)) (node (lf 483383) (lf 666609716838957068) (lf 483383) (lf 483383)) (lf 9076870067985174806694) (lf 3408231)) (node (node (lf 10403094669) (lf 9298140911126400680014) (lf 10403094669) (lf 10403094669)) (node (lf 7047028805) (lf 1153018271562596372) (lf 7047028805) (lf 7047028805)) (lf 17114718383) (lf 1026916381478387758))) (node (node (node (lf 1220741) (lf 1144039658604183652) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 124809469181978) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107586627) (lf 6789194542823244169252) (lf 6107586627) (lf 6107586627)) (lf 14020088513050675347548)) (node (node (lf 113810124955787) (lf 1144039658134208556) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170915) (lf 124807724630084) (lf 12148170915) (lf 12148170915)) (node (lf 122610245034143) (lf 17181687996) (lf 122610245034143) (lf 122610245034143)) (lf 3440941)) (node (node (lf 963853893275631750) (lf 1135019264605519926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 466993) (lf 1153035863212032012) (lf 466993) (lf 466993)) (lf 1908905) (lf 3219847)) (node (node (lf 2214846491) (lf 1022407284762116108) (lf 2214846491) (lf 2214846491)) (node (lf 6107537483) (lf 8560009908611962896406) (lf 6107537483) (lf 6107537483)) (lf 1153052362330144944) (lf 1035926879268028468))) (node (node (node (lf 79791760605869320014184452) (lf 918821190502891550) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 138003608764448) (lf 11879653541) (lf 11879653541)) (node (lf 14094467220) (lf 1153018272770555942) (lf 14094467220) (lf 14094467220)) (lf 2105597)) (node (node (lf 5436088337) (lf 7600896323561772761134) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 124809469542470) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520221224992) (lf 122059750080592) (lf 193520221224992) (lf 193520221224992)) (lf 3342661)) (node (node (lf 12416393367) (lf 1135032458745249846) (lf 12416393367) (lf 12416393367)) (node (lf 11953940559313576148996) (lf 7305631307199385174030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958059) (lf 86870478651422)) (node (node (lf 122606218076303) (lf 1022408384407977998) (lf 122606218076303) (lf 122606218076303)) (node (lf 51132727140365) (lf 936831192039817238) (lf 51132727140365) (lf 51132727140365)) (lf 2056419) (lf 126452763508790))) (node (node (node (lf 7379454317793767374980) (lf 9371972897029367824414) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1022413883576811558) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 972880885416919088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260685)) (node (node (lf 10134659219) (lf 9371972905825460846638) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 140752723837016) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 128108474179749) (lf 3359067)) (node (node (lf 12550660251) (lf 9298140900131284402234) (lf 12550660251) (lf 12550660251)) (node (lf 118211393151171) (lf 891790797719519246) (lf 118211393151171) (lf 118211393151171)) (lf 15906676941) (lf 98964972404780)) (node (node (lf 1335331) (lf 1022407285298987028) (lf 1335331) (lf 1335331)) (node (lf 12322920481182758551622) (lf 1153040262198132762) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7986667575) (lf 927853682484691020))))) (node (node (node (node (node (lf 90119) (lf 1135019265344110668) (lf 90119) (lf 90119)) (node (lf 11476983971) (lf 1022424877485293588) (lf 11476983971) (lf 11476983971)) (node (lf 122609573945487) (lf 846768000148488224) (lf 122609573945487) (lf 122609573945487)) (lf 17114783959)) (node (node (lf 2885902347) (lf 981880382318559276) (lf 2885902347) (lf 2885902347)) (node (lf 11068532859376786243596) (lf 1022435873809694758) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1777753) (lf 1153030368069730352) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 12013723795) (lf 1026919677798301748) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 17181728860) (lf 103916399648939) (lf 103916399648939)) (lf 1062975421309026468) (lf 3539291)) (node (node (lf 14698111115) (lf 9298194943326812946490) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 999917874062229518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735119) (lf 126450682658821))) (node (node (node (lf 1335435) (lf 1026940570734198874) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 124804636835862) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448785) (lf 8560181050895361425440) (lf 5436448785) (lf 5436448785)) (lf 140753059381432)) (node (node (lf 918813498284261508) (lf 1135009369000722476) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071952929991475342) (lf 124807187726392) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1126021967331868826) (lf 972891881338503248) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195163)) (node (node (lf 1253525) (lf 918836583665713206) (lf 1253525) (lf 1253525)) (node (lf 450591) (lf 7305631306099873546252) (lf 450591) (lf 450591)) (lf 1621353597059530792) (lf 3309929)) (node (node (lf 12684894349) (lf 9371972930014716657754) (lf 12684894349) (lf 12684894349)) (node (lf 14027399367) (lf 122055723548692) (lf 14027399367) (lf 14027399367)) (lf 16040730801) (lf 1135002772669693998))) (node (node (node (lf 188423) (lf 1144040758250029158) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 1022408385615937568) (lf 7046766631) (lf 7046766631)) (node (lf 1728659) (lf 103365099618340) (lf 1728659) (lf 1728659)) (lf 140754468946156)) (node (node (lf 7600842271574581174406) (lf 9371756733043346669614) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 16846143676) (lf 1482805) (lf 1482805)) (node (lf 140202699514015) (lf 1153040265016705092) (lf 140202699514015) (lf 140202699514015)) (lf 3522869)) (node (node (lf 2214797335) (lf 1135020364117164086) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 1153002877996924942) (lf 1597507) (lf 1597507)) (lf 909355) (lf 3473789)) (node (node (lf 2080595991) (lf 1022431474018287628) (lf 2080595991) (lf 2080595991)) (node (lf 13758980235) (lf 792716003963699222) (lf 13758980235) (lf 13758980235)) (lf 974965) (lf 102263641554998))) (node (node (node (lf 1646727) (lf 1035914782559354910) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 1022413883442593828) (lf 15637881001) (lf 15637881001)) (node (lf 65426780905495) (lf 891803991859052582) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 14026940559) (lf 9371783754641110941742) (lf 14026940559) (lf 14026940559)) (node (lf 846776247694688404) (lf 1022435876628267088) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 843875) (lf 140752388292696) (lf 843875) (lf 843875)) (lf 3375437)) (node (node (lf 12416458905) (lf 8486421110491804434490) (lf 12416458905) (lf 12416458905)) (node (lf 15369576645) (lf 1153011674090078222) (lf 15369576645) (lf 15369576645)) (lf 1663147) (lf 918821194462494750)) (node (node (lf 999887088878043278) (lf 1022435872199081998) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 112713566560397) (lf 140752387751958) (lf 112713566560397) (lf 112713566560397)) (lf 1728691) (lf 139647037456438)))) (node (node (node (node (lf 548875) (lf 981897977524863054) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 124809469132820) (lf 1351717) (lf 1351717)) (node (lf 131406606491847) (lf 846777895753285664) (lf 131406606491847) (lf 131406606491847)) (lf 17249001657)) (node (node (lf 13624254603) (lf 98959670804524) (lf 13624254603) (lf 13624254603)) (node (lf 3288719375) (lf 140752723427366) (lf 3288719375) (lf 3288719375)) (node (lf 1777879) (lf 140752387964976) (lf 1777879) (lf 1777879)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 9371783757939645825076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486385306) (lf 17181728990) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 108203214782563847118798886) (lf 3440993)) (node (node (lf 102815008776331) (lf 9371909871923351961676) (lf 102815008776331) (lf 102815008776331)) (node (lf 1646665) (lf 140752387686414) (lf 1646665) (lf 1646665)) (lf 2089199) (lf 810743599498428462))) (node (node (node (lf 1597603) (lf 1135026961925505114) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 140752723296278) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027448521) (lf 1153035864554209312) (lf 14027448521) (lf 14027448521)) (lf 1007707)) (node (node (lf 81605370723237347941498886) (lf 1144026463994478636) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702697) (lf 1022435875017654328) (lf 11879702697) (lf 11879702697)) (node (lf 6241869901) (lf 118759873019992) (lf 6241869901) (lf 6241869901)) (lf 3227941)) (node (node (lf 47832447049751) (lf 1026922976333217846) (lf 47832447049751) (lf 47832447049751)) (node (lf 1040415) (lf 1153018271025725452) (lf 1040415) (lf 1040415)) (lf 1908967) (lf 3482023)) (node (node (lf 103364831690900) (lf 9372081021903331885156) (lf 103364831690900) (lf 103364831690900)) (node (lf 14564270277) (lf 1153006177068728342) (lf 14564270277) (lf 14564270277)) (lf 17248919729) (lf 98965106638900))) (node (node (node (lf 1237127) (lf 1144001175226777630) (lf 1237127) (lf 1237127)) (node (lf 3825606697) (lf 138001327063072) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 1044925280483508260) (lf 14698569923) (lf 14698569923)) (lf 2089087)) (node (node (lf 2214731791) (lf 963865983540707374) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 1022435875822960708) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1144036915530023070) (lf 999913479773749318) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3350935)) (node (node (lf 3825410069) (lf 1035945568885194806) (lf 3825410069) (lf 3825410069)) (node (lf 13624729795) (lf 1153003977508569102) (lf 13624729795) (lf 13624729795)) (lf 1941731) (lf 3383707)) (node (node (lf 88521357615247) (lf 1044959917515800588) (lf 88521357615247) (lf 88521357615247)) (node (lf 14698504387) (lf 828744800982728726) (lf 14698504387) (lf 14698504387)) (lf 811091) (lf 113258757996598))) (node (node (node (lf 1646725) (lf 9371783745845017919518) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 1022431475628900388) (lf 3959791659) (lf 3959791659)) (node (lf 122610110881943) (lf 122056931508262) (lf 122610110881943) (lf 122610110881943)) (lf 3227913)) (node (node (lf 11879587985) (lf 9298077843139431333934) (lf 11879587985) (lf 11879587985)) (node (lf 3825655831) (lf 1044959922079203408) (lf 3825655831) (lf 3825655831)) (lf 1859747) (lf 3178833)) (node (node (lf 50031738740763) (lf 9298086856935755857978) (lf 50031738740763) (lf 50031738740763)) (node (lf 47834057990211) (lf 1153018271159943182) (lf 47834057990211) (lf 47834057990211)) (lf 7315693613) (lf 1026907585519583262)) (node (node (lf 2214846489) (lf 1044959917650018318) (lf 2214846489) (lf 2214846489)) (node (lf 936861435992506508) (lf 8560009910810986151962) (lf 936861435992506508) (lf 936861435992506508)) (lf 7852564533) (lf 981886982408585274)))) (node (node (node (node (lf 1138821) (lf 1144027563976278094) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1022401787874983958) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781587041621250719886) (lf 936852087324147744) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17248887001)) (node (node (lf 7453250302387237781643) (lf 113254932594732) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1022425978875985968) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696388745191374922) (lf 936849883737489464) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326229)) (node (node (lf 10182836929063844724740) (lf 8043708256622689763380) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16980091067) (lf 5903597691702104670220) (lf 16980091067) (lf 16980091067)) (lf 9076870068535266394310) (lf 3424613)) (node (node (lf 10805797013) (lf 9372081008709192351820) (lf 10805797013) (lf 10805797013)) (node (lf 7047028807) (lf 738671708923527188) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 918829990555516974))) (node (node (node (lf 303109) (lf 1035953267547095140) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 1022425977399590938) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 941365585509941392) (lf 140748226527264) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056379)) (node (node (lf 113810124972175) (lf 1135026961187029036) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691421747) (lf 1044959920468590648) (lf 3691421747) (lf 3691421747)) (node (lf 122610245099727) (lf 127555966140508) (lf 122610245099727) (lf 122610245099727)) (lf 3227943)) (node (node (lf 118208171532435) (lf 927853678659469366) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523309087) (lf 999906878811570188) (lf 8523309087) (lf 8523309087)) (lf 15638257833) (lf 3252619)) (node (node (lf 1302559) (lf 1022399588180606988) (lf 1302559) (lf 1302559)) (node (lf 15638143177) (lf 7305631311597431685142) (lf 15638143177) (lf 15638143177)) (lf 15638077617) (lf 963869285364187188))) (node (node (node (lf 204817) (lf 810734797969588254) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 1022435873407041568) (lf 11879653543) (lf 11879653543)) (node (lf 14497235140) (lf 792724800056721446) (lf 14497235140) (lf 14497235140)) (lf 1148555360443678942)) (node (node (lf 3288473613) (lf 1135002771930923054) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 1022431477910601798) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241787937) (lf 140752388145222) (lf 6241787937) (lf 6241787937)) (lf 3227973)) (node (node (lf 5973155865) (lf 1135026961187029046) (lf 5973155865) (lf 5973155865)) (node (lf 1613893) (lf 6125039686479826386958) (lf 1613893) (lf 1613893)) (lf 1958115) (lf 3506559)) (node (node (lf 122606352326799) (lf 1022399588314824718) (lf 122606352326799) (lf 122606352326799)) (node (lf 42336231399437) (lf 891795195766030358) (lf 42336231399437) (lf 42336231399437)) (lf 2023651) (lf 119855827861558))) (node (node (node (lf 1384601) (lf 9371873817837565493278) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 1044959919126413348) (lf 12550758563) (lf 12550758563)) (node (lf 135804653068439) (lf 999900284157624368) (lf 135804653068439) (lf 135804653068439)) (lf 3178765)) (node (node (lf 1543675923) (lf 9371909855430677545006) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 124809469689944) (lf 1515577) (lf 1515577)) (lf 107598678076773038304280612) (lf 3227993)) (node (node (lf 10404368998033136959498) (lf 9371909862027747311674) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821732469624815622) (lf 140750105985038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2072813) (lf 1144001175831429150)) (node (node (lf 10805829785) (lf 140754333843470) (lf 10805829785) (lf 10805829785)) (node (lf 1062963875027648652) (lf 140750106083354) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523800631) (lf 1135009369739460666)))) (node (node (node (node (lf 1138823) (lf 1035945571099918422) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1022418280549646358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712209) (lf 1044938478381236256) (lf 1712209) (lf 1712209)) (lf 140753999036632)) (node (node (lf 9887797121270128132100) (lf 126450682740780) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071953480082866342) (lf 124809469362224) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610245066907) (lf 107764756742212) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 12147925139) (lf 9371972909123995729972) (lf 12147925139) (lf 12147925139)) (node (lf 483375) (lf 1153003977374351372) (lf 483375) (lf 483375)) (lf 1908841) (lf 3424615)) (node (node (lf 12684845205) (lf 9371972923417646891086) (lf 12684845205) (lf 12684845205)) (node (lf 5973352521) (lf 972880883537870868) (lf 5973352521) (lf 5973352521)) (lf 16040714415) (lf 1026916381612605486))) (node (node (node (lf 1351813) (lf 1144039658134208519) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 138003608715290) (lf 1384489) (lf 1384489)) (node (lf 6107586579) (lf 1153018272636338212) (lf 6107586579) (lf 6107586579)) (lf 1711436586065756268)) (node (node (lf 113811198828687) (lf 1135033558256893996) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 124807858847814) (lf 12148170899) (lf 12148170899)) (node (lf 140202699612319) (lf 140753059151976) (lf 140202699612319) (lf 140202699612319)) (lf 3457325)) (node (node (lf 963857191877664902) (lf 1144026463994478646) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 466977) (lf 1153040261258608652) (lf 466977) (lf 466977)) (lf 909421) (lf 3375485)) (node (node (lf 18144022421519) (lf 1022408384273760268) (lf 18144022421519) (lf 18144022421519)) (node (lf 6107553867) (lf 1153009475603660822) (lf 6107553867) (lf 6107553867)) (lf 1071986469257216176) (lf 1135006071070359604))) (node (node (node (lf 1106053) (lf 927828389891850270) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 1044959918857977888) (lf 12416524453) (lf 12416524453)) (node (lf 14497120404) (lf 846777896155938854) (lf 14497120404) (lf 14497120404)) (lf 3195139)) (node (node (lf 5436219409) (lf 7896044228741662457902) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 138003609075782) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520221159456) (lf 140751447752784) (lf 193520221159456) (lf 193520221159456)) (lf 3211591)) (node (node (lf 14563877015) (lf 1144039658134208566) (lf 14563877015) (lf 14563877015)) (node (lf 11953940561512800755716) (lf 720654011879129102) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1859787) (lf 783713205641134110)) (node (node (lf 122606218043535) (lf 1022413881966198798) (lf 122606218043535) (lf 122606218043535)) (node (lf 51132458639373) (lf 999913476552523798) (lf 51132458639373) (lf 51132458639373)) (lf 2056403) (lf 126452897726518))) (node (node (node (lf 1138699) (lf 9372080983420424912926) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 1022418281623388198) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9076798002144061571222) (lf 103365904924720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326221)) (node (node (lf 10403094675) (lf 9372080992216517935150) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 140754334449752) (lf 12416622761) (lf 12416622761)) (lf 130307497435301) (lf 3391835)) (node (node (lf 14698143899) (lf 9371927876426256826426) (lf 14698143899) (lf 14698143899)) (node (lf 127007486173379) (lf 1153030365788028942) (lf 127007486173379) (lf 127007486173379)) (lf 16980484301) (lf 8925921324)) (node (node (lf 2617548835) (lf 1022408384810631188) (lf 2617548835) (lf 2617548835)) (node (lf 12322920481182758551566) (lf 140747823874074) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2089207) (lf 981896878013235276))))) (node (node (node (node (node (lf 548871) (lf 1144026464464650316) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 1022425976996937748) (lf 12013854883) (lf 12013854883)) (node (lf 122609439695047) (lf 846773497706709024) (lf 122609439695047) (lf 122609439695047)) (lf 16577781975)) (node (node (lf 9597722763) (lf 1026916379263352876) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 124805710577702) (lf 1433647) (lf 1433647)) (node (lf 5973401673) (lf 1153035865627951152) (lf 5973401673) (lf 5973401673)) (lf 3293455)) (node (node (lf 14161207443) (lf 1135006070465806388) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 17181925468) (lf 102816351084699) (lf 102816351084699)) (lf 1892455) (lf 3318163)) (node (node (lf 14698373275) (lf 9371981919621785370682) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 1153040261392826382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735087) (lf 139646903238700))) (node (node (node (lf 1597579) (lf 1026940570868416602) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 124809469149206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396576851988690042896) (lf 1153030366995988512) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056315)) (node (node (lf 1171471) (lf 1144016568389681196) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1022424879901212728) (lf 1450033) (lf 1450033)) (node (lf 1126021967331803290) (lf 114361826508880) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3244315)) (node (node (lf 12147957909) (lf 927843783054671926) (lf 12147957909) (lf 12147957909)) (node (lf 1040439) (lf 8560009903114404757516) (lf 1040439) (lf 1040439)) (lf 1621353596925313064) (lf 3359083)) (node (node (lf 12684796045) (lf 9372081016405773746266) (lf 12684796045) (lf 12684796045)) (node (lf 14564270279) (lf 140747421220884) (lf 14564270279) (lf 14564270279)) (lf 17248919785) (lf 1144009971790233646))) (node (node (node (lf 319495) (lf 1144052852743716988) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 1022413883174158368) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 122058408493092) (lf 14698602707) (lf 14698602707)) (lf 1153060609606910140)) (node (node (lf 7600842271574514024582) (lf 837765192095285294) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638579237) (lf 127558584074344) (lf 31339638579237) (lf 31339638579237)) (node (lf 1144036915530088654) (lf 122058944774212) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3359031)) (node (node (lf 3825410071) (lf 1144027563506122806) (lf 3825410071) (lf 3825410071)) (node (lf 4765294659) (lf 7305586271203111387150) (lf 4765294659) (lf 4765294659)) (lf 811083) (lf 3506557)) (node (node (lf 2080595983) (lf 1022435872064864268) (lf 2080595983) (lf 2080595983)) (node (lf 13893198019) (lf 999895884366217238) (lf 13893198019) (lf 13893198019)) (lf 958563) (lf 112159112134710))) (node (node (node (lf 1187973) (lf 1134993975837900830) (lf 1187973) (lf 1187973)) (node (lf 8560118009301034123428) (lf 1022418281489170468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12618104419557713788998) (lf 1153030367398641702) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3383707)) (node (node (lf 10805715085) (lf 7600977388355065577518) (lf 10805715085) (lf 10805715085)) (node (lf 846777897163456660) (lf 124808529150032) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1876195) (lf 17181687900) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 14563942553) (lf 9298077849736501100602) (lf 14563942553) (lf 14563942553)) (node (lf 15369609413) (lf 7305658328797149446158) (lf 15369609413) (lf 15369609413)) (lf 9224444023323630321834) (lf 927828393717252126)) (node (node (lf 999887088878010510) (lf 124804099964942) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 114912724033677) (lf 6125039693076896153626) (lf 114912724033677) (lf 114912724033677)) (lf 1126035161941164210) (lf 918836587625283642)))) (node (node (node (node (lf 286739) (lf 1026933973798649934) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 138003608666132) (lf 29140078338083) (lf 29140078338083)) (node (lf 122609439662223) (lf 999900283083882528) (lf 122609439662223) (lf 122609439662223)) (lf 16577798361)) (node (node (lf 10403045515) (lf 1144013269854748716) (lf 10403045515) (lf 10403045515)) (node (lf 3154436111) (lf 140754334040102) (lf 3154436111) (lf 3154436111)) (node (lf 1777865) (lf 1153049059767681072) (lf 1777865) (lf 1777865)) (lf 3227925)) (node (node (lf 1220629) (lf 8043699249423435006004) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 17181925598) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 131407277777095) (lf 3490145)) (node (node (lf 120407194820747) (lf 8412697194487219961932) (lf 120407194820747) (lf 120407194820747)) (node (lf 4899528773) (lf 1153049057485979662) (lf 4899528773) (lf 4899528773)) (lf 1958095) (lf 95666437537838))) (node (node (node (lf 7158066364012550996100) (lf 1144034161046044762) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 140754333909014) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448465) (lf 999917875270189088) (lf 14027448465) (lf 14027448465)) (lf 2072827)) (node (node (lf 81605370723245044590043142) (lf 981897974504865836) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702673) (lf 124806918537272) (lf 11879702673) (lf 11879702673)) (node (lf 8389369947) (lf 122060287737944) (lf 8389369947) (lf 8389369947)) (lf 3260709)) (node (node (lf 84022336846697872777953286) (lf 1035930175722176566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873583) (lf 103363489005580) (lf 3959873583) (lf 3959873583)) (lf 15638257865) (lf 3424627)) (node (node (lf 103364831690892) (lf 9372081023002843512934) (lf 103364831690892) (lf 103364831690892)) (node (lf 15638012101) (lf 6125039690877872898070) (lf 15638012101) (lf 15638012101)) (lf 15906513073) (lf 837768495797583924))) (node (node (node (lf 1368199) (lf 783713200205316126) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 1022424878290599968) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 140748494962724) (lf 14698569875) (lf 14698569875)) (lf 1720444884832141422)) (node (node (lf 3288473615) (lf 981880382318624814) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530132) (lf 124807723843652) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1144036915261587614) (lf 999917877820325958) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3522881)) (node (node (lf 5972893717) (lf 1135024762163740726) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 7305604285601620901902) (lf 14161600707) (lf 14161600707)) (lf 2056429) (lf 3408255)) (node (node (lf 122606352326811) (lf 140752723214348) (lf 122606352326811) (lf 122606352326811)) (node (lf 14698504331) (lf 103364160094230) (lf 14698504331) (lf 14698504331)) (lf 679987) (lf 117656670355510))) (node (node (node (lf 1253521) (lf 8043699237328807100446) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 1022435873675477028) (lf 11745452195) (lf 11745452195)) (node (lf 119311441649815) (lf 140748629180454) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 14027071633) (lf 9371864819434403758126) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 140752723771472) (lf 31339772698647) (lf 31339772698647)) (lf 1876069) (lf 3408215)) (node (node (lf 50031738707987) (lf 9371873833230728282170) (lf 50031738707987) (lf 50031738707987)) (node (lf 56630687948871) (lf 1153022669206519822) (lf 56630687948871) (lf 56630687948871)) (lf 8389501005) (lf 1035914784774340638)) (node (node (lf 270367) (lf 140747018625038) (lf 270367) (lf 270367)) (node (lf 8707800064226900869260) (lf 1153009475872096282) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543) (lf 1026922978548154426)))) (node (node (node (node (lf 1204357) (lf 1144027564110495822) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 1022405086409916438) (lf 125906229469349) (lf 125906229469349)) (node (lf 8781650092566125297806) (lf 972880884343177248) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17248886969)) (node (node (lf 1155085) (lf 117653515976748) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 1022431476434206768) (lf 131403519221903) (lf 131403519221903)) (node (lf 12765696388745191374874) (lf 122058139467832) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3162391)) (node (node (lf 1243022085866012676) (lf 9371873829932193398836) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16980091061) (lf 6493893502061884063756) (lf 16980091061) (lf 16980091061)) (lf 9076870068535266394278) (lf 3457381)) (node (node (lf 10805797005) (lf 9371909873022863589454) (lf 10805797005) (lf 10805797005)) (node (lf 5436416069) (lf 792714904452071444) (lf 5436416069) (lf 5436416069)) (lf 16040911023) (lf 927837189810274350))) (node (node (node (lf 565253) (lf 1035953267681312868) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 1022431474957811738) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728595) (lf 140752387833888) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 113811198713999) (lf 1144034160575987756) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959857203) (lf 140752723574840) (lf 3959857203) (lf 3959857203)) (node (lf 122610245099679) (lf 17181409372) (lf 122610245099679) (lf 122610245099679)) (lf 3260711)) (node (node (lf 711652314142883974) (lf 963882476215304246) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523276335) (lf 1153029266142167052) (lf 8523276335) (lf 8523276335)) (lf 1908965) (lf 3449251)) (node (node (lf 18144022454295) (lf 1022401787203895308) (lf 18144022454295) (lf 18144022454295)) (node (lf 1663051) (lf 720658409925640214) (lf 1663051) (lf 1663051)) (lf 17248690353) (lf 1026919680013271092))) (node (node (node (lf 335889) (lf 9371756724247253647390) (lf 335889) (lf 335889)) (node (lf 12416524455) (lf 124805307924512) (lf 12416524455) (lf 12416524455)) (node (lf 14497235092) (lf 999895885439959078) (lf 14497235092) (lf 14497235092)) (lf 17249067261)) (node (node (lf 5435957261) (lf 1144009971319881774) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 1022435875957178438) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973352481) (lf 999917878491414608) (lf 5973352481) (lf 5973352481)) (lf 3260741)) (node (node (lf 10268893333) (lf 1144034160575987766) (lf 10268893333) (lf 10268893333)) (node (lf 11953832472922519257092) (lf 6493974567954688507918) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2056431) (lf 9060139013)) (node (node (lf 87421577519247) (lf 1022405085873045518) (lf 87421577519247) (lf 87421577519247)) (node (lf 51132727140421) (lf 999907978994302998) (lf 51132727140421) (lf 51132727140421)) (lf 2023635) (lf 125353251864630))) (node (node (node (lf 1646745) (lf 9298140884738121613342) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 140752723410980) (lf 12550758539) (lf 12550758539)) (node (lf 135804116066455) (lf 8560118009296671146032) (lf 135804116066455) (lf 135804116066455)) (lf 3195149)) (node (node (lf 1812111379) (lf 9298140893534214635566) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 138003609223256) (lf 3825655861) (lf 3825655861)) (lf 107598678076771388835266596) (lf 3277145)) (node (node (lf 10671579283) (lf 8412697184591615311930) (lf 10671579283) (lf 10671579283)) (node (lf 98531217821735768226848774) (lf 999906878945787918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941709) (lf 95666437472300)) (node (node (lf 10805829777) (lf 1022399588717477908) (lf 10805829777) (lf 10805829777)) (node (lf 1695823) (lf 891797394789285914) (lf 1695823) (lf 1695823)) (lf 7986798679) (lf 1144016568860000314)))) (node (node (node (node (lf 1204359) (lf 1135024762902249558) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 1022425977131155478) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523156041) (lf 140750106132512) (lf 44535523156041) (lf 44535523156041)) (lf 140753999036600)) (node (node (lf 9887797121270329483268) (lf 138546787041324) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 1044959919931719728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610245001371) (lf 122058945560644) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 1220755) (lf 9298194940028278063156) (lf 1220755) (lf 1220755)) (node (lf 483359) (lf 6125039685380314759180) (lf 483359) (lf 483359)) (lf 57731273498665) (lf 3457383)) (node (node (lf 12684845197) (lf 9371972927815693402198) (lf 12684845197) (lf 12684845197)) (node (lf 7047094345) (lf 140750106034196) (lf 7047094345) (lf 7047094345)) (lf 17248936169) (lf 1035923578652311557))) (node (node (node (lf 1613957) (lf 1144039658738401380) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 1044959918455324698) (lf 2751782949) (lf 2751782949)) (node (lf 1761491) (lf 7305739405685070168100) (lf 1761491) (lf 1761491)) (lf 1711436586065756252)) (node (node (lf 6420178585566483398790) (lf 1144040757645852716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824099) (lf 124808529936464) (lf 12550824099) (lf 12550824099)) (node (lf 140202699579599) (lf 999907982081310788) (lf 140202699579599) (lf 140202699579599)) (lf 3522861)) (node (node (lf 963857191810515078) (lf 963883575726948406) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 401441) (lf 122055186677772) (lf 401441) (lf 401441)) (lf 893003) (lf 3391869)) (node (node (lf 2214846487) (lf 1022413881831981068) (lf 2214846487) (lf 2214846487)) (node (lf 13893214411) (lf 1153011674626949142) (lf 13893214411) (lf 13893214411)) (lf 1153052362329948336) (lf 1144013270325116980))) (node (node (node (lf 1187975) (lf 963857187447685150) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 140752723378208) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 828753597075750950) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 9731956877) (lf 8043618181331607306286) (lf 9731956877) (lf 9731956877)) (node (lf 846777897163571364) (lf 1044959921408114758) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 193519952724000) (lf 140752388227152) (lf 193519952724000) (lf 193519952724000)) (lf 3227975)) (node (node (lf 10805780629) (lf 1135033558256894006) (lf 10805780629) (lf 10805780629)) (node (lf 13758931139) (lf 999887087736193038) (lf 13758931139) (lf 13758931139)) (lf 1859755) (lf 810734803405406238)) (node (node (lf 720663361889681550) (lf 1022418280012775438) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 100344827939109294114947140) (lf 1153035863883120662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056371) (lf 138547391594550))) (node (node (node (lf 1006739467) (lf 95661135872044) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292772) (lf 124807187578918) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9076770979996205891734) (lf 122058408591408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 12013707411) (lf 918833285130797108) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 15235530844) (lf 12416622745) (lf 12416622745)) (lf 1062977070778040516) (lf 3440987)) (node (node (lf 12550627475) (lf 8486529196882861523002) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044291) (lf 936826793993306126) (lf 127008023044291) (lf 127008023044291)) (lf 8523735143) (lf 102263641554988)) (node (node (lf 11208532131) (lf 1022413882368851988) (lf 11208532131) (lf 11208532131)) (node (lf 114912858300559) (lf 140752387784730) (lf 114912858300559) (lf 114912858300559)) (lf 2023655) (lf 1026932874152804428))))))
set_option maxRecDepth 524288 in
private def p22844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d46c9c2cd0e2e1cb436147158bda138c2b682a904d613d413f86bb8e2a1cdc35d4b138ab616fa583c21114d12bf611f8a8a95e30a4c1884a7980b6367404f4a2f8b16145a336c2d70cda211c412c5fd0fbf1634329471d8882116a27fc4e709fd1ba638e87370dd113fe29b84fe80cf019c03582b08cdb0c9c3ef42d78cda0b5a3f7c48d08f119b601d803f0bba116a313c72d0e2d174e39a866d00b50b5e2e988250fde14ec2ab86270b7e0b5c5898a2f14f22c1a571c5e90ad2138c171820d1b2613d255cc7150e6e1d0a547c15b00f529e65698a610c411a5e39c869694c3059453c4a2f8aae15a42b0804b00a21054530861b145e2a3c5788ae307f227d2547c5dd009a01442e9847f10162bf42308ae2945f01345174a618ac2012c2ab8051082a0134319863114c228bc54782ef15712a3e0278a8e94c31f543e687e50c5712bc315466f8cde016a346c73b0d19189e41282d70fde2c4c530851d0c4d367e02d80991b3b19dc33546278bd215a427186270bba11541aa84f31b271c5439b87430c7929862da861b1b2603bc55c8a611545364e30d85b50a762ae45518d9300f6059c530c34114c1364e2ab804b0ac6013c14f804d15722a8c51789f5151e0bbc14587909a3b03d40984b138c6218d449889890636258a397c7370e5e174237ac7350de919fe39c867e92630c8419389308cef1cec33b4b079b3a2982569c16714f303b403d498f8fea0cc43f047ef85ae20942ab85bb0b721fbc01e803f162629e42788ad28fdf03c42e9861f04c21fbc03d8d250aae176c2e9851700a218c431a898f0fe71fcc1908844931f2c4c547850915c520962e985570a7216e4407c3b10c391ffe077807a85af0b5c56547ef8ba618740b4861e85af174c3f78621131e0b5c0b38a6085af263c2e987ef0c3e14e429d82d71b2629843ff8825160d1ffe2b085570b7e2bc43ff80ed00f634740258ae3082a27d41fc880e931f174c3f7861f1572263c6cecaf109aa2c1a4c7c5b506822a8a412c633095e209421984b3131d27462488620904b209c412807a8fdf1fbc30d89d09b3734bc22b466f8cde044c395869093a3177431a845705b20c623ffcaf10ac200fc01c83ef15a627441ec87fe8fdf0b5c2e985570b7616e430e80f1076205a431882611b2e18d41588d9b06421fba6cdc5630aae349403d8d9980960a92356c7350d59365e41d883f00f50b5e31a82d706313656072807a9b2718c44d68635064226026c8c16900f50b5e2ed85d30a6e187c16b85009b1f091c1094d8d869e0d2422a4d8b85820afc1e04d898c62166c3294d878c62180c2c986528c8b18cc3224d858c5e19126c1c0ed03f11bc639b86f09b031104251471f8e5a1c7a6bfc3810a2935f621c84949af71d043854d798be215fc3274d7781c603026bac55d0bc212a26b9c36f0a1535c615f84551adf0d7c0174d6d885210526abc3af00f533be31a8ced061e33bc15f82c11aad1b3e18a86350d9d1a8e39c86a29a6f34dc02d4ced8c6a159413a827719d91b2e38386ca8e5315dc2dc45498e521522328c58d0ca135562c8829c9a9318d42f282bf05823554255474b8c6a12942f283108cc3198439f470f8c5a0eec2b78d488dfb09c42b346fb86ce0faa333c74d0df5125e314874b0e9e199c330873d0dfa125a331c6630e1d35ae081813e9ac715c46b1864e8887110c222802e9ad3098c15844818c6a06446a8447b8902175c23d4d6787960f1c0174d6589d216541c086070a35358e69d86409ac3096412985009abf13a427682348e4f199c39385489abb152439e874d0e4d1c0e33187028c7715bc258862b8c56345431d8d5b8e7a199c37d874b1a0934561de85850c5617142e4864f1a2a12526acc7410df9355e1e78d55879a00ba1e0c3c5078200ba68acd150df935066a087509aa713ac276802e9aa3111c25b84aa9a9f17cc32746e78e5a1b9a6a6c189031a00ba6a5c43f08fd35263a786610dfa1d2c333873d096218ec2e484949a8f18d469f4d45840e08ea6a1c0bd04e20a8269dcd3b0e95350639b871c82db05b45f5464f8c56193a69fc17b062134f637d8d3b8e9a1cf269cc2330b2e08da69bc72b0cdd34d61a4838487cb00fc04683e5014934ce22384a48203040407f85e69a630ae41844d2f8076058403d4d2d8a220ea468f4d2b83fe086a1a6c051069a0efc1c14d2989ce13ac1b44407880e0d341c14d2787460e941f54d1f809e347a692c04f04ae01ea691c49f0acd34861e185669a3f08dc01683869a3b01441d4807a8d571cec3554d1984a6346268dc16503f1346602781ff046d125e24b84990b9214fc3214d17876601ea0c7c59d0835062e0c5818f005d3456330874e87c310841dc83e099d733ac2554d138842137267dc4e30bda15b467d464b8c5e192a688c48506aa1152687c4e709fd343634d87350d05342e15382809a131104683c633078612a2682c62b0b0a0ef432785cb0929340e31786cf8afa192a332c6650d9d12d631984b499fb18cc67e4d0189ce0d9c2824cff8bd615c431e44b5888e0f2425a4cfd888e0f242544cfb842213da67cc42109b133de31586fb0dfa199c330873d0e9e18ec29e864e99eb1d343a54cf38ae21902678c12905c133be25485e5061d12d625a84a299db12a4675c44d089e00ba1c5c34d071533a61dc836f07f5) (q (ReplayFast.packedGroup 6 0x187a705ccf5092a150c3274e0988821152703cd3b0c79381610182189c070d241c14d71896637442108d710e8d3806259842119b935be09482bb1ade116a6ffc43f08a937f621f85e69bf709641194df982c20c026fbcd59092937d61ab86cd00b537ce13882a48ce31c0c3384df1811e02fa6f7c0fb026d37b6189830e9bd709841804de985420a8c13782368dff119c37886fe9b7b36f46464de78d620d5a6f2c4b31bc715bc3204de18d2e197a6bbc08f1aed377e04780c09bbb12143124ddb8786128a6ecc5791b09375e1e48d809bab10e46e9c4ad19e537462598dcd8ade190a571c57b15c5363e2428ce88df715ec1e186fa8e6710843994d7d8ade12c468e8d3d0c8535ce07280c49ae3198c26c4d638afa361268ec439096233ce1dd849499d72d8c0df8b4c99d307bc26d4c43877a1252578c3bb09312b8e1b38d0e94f3111c25144138ab2104a530c349070d20961608d708e9b00c453c47418c522b8a39dc6291ac51ce60258dcc8e6f18cc67547358bee35ca399c58119d11cc63198c428e5b18d4578472b808a3472392c26114c11c8e3168d7c8e2700d46c747078c5233ca279c4e309e5142e272850a842b00d410a4213806a084a1acc03706b10d5e01b835686b700dc1ad409d8062027204cc0310131026e018809a813f00c404f4133808a04ca098c045026104be022812e822b00cc08a40a9808602a2056c043015902ae02180aa8163010c05840af808602ba114c0470451089e0238226823300cc08c435d806e0d72115c0470455045e0198116822700cc089437380920dca1bac04906e90dc6024837086ef01241bb46e18e821c4a363c74d0d8d004e39580128daf1cac36b46b78e561ada357c72b0d5d19ee395867a8d0b1cac34246df8e561b8236dc7350e451b5639a86d48d6b1cd435a469b8e6a1a6a347c7350d1d1b4639a86de8d8b1b4436246bf8da21afa2a4c72d0a911b0639b86c08d9b1b3436d46f98d9a1be2371c6cd0dc51b4e38387248d731c1c35c465d8e761972358c73b0da51a9639d86a48ce71ce435845d18e661742338c7310ba1016e339805a8cd719c402d46698cd6016a32fc66900b5004e32f80128cbb197400946438c52190a320c6290c8112663168498893718b424d44958c5a125227ac4e309e913de27184f68c6318c441247df8c621f7a6bbc04b1aed28be2748a2e9a7f10a469f47c38aee1f0a16bc62f05ad194631886509a8b013c6a24d39809e34e26b0c4e71ac134d60288d349a8716746a14d6b809a35aa6e7c5851a9d35463198d509a6718cc6994d318c6a34c2203c051080d34ae1298d2a9a5b09646964233809e08ca11ac04f046908de02782368477013c11d438780a20e1a1c2c05107090e0e0288382871301441c4438b80a20e2a329c6310ca5195631886548473013c11c421b807a086a253c633094d129631984a4862318d418844ab8c6612aa251c633094512a631984a89b0318cc6c046498c5e1922105c4ed04150d4e27583528187012c06140c78096031a28dc4e90a3504e602681388277013409d413f809a04fa09ec04d0279031602580c4817f012c05f40c180960302052c039014904de02681368a03139c280450389ce140a28cc4e90a31145e27485168a2b13a428a4219807a0862110c03d0441087601e821c843f00f410f4369807e0da2184c63506110c2e31a830a861b18d4186430f8c6a0c3a67fc62919fd141627385048c8f18bc3234dbf809636fa3fbc03d0fed13fe2b984fe9aeb18cc6ba4d5f809e357a694c03f1a51373605f80911b97024c2b3411180b60444346866a9b93179c08680949b8f1124225802e9b8b307c65584d7196102562af855d012a354a6e1cc1f19260d046404c3f836606b404480a498730bdc6ce8211187e142461c4dbf81ca0ffc6df4dc18baa18726dfc093018109fe2b6821104fd35fe300858f09d214b46bf4daf9b5e014423d43fd877210841fe4dbd99360d0461b4dbb8c0212343104db9891a11ea6d7c60108f611f41a783849b5b0f2c05d80949b4317646bdc61d0c3e05a41804d3f8b1e0efc20b4c438882179a3fbc063004208723e1c58f085216fa2fcc58f0a7210b42dc450d89ca160c2fc850c8e7f35ec39f450d844a14323d5c5e90ad218f6314863c8ed313a46d6466d8ed219b419383210f851da633682d7104a1d663fb831b0fc519b66d18daf0cda1c5c6d083270f551c5e2fe8d888cdb0b14034806b0cda0c641808c428d871b0c35ec72d0d7919b63368daf007e13fc16b82710e2e17642fe8309062234fc0c381990eb21da238bcdaf007e13fc6c487170ed320ec19387d68e2f36bc6c48069058a01ac180866d0ed2187c2b486290bd618f43a2872d0e2e138c28e84f504220c9c3be476980d20b1403583010ed1310e01d803d180731245cf82c919251da601e87e30f0e0bdc1088c428eb300f4601832d0eb21da410884af189d300e01e87870ee608440f78c029407280c53482c9154936de10887869b67163c2dd4da1807600f46d087be9b5f36cc6d74db58d4605ca6d9c32b1b630c9c3c74daf85ae20943f183230f4d18fe314863e9b5b14b42ff8a2e9b5714b46d4c58b0b751bae39686ea9b3b08446ce471584221c526d3c2c30bcd36962f2845a9b4700ec01e8da185720c4c1724d9d8ada138c2f682b505ee) (ReplayFast.packedGroup 6 0x3dbe2b985ba9edb182c0824f6b82d23492318c6590c613da61d383829ecf0f5c1ab4f65888212923b9c7750ee601ea745c0491d153d8e00b801f00f5005600a801d00f53d1e0ec8f469ec30f7404d4f5f876203bc21a4f5d86960da27adc3b1080211a41c14f598c0217fc1c34f5780920d1c6fa4f558b2a145a046c14b1cfd022e045808d0acd3d1e2368f469ea713ec1b44f51851e02a277bc2531ded3d3e1fc80aa9e9b070c14580a89e97070c72d466f806619ba7a4c3470a120dca7a3c15d1c813d1601c80e700f53d0e354867b01353d062cc8654852f0a4c14b85668a830764720428588c204c213ec27d0a820a12723c035029201141d08e46820f11c408381389e7f103c1c14f3d84ca09742804f3b881e377a79cc43f091a1162001c6df1a6e000c1b84f37886a3cd62bb83f29e67024414980c29e630e8c2078e029a2f03c468b4f2f852a08d401280c29e5b020c0544a9395260d045524f2b811e354a794c04d0206354c0bc81369e4f03344f14f2582863c7e07a812e95fb3c7c57e8a749e47037c04380be9cd3139c2768e689e4307541524f1f849609145314f1d81a6036c4e24f1b85b63aba78cc08701852a2e78c8a9f04822a2a78cc24f048a29ea784c3a71e113c5e0658d369d5f139c2768eae9e2b13c45274f13828a04c2788c6d70d393c3e0248045143d2bce2ea85e109d213ac23f847d08020e12572cae509ae13545794ae595ce134c5724f0d89ce13b412f821c9e1710147364d299ac634a2335c6d30cd53c2627484eb08d20e1a783cafb15de135c52f4f0587560da26eec03b1bb93c0e53a8a1105922ad2780c05b0d9a0d7277fca6709e22a9a77eca57155e0d0454d4efb81d610d2757c25d04392bd656d8af508c2289a6eec0fd0112354a4fac185030200ba239c04508e62d3237bc54b0aa60a82289c4890dbe1bda239c9f513e201240238b7d16d211cc28885130c3a187c2378eae9a3f081c1614473808e2da40248b7d13ea27c46ee82370052081c2398d1f02753a0e0ae8e829bbb01245be807900ea37745c3846f070e00ac09d4ddd808e2da412b82591bb911de36b86f688e711cc23b85e69a3f01dc03a8d1e9df3095c11b4ef783fe08626fdc51b1bf6145263fc50504be343a598cb31188e09ec63f4ef581d203c41f74ef38c1a179a778c5771ddf10cc07383f09ddb03846f84eeb8b5e16942b34ee9809a012c0f447378e6e0c3a349c5250da61a4a773c35f07d535262f28d488e6f159413a82770e6d04b60968be09dcb09741104ed38ed236ac77182551da53b8e2c5852d0b713b8634286a88b8717cc21c85c29c0f381c32745d18422174276fc4391dbd170e2578cf68b83170c2a585c08e6b139439a449d8bca127467683109dbf12bc69ec6431a7a310a76ec15b0279352625583cf1a913b6e24e8cee9db30ee41fd4ed799ea35e276ac25b05613b4e07882b08ba3399415a85d09da3097c1104ecf86de373c3a986eb07f53b362578c430e061d1c3204ecb86ce13fa764c1ff04653b1e1e183cd06d13b1616e845c9d87059c760c0ef03f13afe2208e288f2b175c31147938f261e5471188e89d7b061c6844ebb888e341a75cc53b0cda01ea75bc52d07113ad630785e69d67070c7384eb1851e089a109c2c904253abe0ad86130dc704ec082c107020a179a344c6e30d113ab613782310b2e0a7234bc6970cbd0fd607a811487db0fd42a883ec9d570afc13a830e9d5314241144ea7800a026a34bc6970ce604bc11381b5050e02fa752c0d30062011407a866e9d47154c2b283f09d4305940708d5689f30ebc2bb84f888331b8c35044138826106274fc32b063a0c8c499467d86ae1b3433e400f825e003c1134e939d26044a74ec2630c3d3a6e66f8ce509a2339a74cc44102fa129274bc3a907113a562eb84569d271b3434a4e91829e39fa747c5590a960fca746ccdf09aa339a407c3b3101d3a2e1ca85d289f313e41b44e6181be3982744c1130d1e1a0a743c1090bcd3a1607a81129d0711bc09d4e819c8a044a73fc0f7022539f63958e7b8d3239e634681129ce301fc7384e778cee1a0273ac1151c9a04c2739c06f086939c60558e710d011a9e07c817502621a6c3534e718cee026a737c6a30ce939b604380df018139ae1e484bb095539a612d821c9ccf04a417082e504ba086a732c2b505ee0b32731c0ed1a35355e01f8d56802334dc02d869d0dc604cc00883709cc3021c0524e5f957213ca72ec0f9025d396e04180aa9cb32b5c542850915f1395e33586d30a4d3956086802e94c30e8c5304e538cc218fa728c1590279393e08a8e4d8d1a1a62725c6c1059d39261388e369c8f092c69b4e458cf61a42721cd370dee1222720c103027138fe2ca86070702145271ec2110bda13d271dc0d3013d38e610882cc9c6f0c4c6984e2f862638ba71acd670acd151e2a384949c6717ac718c5710c8538be15c830a9c5b057409e45d18d8a1742715c257047138a609484569c4f0d7c22a4e2585720b8270ec585084238741fe4e23830e33ba710c1871a0d387e2ce85669c3b070426e4e1b8572179a70cc73f09b537be0928dee9c2f15a42f48642818f02440634e1584ea09dc2214e1382521172708c16500f536061e18d809c1f36042a886449c1b15c431e4cf799ee125429f85430c8634ec327452b8a56))) (q (ReplayFast.packedGroup 6 0x41f600986a902e541ee1388ffa9b1715dc7fc85e31b161392825c12905c938ce719821120961d0a83cc31320ef04a471250758852163c3944e1f84e2387a839c4391885112e225873c9a17025c6854ec59a020d9c762507181ea19ba837c5750c9541b618b8648889718b422544e58c6a1392807c633201d34863198d209f43020c7d04f4d819e3d32819c57320650fbe2bb83ee9c7b15b471e4ea180963a8234bc0470d2d364e2b68e3d0422364a835c5770b7541a6049834aa0cf0ec421a457988521042282c5790a09063e05e818e9f8310847e050658e16136282fc08320bd39d607a8e74a0c72ae4321506186920da282fc1c30d4d41762c784149db3108476c50338b1640ca454c4af096622a271ac58f1c69049e22a845706c6049a82dc36908b541662428454824f049c03d50578742174a82ac5510ab216ea28cc58b0a31414e05083c507e141462b182a0a09f181c23e415782ae04ea826c58b0c0e14a428a504b8d820b321bfc37f0a3541261308d2e98df0bc46375047809a012c0ef4e4b9c961d0a822c071016637a22a3c7430e7a1cbc3338546827f041409f4d3b9b9a34ec6e75043853609646f4504182fa129a81fc15b027529e61e18a78a07b1aec13f503b8aca0a82687c5731a1d3cbe12a8f2ea0730384060503782fa34ca81ac1911a65129e1e484a68caf15d432b8d84894f12ec2534d33896e34ca80ac56509513fd60ab8ff49bf70e0430385951bf51c9e2c784290b79113e6ba844f09511bf62198d2489cb164437e444b89ca0ef4393444988fa11ec2ee85e1089611240289014a06714a42de503182fa3f92227c44d089e405680a8566a05f15dc214900a87df10a41df83eea02f03d40a190169e8313147a0502d83d606aa282c03f007a1412815c59b0ca940a61e183f0a01b15c470682a904d640343a250278d8a1d22812c17b1c5d408e2ae85e6a0430f2425348f992ae0c8c47c4ded857237b280fc271061940762ec8622859f0bdc167501b809e014428d4227844e1ade35b869ca033298420850179c9e04ba6d3c02b005a369a80ac27304de00ba809c355012e0fb2808c4470bcd1c9e2c08726a01f16741e48566a01b1af4140500b877e0fc2690c5771a41402603a806f0561401e07480a4a00b0984158434b86960f42801c60108f9145e2ff8516979f2dc460c81bd179d40064b1832311f90dfe028837f005d3ffe026804b03cd1d2e3a58565094d35866b082369ffb009c0604ffb82f60c3263fc50518fe08627fcc271062137de6a784391bee1d3a7fbc2711a611cde0c887369feb03ec09c44f58ad217a427a4ff3889a0f342514ff19d56086a7f7c2a904d609fa75cc5391d7120962f2882480030e4c00046f3829e1bca7abc38f1ead1b2e0a386ca88ef0e4c23b4fd187423f42151c1c305453e860688fa09f4703447d14f4d81063d32759c0cb1d653a960a28ea49d9f161476740038292000a3efc04d0fbd3e960688fa49e9f03447a74f4987363d22142c14905093cbe0718f2e9fdb052c0894e71819639c2750c2651d413aa61228ea8842709241094d73880a35ca7a9c3af1ea53cee0ed8f3a8e6b160439a4feb84b6086a395c1430e553b261298ec89e67038c7994473808611ca78cc0df1e31380e1d18e0285af153c16b4d35874634d2695c03d1a553fa62ce80bd054919462fe86509fcf07dc0fa807a9fcb0f0c2534d9184c236427f1c369004e02927f0c25b043111de0a4834708c20d6c23b84888e431ac43904011874a10041c4400388c203e4099400180921184008800300021a740994d7383ba35ca7efc0450292174a7eecd0f0435085612284f103fa08527edc0e301863ccc6e54fd98bfe145214cc2730532372a6efc0e5080a076c6ef4fd78b1e16f47eac551082d3f4e2ce84149fa309447e7c1550ba5001e01b86d50ba6001c1ab4df181c637c275bc40108d23ada7e6c1b91e593f2e07280c29a2f098c68b4fc9805a086a7e3c0f108693f1620280e50869386e2c783bf0fff15dc2b343df8ade0eec25883de8fbf05643ff46058c0a1f7a328c6590ca1060e31a8e1a82ff060c0bf8d529a7f15dc1df8d3f1f870a5c07187389f830ee41ef4fbf8bae18827dec4eb09d217842ea84791f330e941c242a39e9603e47cc429b8546156c14d4ccf894e12a422384ce820f05640838139089e128a2a0c0e11bbd041e0ac81070a8212a25c2cb8519ae0fe46674fbb8952073c2514fb98e1233d46e74a79896e29e273dc0f51cf53ede0a18e849f6b19dc7c44fb38ae61402743c07500e207e273cce790db91b2e17d86cb025d042e0858e869f630f6c7d7c07f1f5d34062bd8d009f5f032c04d4fad83fa089a7d5c4d318f93ea61a3838f06ad005e00f801702c60ec403d4fa7874e01ea7d2c0831e9d3e8e1ed8eb29f43071c7a74f0b83ba3c2a7cfc3a508060e0a7cec40f03aa39b233ec3d90cfa3e327cdc3b51f2d184630885e69f3334340974f9782ce3d12379c4891cf21bca7cac46109113e4e0b380e11f2307540fc4f8f87ce10d27c6c0d707b2026a7c5c0d707b63e26040809a9f0f099403d4f85888212a27c1c1671f0303840fc4f7f8926132278fc16703f11b2e365869e9cf7050c73d8f1e9efb095c1804f7b839639027bcc1cf03f13dde03f80cb01553dd60b380ef1ee706d40fc4f718a6e) (q (ReplayFast.packedGroup 6 0x13ac30c85b90b76191c13080f1046e3d8c00a866d005e3e9c4228ae1951a142457050d39a9a3c8458850d1831a3fe2866c5e108a908963f28845044a1ea2790c5e10c321152783cb1115a213c453b418d831206346a94ed78abe178c76b4d4d9a9a185c30d84e909da099411b85550abe0a7415280e31e42346c2da8f069e4315542af829d0b6a3c1c7908b0c95430a245504d4d8c36099486883011a9a4334429c8d7064a214a6a6c7a721a63a7a3d3c55f0bc613b427587a711ae1ea418d88e51a9a0c42869c55f04ca186c8688ded060143462f090cf82c2115a866c55f1c6e3a7a865c3ad0aba139c2a684eb07e20da2864c5e309ce13b418b8e66a18f178422c50c586322b1a861c9b9148e09ec52150c184b208d285fc2551abd42f62f1831903460b8a832c249049a2992554ca7d0a122aa2831c3e706d13fb62f0845a9fab2b6426a8ad49f7313a4275846f070d05fe18c817f06213cae1f880e91b213c5630c84589daf05fc1874e0f9e2a290a6e6c1a1032a02526dcc4ad134d264625784b31321335627684eb19a9365683184f29adb037c03d4cf994ee2a8413d89ce99bf09646af4cd593ea35d2668c19d023e069c04a4a939526292a628c4e709da3faa614c5e1184f0eb422b4b4380123fb23f5c1031e551ca62a9855b0b751c261d88d948c073144646827b1685171661a8ce309ae33722ccc54b1fa9165626a84d319b1164e725864289b3123430e44bf85b20c0225ec5390a7601ea25cccdb17120fe4668446b99be33541fc8b8c8837106c3fa805d090a12e43f584bd0fce196c028804d17ca335470784630fda374c25686670e1211aa25ec41b21121fd225cc05d00a201346dc446b80a2012c26c8cf9083a104c3f4441b80ba0144026841b0fda11ac2238601090511ae20d87ed08d61fe402e84850fd636043f384b309721fa41e485c489733ee467c446b80ba194220dc46b0fce12bc02e80510096121425c87e908260efc20e841b09b216642ca87090b261fe225cc4af00ba014402683bd0ca21fe42c28df71b721faa235c05d00a2012c242846b08261fa4210837e88d7121420e837f895e180c832405d897a1fa42c784bd0fd2426c3fa84b90fda15d43f3804f003e007402e80210e1e1b8439e86671a3a1fac25f846b06fe1fe438dcd7910d51b862b78645895e1902301cd590cc2374c2e48dcc8973426c3fa84bd0fd212141e484b90ff215d42e2c051009e012c3f384b30b1e105420e84d90ed21c242c9ced710d515d62c7805100960efc6b644bd897a12142ba87f50c0617242e2848d0dc21fac32284d90e1a1c243788cf508ce373c1b785928c8b12cc32243b987723b3a370c4210c8b3b2c3f34603890a35c43f38ecb0979164e3fc859310d512f625e87f50cb612f43fa83f700ca017c3228d63086912f625e87f1009e1da4301886a897b1fc42b485e900be0184028804b009a164c4358659091a1fac1b78b7d17b23b7c3f684bd0ec606f40fc8c268c8b1fc42ba87f5009e1da443586030cb217a42428d710fce1ca42bb851d0c8a1c6c39a848d0fd519162b485e90dc219842798e1706aa12bc1f583c30fd9180e2f483f7090a1fe46bc8d710e9e1f9c3308e17095e12343f6908d099d15d62ba86570ff115d632d864d07ee123426385750c89164e2c98603203530860de8c2107f230a285dc52d1fb142e61d38e8308de00ac1c150b782c603ec236813a9f4f01447d350b5877e0f9c1a484149b9b12c46e644a38882128a811c3a5070d12ae3199023095542ce1e580bb0835357627185691aba1eaa2b5c56b0bd212c432150b184be086a857c2bf04ea0c42856cbd3037a2dd267bc4390be633da855c089005d40463199010a15300f401d82e29bdb05ec6f64579877e15e2394c58d0e51228e2b484b30842228a7e3c5b91f8e16ea853cc8309e230f22a0c1cd0a81382e3338e0aa14b16142c388daa02b061c80a8deca14741d481787c301d235a2727c0f50286393a850c5911a4136d66da868aa12315dc272508f8a6e1702335c6c105a114963358524a0b307045c54f87874e0e1a689c1ef1a25128e1e484b909452f7e300862294f3196c6ec492fa0b21362451c5e90c861cfc26e486b914621ac192892e930f068c22b49859c8a3eda4bcc3f917bd25c61d98f8692d72e340de8be492cb12f432848a3a136261484888a30e7a423a451d0a112ca228c4c38a7912e2199c67a8dd51b9e25e4820896aa143261484888a3130e29e44b8908d12f2170c68a85e912d641fc4bf509f82fa341a848c4b3095e25944bc908d82fa3422451c9850ca242342b888a2a11b29e44b884c5097a25ac4bc908b88723b3253cca7921362612844c65b1ac529e6844908d12ca130c4c3908b213e1cf43338cf51a0a29e44bc508ba12212bc845509f9c2e3b2c4bf508da11a422431d903712f142264b584c1211219444c3507f8ae60efc1b3907ea13b12bc70b509b8cb642662ba8d849a23344426c509784120b0a84ac26f201d424e21f848d08f942462578d3312f1423e38388a2a11b261c261c4c30ca1422e0be8978a1130c9c49749299252249a148c255040a0a4411949299c7e24a2843c5fd0ca9003e34d86b5001d421603f80a8827b04f409b86010209420e1d6803f0096038c6c85081877e41fe21483ea8ce318b46ea84390ce1) (ReplayFast.packedGroup 6 0x22bc27389990bc613b47338915043e2c1a213c4d10bc215740b584a906d61554053841d082a139c2a684ed084e26644cd90c90c9622bc48a821f0422290c53781a52195109e1c880d1095a109c376867f1f4105fe0da817f14aa29646a6c46d0991194e32984c69a8f139c27583ab20c5335657483f915b52b462f485691b292b3e0ac8f7a951b01340818a8c959b178422b4abb9cee0262553cee102e922ae45488aa905720ac257884294eb18c42654a4f85e21e42502ca75140a293c0d18aba949f293c56784d3159a2b4430c833d154d334607d8d52956f077423f40fd809603f2554c4e909d6408a546c4ed09d600e4855429584aa0a546af4a778102035404c4a75821e3fb24eec047048a19a2088c0f5022122fe0ca80fb117d25862ae854d07d6398245fc04d012905e60bc8d5291730c9c46347418bda17ac45c44e1819a03644ee4317807637320c6c03b19a105fe72581b70372275208ec11d02fe0c5c27088530e820c94279818d10ad1e9e2aa855f0f0f012c02782a48e8315542af84e91a3239a414e44e182fe1d0408e831b121a0bdc27047418abe178c6a34317864605fa08ec17f064604743d38852844b1234311411d8aaa157c274811d1a320c5a08ec2250bc60b8c854817f0aaa157c3a0804f1e2a0a8407e831102391d0611285e305c642a40bf85550abe0a74152804b01fa1cb408ec11d1aa602e4279c325063621b2270c8a709ce260c11284ed043e2a34486418d8abe178c188817f044a0c942708aa10f1221343c3818c89c3139c41d8d9910f50c5e628829c82ff1d0418b85550abe138478a8f2111ae0a9427489610fc61f94273895d044a17544508c510c4613cc45f817f067a07bc5548eff10d23fa469a48bf89ce257411285e319a905fe628855f0bc622fc171817e917f31442f180fd08a61cb485e8e0e89e71d0418b84f312c51d0627085b3062e15542af84e11e2a3c8446b82a50fca139c4ae82250bc622846288ab714ee2b2419e821114be242485e82e301fa0c4218bc4e1062e16cc6ce43178e82138462888a109ce257453a8211062e2b1a3a0c2250baa14746cd44e1917e138432d896289c315542a68d4d09ce257411285bd083a17543d587470cc6188c242874115220cf42704741844a35342ea8623090a139c4ae85550f561d1c331854d0b7a107419f84e18e8213826a6c5550abe353414e8f2111ad22fe27484ed1e5608ec45f88d69e5708942ea85550abe0a746a6861e9e431f8c3f2855f0bc63a7c1948311031a21a266ac2df1e411d063f187e519a90c5e18b890889e7139c4ae85690bd22b1c3d587450c4e13d4279820d1e56139c4ae82250bc63c0c3a089089e570d542ae854d034e2c0c4e683f307ba24f266ac4af19aa255a790cb0712113c5627484ed04aa08da6cccf15009e15542af8d991e2b178c8684e5988a6188a725ca170386275a07ec03b09da13ac04780fd005d36762a68d849b37196c30f4d4d89d213b4697c259046d2b5650d8a2b0a12287a550c2f7151b084453348bf95422a32335c07700f20c02323ca59141a272c7528a26844b089433582250c8e196c694466b80ee01e48648300844b191c6a685e1044a212433588bf00ee01e47148300952b392c56a49af9b36294245fc4e709d6191c1b48d4d044a2124335896309d226bc4d6880f007e365c2aa85e10a9a115c0b08dc1117e16f42148433070a01ec46082fd124608446ce8a630a1229aa45fc5b7117d19ae01f84e709d60eb41b485550aba153454a8f2b0b7908966a685550a9a19ac11286190b71089627384eb0c8e19ac1d68369044a00fc6a68a958aaa15342198d910c3216ea335cd4d1b8208946a686470aaa139c2a684e909d619ac1d18d3506d210a42de88bf84c215742f0854d07e2115c0748d2e8cd7089454a866b04c222fa57cc39507262be245fc5e1117e433c18048bf89d225842af831b1c6e21aa335c4e909ce26ac2f489610c8e35342aa85e10a9a13ac2de83ab06d2115c219810f1a5e22fc17e8e0d12421d0c15a82110cd52a56112880f0c8e365c6a685e109ce13ac72c8a9507263c5472585b707560da422b83d307ce10cc69782fd1e42366c0a9804915fa431c28489cd14ea2a7c06a90c4a18f298c53d89bd01b2431613d874c9e43365c6a6855f0bc606540d1830f218a142453f4f159b2e353432385550a9a10742de82611e2a01dc18085e11c513c5601f872509ae366a725caed0a122a0a6cdca450a12297254ac80f14d6191c6a682f50aaa1784273854d09d6366c03c826105fa0da42de8a9507ce115c4e1810f04f622ec44788a10bd20ad472587aa9b3735341128647007e178427384eb1e2a3c841b490c70866366a863c5550a9a16f456a872509ae2942790c64706c6264456c4f159e2a01dc75f83009e2b15742f084e70a9a13ac1b48d0908ae3774697843307e108963238d971a9a17542aa85e10abe139c27484eb00ca01340258051108a0da4570861908fe15d4411881706de2a04152822495c32b84588480f84ba13b4273821a8c8f191c78a880f097f058425f4f159a9a15342aa82611e4216ea6cbc4e909da3be2407c5e11e2a35342a685550b7631442dc80f104c2175440784e7218e05a47838d968c8f43346a685550a9a186432383b10b71191e0b490d31a9a15542a684e909da)))) (q (q (ReplayFast.packedGroup 6 0x3a844f846538baa1882199c3af015b15742f084e70a9a13ac1b480ad08ad05e60bc833313e20eac07783f709ce13ac1b485e108ae057c2748d35007e012c3298b0c866705e4077816703f205e401f84e907ee34d41d58d2908a603bc3c6861b02ce06d425e804d0096013c4ea89d313be0ccc4ed478d82ce03bc2ea85550aba17842a685bb03f23eec3bc87839b22187a3bcc4e90096013c4f089ed13ce276c284882a82f30fdc01f855d0bc2178c2a684ed09d605e4229891507e227c40258e6d010e07440e68e548cab153422989150aba0fc42ea861f13e2059c07383ad007e34942aa855f21060a7478c41cb8a9a114c48a855d07e2039c0b3803f039612f402589e882f327c407085e102f2057c22b417983f2075458640ad83420fc202eca05015a01740bc46538baa15542f081f90f6a074c683847f0ca5017650280a700ba02bc2f0845709d20fdc69a8cd5039717842a684e709d60eb41b4855d07e2065c254878c80bb28142ae85e101de1e0c22b816700ba3eec0fc405d8bc2115c0e580ef07ee059c6a384e91a6a17542aa881b03f206d402e81b1039e05ec5138a0d0caa106c73d83310239017603184e709da086c2f08457009e0fdc02e861b15fa1de43c6c48d0fbd1de60218a2713962b6c5068b0901960e54343433385de39ea02ec5e305c603bc0b3819903f2029c2af81e906220ccc02e4657828639d2199c7a7217a195c08e833309ce1de43ce878d15421e4240dc5e108ae059c053803f0baa178c2ed8dc90f6b05dc0fc41cb875603bc0b38d470f6a072c0fc47b589ce13ac1b483d307ee00fc2ae85e109521ed44e58faf0cea19fc35180cb00fe0fdc3da80a7009a025407981670ca204740fc81b5210a28ec19981728f6b074c6a64783940a351c053803f117e281422984e907ee34d44578af50bc2175423f80a709ce13b418b812900c6206c10e87b50f06084453948af88a613a469a85e10baa11fc2ae819509521f7e31884c682f313a41fb8d3514a20fe45298a5909ce13ac1d5836907a6351c4dc8faf0cf21a3c2f0817913f2115c0d58fb71e8e285a0bcc6f51a8e00fc2298a55072605e450b8461029212220bcc11f024a029c0268f29012902b650284e9015a05e45288d350fbe100452c47df89d234d405385550aba294c20b8f0914aa0dde2688a5682f3281427384eb06ee0eac6a3836907a605e44e18e71036a03bc3ef8a1f02b207e23efcfaf0cf21a3c7598fb7146a065450341798756351c07780a7007e05e4376c0510baa17842f185db012a047c22b8fb91b9105e60288a6f02ef05dc0bc4377940a029c05780a702fe262c0d28abc82ff15542ae85e109d234d420b8f0908ad02b6502817f015a0dda057c1a1115d02b605780ad0aba0dac2aa80a7082a157c27486d11e2a2a5454182a5051e23c2368c5550a9a16f2056c5e109ce13ac1d580ef06d20f4c0568e71036a1b4478f84568da302b427384eb07560da41e98e71036a03bc08bc15f03f102b66a38043139a0e5408b89bf019e093c05686d102b2072c76046d19a8e26d40ca89b30d0f050c83840ad819e0eac6a3803f136e02b44da81c31e961a0c347869b0da102b64db8083049e033c1ca80ef0086029c02687df02b2025407980fb136619bc0a689c11a4a09744de89bb051607f40568ea90d721a1a08bcd470756029c01f8117136e020c0e386ed00aa02ac341868f0d361b444da804d012a1c9407d89c1029a26ca376cd470dda0a1c85f828f1379045e6a38117039e272a376cd47014e00fc4db81c7010602c4341868f0d361b444da804d012a03cc07d81131365045e0778a6e815f02bc06580cf0dda351c2da89be815f139c27583af06d20f4c08b86790d063ebc37680ef1a8e16d44df89d1015a02bc04181b5136e29be2f081f9032a28ce0b3845693a30a1c1458cdf1379045e27384eb075e0da41e98117036a39c43768d470b62273a368cfb701f226cc1428a32822f1a3c27385e109da1b44004807f01061bb46a389b7032a066422b89b30c36045c8588a028da31b4427384eb075e0da41e985d5015a1a0433b809b0dda03bc2d88d1b13a207e2519c453138d1bb64e281a5157d1b4627384eb075e0da41438cdf0da22a0c1458a9704c615742a683f101ce0ac2368c28719be351c2da86d1006226f414589be8da31bb4077828719be010c53d899b14fa09343688f1f1509266e0778d1a8ddb03bc021828b0b6a1bb468d8a908ddb090c3688f1f15311b461c98fce86ef139c2758a530756351c1b489b907a600c403f80cb013639c433c8675036a19fc056828706ee337c522828b0b6a291a1bbc68f0da2010c52e83950dda295422989f91f6e285c1bb8a49029a09442e943779b2e29741ca836b135e0ddc22f8edc8ddb0e5402185e1090a3f4422b8a491e36290c1258fdf1bde285a0bfc6ed02fe295a376c17f140a029c20e86ed115d266611b8afc9317029c45746ed834a2b020bfc0a7083a28140bf86ed115e065c0d28a32922b178427384eb184e0da2457c55d09ce153427583f106d201946148317823e0c5a376ca31084e10742ae84e70a9a13ac1f88369075a134452a4427833e292a0bfc55d06d61554053841d082a00fc2f0854d09da13ac0b580830952134421384b3095e262c40683f120a600bc07986ed034a05fc5538f4e8ddb) (q (ReplayFast.packedGroup 6 0x3fac5028d47012a0eb401f82dd013a420c6c88051009e0104026805d015a3f5455f805d09aa0e445388a25150e08fc343409d80ba0b740a58a05012a114c27684e71fd6027450181190d220ccc1d784d514e22abc57f82491e122b6402483911a6d0ebe5028d47157d0dde1ca8d36866707cc02e42dd80ba281404a84531a8e084e50484d5141505fe27384ed043629920bccd0d1e4905de7da8668824f2d0c04d412181ee19ba07ec04d19a1037e0dc8fa4812b017450280951a8e2b9204ac0df09d6281427383af06d201742ae854d07e216d404a8a9909a62a6a04ac0df140a0ebc2a684e709d60da42ae83f10bc2115c08f8125007e0254502803f01be0ebc27384eb06d2178422b81251c523c342a6855d07e205dc07e805d0b6a072c1e984e915e6049c530812102f20d0455641798c2e2bea0bbc5b520ca091c1208a670dfa298a090c12104f6134c53841219e1e1d341c984d315b103f60bc805c81bf281401f85e101fa351c22b8125023e037c04ac4eb09da01340178f29026e04ec04a80bb03ba3ef206fc0fd0bc238a427384ed0242087c02e84e9140a0eac5798a6102ee049c7878d4702f228146a380df00ba033427384eb07560da41e984e909da3ebc33c85d3047a2662090c0fd0bc2115c08f812500ba28146a383ab09d22bcc530817702f2048402e80d3006213a450283ab15e6298478784e709d60da41e98d47007e13b402580e5005e01ec03e823d02fd072e06c80d3137d05fe09386690cee026c0bcc9c709a627220bbcaf915ae0e8456f412782a60514511412193ca134c4f3411b8092011c54040fd95ca017206fc035006226ea056c0db1e4d0276019803513f5023e1a08aaa80bb28140bc808f013a017405681a302be03840fc81d5158502b656680e102ce02b40fc40af94560e5450f40ad82ce012c01f80e1075a01ec11e8453122a15742a684e903a207540e583f10f3a3c3c2db8adb144e2c2450689cb153a0e5406a8686813f08ec133405d813a023c02e8a05013e03f405780ad007e037c02883a302fe1ed46a386ec81fb178451940df815a274c0fc81b501be018c026804f0ef227544ed90c91cf60bbc18089de81bf02b40fc803f0baa17842f185db0f6a03f40d280df1b9103f648a803f0bc2178c0d880a11aa6043406fc1d313d102be056803f0aba178427684eb1aea3eec4fa806103f102b627384eb00e6194a04fc03f0a9a02bc0d181951aea06841d5864b062e1bb43bc409d811e05e4502809d013e16c4057409f813e05e204eca05075e139c2758369011e00fc2ae854d01c2027405680df02ce0fc40e581f881bf2814047809d066502b61d78453015902762d88178811f28140bc805d13ae0274047809f8bc2185422b409d89ce13ac04783af06d2012c01f855d0a9a13b42298a55013a294c1f8839d01be021c01780f301f6046c0908a171aae3c340a4823d04ca09641318a4314922914523803505de07f406e8696813b16c4047c08f0b6e0eac6a3812714861784861809d013e115a04ecd471372291c06a812721862974274879d14a20e5402484e709d60eac1b483d301ca290c125803f08a603f452a809d1462292404081610e9a026c69281490cf229144d78a170d6a07f411482871ae62962047c08f08a629541bb8a52817f0c84435408f94ba294c1cf89f9017e26e406b86d1011e05340a78a4921062952047c12714860a5452281fd008e29741258035007e19a4346808f1cfe28c2047c295148a038c02584ed09d6023c3f5802f142e03cc1788696817f27e405f814d029e292430c8a54817f012c27584ed007e021c01780f313f2294c52e8127148617842f182dd01ba291c14a8a4503fa02fc14381770fd61cb421381150d1619cc754821314a1109e1628a4b0cb60c620bbc5e10bc6109c08640bf809613ac276803f010e00bc06f85e10bc63c6405f848902ee0432244c5550aba13a40ee813520310b7652e81271486092c529839f05ba012c27584ed007e021c01780f30cde27e216ec5e1009201145288a1704270e8c7dc8456824f2974025855d0a9a049c4078a4904a2084c4fc8c51122a00cc0a683f101be0b7452a83ad14a6291c06e8a5d073e00fc274848d0922298403d8a5104a601244d7852485bb175424286228427203c2ea8e58824f012c01f85e109ce13ac1d580e506d2084c12e8eaf00f605a4093421389d21e7452883951a8e26e401884e709da2924628821f1a56291c1628a4501aa292c16e89f9029a046434689dc813b139c27583ab06d20f4c6a389b90bc213a452a84570742055407e8a311a12020404e86790dea122422f8a5914c2101452884c908c2077450b417980ba05e452f409f88a627e427384eb06d20f4c4dc803f0f1a1a4433d86af013e027406a800b148e084c8418a488f1b27e40258fb7142e1fac0d5465585ba3c32329c3690aba153477741cb89da13ac02580870ca905e6502803f09d2194c1d68d2902f2072c2468a610f191e762018d34839705e40e54655805e17842f181d1039a04320e5c54d08a624542ae83f101ce059c2aa84e9091a1e7432a417988a624540b385550aba1534274817903960fc424680e70f3b298420a8f91082105e630d8453122a0eb40778d2902ce05e42a684291d720134025804f13aa277c4ed82ef0f99194e5028dc10ca6) (ReplayFast.packedGroup 6 0x1741aa8960802f005c04785b50baa16dc30e4017819a005c05789e100ba023c2da89ed09da139c7f589d909e200e406484e9076202fc4ea8f1513b6142441b8d9113be0bbc4ac40bf876201740668017015e27841a3808f0b6a27b427684e71fd62764278803900b20324026815d00f609544ed8509017e1b641ad40bf80b2015c3698522815f033400b8127080227a2029c403024d005e00b805d06aa012c6ee8fec802f012c01c80871aa6023c14a85b509da139c7f58053019217542f184e9002e02bc06182870e5a048409380f31e1603f48158a6314d6047428480be81e703cc02e855d0bc213a450a8a191436287c56a81fd068e3aa443584a9021a1aca093c4e909d63e6207ec121010e00e407e8f0b141a0174278804b0072021c6a980f300aa016406480a507a63a4c1ae805c8243023c2da85b7162102be0258039010e354c079808f0b6a13b42738feb07ee101420180ae821b017401b84e709d207f4278865d02e2268a057c5e30baa1784255808f052a014c02e80370abe139c2748a8914e628ec56d8b0903fa0d1c27885091e92268c36e865d062205c44bf4017802e06d40db8e6d080a28ea00bc08f010e012c01c8d53052a032405780c307ee10142018a890bc2178c095810d01e6023c02a80c902423c4c0978af505de005c1308ab08243023c34e86df15b601747a485b5161104661a38370815f021c02580391aa617842f1812b021a02bc079808f052a01540648f13025e117c55482f101e62a04176828514fa2a141308016815f023c14381a7052a13b42738feb00ae1a7c05782f114fd02be35c8a7f1f5a29a204ec227025d023e0e584e1009600e40438d5300ba0d542f0811f08b50176502805d013a023c0e58d4703d9025677e86191609023e02e8a05012a114c04789150242052c04e83d309ce13b409380af047a084c199817f051619e434781191f6e0b1416e821d0c2a2bf46cb8f0282ff08f4127824b02fd084e04a809d137e093c11f4127811e0484502809508a624541e9805d024e0ccc4e58f091385049e02e8a05012a114c04781270d32153448a855d07e204841e984e904260d0407a8fb7037a1a44789867b08be3ebc53089c28683281404a83ad06822b6c7dc8a2686833c2450f8f47146902be02e8a05012a114c0478127122a04840a5803307a601241b58669072a08fc199828b0cf21a3c7db82dd0c2a28fc5848f47015d0b765868a2d1e8e2902145c05d140a0254229891507a604842a6855d07e208fc199809d09ce13b47d78e3b051618548588cf8851728fc4f68ddf161108fe4e786151399023e02e8121013a281404a83ad1a8e08fc7dc8a8d1faa0b74024808d0d220a2c26a8a97011e2bba145ca05012a048402e8d47047e2a3416e808d0d22049c34083ad1f723f54024815d009a052c019803f15ce0e4406f8d3713ce08f46b6423f940a351c02e8121029600cc04e809505161a4411f8ae7153628940228aff160a3c247ea83911a6e093c1268b030c2e2aba11fca051a8e0a2c348805d013a025426a8a9714422ba457780451e123f54047c08f00ba04840a580330c2e2bb411f83768517048402e828b09aa3edc510428b82423edc5124127940a0254090805d0d1a0234229891507a6049c7db828b1a8e0b745468a2109aa289216ec05d146e135451c428b812a26dc4da8f471395049e33b868d024d08fe04e84e909da08f411b8a8a83db027402e80db01b22a5a090ca05012a04842298f0914190486502809508a601745058a070242017404e8a05012a114c4ff81ed1422186c1a08a0083db281404a84531a8e26cc018805d009202744ff80d9122a0f4c127839505ba28046cb823f13fa03944e98faf051619e433a85d30cfe07b484242dd813a281404a845313fe0d0402e423f872a0274502809508a627fc1278d471366017402480d9122a0f4c0f5803f02d208fc4e9804b0e1209744fd827b0e9a06ac0a287eb13ed08fe502809508a60eb40b4803f1a4a27f428489b3013a27fc48a83d30aaa157c27480a71f5e0a2c14f86790f461ad403d8ea904ba07f44fd4213812a2814274823f0f3a084c51a423f93c23c244f4421389d21e746ef8ada813b281404a854d08a624542ae809d07e216d402e81eb007e13a4109804b0f3a0a546288afd05ba377c3f58b0915b60e543234213847e084c16e433381a602347228f8885bb281404a8453013a40b402e423f8a9a281404a8453122a157404e83f10b6e2c32109c213140a02541d6854d08a624542ae809d07e216d4078805d007e3c247a3823f136227b44f089d5072a3a94128824513be3dac4ed423f8426281404a854d08a624542ae809d07e216d41e9805d019a08fc7d786790d1e3edc2db8a2c847f3c3c4e689c3136a0e5434382451e2a26f2109c54d140a025422989150aba02741f885b714250276502809508a601746a3809d0425048626a8a08813b02740cf8a051a8e025402e823f024213544f38a3915fe0234784868b1faa19fc06f412180ba28146a3823f015a052c04e819f09da139c7f5809514da278c51b804315d22bbc78485b31faa2bb41258395024108fe02e814b013a067c0748a051a8e02541d68453007e17842f1804b010e0a546a980f3021a05747dc807b02363f5411e8263066619bc1c8839515d9027607484ed09ce))) (q (ReplayFast.packedGroup 6 0x161ec80070cf2026c002800d0035142e60f833d1925140e1e4905c89c32f8c5c581bd186911fe5f181c3171505b6303901a815b10fc2468456803b00742c7804b00a2007420984150792132c011c051009a18042468d4a803f152c2a88414803b007440b850b0ee900760b6801f0ca614bc281876508421104056801d08fe138200ec76d0eca0194011836900be0074010806307ba086c052875b08b62ca410881290ebd02b600f816d0a06019401183690ca61104028804b08fe02b2298c4cf1b0114be28586528a07007c2208ddb08ff11fc267416d8ca6007c0b6850309aa15f4030805f099e14ba281c16d0b06018402f8531099e140c0fc8c2a8a6315f400f416d8b0605b42988545003e138426785db0df61eca2edc0510bd6176c82688031af2394c3a745db888e012c026857b2052341c0cf8197179d160e0b68583003d05b62988545003e012c02684b3084213845ed8b7f099e176c3af85eb1ae212140b645db80c2017c028865e8a63151400f804f009a176c25985310ece380421084e117b631a4267876105de325430c816c8a6315142ed84b30a62018402f805100960134323842117b62dfc32fc1f91841191e19a87e88bb7007c2ed86fb0ff5176e00f850b0b071bec3b24531803e160c32387fb0bb61d94030805f0a61191e3238653865a1d9a323c5450966007c27085db899e111c80a4583803e0f0c0c38cce8a8b151453c877082db0144026816c8a8b1514285c01f00c2017c0fc81ef0a16133c2bec44708fd05b6223816c8a8b29e4409453189c2140c297c1f90a1511fe028804d091a05b6300847e803f133400f816c8a4b2f5c1fc8bdc8a4707040df8b4a8a37018402f81f8803f018402f801f03f2146c3b3880d102607bc2578c328a371384285821d0a07012c02684d5170206f45ee421d8ed612bc3b8401f80c2017c0fc801f101a1dac0f7850a803f007c00e804b009a140c3b381ef16be30cc10e84ad17d61fec36781928a07012c02684e1095a142c26a8b8117ba06f428187648a1701440258c2b16be0fe461145038afa192c18a85030a0b0c843b1450380a2012c19a841b170a07bc280c4d1185505b6266806100be007c00e87751062205c27084ad095e20244248d03062a07e40c987f903de05b2270c051009612e226cc46d1c5900e62bb82dd0ed213a416b8dab1dc600e4148834d1dd512ae2988da8818336fc06280c1086a02442c887fe891300644b84177806205da241c1b702610dc634286df015600341b84467848e0a247d642d584ae058416a8300886f0e5c01b80db02a219a2213c3471ecd100e01880cb0cbd0fee20180c087df10fc30087ee87ab142c37483fa875f00642eb861d1f7e09947084381817a16746f9418f8032167430383810a36063c85982311ace371c09a848286d7034c7c4435d8c021362090c5ed04da048419d8d9286b70cfc19d8c1086670e641ab406d82b604f2035c149026101a600c807b1b223a72033c01901e2345c3c1403f8ae614dc280403d80320134547403b88de3a0c0158386807315dc2c584310a5e16e200dc03707b20e5c6fa40198c62006419987588033368c00d909b00321ef431480390f160ccc3df803f09fe196429687b70cda1eec2f485770b52160c3d8877b04d60aa48068d5d07aa320a00dc019003600e43c583330f7e1964033877b0552323a00dc33300321efc01c878b007a00fc28e801b0f6e1964033877b0552429a00dc03d007e140a00cc03f00763ce4199803900d2006400d806b00da08cc1808769070e0d6c1ae83230fc50d7603586590bfa35ec28e803f09fe0d7438a83230fad0d76191877c86b701ac01c801904661da401f84ff007a1e6c3c787a118721dda1a0c5ed1c7102b60568b7686670cac01c8db085bb162c85d428b808a1a1a0e5c5ff0a5a187201cc03b007e3ce4145845d08b6121421b84410fa6072c3e785f3007200fc2c882dd21761f6c6bc87510e9e1bc46ac84671ba60dbc3e383ef0f950b763e78039003600fc036836b0706119c1f786ef0f8e35646e9428b864e072a11fc5450505084e1dd84b11bed072e01d803f0e3a072c4178213100e08fc8448846847f072c01e8d01107600fc01d8f39104210e401c84af0bd215a469e83ef1029084e0e5882f0396084c3df84ad0fc601a401e806b060208fc17b88470a0a20ec6db8c408427072c01d803f047e211c836845d0c32084a11fc1cb007e00ec79c8821044f375438187470dc108760e18bb8842700ec01f8da5215107b62eb845a839717f40c4c6591b1105c658d827b1729049e03f80cb15764212090d03d1c790476027804b0aca1564152410d8746418207ec18905823fe2079c03100863c5a05fc1c71e5902be196831f11c902b666083f9197d023e02e83552199014e02e83551fd9005e02c80c900ba034c066808f002e3c744d885b5052a27344de805313860d1c28480ad136a02bc4db80f9036e02fc1ba84191e2502fe02989c300ba0d542ae84611396271c20283b11e6d02be6ef89ca815b034c00b808f1e3a16d44e680cd13620a544de805313861424057804b0fd602b2057c05d09ce13a401e883509e226ea056c0d3002e26dc0478c51002e034c04780cd13620a544de89bb00ba3c742da89cd09e2014c4e1850909ce13a40dd887903ba272a00bc017015a) (q (ReplayFast.packedGroup 6 0x13f63cf84fd0acd26de06680d3163126d625984ad11ed26ce5e48c5b10362e6a4d8c2d30631166e6c3859a935f0efc7e949999332323a4d1ccab183e135465b47bd81b21ef24cccc5b0a123212476cb6117da070c5dd46a58d4a05d2474c805095a20b245ac4ad116921be47684af11d111fe23f8bfc85b30b6430f480f901e21bc5a981bd175921c68538c8e90df06e40db8b4c908f211c43884af10dd01a60718068931714d403d4985976e07245ae4089811202924bfcd190f0e0b8a4b8c54d0aba0faa2c4c33b180d0f062a6855d07e50aee15d82e085cf0f042c4835285770aec17344f1993a32d42788c448f07059c7bc426384c61e0a4b0c2550f0d25362208ff31b02416a48ac3a7071124461d68368921f3b1c22d48f186760cf460448bf84ce0a74100821e832713cc42c832110d100567b18015032522ee48884af121d22be5e582f118b90d4e017844306a5226e024804700862d9a443c2570f0d090611e82390481001e1ee800690f30efc20a4835906a09241288c4c90ef0bb41788c5e908f12b42598876908313ac6d34207840e00ba1e3c413078e0e1a2cdc59b1bd1001e0038841001b00dc2e9867907ba3d840068df4908319e475342038406087c27685e6907700d4278839b1e0120d6620824b193120ce5b68bf303862f22417c5d70c3920ae2a9826f1fb920a62ec8620824f0a3c093467d872e19f23c1c04b0f052096027807a9043176430f481b85e239ea40ac4d11911201e4038b5701962c82407cbef16c6070c5de47c782521f1c678480781a6033458b480189a6322a3ffce8d186d1fbe17690168fd7322c2698c888fc731e419e8c0a8fb7322c3ecc4d5190d1f5e25782b68fa71eac2f48e5e8f9f3efc22b47cb84e6372c14f471380a20e8c03d400b80161c4a3e3c25d05c91efe17e807a8f7b033c06a8b14826703d409947bb851a049a3dcce0307060d3e1a7845a8f6f01fc04c47b584f61d8a1bbc04906ed1ece2eb861e82733db409c42fb85de0bea365c577210118be3958e4d1f6d05360a68a5b15d613545804561806e37d20a6c14d15d62bdc2688b00829b2c3c0b3814d1b061eca0a6cb0f0c322acc30a8b0b036a059c3da8aeb0ac2155c3178acf03a228f420b89eb0106034409d90b901f62b74507814d1e9d18be5878a290c5e03d407c8a0f032a28f2317c6191566185458582510c6a18bc17686cb058a0c6456247b5958a068c056414d829a1a0a3d9c5570a9e18542de47b192fa1e9e18d895682af03ec0ab468987f23e94344811884831e9c3d8824f048231823d8c7a718a6091463b47a7848609441268c588e0309541194009851a0bc40044099930a0262336c66d0e022d041eb8b368e030f641ed8cc88cdb330c59d83dd19b9173659e83d9198917265b683f9190900161cb80048b8f19b4640458986be00ba2a4c57104d618a41de85890b8e152438087451886172471845c78b9a171c69e46ff88721bfc839448982ca03bc24447a1895a3eba00cc04b00311e7e10082188f3b179422a414d84a200cc0a68e8a86e70fe47d0868906e513ee27d8fc91ea51e6e07081d51e7e103c7fe478f81d60eac7c7478d89f634aa3c5c0f50de51e1e10382368beb17d42f885f312991e1626b8bf88f07038c03d477d97422e4c26b8ba284b3013c12c807a8407080c10f477b89e21d8a3bcc60121251bde05e86f68eef154c2a587868eeb00ac01682c28c7313c41cd8e56892b14fc2e4863909291db61e683cf005d0aee15d821a8ec7226c3b1832711751d9e15c8e37062609d473347638cb21d8c38b88868ec70c8c44d473f82fa3e1215bc4dd0e7e1902037c06f0601048615b81208ebf086c16f475b885e0abc05b801f803e16fa0f4c1e503d207d409d4003808a000c1c98de08153038479d409d838e049a007c0f9038605d2004c241001e1a0c0548009001602723acc1d31fe914ae2ff852a8ea314b4494473582460b8a045c08b01491aee1df8ef501c6298420a42838d760a0a322c5370b7113de12e830086cf1cd46a08dce85a30b4484d884085a31e142b88031006a0d9c3a286bd05060b44136826b0bd621ac3cf8e490f710b461b387450d7a1e142b88031006a0a0c136826b10d61e7c7248367006a1d0c36080330f720b4415a87d886cf1e142b88cff0f7204a432288290882116c27b864110660d9c3a846458f0a15c432244f78ad21eac55c8035006e17a427b475189662002384c0f9038a05ca00cc0190e111d3600c8d988e6f006476b44bd803212f2396c0191fcd1c9600c8fa68e3b00646c54715803238d20c5c0190315113e00c844e88930064224470380321cda37ec0191b211bee00c8e228deb00644fa46f18032345a24ec01909391bbe00c8e148ddb00646a446e980323b6a370c0191add1b7600c8c3e8db3006456946d380321c92367c01919d91ace00c88248d5f006467746978032359a1e0c0190781110e00c84428d0f00646a9467380323492017c019005d01ee00c807a8cdb2ccc13d8c488cbf33ac0e481c11779194e0a3812e8c8f17ac719418f8982063a316c6351c3d13ce19384f287eb050c1fa43fb81ca0fea08cc38f023100ee1d3803a8bb703347e64583819642122bec1cd1dd9151e31685468a8b163c69f400182920002297c3b31d6d026e01b8f56803700641da826315a5) (ReplayFast.packedGroup 6 0xc843a6457b84ae34e2037c07100dd097e768825f0af61e7a508c4c71965230e19583271185282e0c88a0a89af32a426b8c1a8a8f10e42a346458ae619124d2c03f1349105e0e98416941f35a42dc441783a2105a506c02d070d249e1958703864e233a376c1910dda1c0a28bc327124d11662eb8458845f08bc29a85168c431b7431048b982b61b8a3a6c32b11710e2669383888e3b1d34848811d0e39282e3a680fd09ca42bc1e783cd023a00ba4fcc03f0ec50f561b783d48def02f437b89f88c7b1eac31e85710ec528260ef840503c5281e13882b093ff27fc1f546ef8bca1bba4ffc5510ab216e24e8c82105c10d3e7c38a61069d231e51d81b7144d0a8e06582a290a3020c06889ff001e10847a1484f93a2214418d884e8ddf1bbc1884125824a04a4180472b9cf63edc191872b0d1512a6194831f064a231a24ec49d0951178e2f18c5105c928160e381c516951e163c28bee9407097c403497d84023faa2d7c08101062c622d2cdbf0b5e16947e143c7878e25f47eb49678aa215642de43c78b1e105c7eb852d078d22d650188b4869b380c1a68f3487f710a42c78f6f1e09009e1fd80271f3d07061c98966837706ec0e08b50940706ec0df8baa8f7f154c2ad85bc85a300c43df82d08b1316246064a01867e32024ffc0cb13bb003c7708f4a8ca70bb43294985837e2f924c0c4431c4e00ba4bec3a9082508c6118898492e72e9c73d8be282ab05240aa4967874230920aac155176122d65f581c5177122ae086903314c122a645488b511551efe58f87bf164d23de2eb8454914b0eac7ae47c78882115a2fac5f50c9d1efe2848b248f7b03ac044444f8b22113a3c9c57113b910c62a9829e8003023c0004283850610c2388c7930e211e9e18f89328e3309ec6004001a0de00022e2c9ff196d100e20185c486bf0d7c67346dd85fe1efa000c0010dba1c466568c1909ae329a36ec001183225f465b44318e3230ca11fc4bd0c39000611f86fb00022812074c433086201ea000c9ff047e03a400046bf80ee39ca074d08d02fa06bc319850101d10f96770800e81d338247c283e50aa2156403980e91d8e14dc2de45018b421c42000c23f0c66133c1fb858f0f2616ac214842d085e100420286bf0f2616dc3de86dd1fea049403d823d0a02305c5d98c1309e600023c9ca0709a613546524639849618e238cccdb09ae33822cac4410adb270c252450189a61354652833f0b6e31ea201c59518621344616428385061404617428389a6135466b423f8ada0a0c11f8635195a30640a984d7194e32dc65985b70b6216842d584cb098e101463e8cb50d7e06d41fb8b71049e0e845978f770cfe100a388c5ab0d7f03ac045456d850632b460c8cb309ae131c2148ca6866f34542e14283847e0cdc25784b30ada0a0c4c88a05099641ec19587928adb131c5024337847e2814265907b0ada23dc4aa8337134d15b6256856d132a0c9c49d456d847e281414184c686bf30dc2698ce4850715dc31a84290d96386c829835f04ea1bbc017811f08ad08fe50087a7050625ec4c48973095a259c3e3890b140a131c365907f205e0d544c088a5012e15b41088cfb0e221c6467a86bf047e353a141c7a705060c844d34283940a131c2568a030642248c4ca8ecb205e1b2c4d688c1012e0d542b6826d04220a0c67d4a07982e134460a4a059836134c6574a03895a0c843e389948f4f1e9c500ccb7195a306426b8ca712fb16dc19f8c7c8f4f12bc3d3897d12570c9c49547a7895e0c843d349ff9962134c60f47c7825238a422e81b30bca0d8c0518cf10f8e0bfc03d49fd96be07245dc49fb81ca419a4dac5a1136927162a885590b7d20ee02e883b013629aa1f8c3f10b42159a1ebc05d07ba0f5c4e240c181ca03024dac5ab0acd21be4da886e93f3164482185ba846306fc0e08b48845b1644118822d1bd127de1d88fc493eb0ed41d885c093e301741cd838f15bd27b616083050e2921e62c7887893d70ab4157807a93d335fc43549e78ade12cc21082b693cb0c84195885090a70ca442944958c82125431f49df895e277a4f1c7c30c2a1c9e2bb872693bf34546ad863e93bb15a43b14921924223142868908906f2b8441b49db9f5e39dc2c14069809601a24ecc1671b0506f66198be1037a2e224ebce190c810dce1c8837293ab0d1c1c783748e5719fc2c141b983722d6c5da81c317d106e60dc8b4f037a2ea20dcc1b9036e2d1a1b8c72b06e21a724b5c67706d5120e07c84828fa725ac61b400581ae00123adc5690fa51b862c8875a8907051424144038086100a213c38f084d04ce0a1813289f7097c27d45798b1e15e2033c3b100cd16062f286e087ab16041ea417781a605da2c9c5eb0b25113e319844e93a72e2c61a81b917f92746191831d10b102be19480ae8207079c7ff8103005d1f8e5e482ed18f10d6e1ad87e2939f1304209400f8106003a4e5c2ed05d62f0a4e3cc9b067632324e1c4cb099e27061e48f848b3b167481d8fd283db3d641a481ec8edb1db466d8b3f07b2331a4dfc32b06422362478c8f118ea0cfc607476d8eda2cd41eb8b388edb0f6c1ee8cc086fb1db47c2420780a23d541be8206900f0aec110421f834e370a06ec0d101ba2db204fc21f013d1ef63de8806937b42b460f49bb85b63b923cfc79f0acd10560868f5d0829))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad46448e470d3a18445f981db19191ad60a2812b165a034c1328c8f00e201e403a867318b6097411e89b3187a00d4023845319060e6c69b86690d3a1aac308821517e606742e3422988a62e6a0eec1dd191900ee0698c5b008e323c03f828f1ea21a0c35a8eb104520bc42838999179200ec644815320ad049e038807900ea19cc62d825d036a1cdc0e6819703322db459685c7024d1cde038807900ea19cc62d8bf31902068c0d28b9b165a02046468105179207545b68179819605e235dc405018111d60828bc901f203d435d8bf2820b1cdc0ac8aa3026e3944646847502091cde0e98c8c8e63249c47c42598766096238ac0d3019a2cb47308b6c8dc701e411e8383068a1582368c1a519011b0e1fb8f4a8d7706545cd46879d023ec232ac4011c05192e0f78ddf16da28040cf872b1659052e0a2814b179237bc5cd43e7954603ac1f383ab0c73022c2b98fe2884f2e2c5bc8427170514962928b4a86fb061c1be462d9a5e3be431141ff9a3207fc69c8fd88c2303e4178812e82f3072417881791ea117de5b482ef1699179e7f786c30681085e10b803e8bc7272c7f245e18c020f02294c529145e3bdc7d945b98b7218c44c645d5895e125a2dcc327126d0b6630082d88acf3a7c2b345a5865a0c9c42545678e9a159a2cbc14901ea39f22c0c877053d145e19085168acf235c18d88e48abf0c84495455d85ee191a2aac3131c49153646588cd1bf6234a1eac5f707a900f61ae8dbb04ca00f2003c007140d151600388ae84bf001c12f43c5800e0f12280c007117113f6003861089db001c2d2413f800e04fa275c007212913a600390a089cf001c4da44e5800e3bca24ec0070a0110ae00389ec8817001c27e43fb800e1b8a09cc00702710f6600387ca8117001c045406d800e01b21ebc0070c59030600380c08783001c808413d800e04f21c5c0070e290e2600384e486eb001c807434d800e348214cc00705310cde0038fda862f001c70d42fb800e15120c1c00703050a5e00382968217001c08542f9800e3baa16cc0071bf904160038104857b001c75a4295800e1ce2148c0070e610406003810084c7001c2b3424d800e179a117c5710ade22b2103c34706e908162a9855b0b71071e2b985bc837706ec5f581c716bd00f601e8dba83e30e2c1c4418da05e0d320bfc49d0e9505de1fd85c082a312bc19b411b85220812020c1470081040e2cb822e812b040c0f2408f88561aea001c1490005017615e858080931764103404184860bea00bc0f107621bf2003c05d06aa15742f0854d000e005c020864b00920fcc28d8fbb1582014e47484af09661ff2024c049000d005e0478007012a03bc1d8805d06aa15742af8053032a068479b8ec31b5a005a04ac007011e059c04a8d8300ba0d544b880410e6e155427684eb1582014c18b811f0342075401783d7210e02e44df4095811e046c30a86d0809306840294041800e068c029400780a604a40034017823e1a1a003c007012a023c02e8e69008218540bb803709d213ac2468f870092292c5528a69158e005c0a8863882ef025404785d50c3205a430d826102ee3c6c0bf80f11b2e019c392805d06aa139c2748f07106d05fe047861903e105de04a80070bc6025404781691bd5046e2aa854d0b7d02560478041000e186454940419592001e02e835500a60f0402989e12136023c00380530082314427484eb091a3e1c02481a70c3218542db89f1012a0f5c09488bb0236294c5248a5d1372035c12882f91075046e02e8037002e1354536811b15d902560ce805d14ae2b9c5578835139228e40a883d902ed01060038053011e058c2ea80410b6a0252020c00700a6023c0b185d50082025630f82d91bd50106047854d1b0a001c02981a702c60ed41318b0507ae06740c68d7511d212bc3fe400780ba0d5402983c10caa023c246805309d213ac7c3861513e2186404a805d034e102c0208ab514ba273454f8151049a001a020c09500a6195432d81a70816023c24682950c3213a42758f8709ce05fc0ce81291aea27ec463804d00821fdc4748a15096620ea463c11f033a157c343818d1b5a27dc4238ff5118e29624fdc3b100ba0d542ae8f3713f6017c0c646558aaa15342dd805d06aa014c32a83c1834e0f0232ac0530caa15346c28095034e278467c88a8812b025404749e1833a35d214ac54d0aaa16f4047861503e32c1452f84d515dd046e0f886388093012414a811a8817005c52380d513710126024804313c10d4e20580bb06a5285e1d08fde942b28545248147142d28560a28151143926fe4df88ef063a25a2509c26f056113e62b9857709f23c142e0423b88ea055a102c553040a08ea221c44308ad0d4e2078352940f18cc69149cb899a3aec267498b8ae631fa457c635140e16b42b347858f0a2fea1bbccb719621344655403d8ef20d741f783a90079091612283768013033c0044689990e32145b68c830d122fca11dc23b046521de2a98b128f3f163c2cc85be847712ac11d42ed915e0bb41758bc0844b1804112477b8a224302303c87713962f321f8cc7d067632421e2c5770c6a0f1413b83f089af32e46238c9f16621dea23ec4d7195d0e1623d847d0c0e0e1223ccab708f105560a981548a6714cc4c5414f8f3e2e440a78c168f3f054c0a58b9c8e332c8c38c8c068e9b) (q (ReplayFast.packedGroup 6 0x321c0538b6c807720046448c8b0fb20ec484d8801191200ec0b584531906114464580ab16da020c0f780030fb232340588ff5179203744ee800f07ee1aa4264867b1a0e3d8477d8b2c81bb124c26487c3108d02c66458c8d1002322401d8453190602ac5b680830006052c0f7845f08da11a45e48c8501f204c43538347071e1a642568de681571f6c053c8011912000c55183b10d76323201dcb9b01ee0234345867f0d46322c4008c8903de000c55187d90762323435d8b6d010602c42ed40198a1e103474b401387a60d1419940038006322400988011815000e0098c0b0fb6004c01d8b6d000600640b4835a807700ec5f980a71792076464640a780762fcc0098c0b014e04ac0f38a01033a2e6c32587da807702ac01d816b014e004c55181df051e316c1ad80fb05aa0b6481f40ab8076020c0da8b9b01ee02ac34586a301630c740b9403b802600ec0b580a703bd00ee058803b002605ac05381e506b608ec07d8aa305aa40fc238824c8163004c60585db17361a0c347808c807700ec62d80b105d631e2058c0131816176c058812902c2000c18040b18d061a3c055c01303fa302a023c16109ed00ee0098c0b0bb606d4341869b00762f24347816b014e07940fe8013181642dc3f5403b828a3972009c1b5020a2f2401d8c5b05e2004c341869b1e4a2e6c0d18c80802706d40828bc9191a07540e78bf3002600ec62d80471912059c5b6828f0536020c0018f2d0b0602c406480dd165a1c946438c8507620dbc7cb87690f45011e1788b6d051e117c0a484610c22321434f869d0d721a14796805701ba08ac6438507002100ee64681d5007608b402780030e5a00ec1438013020a2f2464681cf17e607545b68045000606d41c680471912118464283a507520e8c6438c8f1906037401b8f2d0d063f447ef8c79049615ec61e882b0541011e64681d5000600ec2cd801308be073c5f98b6d010604145e480f9036a0ec41d38c87190a16747d284c70d02124c352403b809e32340ea8b6d039e2fcc001803b1912011c11a850703ba0ec41d683a70155011e64681cf215e000c0238238815732146438c83068e0dca01dcc8d039e2fcc0828bc901f2000c0da803b0d3a194c63c82331c5642bc023403b8026117c0828bc908c2321401d8c8f191a075400180ab074a321c06e8e471d9230f2055c1cf015608ca093cb6d07ee100472d80dd190d02ae01690af070e011e6c3856680770ea43bd85111419004e64681cf17e606d40828bc901f2049c644806b0d32004c64381d516da1a74342808301ba02ac2108046802732340ea8b6d031a004c027803a8027004c0eec0030e59004e0da8105179232340e78bf301f2049c644806b0d3a1b7c0ea8b6d01060114001838d07660eac1d28c83190a00dc1a382070026141c4cc81fb046d06360da8105179232340e78bf301f2049c644806b0d3a1b7c34286990d1a07545b68083008a000c0c6838d07660eac1d28c83190a00dc1a382070026141c4cc81fb046a0a1c2c182a31659063664684c101de06d40828bc9039e2fcc07c8127191201ac34c843507a6011a093c105179232340e781d516da000c0da816703ba049c077818c824f06d464681cf03aa0774001812700a21cb2093cc8d03aa321c06e81051792073c5b681b5190a1a24093839106e208a20eec3b1075a0e9c344418d904a01ec62d829b051e293a01dcc5b05360a3c3cc4003800607c45f94003800600ec03c81dd06b207ac605836b034206342348c8c83d70d640ee816b000607ac10f81eb191606ac3ec8453191a3a3c297906a843f0d64001803b05ea087c1b5c2f500ea01c40318079091a07b41a785330c3d0d6601d82f506b22f24082835a86b300ec64481dd07a60bd41f38c0b06b219dc346836b165a3a4410f8b9a86b300ec07c81b506b10f9e07c81b5008e0d6634c8652808f19dc34682a3165a3ebc02342a383423a445cd41dd83ba32320fec08d173507760ee8c0b000601c403c8c8b03fa10d43ec41fd981610043ed41dd83ba011e0238b6c83bb00ec0828bc9028e11d417a823d00e201e40da86d1165a1f8c32982a30d321a741fb867701e610d47d7841f190d000e0fe8c0b03b63234018803b190a07f460581f117e604145e480f906b21a7434281dd05ea08f40da81d516da1f8c0658f4b1f4a000c1fb8c871ebe32221acc105179206d432941fd807607ac0fe41f183e20d620eec1dd020a0d620eec1dd06b300ec0fec2f506b507760ee8bf303e3073c64641dd808e2db45e483d3007606d407c86530d3219dc7d781db8da22cb2093c5c9008f0754646403b98f2049c60587db18f2099401d81db024e302c12e8c3d006a01c403c80750ce6316c023823d03ba320c43881fd1df60f4c1f4906b191612ac2c88f1916da03341f38f9903e20d141ac84d30d623224334846f028a2f221f3cc8f190a26641a385210e420d620fecc79007607740938c0b036a0fdc12e826510e2076c0388c8f047a1f0c04487151cc22fcc5b68e5b0d061b6c29341dd8f1e163c1f341db991e0e7c1cd8395190e320c642878f069205da01dcc79024e302c596825d187a00d4038807900ea19cc62d81fd04ca08f40da803b16da076c0ee8bc883b706d411e807100f201d4339826504ba30f462d81fd006a049c6058b2d00762db40698c8f028a) (ReplayFast.packedGroup 6 0x740258005022e0a3c09881050f4904c600e8051009601340028131039225e45ec41318262045c0258005051e04cc3188168826718c408b804b000a0144147846b07ee131c099817d023a3e12098c117009600141478605026205a6030805f00c601943b9875d023a1ddc1c485048263181408b804b000a0144147846b096e04cc2c8811d0eee04c41c4816d04d205a44188789108a12bc2b8844b0e0d05a60b483210fd905a6315857106421dfa099c7a9064e1e42095c01d024f4264424411780960014028804f18ce0fe46354105803a426205fc02302e5007609586370cb20414030805f003a07e405f8117024e12cc8468808822f014c0118116824f018402f81f9039e014416e84bb096e423402f80630966200c3fd85b91f0a0d9c2a88559023a147415885bc817f04140958659003a018402f81f9039e02fc099812702d205de70b8de3107e3b2c40441698e8a1af40b4802100c640943e082190f1200fc41f8fef0f5209c4098412780a20b74093873d19ea35e419387dc824f385c3838de30c7e05dc2f583210f5e1f9c20d8ec50fe102fe082812b0cb20074030805f03f2014416e84bb096e02fc0cf88111af21d3c3308126833f014416e8321033e1cf467a8d791b9e20720cfce170e0e05dc3bf40bf820a018402f812b0cb200740fc84b70976124c0e7805105ba013c025804d108a208c40b836f18ca2f545bd8ccb17ee0a3c06883e5017d04ce02882dd0266063601184c682ef00840319025043227e2099c051009615d482e89cf0aca0c343f98133106220240b9c227104504ce6bc83210fda1c3c3f3401d803a014416e904702fa05ec3f9816b026605a63fc831b0fc904ce1908d790baa1fb2098c04f00961644152412b820a0144025865b0cb20b7442488431af21d4c3a786eb1ab2008c40f8117100a1ccc6ea88130a0620b208bc575003a423426341058ca2196c08281170256014402584af0971045e09581170046207a08bc849077a373c21c874f1ab2007424d816b1dd1041632d8105022e20b2082c0230cb604ac028804b097204ac0258051009a045c418881900a614946e7874f0cc204140258051170a185457187ab104d04ae02580510826204c40b8117101a04ac011880a825712bc2f984391c161cf4093c7070f01045e7b2817d0039041623084d1199903762668d65099502c6028804b009a06e2055c2fb13c502a62628650814f12bc2a34041800206543e3403b897640c2006c02f06c2262a004c1c900110016031800516de2dd401d804116c607bc0208b6303e60032020c00516de013c5b4804d169a017c68d81b505e2010204cc1b50a3501065ba804d169a068c73d8b44807712fc5a2400d809a2d340a28033000a2dbc0288b7d009e2da40268b4d00c2018c18082c507ea195c3488461048a2e1c30d8b8e800b013c0268b4d0bee0014006804100762d12020c129001a013c02685f70f5900360108063058a0264002804d169a051c1648b4516ea068c0d3819d16c62c645a9880f171616bc24186a70d3212b44b54005809e01345b48243169a051c0288b7d13de27cc239846108ca118c5c38041058a001420e80a7168a114c5bc8b8b071e02a45b282c705961cbc5ba870d034e2c6400689b709bd02a601080630431029e02082c50042018c164809984322d92002c0990d2201345a680051f6e2d12002cb83009a2d340288b7d08c22e1c0278b690486051c239845316f2109c3588005086e2c640d08b62813301445be8b830722013c02685f70eae2d345b48243028e11cc69b8423084a1f3443c87c88083013c02685f70f5a2d345b480410d921a341fa8129168900ee727813280070264001803b181602a408280a71066038408b40a98076302c0ed8b9b0076302c08280a701322fcc646883301c2000c5518f1f191607e46448e9100ee1a4435d867b1f16321a04ccc8d191602a401d8c0b020a2f240018e87033206540cb8b9b165a050c08986910cf602ac5b6807f01961a1c7d780991ec2321c1e985c719063b044cd86bf09f6201c1b08176815700ec605800319163e0c6ef8c8909a2321a054c03b08ea302a053c03b181604145e480a71912052423a80ab1736323406e8461190a322c0938bf3032e02a4596812b0161049e01d8c0b020a2f240538c89029211d40558b9b02261a2c351867f01ba1184642845f191a000c09384c9092605d4007807d20722db2093c40f024d03760558b9b0076302c0538c89020a165c5e440ab8076302c001815f01ba02aa095c03b181603bc0828bc908be118464283a5080219542038f3681bb322c40a80a7991600ec60581670006037476080a681bb00ec60581051792068c09581431735029e098803b1816000c0538c87191a0f6c06e846902d22db42e48e7082d300ec60580031f050376643803b181604c400180dd1a35052e6c3891481bb0f6c646803b181604145e4800300e6038406e8b6d10a239c45f983f70b9206543dc41318262320206ec64901b904c601d8c0b020a2f2463c8147025700ec60581670006068c0d28ec11f062e6c59684750163321c3438b6c81573b0464340a7965a039c68d403b8fb6200464483b1014e2cb401d8bf3000607bc5518c8d1e8e1aec5e48b6d01561cac5cd40ab80762fcc0ce8c80814f00ec5f9819f190100ee01d80db019a))) (q (ReplayFast.packedGroup 6 0x3340ac8bd3028a01142e9805b0d061b3406c83d31f520d5c65183451eb503660e88cb1183e32dc26a8cab076232ec066806702b22f4c730819b1df62dd43618bf481a7034c65140cd81b603346558b75080a0362033cc1f196e019c2698cb080cf32ec0b184531942307c65b84d519562ccc1ee81af183e377c5ba8faf0cf21b547d48ca308d200442ff80671401034e0ac8bd308a632841cd8cbd1a5a186c082408781a6021c59940d99596036406980cd19022ccc5ba8e611e320f8c1f4829682b3056465d41cd83422cca0acc1cd03a613640e6837703a605620e6cc1f042a07346584215842a2b2c28586130a0103ee649824901f6312211dc6790daa3ea210ac46d0b89074660f81cd89a632da0a3cca108ee011465e8ca108c205241ca8513028e32041ca803113aa046428385090a3e0fdc6318e431e5e032c5ba4147872a00c406a824f1c85050619d8002806b05040a38143003a324c5cf825d0069021e0668b751cc203345ba808701b2320406d8cab01922b2c1f183e9052e030c09bc405197503ee649824304a2318c3c68cbc813b2b2c06b80cb19562dd403cc1d50d7501d60da81cd17ea0bc430886b708cd00d6624825718c6099465e8079009e000c01a823d00ea06540d08bf51666171c06a8a770cf21ab410a8ca1013a2f4c2298a171961027607d8289026e02740e88b7484730b6c6fc401b873e0e7465e801b1961014612d8050846f093c06c828a845b3ccc17c422b850a106423089d484530954028421f9bfe34d46a5421d8852163c2bb8a0f0f85081e0bd871c83fb215c108884c827f04fc7168def1d2907ce22282c1049907c61df83d6838f14dc0e341eb86960f441a8845483cf12442478133016e170430f81e5885e05aa05bc11d085e02dc3708d2d0b0106e60dc807702d907762578494815f02bc0ee88dd03ce077446e909b11c6079439e8cf50cce18c447284af1a0a07aa0f2c1f111c23b2c0f288d883e3077446e80af213a079a0f5cd7913d2236a0f3d03711bd07760f5865b11c607c439e81dd11be079c44041dd895e07720f8c1eb0cb6238c31888e50be602bc3338cf51b9e193c46d85432082237c257872283d7220431888e52132238c0f388df044e054446c90a311b5079e31888e50be602bc846904111b24294259873a83cb12cc0eec707110102be31888e5015e27920edc04f03510406080810b035105660ac8ec083b321dc0cf87288273156c2a980e5052901060ae8138800b0014020400d800a00320dec00506f9005e00280168373001431041a7800a0d4a0cfc0050911063e0028442831b0014376418b800a1bba0bfc00502fd05e6002844e82ef00148244173800a26020b6c005047d05ae00286dc8003001400040e9800a03a20b4c005085504ce00289ea82630014173412b800a0eba093c005031d006e002801a80cf0014033411d800a12f206ec0050e5902fe002838a816300140c54099800a1bf203dc0051e8901960028f9a80c7001437d4061800a1bd202fc0050de1017600286e880a7001402e4051800a1b62027c0050da5013600286ce80970014359402f800a1aba011c0050d2d0086002802e803b001403d401583922eaa002d09b000a007419387e0800b00741908021003a001419387ac800b007401180050096005420e85eb00a61f143ee857f0be201343e689df1c0e1f5429f8d331d9e1f42026c01d009e0e0419587908097014416e402380c20014760801d0046007400a80050096013419c880f00be04743ee405f802a0014027804b009a203c05881ef0b6223b42848baf16aa070c5f340218042017a029c327003900867178015a136005403180530aea0074010818702f60cb410e402180c6007432687f50fd2277c01087ec80a7014c0c387f509661f9a031c3210039005600a817b00bf02fc00e4015824e02640b5801d0c9a018402f804f00c6019409580150ed603743b78d790e9e125c6ac877109320c541dd8d030ec904ae00e81870a09049e030805f036a07e4026804b04610266025804d024e06f404c8127803a008c0bd80be822f01fc0bc40bf864e0c843e24023864e1d8200ec117003a049c41880231012196c05f8848804715d401141278046049c6eb4023800a045c093801d00be019421a865b1092360440b88310f1215c4011908b1045049e08b87890256017c0028065003a045c32d8849024e10d420e806100c615c415b81ef0ee642340c6412b800a007408b865b1092049c25788310043008c0104127883a018402f806300ca15d440484b3024e1c2c26e81ef0ee612ec26081731061049e2ba8809096619840bb411d80a2013c2d88518822f196400e410598c60bbc6494021800a017c0328435003f4234298401d8c620084002801d1062007c42484af00a2334c0268be3083a117c2308ce706fe131c2ba88088043008c411401f803a20c400f802100c641b46ec878904321f0441f8211189d007e2568d63101100760938005003a10a4404801f00c2018c02f806509761dcc259804b000a01840268ec109c1007e6eb801d800a017c0328435211a0184031805f00ca1dcc025804d03f2197a002c01d000a18c4028804b020a163c82e801f023a017c03182b0820b205c1958797023a1ddc1c483210fd10016098801d000a04743bb83890c6204ac6c2898e800b) (q (ReplayFast.packedGroup 6 0x3a143498cbc8027003c0ac8bd30026006c5ba80cb03860334599401b801e006c2a081971666035c09b8caa8037004c0da800919760064736840506ed006601381b08027056401b8bd2801f00241bb8cbb001232c40e880190036328c1d28009196205645e98027173e03d40a18045159603bc21a83d3001e117c2438e03070600442038ca1068a162c371856106ae007436681650d2a324c08a8251058a300c12f8cbc801f006c65183a5003203bc21a83d300262dd40ac8bd3004e2e7c07a81430c5e044c0e1869117ea19ec7d7800e80370024658815917a611841c980270f162e7a00cc01302b200246588bd30036328c23083f716ea009c5cf803506e226f407780f5028601143378019194239e408c4035801232c41c98ca30037100465d4013802632ea00cc3ab0035004e0048013194600641bb401b847a03ec0b2801c80330024658815917a611845658ddf080a2fd400c81d51cda1aec59983ab0766051a00cc027173e05645e9801b183d004e0048027173e05645e980130032307c6e28ddf17ea006e0db862e80332b2c0ea8019074a1aea00cc00906ed004e2078009196205645e98027173e03d40a1845f1e62328408986910cf61b5c0098cab1b8a3e740ea9039166601f47c6401381ca0e947cf80130869003e0cb8b32801332ec0048cab02b22f4c0138b9f01ea050c00c800f006a15f40cb8b7516661a1c65b400f80320024655848502b22f4c0138b9f17ea006c60f81b7011a18bc73d868b0bf6135433f86a3001e2dd460f8a010a16038c802400f836e036c06f800f0dfe396a00dcbf500320024655814517ea05645e98027173e03d40a181131cf61a2c33f86a300aa07545ba808300360cbc384405582b22f4c0138b9f01ea050c089868b0d4619fc317845f17ea06c47918b7501a2396c00783f71efd006e0688f2c80330a1c00c8035003605645e98027173e03d40a18f9316ea01540da81cf17ea3a247964055804e2e7c0ac8bd313b23c7c00180e705561edc599401b801232ac06d801b183d006601a801b001205645e98027173e03d40a18045003219ba00dc009195603240688f1f03aa2dd200cc48f091a059c655839100360e7c1cb8ca3197a328400c8e0314c21e6c30d85350a56144414f807b1d46105201ac9a3001300d401381ad1d8606d41d880ef02ce00740ac8bd3004e2e7c0a18055002e19cc0b584f70006318c624800900ea2dd202ac15917a6009c5cf8c930fde300c12d8140806b015401a845f02b22f4c0138b9f1eea18ba02ac03508be009c5cf815917a618bc0ac89bd1bbe32ea01accbb006a03bc3c1403582b22f4c0138b9f183e142c00b80030c3632f411b839b19420e5401a4037804e18bc5cf402780b6058c02d8067195603bc0af8f7302b22f4c07c803700aa009c650405580ce32ac035815917a6114c6588285197600d632a8ca2804f016c0d08b33010200c465b803702b22f4c07c8067195603bc035815f008a0f7401386791976015465883b1003a027401a823d013604bc06985d280ab019c655805b03422ccc65b83dd01de01ac0af815917a601140a482850732328c1d28401003a0274371402787ba019c655806b00b605645e98f611f5e015406a8b75025e320402f8cb119760a140ea80271945017e0338cab00b605645e983b1002e08a4082403780ce32ac02d86990cee00dc65883b108a6328465b81a11666020406c8f60806f05645e9814900be2dd403c8ca107321a8437c8067195600dc1d28f95194500de0ac8bd30292017c5ba807919420e6401b869d00b6019c65580ef02be011400e80f3047a34da079c05b039a036604e8cba80f3019c655805b15960eac03c8cba80bf016c02f80cb0399017e041815917a6052434e86850d3203e402d8067195603bc0af80451e5a0a1c06c8c8100be32f47238c4904b600741d583a51942328c01b83470456091432e850718c607ec11a40d982b22f4c0a4868500b6019c65580ef02be3d346318259197a0e8412780f30399019e65d8cb702ea2dd406881d317ea020c06c815917a6114c650814b00ce2ccc7b08e6f001d052e02d817516ea074c5fa815917a6124c0a58fa30399052e06c817516ea01ac1fb83f9098e052c651417581b205645e981d317ea03e420e805b196e32ec0ea81a108a62ccc65083ed01023e3433a86a3028a05d42498649108d05160ac81c517a5036620e837680d7016c0ca8cbb02b22f4c5fa80f9042a066c650845f00b6057c0a28ca303422ccc040806b036a0362035ccb7196205645e9806b0d320ddc33b83a5013a3d820a2cbf502b208540cd8ca1068e2f4c07c8cb108be016c0d08cb7166605141ee806b1e220cca10ac19b1942016c2458cb7197611a4651819503422fd4599808107ba027411d8f608337114c65d8067166632c422f805b03360ddc0b183ab02b22f4c0a48acb01f2020403586990d3a19dc34282150d7632dc5ba87a120bd085602d815f03aa2dd406585831ea20a346318c8101da095441287130756328c7a78caa83a7065402d419b80b605140b1c19517e905160da805b02be05645e980d983863e045ba40cd832e2fd2033c1a100b732ec60f81d11962114c6508cb709aa32ac02d839b071e32f42978ca280b70744658816300ce307c65b84d5195603ac1d8801d047a114c65080371976) (ReplayFast.packedGroup 6 0x79621681e48003000430c8ebe83b7426c80041d3a13622a20e8d09b10dd01ae84d806a839f426c4d841cda13622ea0e1d09b0e8106b684d89308353426c4d641a7a136257a0cdd09b12a9064e84d894e831b426c4b6417fa136219a0bbd09b121505d684d897a82d3426c43e4165a13623520b1d09b1289057684d896282b3426c47e4151a13626820a5d09b1311051e84d8994828b426c4604141a136269a09cd09b063104de84d89068247426c491410ba136247a084d09b1275040684d888881ff426c45e40b1a13626a2037c06f0cd610d2052c0d51b3d000684d800106321834148802701170afc0de404d809a42bc0bf8311079a0f3c017c2c10041009609982788003196430c8025011619ac0378deb0b4609842a2804f02b600bc1e683c9093e12841c28000811700940c3861701621efc012830f05823aac0de4025816218cc306861701fe0094085808b014a18cc335804f0201022e0378633014a168c2d6834d011502964b38f84804b03fc037810909d2048c01280a5024604242c880ff0cd619643198619026e37ac2d6804f0272056c1318375093e1284000904f1b5d04de2c880b1038e3ab414e8ee504ae1e1c09b41398cd601bc0bb81da826f196430686190782082c7be81650001048e30682c30521042632c856681ff01bc05886170f7e09840848a1301fd042605886170f7e37ac0ad866b009e1964319860d0216159c14981df01f103fe130806f0c660b0c272844d004209cc15840b1816205f4220866b00de02c4735909f086902c630c80b10cb2266c00040b18b5618cc2d0812304c619ac32c85e1041202c407f80f9060e3aec24e40b19aa212043ba80b081ff266c104806f021203fc21a830719f9042610484471c4203fe16180ff021206a2091c66b07920f0c0378434810f131c26b407f8c62048c44888a100fe0cd4425407f80fe225c04390371131048e03f8897010e226409b90351095021e84d88a1113e12bc03f8897010e22546bf889d1af21d3c38786611126385c7658762810f426c44f862b0c761e4c765889280ff228403f8087113101fe09b884b00fe2282043d09b0be6227c257815119ee10e470588950bd217ac372858f0ec6223427f8ecb042e14dc1aa83651126084c1ef85870afe107443f889d038e0abc0998769001e05ac0918086826f22840da85a480ff05f403f84a7112901fe84d889f0b0a373c3a987550dce1bac3318441211a224c259856f1f823b641fe83e106da01fa097c591023a04cc2dd405ba136016a095c32b064e232a047c5770b1e023a074c601091a06e2047c7c3011e087203fc07f01d1049649e811389c6049207bc0f71b6a044a092c5fb0249049e63d833f182d04962f685d0823338f40034115986e0cfc001411183c6069c0ef40d18b120cf4068410585a620a207dc4a9109d03e62798193065a1e9a07ac15d07f503ce2af87b081d736ec1ae826502490126024851480bf00fc02f8f7081d30d5433e892e81bf057423680de81c7084467d901304f9037e72080db9fea06aa06cc985186d035e0078456802b281400a8b5081a7067474a40d18b120cfc63940cf885208b2054c55720a1001e003909b12b5001e05480cf000e130c4a540cf90c602a432c871701a1001e84d895b000e02a6067895c800f02a400389528153426c4ad8793044e422c49c89430aee02a4431831f065224b40f888d0800f426c4ad844112ca128c431894303de279c49c8d07000e3602068c32911a1033e190892d019e03444a98187138103460688321125a05ec25780cf204a42bc3b1890519fe1cf40338cf5129635e44ac81271bf503461968862819f250c06789530f2618aa067c943064224b43268187019e034449c908d0bc503462598dd11a761d143a3894b0dd6198c70e903510c5033e2f589051d7e11040948f85091e243a019c1430065033601680cd10ee34c2066c12905720b940168d310ab619144be40cb8c6a36fc072838900ad026e31a80bf04ee0082016c02d00bb0bfc0918e24805b00b417e9076805b0ae431a82d9019600b407885b7003a05b41d5812908b100b602e8651019600b47608000805b0ae4825805d20ee03a416d809b003a04741d5842d09fe00b43948dec813703bc075817b035100b631a818d043600b4012820107a2139a02ec2b9013600741d5842d09fe1f7c02e8ff706120ac413a80cd0ebd026e06582b90c6a03bc21787df00ba026c12640cd857218d427e84e50e520c22065c2b902520b8400b861b0c321ca469840c581e23b52019c0450066044204ec11d0b81011e16d8046813717f4000408d89820fba003c1850bfa0a442c6857700a6001a043c6230bfe25fa041c27307b20a64150407b8a9610c203ccbe118da0bbc64b40758aee0eb41da89fe80d726446dc8994800f06040c39097000d019e2f984391c161cf4320853d0a7e37da02fc2011fc1016e18c800880b303bc761812a80af03142c7829480ab177c0b4403784a607fa01ac5630271009e31a81f28037102c11040198c6a04f2009c63507f5004615d853713a1003e2478491003900260078009010e307a004c00f01920024658815917a6004c65d8461194600445ba8f3b1f3a0062008c009196205645e9801308c2328c65d845f001e016402b8027173e050c06880cf1956320400885b50a0e)))) (q (q (ReplayFast.packedGroup 6 0x17ac67f87430d8203be732820d007e02fa068c8c3067a02e40bd8cff0e7a33d419f8327215e03443b48d7911a503467648701046600fc12b8007042230ea05fc8fb0422231205cc165016718c40ac402f857e00ba024c5d90091017e2ad805e80eb0ec403a4055857e015202ec31300b902960c3859481330ae416f4085817e03440bd8ff90bb218d472485e520f6081c8578099040606d431880ef0206131c059861901ea078c0d1808518962e9464b8be105921fba042c631010a040c02280d1040e029403540b382f642bc07e81030c6203bc05f80d1098e07a405c80210166081c1388ff90bb204246aa862d1b1a0b72084c591055a07ac2a24103a0f612340bd8ff904e2081c8578e49013217642f28103021a1e72081c59108f20b7431682a481df18c4042817b1ff2392483d8207215e026408180ef014a03ac02241039c92081c83d817b1ff242bc04c85d90c6a179410180d1010a18c4627806b014a0c9c075819281df06a40a28211024502fe724817b1ff242bc13880fd0c6a02fa042ce4902f63fe4857827101fa18d404280bf817e350c2d485ad055a3682042c08101a241ec724820702f63fe48578099056602140778103064e240a081c5e9064e1eac03f89410e8a1d0c39e82110c4e1b0467a84f5059a373c28e82f5044a2522042c08501df0c9c0034085864e01fc04289010c7623fa042c7ab0e861b043a286270bd238f41a0851d13be0bd449a8d7d044a24fa040d07b1c92081c0bd8ff9215e02643c980d101021cf4320863d0bd60732040c0d120f63924103817b1ff242bc04c85d9056609c407e86350cce02047a080bf1a860e0403180850b52258471f81028103199c83d8e49040e05ec7fc90af013203442ec8081031202163148063087234744568913024a264a040c0d120f63924103817b1ff242bc04c82b304e20c0c07780630206049c040807f121204244ae40818566018c08186670f2606d4040888f115a074c3b181c31162054c578408180c61b1c33382b3036a045c48e883d1072264c2f584b115e2190c67985930e8a1d0c2e5843d087618bc35e86c105e60b34111820f1aaa41f41538081010a0a0208bc063022e244c48b84b10ad61d14373848d1f820d543ce412785ea08946dd85b30a5a34bc6aa411785ee0426159806b0c8d040e2dc8919116625444cf84b10ab903be0bd8ff90bb20622068c17b215e03f40de40a5a0f63924103817b1ff242bc04c82b301fa17cc19381370212001c27185ed0ce206f40cd40998bb21644138898b0a5215cc6b08a0b0712015483482a4808b0544193819280872ffc0e28be4803b0644026401782ce010c07783b1002e0074339825d008a06d430c861302d6026400982d70c6207642808d55014a03440cc8139009a035409381170c06040c0b88c6f1cf5045e00981b5027a004c0ea810316562e5c5b5811718a904f662b881b1731049e0938bc502062f1a093c0d5163a09ec5df40d5842601fa068cffb0acd02960d28197061a159a04cc0430c32067c1ae40459d86010e30c861b0b8203b42478098806705ac02d403181de0882005c1b3008608a406880471646301c5d98719180201fc123800905e2185c30c8c05183a049c0a483a1008a035401886690d56058412b8f7d04720b140198c0100160292019c2c501aa09ec1558c0100660b6c5c8406d8c6205a2021c0d10452301c09e80091646185c30c8c1d024e0e84036804316b2075c0d74043849e035401880430f760a342c1827b0d06300436d85d30a4e053c27789ba80db08a40688a4d00d904f6526815b036a04f2114c33f0012034430c8fab024d088607680e10f3d06760d28008800b115c2b6819d0009086e3188875064e217210bcd7f10c908560bc83210e9e1c6a109c323064e222a105c3a107321d6a100c56f0966275a0ffc20103fd0776382874903b90806192807e83ff07ec318884c82a719043a286e71ae2228c1f08153067a020407b859283f70c9c03f41cd89660732075c0eb0159012e31a82d9091a02b4075804b01420f120b2c32702c9040644588830202277c44241799ab219840ee4141a0b230d2066c313019902a64928631064e25a2030c3c900c205e2043c2dd0bfe123424787b91ed204a442040018c46000430e40638f621cc40318e491235018e45b80870e861b0403188b6810f33fc0a0406392ae05042f582b505ee39941a0820d1349014615a82ce8027004c0fd806300a2114c07380ef0c2a03840768071034604a47eb8d0f0ca20884043406383f6004c32c81f7032a270a028c1951ec9004e0fd865903f6185430c860b001e123c0af81a1032a068c78f845309fe004c3ac81d50152014411481330b6e0fb403182008153114c08f812908a213fc05482530536084a054c26707e202a4081806380c6159a081c4c713c607fa054d01f0152347c126401388a607ec27f86150c32003c247811f025211440d0819503463c7c25280130416164445f81031a3207a405e80868417068c0ca81a108a2123c0fd80130c2a182c228845309fe04a40d0820b0427080c31a8566841713fc26b4013894a114c27f86150c32182c0af8051045204cc2db83ed0ace004c100c2ed000e13c40ffc06b065607420fdc1a3001107ce094805a818f09c406341e18c6a05ec07a81e083e3027408e8deb0c49) (q (ReplayFast.packedGroup 6 0x4e1f6866d0151004600680110c62132c14140118c620044265802d01a235ac0dd4011899618d406384ed022900360088631001a12442478e2d099600a402080d10046004c0638114804704cc04940138c6a02ac73080a90b1e071c01a876c801b18c4008863502f6003401585d901ea1764248848f002628240ef80b500d20272009c1f7002e0252006c17b215e004431a860b004e03d4006801308a60442006c01102f642bc30580270046003402b4023804615dc2148ee70135003624786350c1605ec0c5824d004e186430a90af204a004406e81f702f602142c786351b4a18e40d88055060a16b46d680490019015e305817b0c6a06ac730805c801b003404f40419d86360c7c183c6806b163c08682dd006900560188f1e80231f7c32880571c5a124400a802d0052010405c8d831d860042020c0571c5a1f7c3288029002a00b42a080d8802b1f7c31a8057008200b40328f83002a066403840658cb2022c06480d080af18d4042817b0fbe015c032860b0b5a168c013833703d1019602b87df0c62019202bc631091e023c3ef88f10c6a023c24880c30c1605ec02b818b0499015e00980dd0c16009c31a80f50c2a1f7c15f8057018a0afc2f2802720f21f7c042801b02f606d431a83030f720b746a282670406003403e807905522fc45cc8bc7028603da03cc07f03a601e2062c57720a61ee4098405782f6021431a805703d1030e3ef8dbd03ee00ac04ac11d1041023e3ef817b010a1864309861b002e03342e0905503c201bc78c857702320fca032c085091e40240bd802b0bb20b0403481e880bf14dc01f85730b1e36cc062864480570214066817b0c6a0c4418585650236017c08f818b057a081404a81a3010a05ec0c5845b019a40246f5801b036a18d401580a9011e033c3ef806480570f4c488802b0276030c195806a8187181c4b94095823e08140788085201209dc0bd812502ae04ec0158095043a010a04ac17b215e02143ef80c3012904960f18a09098d047e0bd86350e5221dc4fa853b0c1e037407a8a090fbe078a08cc1ab08a60d7a03bc07702e5036e06d874c822f006c0574101a0820012065c15d0636052a054c0a9019618c40a340fd864a00b2054c631019603f40548101005a24f4191808111dd040631880cb064a24f207ec63101960c6c49e40cb81ca032c077c08501b50396196802c81b70cac00d4087888218cc2ff852d010e0002065c3210151024e049802c816f00b461a89d317fa06dc73080db17c5024e6f880b881230cb4192815c811f15dc769808e810702dc29c813280ef047c0c7405781263f2c04884e68087401c0d5401183320042014c02d002a022c06580e100863c7c0fc807702be00a42d986090a6e14b42cf85a701ca177402b8083207203bc01a845c81df11ec204844881cb0384801814d00ae020c81c8455006b298420885791eb900a607081f900ee346c78f901d01ca00a401a80f881cb038468d8f1f0f2a1152065c0430b56032c07c4043808600b2063c5ab019500d6188855b0aca031c13880350821034601684cb0171024e04983ff1f950196638828f171900462e0852d0a76423c30d89c513ea3c7c00980651de20d3c82e80111406034432884c9030e016a068c4cf129a2cc40e98cb2819335dc30c88f08173148c4fe408b916a078c016407197a207245b9406d986a06fc5f1405d81ea077a026c11900fd00b6318805d064e01b442c805d005a15cc27f8ecb06c20d5431a804d10b615bc6f284b30e8a1cf43738cf51f8201c410d82bf0582026a016c05d009a001c3d5873d19ea00b4045886113be35e410b821a811718d402687ab0e7a33d403882c1011500b6026802d10aa17ac02e885f0b8602944304071809a00b442a85eb05b2217c6a785c30afe218443285ff05210176434804d005a215c2f5805d10f61eac3a186c103fa399202ec02d10ae0bdc15a804d0bd600fc765820d10e60b348138dd0805b01b4016863110da01b41938858805b0c4c016800900ba1c4430c907880bb017418982b91b060c2c189802d032a38dc2aa86170f7d01b63188321063621a2002c441000901360bf832700d900a61a48f590c45006e81286310036230c462401b803602e482086310bd600a43a186c1009a235c077888a809b02e400d90410bd600a439e8cf507ee05ec31883270e6242bc2e18d790a9900a6706863f095e221200dc17b009a006c05c8631005201c44f380d1020101c609588f28053232419388ee8037006c05c80fd090a05ec31881b507a615dc68490530096131c14181f701861cc42578a11171206944ed8b3e803702e40bd8631083a006c6848ecb02021e4c06887d70e06018a00dc41d01fa121431a86bf00de045c5ef86230c4a17fc2db85a1093a090409284ef007e13fc1b28ef71c0610d403880c901ca086400d889b00520edc09d80dd02aa18c406a80b901fa15c406882b705a207042598e431cae239c1ea88ea824b02e407e84850c6201bc08b86250c4610740bd8793024a15947c281d10202034415b41258c6a139c45288f6822f0ecc2d8853b0b6a03741ad410388521c9c685900a81fb02e43188117118a235c07e8102822f230c05c811703f605ec67f87470cc60c9c26d84af009a233a08bc0d1021318c406a41038c62222a068c0b90c62034446288d701fb) (ReplayFast.packedGroup 6 0x1c25a8015001e04047168f1f0461000e0038009096a06140148355002a003c2c785c10b7e147427d857300062d0456887b5189d00a63de8089200e22ac37040098b1e0022007c58f096602a4004c577069a1f0c365902f21460a4c13790b500c1001e003800f002a002401f855e80130024091852d06b90026003804d001e00541fb80090052019c190803f064e1d42014c007001e157a004c4b301d602a48518577085200e405e8028800f003c00482d7000e048c246804700b5001e2c7804d001e001c2468033017a1244247805b010604cc0f38db30bb2184c03d812903da00dc1714033801e015a003c01500c612bc6718015001e00cc031804d00aa001c02d84af1c2e1cf4333820b001204a470983550eb61474312882f20ea18740f289870152034c3c2877d1baa05bc37940078636001a02ac03300aa01c2019c58f0ae614dc32285f90c4a10bc0194055802a12bc70b873d0cce015402b833f017a000c157805b01d206e406885ff1baa02a42bb8429005101562578e170e9219942f480ab00ae016c02a81cb0bde180437b80d1054e029c1748342809b03e4007c059005a0cb400a805903fe15c4007858f005a07bc004831300c612bc38381790fae1d14385841d0c4e33a43228485064a001c06c804d19f614741aa806480b3005400483130606021408b80ef00c612bc037805f0f2619043a286bd02120c8c154826b000e09fc06c4043864602d201ec1ef040100c60168ce7028201b42028e6101be100a00ac06b01d600f453a800f002a12141af8e9b00623a1c2168ec100b2057c06b4015807a010c007802d03de005453a8091186201cc0fc815f015901ce2c78073085e03b407080e719b2071c3e184150b9a02a2048c48d14e900566728015186d01be075812280d7032c04280f68087010c0088035010a016a023c10505b1010e06680ca801f02e4007403d8022005c82080e4802f03ac2208633001e007c07a873f0aa215641e783cd002e00f429c853706d2382422d82bd025200bc02d403d8c4a123c7e3401781d6003c07a873f0ab215440be801f00863afc00b803c808719ac03781191f8d00f60948ebf0c36010a013c02700d6004428e8063095e00f430a809d15a100f6013806b0c2e14dc01e802d063e41e4038403d8022001c18d832300e20204023402780d6004403184af0a6e047c31f87430d821d1438f86270a5a14740488027007a1d8c02683250a1a0c6c732802d017e02140384091802212bc29b811f0c7e1d0c36087450c4e14b429c853b0c2a16c428e8ad106aa117408780930132024403e4099802212bc08f863f0e8a189c38f8e3d013200b419280d88133021408a4093821e0044257811f0c7e1d0c36087450c4e04e40498e3d01160c7c01680dd0e21024e03e8011023e0246028804c80d701ac30b853b0a6e18542d8851d0122024c19081750aaa0c4c04c8ff1032a1c4204ec3551c25024e83c8e1306aa1d6c08d4091812214b401f80ca812301ac30b907880d714b429b851d00d600fc0498d790ea6189c04883270099024601a809102ee0c6c09b4091810a02440164093807e024c085403f865a00fc10a409381260256196803f807e00d2049c21510d603fc09080b080d70cb401a855f007f02140164011814a02540528011010a0c8c05940118c6a024c29b803f0ae6004411282d91e7a0ae47024011813e00b404980a51d960104008806b14ea3944096409586360272049c093012a1d9c04e409586360292049c09501b6029404982b505ee179c059831b013a021407e41238fbe003a08fc5e90bd600f208ec101003d00a61df8029135d046e190897681ef00d407b40cb835a032a08cc6170c36099429c800f0806037407a4031801e00c41af401f8c62007a065c631019504063188100812318c404841158c62248205fc631017d00163188004808b18c402240638c62018a079c63101e50446318885281f318c407c410d8c6208ba07bc63103b501ae318806a81eb18c426740f18c62229a06dc63103510366318890881ab18c446b40d18c6225d2067c631132d032631888f4818f18c448c40c58c62251a061c63111e50306318896e817318c426640b58c622542055c63112650296318815c813f18c40a8409d8c62052a04ac6310289024e3188122811f18c448b408b8c62243203ec631111d01e631888b080eb18c445940718c62260a034c631133d0176318899c808f18c447d403d8c622472013c6311355003e007802d05ae009c3ff835f0762030401e8e2d0fa500f601e8027801e009c023899b138d011e74d8017138d00f6246835e804f03ac007802d05ae04fc06c8d831cc627640af87ce801f18c40078577004e0d7c0fa81f702da04742eb8e9511ee18944c381a1008e0d8c0278b31025e0352013c00f206215dc246849100ea00340138433025e015a013c63109221ffc0fb812f0acd003e3188e99004e1ffc0fa81f7013a00f408e805d00d2003c00682ad0acd01a671481f0804f009c29c848f075601964178454804f3a6421a81f706be1234006802719cd01763d98017105d009e31880a900d60c8401340578c62159a021c3cf0786010c82a40558b22072c0dc82af20890126318902f003d010631880a4806b036c072402b81523b2c3c9402994c20faa013c4b3095a05d2011c57100fd))) (q (ReplayFast.packedGroup 5 0x400384b30016378c39e8cf5000a410404385f50b0a145a002c007005a0014242803c800f0114003800d81ca0002003c17d001600044e08087000e10841dc81a7066221aa004c60b0499001e0c6833102c5000600380090c0212340069037015a00046f7852d043d003600480070006009c112800d01721de40ad801901f100360088007002602040068011002602040018009004e089417a8063095e003c76685cf015a043c094859301160c6c06c401380c6001c00980c50646030a009c011095e0024246843f0c02004c03f831b01e200540c1807c802b077436285eb00a2043c22b40138022152406a801b063602ba007c0110ade15a4011831b01523b2c03840098012001c008800f0882007c054810d0966378c3a287470dce198c00684211a223f02007c009000e0044031800d001e089c015908a801f02d418d80d0801b030418d80c48013001c0048063001700740204009802218a424984af0fbe00240548ecb0f2632cc189811f00163b7c21c807900ba023c08980c48017004405a807500d2031c15a855c801300440bc870b095e089c06780751a26152401680850191001e0088007015212cc6f187470cc600240318227001a002c00780d1010a010c00d400f8022089c18d80b48017004400380a90966378c3a386630012018c3a286e7091a002c20e83df06aa37fa005c003001a003c2608779011a0de42468011000e02a42598de30e8e198c0048027044a163c0a682d9001616f402781cf08f9002e2c785510b5a166420b81cf1cc2002a007c4c10ef204d4046837b0c6a0b6401782bf04ee02ec1e5809b09ce1662006c0070152004400184b31bc61d1c331800900c6089c01387490cca15bc2c7802d03de1f5c20e800d1c7e089417a8343054e16f43df854f05b2221c6aa8110801b00b419280b480130f2425a873f0202363c0164007800e018c01d8ebd01f1001e2bb842920a6124c003863500960c5c006827500ed001e00880031d961e4c25786410e8a1af43138493004e1c9c15386cb06c640bc05180970aee10a4829800701e201c4081827d01c609ac106808b015e014c0b587350265001e00880031d961e4c2498027095e19043a286bd000e0c6c03f40078aee09b40814003800e005c00180070792270439f818701f5000e0038003001211040c381f308b5002600383c90c6612d40048015001e129c810802d002610b435d80b7020e11fa009c007094e000c25a8009002a003c05b819d0025000e00389c1000e002400a800f030e05f4001805b0062276475f4003800e06040c28003005213e42758020805310b4003817d0c663fcc35d842f005a) (q (ReplayFast.packedGroup 2 0x40018027000e03ca002c00b005a40dc002400b865a0002002c00d000a01aa004c0950001001600080950012000c00280270002001e257832d006a00b4042800680130014079400780ce0c8401f89df064e24a2002c005015218cc0018441003e04740248ebd13c60c5c248848f001202841048024800b) (ReplayFast.packedGroup 0 0x48001001601ac0164001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22844 : (runProg 6 (evenMask 217) (s22844,get4 s22844 0) p22844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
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
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22844 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z6126,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2008,(R Z7401 u30 30),Z2008,Z2008⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u1 Z180 1),(R Z5059 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1100 u30 30),Z6422,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2240,(R (R Z7651 u30 30) u64 64),Z2240,Z2240⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R Z5316 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z6692 u47 47) u110 110),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R Z2608 u122 122),Z3738⟩,⟨⟨(R u78 Z632 78),Z5575,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1808,(R Z7024 u47 47),Z1808,Z1808⟩,(R u53 Z2818 53),(R Z4148 u86 86)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z916 u86 86),Z6210,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u48 Z2032 48),(R Z7470 u110 110),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u78 Z263 78),(R (R Z5101 u86 86) u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1179 u95 95),(R Z6490 u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2339,(R (R Z7747 u30 30) u64 64),Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u106 Z476 106),Z5411,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 (R u31 Z1557 31) 32),Z6781,(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,(R Z2689 u56 56),Z3794⟩,⟨⟨(R u78 Z689 78),Z5816,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1838 4),(R Z7162 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2893 120),Z4234⟩⟩,⟨⟨⟨Z88,Z4701,Z88,Z88⟩,⟨(R u4 Z976 4),(R Z6290 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7518 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z329,(R Z5192 u86 86),Z329,Z329⟩,⟨(R u121 Z1280 121),(R (R Z6554 u30 30) u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2445,(R Z7805 u47 47),Z2445,Z2445⟩,Z3566⟩,⟨⟨Z546,(R Z5456 u91 91),Z546,Z546⟩,⟨(R u32 Z1623 32),(R (R Z6880 u64 64) u110 110),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2725 53),Z3875⟩,⟨⟨(R u31 Z713 31),Z5986,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨(R u117 Z1903 117),(R Z7217 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2910 120),Z4312⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4958 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z6348 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2198,Z7586,Z2198,Z2198⟩,Z3331⟩,⟨⟨(R u68 Z365 68),Z5229,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1337 u122 122),(R Z6650 u64 64),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u48 Z2480 48) u64 64),(R (R Z7843 u47 47) u110 110),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3647⟩,⟨⟨(R u68 Z586 68),(R Z5502 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 Z1746 106),Z6944,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2749 117),(R Z4064 u91 91)⟩,⟨⟨Z753,Z6074,Z753,Z753⟩,⟨Z1948,(R (R Z7287 u47 47) u110 110),Z1948,Z1948⟩,(R u121 Z2942 121),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z6146,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2016,(R Z7431 u47 47),Z2016,Z2016⟩,(R u124 Z3083 124)⟩,⟨⟨(R u65 Z206 65),(R Z5071 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u31 Z1134 31),(R Z6438 u47 47),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7681 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R Z5326 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u95 95),(R Z6702 u47 47),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2623,Z3758⟩,⟨⟨Z637,Z5586,Z637,Z637⟩,⟨Z1816,(R (R Z7031 u47 47) u110 110),Z1816,Z1816⟩,(R u53 Z2822 53),(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4629,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z6224 u47 47),Z940,Z940⟩,⟨(R u120 Z2059 120),(R Z7475 u110 110),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z302,(R Z5130 u86 86),Z302,Z302⟩,⟨(R u32 Z1184 32),Z6506,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2346 u110 110),(R (R Z7756 u30 30) u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3446⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z5422 u91 91),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 (R u31 Z1561 31) 32),Z6800,(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,(R u120 Z2693 120),Z3806⟩,⟨⟨(R u78 Z699 78),Z5855,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1854 68),Z7181,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 Z2898 120),Z4252⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4732,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z6306,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z334,(R Z5210 u91 91),Z334,Z334⟩,⟨Z1302,(R (R Z6566 u30 30) u64 64),Z1302,Z1302⟩,⟨(R Z2449 u112 112),(R (R Z7814 u64 64) u110 110),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3582⟩,⟨⟨(R u4 Z555 4),(R Z5473 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),(R Z6913 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),Z3879⟩,⟨⟨(R u31 Z722 31),(R Z6014 u110 110),(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R u117 Z1911 117),(R Z7237 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2917 57),(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4965 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1023,(R Z6362 u30 30),Z1023,Z1023⟩,⟨Z2220,(R Z7619 u110 110),Z2220,Z2220⟩,Z3351⟩,⟨⟨(R u68 Z372 68),Z5250,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u31 Z1342 31),(R Z6662 u47 47),(R u31 Z1342 31),(R u31 Z1342 31)⟩,(R u121 (R u117 Z2544 117) 121),Z3683⟩,⟨⟨(R u68 Z592 68),Z5531,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1761,(R Z6970 u64 64),Z1761,Z1761⟩,(R u53 Z2758 53),Z4090⟩,⟨⟨(R Z757 u95 95),(R Z6090 u47 47),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1966,Z7300,Z1966,Z1966⟩,(R u57 Z2951 57),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4536,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z6162,Z882,Z882⟩,⟨Z2024,(R Z7443 u64 64),Z2024,Z2024⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z213 65),(R (R Z5088 u86 86) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1156,Z6450,Z1156,Z1156⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z7693 u30 30) u110 110),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3417⟩,⟨⟨(R Z461 u14 14),Z5361,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1499 u95 95),(R Z6710 u64 64),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2649,Z3775⟩,⟨⟨Z641,Z5686,Z641,Z641⟩,⟨(R u4 Z1825 4),(R Z7072 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u117 Z2836 117) 120),(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4648,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,Z6234,Z956,Z956⟩,⟨(R u120 Z2068 120),(R Z7482 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z307,(R Z5147 u86 86),Z307,Z307⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z6522 u47 47),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2356,(R (R Z7762 u30 30) u64 64),Z2356,Z2356⟩,Z3498⟩,⟨⟨Z515,(R Z5429 u91 91),Z515,Z515⟩,⟨(R u31 Z1566 31),(R (R Z6845 u30 30) u47 47),(R u31 Z1566 31),(R u31 Z1566 31)⟩,(R u120 Z2699 120),Z3840⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5954,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u68 Z1862 68),Z7191,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2902 120),Z4266⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4923,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z6322,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2166 106),(R (R Z7565 u47 47) u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3258⟩,⟨⟨(R u4 Z341 4),(R Z5216 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u30 30),(R Z6626 u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u48 Z2465 48),(R (R Z7827 u47 47) u110 110),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3620⟩,⟨⟨(R u4 Z563 4),(R Z5480 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1703 65),(R Z6929 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2740 117),Z3883⟩,⟨⟨Z736,(R Z6028 u64 64),Z736,Z736⟩,⟨Z1919,(R (R Z7254 u30 30) u47 47),Z1919,Z1919⟩,(R u57 Z2929 57),(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5000,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R Z6386 u110 110),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2228,(R (R Z7631 u47 47) u64 64),Z2228,Z2228⟩,Z3357⟩,⟨⟨(R u68 Z379 68),Z5263,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u31 Z1358 31),(R Z6672 u64 64),(R u31 Z1358 31),(R u31 Z1358 31)⟩,Z2576,Z3719⟩,⟨⟨Z619,Z5554,Z619,Z619⟩,⟨Z1787,(R (R Z6997 u30 30) u110 110),Z1787,Z1787⟩,(R u53 Z2762 53),Z4116⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z6098 u64 64),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R Z1974 u110 110),(R Z7340 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3010 57),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4592,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z911 u86 86),Z6178,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2028,(R (R Z7449 u30 30) u110 110),Z2028,Z2028⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z249 u14 14),(R (R Z5094 u86 86) u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1174,Z6474,Z1174,Z1174⟩,⟨(R Z2319 u47 47),(R Z7728 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3424⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5389,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6730 u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2662,Z3783⟩,⟨⟨(R u78 Z681 78),Z5726,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u4 Z1833 4),(R Z7115 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2846 117),Z4220⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4689,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),(R Z6278 u110 110),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2095 57),Z7490,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3175⟩,⟨⟨Z321,(R Z5181 u86 86),Z321,Z321⟩,⟨(R u121 Z1268 121),(R Z6532 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2441,(R (R Z7766 u30 30) u47 47),Z2441,Z2441⟩,Z3505⟩,⟨⟨Z541,(R Z5448 u91 91),Z541,Z541⟩,⟨(R u31 Z1572 31),(R Z6871 u47 47),(R u31 Z1572 31),(R u31 Z1572 31)⟩,(R u124 (R u120 Z2709 120) 124),Z3866⟩,⟨⟨Z707,Z5970,Z707,Z707⟩,⟨(R u53 Z1874 53),(R Z7199 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 Z2906 120),Z4293⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4952 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z6338 u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7576,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u4 Z351 4),Z5223,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1326,(R Z6638 u110 110),Z1326,Z1326⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z7836 u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3639⟩,⟨⟨(R u68 Z577 68),(R Z5494 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,(R Z6936 u30 30),Z1735,Z1735⟩,(R u117 Z2744 117),(R Z4050 u86 86)⟩,⟨⟨Z744,Z6046,Z744,Z744⟩,⟨Z1937,(R Z7277 u64 64),Z1937,Z1937⟩,(R u121 Z2938 121),(R Z4349 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5042,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1070 u86 86),(R Z6400 u64 64),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2236,(R Z7642 u64 64),Z2236,Z2236⟩,Z3375⟩,⟨⟨(R u1 Z398 1),Z5291,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1406 32),Z6682,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2598,Z3732⟩,⟨⟨(R u78 Z627 78),Z5561,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1796,(R Z7015 u64 64),Z1796,Z1796⟩,(R u117 Z2784 117),(R Z4124 u86 86)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6110,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1984,(R Z7387 u64 64),Z1984,Z1984⟩,(R u57 Z3014 57),Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4496,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z6130 u30 30),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2010,(R Z7410 u64 64),Z2010,Z2010⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z186 1),(R Z5062 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1101 u30 30),Z6426,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2241,(R Z7666 u64 64),Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z5319 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z6694 u110 110),Z1447,Z1447⟩,(R Z2610 u122 122),Z3739⟩,⟨⟨(R u78 Z633 78),Z5576,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1813,(R Z7026 u64 64),Z1813,Z1813⟩,(R u53 Z2819 53),(R Z4156 u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z6214,Z917,Z917⟩,⟨(R u48 Z2039 48),(R Z7471 u47 47),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u78 Z269 78),(R Z5110 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1180 u95 95),(R Z6492 u64 64),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2342 u110 110),(R (R Z7753 u30 30) u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3441⟩,⟨⟨(R u78 Z478 78),Z5417,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 (R u31 Z1558 31) 32),(R Z6783 u30 30),(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,(R Z2690 u60 60),Z3795⟩,⟨⟨(R u78 Z690 78),Z5823,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u68 Z1848 68),(R Z7166 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2894 120),Z4236⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4704,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z6294,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7521 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3183 u30 30)⟩,⟨⟨Z330,(R Z5193 u91 91),Z330,Z330⟩,⟨(R Z1282 u91 91),(R (R Z6558 u30 30) u47 47),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2446,(R Z7807 u64 64),Z2446,Z2446⟩,Z3568⟩,⟨⟨(R u4 Z548 4),(R Z5458 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z6882 u47 47) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u53 Z2728 53),Z3876⟩,⟨⟨Z716,Z6002,Z716,Z716⟩,⟨(R u117 Z1905 117),(R Z7223 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 Z2911 120),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4960 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),Z6350,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2204,(R (R Z7596 u30 30) u64 64),Z2204,Z2204⟩,Z3337⟩,⟨⟨(R u68 Z366 68),Z5233,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1338 u122 122),(R Z6652 u64 64),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7845 u64 64) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩,⟨⟨(R u68 Z587 68),(R Z5508 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1749 106),(R Z6945 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2750 117),Z4068⟩,⟨⟨(R Z754 u95 95),Z6078,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1954,(R (R Z7289 u64 64) u110 110),Z1954,Z1954⟩,(R u121 Z2943 121),(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4520,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z6154 u110 110),Z859,Z859⟩,⟨Z2018,(R Z7433 u64 64),Z2018,Z2018⟩,(R u124 Z3084 124)⟩,⟨⟨(R u65 Z207 65),(R Z5072 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,Z6442,Z1135,Z1135⟩,⟨(R u106 Z2270 106),(R (R Z7684 u64 64) u110 110),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3412⟩,⟨⟨(R u65 Z431 65),Z5338,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u95 95),(R Z6704 u47 47),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2634,Z3759⟩,⟨⟨Z638,Z5655,Z638,Z638⟩,⟨Z1817,(R (R Z7033 u64 64) u110 110),Z1817,Z1817⟩,(R u120 (R u117 Z2833 117) 120),Z4190⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z6226,Z942,Z942⟩,⟨Z2060,(R Z7476 u47 47),Z2060,Z2060⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z303,(R Z5136 u86 86),Z303,Z303⟩,⟨(R u32 Z1193 32),Z6510,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2347,(R (R Z7758 u30 30) u64 64),Z2347,Z2347⟩,Z3489⟩,⟨⟨Z493,(R Z5423 u91 91),Z493,Z493⟩,⟨(R u32 (R u31 Z1562 31) 32),(R Z6825 u110 110),(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,(R u124 Z2694 124),Z3823⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5856,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u68 Z1857 68),(R Z7185 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2899 120),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4906 u86 86) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z6310 u30 30),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),(R (R Z7561 u47 47) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u4 Z335 4),(R Z5211 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1303,(R (R Z6568 u30 30) u64 64),Z1303,Z1303⟩,⟨(R Z2450 u112 112),(R Z7819 u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3586⟩,⟨⟨(R u4 Z557 4),(R Z5475 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1692 65),(R Z6914 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),Z3880⟩,⟨⟨Z732,(R Z6018 u47 47),Z732,Z732⟩,⟨(R u117 Z1913 117),(R Z7238 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2921 57),(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4974,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),Z6374,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2221,(R Z7622 u64 64),Z2221,Z2221⟩,Z3352⟩,⟨⟨(R u68 Z373 68),Z5253,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u31 Z1346 31),(R Z6664 u47 47),(R u31 Z1346 31),(R u31 Z1346 31)⟩,(R u121 (R u117 Z2550 117) 121),Z3684⟩,⟨⟨Z599,Z5537,Z599,Z599⟩,⟨Z1765,(R Z6978 u110 110),Z1765,Z1765⟩,(R u53 Z2759 53),Z4092⟩,⟨⟨Z758,(R Z6092 u47 47),Z758,Z758⟩,⟨(R Z1971 u110 110),(R Z7304 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2953 57),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R Z6166 u64 64),Z885,Z885⟩,⟨Z2025,(R Z7446 u30 30),Z2025,Z2025⟩,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z214 65),(R (R Z5090 u86 86) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,(R Z6454 u30 30),Z1158,Z1158⟩,⟨Z2295,(R (R Z7696 u30 30) u64 64),Z2295,Z2295⟩,Z3418⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5362,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u78 Z1532 78),(R Z6712 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2659,Z3776⟩,⟨⟨Z651,Z5697,Z651,Z651⟩,⟨(R u4 Z1827 4),(R Z7081 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2843 117),Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4673,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),(R Z6254 u30 30),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u120 Z2072 120),(R (R Z7483 u47 47) u110 110),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z315,(R Z5164 u86 86),Z315,Z315⟩,⟨Z1235,(R Z6524 u47 47),Z1235,Z1235⟩,⟨(R u48 Z2362 48),(R (R (R Z7763 u30 30) u47 47) u110 110),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨Z517,(R Z5430 u91 91),Z517,Z517⟩,⟨(R u31 Z1568 31),(R (R Z6847 u30 30) u64 64),(R u31 Z1568 31),(R u31 Z1568 31)⟩,(R u124 Z2700 124),Z3841⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5958,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u68 Z1863 68),(R Z7192 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2903 120),Z4268⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4936,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),Z6326,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2177 106),Z7567,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3259 u95 95)⟩,⟨⟨(R u4 Z345 4),(R Z5217 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1315,(R Z6628 u64 64),Z1315,Z1315⟩,⟨(R u48 Z2467 48),(R (R Z7829 u64 64) u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3633⟩,⟨⟨(R u4 Z564 4),(R Z5482 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,(R Z6931 u64 64),Z1706,Z1706⟩,(R u117 Z2741 117),Z3884⟩,⟨⟨Z738,Z6030,Z738,Z738⟩,⟨Z1924,(R (R Z7256 u30 30) u64 64),Z1924,Z1924⟩,(R u121 Z2935 121),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5001,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R Z6390 u47 47),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2230,(R Z7633 u30 30),Z2230,Z2230⟩,Z3359⟩,⟨⟨Z387,Z5267,Z387,Z387⟩,⟨Z1365,(R Z6674 u110 110),Z1365,Z1365⟩,Z2581,Z3726⟩,⟨⟨(R Z620 u14 14),Z5557,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1788,(R (R Z6998 u30 30) u47 47),Z1788,Z1788⟩,(R u120 (R u117 Z2780 117) 120),Z4118⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z6099 u64 64),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1975 u110 110),(R Z7342 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3011 57),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4600,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u86 86),Z6182,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2029,(R (R Z7450 u30 30) u47 47),Z2029,Z2029⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z250 u14 14),(R (R Z5096 u86 86) u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1176 u95 95),(R Z6478 u110 110),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2321 u47 47),(R (R Z7731 u47 47) u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3425⟩,⟨⟨(R u106 Z470 106),Z5396,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u32 (R u31 Z1554 31) 32),(R Z6744 u110 110),(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,Z2665,Z3786⟩,⟨⟨(R u78 Z683 78),Z5730,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1834 4),(R Z7117 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2847 117),Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4690,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),(R Z6282 u47 47),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2100 57),Z7501,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3179 u64 64)⟩,⟨⟨Z322,(R Z5182 u86 86),Z322,Z322⟩,⟨(R u121 Z1270 121),(R Z6538 u30 30),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2442,(R (R (R Z7767 u30 30) u47 47) u64 64),Z2442,Z2442⟩,Z3530⟩,⟨⟨(R Z543 u91 91),(R Z5452 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z6873 u64 64),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,(R u124 (R u120 Z2710 120) 124),Z3868⟩,⟨⟨(R u31 Z708 31),Z5974,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨(R u53 Z1879 53),Z7200,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 Z2907 120),Z4294⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4954 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z6340 u47 47),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7577 u64 64),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u4 Z352 4),Z5224,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,(R Z6642 u47 47),Z1328,Z1328⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R Z7837 u47 47) u110 110),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3641⟩,⟨⟨(R u68 Z580 68),(R Z5497 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1736 u42 42),Z6939,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u117 Z2745 117),(R Z4052 u86 86)⟩,⟨⟨Z746,Z6050,Z746,Z746⟩,⟨Z1939,(R Z7279 u110 110),Z1939,Z1939⟩,(R u121 Z2939 121),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5046,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,Z6402,Z1088,Z1088⟩,⟨Z2237,(R Z7647 u30 30),Z2237,Z2237⟩,Z3376⟩,⟨⟨(R u65 Z415 65),Z5302,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1418 u60 60),(R Z6686 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2602,Z3733⟩,⟨⟨(R u78 Z628 78),Z5564,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1802,(R Z7018 u110 110),Z1802,Z1802⟩,(R u117 Z2785 117),(R Z4126 u86 86)⟩,⟨⟨Z811,Z6114,Z811,Z811⟩,⟨(R Z1998 u47 47),(R Z7391 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z3015 57),Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4508,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),Z6138,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2012,(R Z7413 u30 30),Z2012,Z2012⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z192 1),(R Z5065 u86 86),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1102 u30 30),Z6430,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2242,(R Z7672 u64 64),Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R Z5321 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1478,(R (R Z6698 u64 64) u110 110),Z1478,Z1478⟩,(R Z2611 u122 122),Z3741⟩,⟨⟨(R u78 Z634 78),Z5579,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1814,(R Z7028 u47 47),Z1814,Z1814⟩,(R u53 Z2820 53),(R Z4169 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4626,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z6218 u110 110),Z935,Z935⟩,⟨(R u48 Z2045 48),Z7472,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R Z277 u86 86),(R Z5113 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1181 u95 95),(R Z6494 u30 30),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2344 u110 110),(R Z7754 u30 30),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3443⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5419 u91 91),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 (R u31 Z1559 31) 32),Z6786,(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,(R (R Z2691 u56 56) u60 60),Z3799⟩,⟨⟨(R u78 Z692 78),Z5827,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u68 Z1851 68),(R (R Z7167 u47 47) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2895 120),Z4248⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4708,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z6298,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7527 u30 30) u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z332,Z5207,Z332,Z332⟩,⟨Z1288,(R (R Z6560 u30 30) u47 47),Z1288,Z1288⟩,⟨Z2447,(R Z7811 u64 64),Z2447,Z2447⟩,Z3570⟩,⟨⟨(R u4 Z551 4),(R Z5462 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1659,(R Z6900 u64 64),Z1659,Z1659⟩,(R u53 Z2729 53),Z3877⟩,⟨⟨(R u31 Z717 31),Z6006,(R u31 Z717 31),(R u31 Z717 31)⟩,⟨(R u117 Z1907 117),(R Z7234 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2914 57),(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4961 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z6354,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2209,(R Z7614 u110 110),Z2209,Z2209⟩,Z3339⟩,⟨⟨(R u68 Z367 68),Z5234,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u122 122),Z6654,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7847 u47 47) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3671⟩,⟨⟨(R u68 Z589 68),Z5527,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1752 106),(R Z6958 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 Z2751 117),Z4076⟩,⟨⟨(R Z755 u95 95),Z6082,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1957,(R (R Z7291 u47 47) u64 64),Z1957,Z1957⟩,(R u121 Z2944 121),(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z6158 u47 47),Z864,Z864⟩,⟨Z2020,(R Z7434 u30 30),Z2020,Z2020⟩,(R u124 Z3085 124)⟩,⟨⟨(R u65 Z208 65),(R (R Z5073 u86 86) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u31 Z1137 31),(R Z6446 u64 64),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z7686 u47 47) u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3413⟩,⟨⟨Z436,Z5339,Z436,Z436⟩,⟨(R Z1497 u95 95),(R (R Z6706 u47 47) u64 64),(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2635,Z3760⟩,⟨⟨Z639,Z5679,Z639,Z639⟩,⟨Z1818,(R (R Z7035 u47 47) u64 64),Z1818,Z1818⟩,(R u120 (R u117 Z2834 117) 120),Z4192⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z944,(R Z6230 u64 64),Z944,Z944⟩,⟨(R u120 Z2062 120),(R Z7478 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z304,(R Z5137 u86 86),Z304,Z304⟩,⟨(R u120 Z1215 120),Z6514,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u48 Z2350 48),(R (R Z7759 u30 30) u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3491⟩,⟨⟨Z512,(R Z5425 u91 91),Z512,Z512⟩,⟨(R u32 (R u31 Z1563 31) 32),(R Z6828 u64 64),(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,(R u124 (R u120 Z2697 120) 124),Z3830⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5862,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u68 Z1859 68),(R Z7187 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2900 120),(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4920 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z6312 u30 30),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R Z7562 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3211⟩,⟨⟨(R u4 Z339 4),(R Z5213 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),Z6610,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2451 u112 112),(R Z7820 u47 47),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3613⟩,⟨⟨(R u4 Z560 4),(R Z5476 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),(R Z6916 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2738 117),Z3881⟩,⟨⟨Z733,Z6022,Z733,Z733⟩,⟨(R u117 Z1914 117),(R Z7244 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2926 57),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4978,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),Z6378,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2222,(R (R Z7627 u47 47) u110 110),Z2222,Z2222⟩,Z3353⟩,⟨⟨(R u68 Z377 68),Z5256,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u31 Z1347 31),Z6666,(R u31 Z1347 31),(R u31 Z1347 31)⟩,(R u121 (R u117 Z2551 117) 121),Z3689⟩,⟨⟨Z615,Z5540,Z615,Z615⟩,⟨Z1776,(R Z6981 u64 64),Z1776,Z1776⟩,(R u53 Z2760 53),Z4100⟩,⟨⟨(R u48 Z765 48),Z6094,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1972 u110 110),Z7305,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2955 57),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,Z6170,Z887,Z887⟩,⟨Z2026,(R Z7447 u30 30),Z2026,Z2026⟩,(R u124 Z3095 124)⟩,⟨⟨Z225,(R (R Z5091 u86 86) u91 91),Z225,Z225⟩,⟨Z1161,Z6466,Z1161,Z1161⟩,⟨(R Z2316 u47 47),(R Z7719 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3420⟩,⟨⟨(R Z464 u42 42),Z5365,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u78 Z1536 78),Z6716,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2660,Z3778⟩,⟨⟨(R u78 Z679 78),Z5707,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1828 4),(R Z7091 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2844 117),Z4208⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4674,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z6266,Z966,Z966⟩,⟨(R Z2078 u112 112),(R (R Z7485 u64 64) u110 110),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z316,(R Z5170 u86 86),Z316,Z316⟩,⟨(R u57 Z1239 57),Z6526,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2438,(R (R Z7764 u30 30) u110 110),Z2438,Z2438⟩,Z3501⟩,⟨⟨Z532,(R Z5443 u91 91),Z532,Z532⟩,⟨(R u31 Z1569 31),(R Z6860 u47 47),(R u31 Z1569 31),(R u31 Z1569 31)⟩,(R u124 Z2701 124),Z3854⟩,⟨⟨Z705,Z5962,Z705,Z705⟩,⟨(R u68 Z1864 68),Z7195,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2904 120),Z4280⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4937 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z6330,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7574 u110 110),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z346 4),(R Z5220 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,Z6630,Z1317,Z1317⟩,⟨(R u48 Z2469 48),(R (R Z7831 u47 47) u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3635⟩,⟨⟨(R u4 Z566 4),(R Z5486 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1712,Z6933,Z1712,Z1712⟩,(R u117 Z2742 117),Z3885⟩,⟨⟨Z740,Z6034,Z740,Z740⟩,⟨Z1931,(R Z7274 u110 110),Z1931,Z1931⟩,(R u121 Z2936 121),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5011,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z6394,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2234,(R Z7640 u47 47),Z2234,Z2234⟩,Z3372⟩,⟨⟨(R u1 Z389 1),Z5284,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z6678 u47 47),Z1394,Z1394⟩,Z2582,Z3727⟩,⟨⟨(R Z621 u14 14),Z5558,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1789,(R (R Z7000 u30 30) u64 64),Z1789,Z1789⟩,(R u120 (R u117 Z2781 117) 120),Z4120⟩,⟨⟨(R u78 Z785 78),(R Z6100 u64 64),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1976 u110 110),(R (R Z7361 u30 30) u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3012 57),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4604,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z914,Z6190,Z914,Z914⟩,⟨Z2030,(R Z7451 u30 30),Z2030,Z2030⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R Z253 u14 14),(R (R Z5097 u86 86) u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1177 u95 95),(R Z6482 u47 47),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2334,(R (R Z7744 u30 30) u110 110),Z2334,Z2334⟩,Z3427⟩,⟨⟨(R u78 Z472 78),Z5407,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z6763 u64 64),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,Z2666,Z3787⟩,⟨⟨(R u78 Z684 78),Z5742,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u4 Z1836 4),(R Z7132 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2848 117),Z4232⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4691,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z6284 u47 47),Z970,Z970⟩,⟨(R u57 Z2102 57),(R Z7511 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z327,(R Z5185 u86 86),Z327,Z327⟩,⟨(R u121 Z1271 121),(R Z6542 u30 30),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2443,(R (R Z7768 u30 30) u64 64),Z2443,Z2443⟩,Z3531⟩,⟨⟨(R Z544 u91 91),(R Z5453 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z6877 u64 64),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,(R u53 Z2721 53),Z3873⟩,⟨⟨Z710,Z5978,Z710,Z710⟩,⟨(R u53 Z1885 53),(R Z7201 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 Z2908 120),Z4306⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4955 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),Z6342,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7578 u30 30),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3319⟩,⟨⟨(R u4 Z353 4),Z5226,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,(R Z6644 u47 47),Z1331,Z1331⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R Z7839 u64 64) u110 110),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3644⟩,⟨⟨(R u68 Z581 68),(R Z5498 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1738 u42 42),(R Z6942 u110 110),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u117 Z2747 117),Z4056⟩,⟨⟨Z749,Z6054,Z749,Z749⟩,⟨Z1942,(R Z7280 u47 47),Z1942,Z1942⟩,(R u121 Z2940 121),(R Z4352 u91 91)⟩⟩,⟨⟨⟨Z175,Z5056,Z175,Z175⟩,⟨(R Z1097 u30 30),Z6406,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2238,(R (R Z7648 u30 30) u110 110),Z2238,Z2238⟩,Z3380⟩,⟨⟨(R u65 Z418 65),Z5312,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1435 124),(R Z6688 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2605,Z3735⟩,⟨⟨(R u78 Z629 78),Z5565,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1803,(R Z7021 u64 64),Z1803,Z1803⟩,(R u117 Z2787 117),(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u1 Z814 1),Z6118,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2001 u47 47),(R (R Z7394 u64 64) u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u124 (R u121 Z3026 121) 124),Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4510,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),Z6142,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2014,(R Z7424 u30 30),Z2014,Z2014⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z202 65),(R Z5067 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z6434 u110 110),Z1129,Z1129⟩,⟨(R u48 Z2247 48),(R Z7677 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R Z5325 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,(R (R Z6700 u64 64) u110 110),Z1490,Z1490⟩,Z2613,Z3756⟩,⟨⟨(R u78 Z635 78),Z5580,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1815,(R Z7030 u64 64),Z1815,Z1815⟩,(R u53 Z2821 53),(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z6222 u47 47),Z938,Z938⟩,⟨(R Z2053 u56 56),(R Z7473 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3105⟩,⟨⟨Z281,(R Z5114 u86 86),Z281,Z281⟩,⟨Z1182,Z6502,Z1182,Z1182⟩,⟨(R Z2345 u110 110),(R (R Z7755 u30 30) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3445⟩,⟨⟨(R u106 Z482 106),(R Z5420 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 (R u31 Z1560 31) 32),Z6791,(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,(R (R Z2692 u56 56) u60 60),Z3801⟩,⟨⟨(R u78 Z695 78),Z5837,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1853 68),(R (R Z7169 u64 64) u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2896 120),Z4250⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4730,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z6302,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),(R (R Z7528 u30 30) u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3206 u122 122)⟩,⟨⟨Z333,(R Z5208 u91 91),Z333,Z333⟩,⟨Z1290,(R Z6562 u30 30),Z1290,Z1290⟩,⟨(R Z2448 u112 112),(R (R Z7812 u47 47) u110 110),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3572⟩,⟨⟨(R u4 Z554 4),(R Z5463 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),Z6910,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2731 53),Z3878⟩,⟨⟨(R u31 Z719 31),Z6010,(R u31 Z719 31),(R u31 Z719 31)⟩,⟨(R u117 Z1909 117),(R Z7235 u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2916 57),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4964 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1018,Z6358,Z1018,Z1018⟩,⟨(R Z2210 u47 47),(R Z7617 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3341⟩,⟨⟨(R u68 Z371 68),Z5247,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1340 u122 122),(R Z6658 u110 110),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨(R u68 Z590 68),Z5530,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u106 Z1755 106),Z6964,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2752 117),Z4080⟩,⟨⟨(R Z756 u95 95),(R Z6086 u110 110),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1963,Z7294,Z1963,Z1963⟩,(R (R u121 Z2945 121) u122 122),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4532,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R Z6160 u47 47),Z869,Z869⟩,⟨Z2021,(R Z7441 u47 47),Z2021,Z2021⟩,(R u124 Z3086 124)⟩,⟨⟨(R u65 Z212 65),(R Z5087 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u31 Z1146 31),(R Z6448 u64 64),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7687 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3415⟩,⟨⟨Z440,Z5355,Z440,Z440⟩,⟨Z1498,(R (R Z6708 u47 47) u64 64),Z1498,Z1498⟩,Z2645,Z3762⟩,⟨⟨Z640,Z5681,Z640,Z640⟩,⟨(R u4 Z1822 4),(R Z7036 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4646,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R Z6232 u64 64),Z950,Z950⟩,⟨(R u120 Z2066 120),(R Z7480 u47 47),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z306,(R Z5140 u86 86),Z306,Z306⟩,⟨(R u120 Z1218 120),(R Z6518 u110 110),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u48 Z2351 48),(R (R Z7760 u30 30) u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3493⟩,⟨⟨Z514,(R Z5426 u91 91),Z514,Z514⟩,⟨(R u31 Z1564 31),(R (R Z6844 u30 30) u110 110),(R u31 Z1564 31),(R u31 Z1564 31)⟩,(R u120 Z2698 120),Z3837⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5868,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u68 Z1860 68),Z7189,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2901 120),Z4260⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4922 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z6318,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2128 121),(R (R Z7563 u64 64) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5214 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1311 u30 30),(R Z6614 u110 110),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2452 u112 112),(R Z7824 u47 47),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3619⟩,⟨⟨(R u4 Z561 4),(R Z5479 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),Z6925,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2739 117),Z3882⟩,⟨⟨Z735,(R Z6026 u64 64),Z735,Z735⟩,⟨(R u117 Z1917 117),(R (R Z7253 u30 30) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2928 57),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4994,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),Z6382,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2224,(R (R Z7629 u64 64) u110 110),Z2224,Z2224⟩,Z3355⟩,⟨⟨(R u68 Z378 68),Z5257,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R Z6670 u64 64),Z1349,Z1349⟩,Z2560,Z3718⟩,⟨⟨Z618,Z5541,Z618,Z618⟩,⟨Z1782,(R Z6991 u64 64),Z1782,Z1782⟩,(R u53 Z2761 53),Z4104⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z6097 u64 64),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1973,(R Z7306 u64 64),Z1973,Z1973⟩,Z2999,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4552,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z6174,Z905,Z905⟩,⟨Z2027,(R Z7448 u30 30),Z2027,Z2027⟩,(R u124 Z3096 124)⟩,⟨⟨Z228,(R (R Z5093 u86 86) u91 91),Z228,Z228⟩,⟨Z1165,Z6470,Z1165,Z1165⟩,⟨(R Z2318 u47 47),(R (R Z7727 u47 47) u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3422⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z5372,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u78 Z1545 78),Z6719,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2661,Z3780⟩,⟨⟨(R u78 Z680 78),Z5724,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1831 4),(R Z7114 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2845 117),Z4212⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4676,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),Z6270,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2083,(R (R Z7487 u47 47) u64 64),Z2083,Z2083⟩,Z3158⟩,⟨⟨Z317,(R Z5171 u86 86),Z317,Z317⟩,⟨(R u57 Z1242 57),(R Z6530 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2440,(R (R (R Z7765 u30 30) u64 64) u110 110),Z2440,Z2440⟩,Z3503⟩,⟨⟨(R Z540 u91 91),(R Z5445 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u31 Z1571 31),(R Z6862 u64 64),(R u31 Z1571 31),(R u31 Z1571 31)⟩,(R u124 (R u120 Z2703 120) 124),Z3861⟩,⟨⟨Z706,Z5966,Z706,Z706⟩,⟨Z1871,(R Z7198 u110 110),Z1871,Z1871⟩,(R u120 Z2905 120),Z4290⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4951,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z6334 u110 110),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7575 u47 47),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u4 Z347 4),(R Z5221 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,Z6634,Z1325,Z1325⟩,⟨(R u48 Z2472 48),(R Z7834 u47 47),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3637⟩,⟨⟨(R u68 Z574 68),(R Z5487 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1734 u42 42),Z6934,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2743 117),(R Z3914 u91 91)⟩,⟨⟨Z742,Z6042,Z742,Z742⟩,⟨Z1935,(R Z7275 u47 47),Z1935,Z1935⟩,(R u121 Z2937 121),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5034,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R Z6398 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2235,Z7641,Z2235,Z2235⟩,Z3373⟩,⟨⟨(R u1 Z392 1),Z5290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1395 32),(R Z6680 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2585,Z3729⟩,⟨⟨(R u78 Z626 78),Z5560,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1790,(R Z7013 u47 47),Z1790,Z1790⟩,(R u120 (R u117 Z2782 117) 120),(R Z4122 u86 86)⟩,⟨⟨(R u78 Z786 78),Z6102,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1977,(R Z7379 u110 110),Z1977,Z1977⟩,(R u57 Z3013 57),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u86 86),Z6206,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2031,(R (R Z7452 u30 30) u64 64),Z2031,Z2031⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R Z254 u14 14),(R (R Z5100 u86 86) u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1178,Z6486,Z1178,Z1178⟩,⟨Z2336,(R (R Z7745 u30 30) u47 47),Z2336,Z2336⟩,Z3428⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5410,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u32 (R u31 Z1556 31) 32),Z6780,(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,Z2670,Z3789⟩,⟨⟨(R u78 Z686 78),Z5806,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u4 Z1837 4),(R (R Z7136 u30 30) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2890 120),Z4233⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4692,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z6286,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7515,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z328,(R Z5186 u86 86),Z328,Z328⟩,⟨(R u121 Z1279 121),(R Z6546 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2444,(R Z7800 u47 47),Z2444,Z2444⟩,Z3534⟩,⟨⟨(R Z545 u91 91),(R Z5455 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R (R Z6878 u47 47) u110 110),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,(R u53 Z2724 53),Z3874⟩,⟨⟨(R u31 Z711 31),Z5982,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨(R u117 Z1900 117),(R Z7214 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2909 120),Z4310⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4957 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z6346 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,(R Z7584 u110 110),Z2189,Z2189⟩,Z3323⟩,⟨⟨(R u68 Z361 68),Z5227,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u122 122),Z6646,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R Z7841 u47 47) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3645⟩,⟨⟨(R u68 Z583 68),(R Z5501 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u106 Z1743 106),(R Z6943 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2748 117),Z4060⟩,⟨⟨(R Z752 u95 95),Z6058,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1945,(R Z7282 u64 64),Z1945,Z1945⟩,(R u121 Z2941 121),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5058 u86 86) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1098 u30 30),(R Z6410 u30 30),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2239,(R (R Z7649 u30 30) u47 47),Z2239,Z2239⟩,Z3382⟩,⟨⟨(R u65 Z421 65),(R Z5315 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1436 124),(R (R Z6690 u47 47) u110 110),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R Z2607 u122 122),Z3737⟩,⟨⟨(R u78 Z631 78),Z5572,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1805,(R Z7023 u110 110),Z1805,Z1805⟩,(R u53 Z2817 53),(R Z4136 u86 86)⟩,⟨⟨(R u65 Z840 65),Z6122,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2007,(R (R Z7396 u47 47) u64 64),Z2007,Z2007⟩,(R u124 (R u121 Z3027 121) 124),Z4490⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22844 ok22844)
