import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s32798 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 918828890909671468) (lf 6789194542823244169252) (lf 286727)) (node (lf 7046832169) (lf 123158993305676) (lf 7046832169) (lf 7046832169)) (node (lf 132505178579145) (lf 9150593986731289870426) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367650955440) (lf 5903624714399380570126) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11476770955) (lf 117656670355510) (lf 972885277557686332) (lf 11476770955)) (node (lf 12550824083) (lf 8265060178308352278580) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 137998641889300) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 7674521155976508391444) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 99516071190675) (lf 1080981567373705302) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124085) (lf 1144037459110920246) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 6493947550754970746902) (lf 3162407) (lf 3162407))) (node (node (lf 1279055281267048460) (lf 9150422824656682041388) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 5436416069) (lf 9372026965513663807564) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 6124985642184786214924) (lf 909411) (lf 909411)) (node (lf 3227993) (lf 747682204565684250) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 1105974) (lf 828753594928267302) (lf 1597603)) (node (lf 12550774955) (lf 15301640276) (lf 12550774955) (lf 12550774955)) (node (lf 14698602707) (lf 9371981942711529554020) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 990874390923231246) (lf 2023651) (lf 2023651))) (node (node (lf 774698310208405636) (lf 1026922976333217797) (lf 990906280384790596) (lf 774698310208405636)) (node (lf 134702322458773) (lf 8855401024664405458996) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853203) (lf 137998776107030) (lf 14832853203) (lf 14832853203)) (node (lf 958525) (lf 6789122476433113088020) (lf 958525) (lf 958525))) (node (node (lf 1677910037) (lf 1144037459715145824) (lf 1677910037) (lf 1677910037)) (node (lf 12819308721) (lf 1080966172667183162) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798918) (lf 1022424879901212728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 990879889018322966) (lf 3424567) (lf 3424567))) (node (node (lf 270361) (lf 9150566939844758159404) (lf 270361) (lf 270361)) (node (lf 8560262142083443769540) (lf 1080987063388209230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859755) (lf 990874390789013516) (lf 1859755) (lf 1859755)) (node (lf 3457381) (lf 891797393312808986) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 15301640197) (lf 936845484885508144) (lf 1368199)) (node (lf 95119232770189) (lf 125359358771296) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106587159) (lf 124803965485068) (lf 48934106587159) (lf 48934106587159)) (node (lf 958517) (lf 7231844330904412749838) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 1144026464464650316) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 9372026952319524274228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114554583) (lf 124809334964250) (lf 17114554583) (lf 17114554583)) (node (lf 3293443) (lf 792714902304587796) (lf 3293443) (lf 3293443))) (node (node (lf 14563877013) (lf 11543167020) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 138003205521468) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 855766396733718550) (lf 3342661) (lf 3342661))) (node (node (lf 88255274378863047984037892) (lf 125356405981236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531337228) (lf 1117012562409111636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177933) (lf 7674566187574735667212) (lf 16175177933) (lf 16175177933)) (node (lf 3391859) (lf 1044956070164627482) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646727) (lf 837768495797583924) (lf 120958627577912) (lf 1646727)) (node (lf 11879686313) (lf 98961684086836) (lf 11879686313) (lf 11879686313)) (node (lf 16577650839) (lf 124804099702798) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 120955809005582) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 123154362794068) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 136347495546934) (lf 1531963) (lf 1531963)) (node (lf 15101272273) (lf 1022408385884373028) (lf 15101272273) (lf 15101272273)) (node (lf 3162391) (lf 1044916484390223892) (lf 3162391) (lf 3162391))) (node (node (lf 119859250946194) (lf 8043591158634331406380) (lf 119859250946194) (lf 119859250946194)) (node (lf 98530627489893313900199942) (lf 8043744298613848326220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 1044959921408114758) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260753) (lf 8560226081394077073430) (lf 3260753) (lf 3260753))) (node (node (lf 88859811120682653817520134) (lf 17046683702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 1144050653250650196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161873) (lf 936825693676208140) (lf 7584161873) (lf 7584161873)) (node (lf 3506557) (lf 120957016965152) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 981879285827190828) (lf 7674674287159932289060) (lf 1204357)) (node (lf 12416524455) (lf 139651667968076) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353737) (lf 9371981937213971415130) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 990873291411587086) (lf 958515) (lf 958515))) (node (node (lf 13624270987) (lf 125353386082358) (lf 120960238354492) (lf 13624270987)) (node (lf 33538930286613) (lf 9371864822732938641460) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867454570696) (lf 1022425976996937748) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238713) (lf 6125012668180596998164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 98966046916740) (lf 1026940570734198874) (lf 98966046916740) (lf 98966046916740)) (node (lf 499771) (lf 1117019159478976566) (lf 499771) (lf 499771)) (node (lf 107598678076771388835266596) (lf 1044959919260631078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 7231817313704694988822) (lf 3440941) (lf 3440941))) (node (node (lf 4228128795) (lf 9150503889449974857772) (lf 4228128795) (lf 4228128795)) (node (lf 7047094345) (lf 131948912214094) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 7010429357724455305228) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 792718200839471130) (lf 3359067) (lf 3359067)))) (node (node (node (lf 303109) (lf 638981) (lf 972868784883204134) (lf 303109)) (node (lf 837764100167843978) (lf 119861129461846) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569875) (lf 9372026979807314968678) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 6789095451536813932558) (lf 2056403) (lf 2056403))) (node (node (lf 918828891648401540) (lf 112159112151116) (lf 1044956073117417542) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 8412724202890844700724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 1022435872735952918) (lf 14698569883) (lf 14698569883)) (node (lf 1720444884563640382) (lf 7674566191972782178324) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214797333) (lf 1080989263820882020) (lf 2214797333) (lf 2214797333)) (node (lf 104465954111648) (lf 8855401027962940342330) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805324288199) (lf 124809335210040) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309881) (lf 990882088041611286) (lf 3309881) (lf 3309881))) (node (node (lf 15100813457) (lf 9371954890327439704108) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 1080990361923141710) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 6789095450437302304780) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457383) (lf 1044919782925107226) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598021) (lf 15436128358) (lf 990896383437815856) (lf 598021)) (node (lf 130303739076749) (lf 139653010145376) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511405016791359471638) (lf 1022431474018287628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114405) (lf 8560009904213916385294) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436088337) (lf 131948912164869) (lf 5436088337) (lf 5436088337)) (node (lf 11511025036863824265240) (lf 981886979388424246) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17047486682) (lf 1022408385615937568) (lf 17047486682) (lf 17047486682)) (node (lf 3383707) (lf 828743699323617300) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576596) (lf 117659287601196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681079912863791333380) (lf 963882476215320652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 127558583386172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 972859988790181910) (lf 3342663) (lf 3342663))) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849485) (lf 1080987063388209236) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 738667308729532428) (lf 15906480301) (lf 15906480301)) (node (lf 3252619) (lf 747685503100567584) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646725) (lf 1008905281503756340) (lf 990896383974686776) (lf 1646725)) (node (lf 132503030833297) (lf 1116991671687888948) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603593) (lf 1022431474152505358) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130775) (lf 8560145012202737745934) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 126452897726548) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455803985946) (lf 981902372551442486) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709890961569) (lf 137999715631140) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773))) (node (node (lf 2214813717) (lf 9371756731943835041836) (lf 2214813717) (lf 2214813717)) (node (lf 127008023060679) (lf 8412697194487219961932) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 124809335472216) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391829) (lf 6493974574551758274586) (lf 3391829) (lf 3391829))) (node (node (lf 1035920284480454790) (lf 117660227125306) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551622) (lf 8855446079352376918102) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111225344864161882050265136) (lf 7674701295563557027852) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3408255) (lf 7969849211738563002400) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204359) (lf 1080958477495304236) (lf 936838887815741476) (lf 1204359)) (node (lf 15637749925) (lf 15033172046) (lf 15637749925) (lf 15637749925)) (node (lf 1080978823225868432) (lf 8486529217773582450784) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 679987) (lf 6493929531958414721038) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 136348368306230) (lf 990899682912272446) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1080962874132250676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9150593986187843141784) (lf 1044959918052671508) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933496) (lf 7010456383720266088468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84023517546404981246148614) (lf 1080983766262743130) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499757) (lf 8043699252721969889338) (lf 499757) (lf 499757)) (node (lf 128108474179749) (lf 1022424879364341808) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 990876590483390486) (lf 3244337) (lf 3244337))) (node (node (lf 1812127759) (lf 1144008871808450604) (lf 1812127759) (lf 1812127759)) (node (lf 14564270279) (lf 1117010363385823310) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 7969660049559096819724) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 8560081968405024210970) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1351813) (lf 1089620) (lf 990896382766727206) (lf 1351813)) (node (lf 26941055082509) (lf 136353804124246) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1022398488668962828) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7305604285601620901902) (lf 1728691) (lf 1728691))) (node (node (lf 79174434898054) (lf 981896877879017548) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638441930775) (lf 8486529193584326639668) (lf 34638441930775) (lf 34638441930775)) (node (lf 123160135155916) (lf 1022405086678351898) (lf 123160135155916) (lf 123160135155916)) (node (lf 1040505) (lf 6493992585651732906004) (lf 1040505) (lf 1040505))) (node (node (lf 5972959257) (lf 1144039658738401380) (lf 5972959257) (lf 5972959257)) (node (lf 104465954111648) (lf 8855419042361449857082) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805189808295) (lf 124807723647036) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473723) (lf 792716001816215574) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 9372062976718496792620) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 1144050653250650190) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 7969687071156861091852) (lf 7584194605) (lf 7584194605)) (node (lf 3359083) (lf 7969849208440028119066) (lf 3359083) (lf 3359083)))) (node (node (node (lf 335897) (lf 16643981317) (lf 990900781484392496) (lf 335897)) (node (lf 1062946280693907596) (lf 139653278580836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 1022398488803180558) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 792711603769704462) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456911) (lf 139647037456462) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 1144016568389681206) (lf 12416622761) (lf 12416622761)) (node (lf 6510288977) (lf 137999447195680) (lf 6510288977) (lf 6510288977)) (node (lf 3260681) (lf 990893083023835156) (lf 3260681) (lf 3260681))) (node (node (lf 6107389979) (lf 131952938975276) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 1117004865827618892) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835916005) (lf 1022425980218163268) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490125) (lf 7969849206241004863510) (lf 3490125) (lf 3490125))) (node (node (lf 8412490009117514285188) (lf 688182) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323533) (lf 1080989262411497556) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 792710504258076684) (lf 8523735143) (lf 8523735143)) (node (lf 3449251) (lf 8560081971703559094304) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384601) (lf 1026919680147488820) (lf 990910677626060856) (lf 1384601)) (node (lf 1466419) (lf 837768492375031860) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1022399588717477908) (lf 66526963769429) (lf 66526963769429)) (node (lf 1144050661371723990) (lf 1044956069359321102) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14161207443) (lf 139646433132551) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 1117010363385823286) (lf 105015911211163) (lf 105015911211163)) (node (lf 827491) (lf 1022435873675477028) (lf 827491) (lf 827491)) (node (lf 3473695) (lf 990900779605344276) (lf 3473695) (lf 3473695))) (node (node (lf 4093861909) (lf 1144008871808253996) (lf 4093861909) (lf 4093861909)) (node (lf 8486466154191170060422) (lf 8412724216084984234060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 5682236762817187397644) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359063) (lf 7231844337501482516506) (lf 3359063) (lf 3359063))) (node (node (lf 2751782949) (lf 126456320278586) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 9371972927815693402198) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 990900779068473356) (lf 132507057856721) (lf 132507057856721)) (node (lf 3539327) (lf 990899680899006496) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335435) (lf 1144008872412823596) (lf 7674728330355460833316) (lf 1335435)) (node (lf 8560118009301034123428) (lf 17046683726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728595) (lf 9371981940512506298464) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7231799294908138962958) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 918836587491065914) (lf 990906279982137406) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 1080962874132299828) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221619183642) (lf 1022408384944848918) (lf 190221619183642) (lf 190221619183642)) (node (lf 1121530463204868280) (lf 8559982885914686996500) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 963853893275631750) (lf 1144034161180262490) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 1080966172667134010) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 1044959919931719728) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 7010483406417541988374) (lf 3424565) (lf 3424565))) (node (node (lf 1288047087359016974) (lf 8043744281021662281772) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15638012101) (lf 1080983764853276750) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 5903633720499123699724) (lf 2056431) (lf 2056431)) (node (lf 3514795) (lf 7969822186842263846938) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 14630469637) (lf 990893084902883376) (lf 319495)) (node (lf 90673421238059478307651596) (lf 126458467762266) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308434414017740820) (lf 1022407284762116108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 6493974567954688507918) (lf 8121131109) (lf 8121131109))) (node (node (lf 1140973581) (lf 1035940073541779532) (lf 1140973581) (lf 1140973581)) (node (lf 30239992635415) (lf 8855473082258443518004) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034196172) (lf 1022424877887946778) (lf 15034196172) (lf 15034196172)) (node (lf 991329) (lf 990882087907393556) (lf 991329) (lf 991329))) (node (node (lf 12416393367) (lf 1144046255204073479) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 124808529051708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 8560081966206000955414) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 12080283700) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1080981565829988436) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 6493974566855176880140) (lf 893005) (lf 893005)) (node (lf 3285391) (lf 7969930273233320935450) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1106053) (lf 17046741118) (lf 855785088431390776) (lf 1106053)) (node (lf 1369121227708629008) (lf 136355548954736) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 119311441649815) (lf 1022407284896333838) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 828740400788733966) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 119855827861588) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280857) (lf 1144026463994478646) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401054597152) (lf 1022435873407041568) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 891794094777925652) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 6862999537914772619308) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878448541828) (lf 1035940071327039564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 1044959921273897028) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490127) (lf 990900779739562006) (lf 3490127) (lf 3490127))) (node (node (lf 1368103) (lf 15301640246) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1117019159478976596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734831) (lf 828739301277106188) (lf 17114734831) (lf 17114734831)) (node (lf 3391869) (lf 855771894291857440) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006739467) (lf 5234933765) (lf 972881979022753852) (lf 1006739467)) (node (lf 12550840499) (lf 8855274923874838855732) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 1022408384810631188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121032761) (lf 6124994653782087483412) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 1026938369496236037) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1117012562409111606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876195) (lf 1022418281623388198) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 990910675210141716) (lf 3195173) (lf 3195173))) (node (node (lf 4093911053) (lf 8043618180232095678508) (lf 4093911053) (lf 4093911053)) (node (lf 4899528773) (lf 8855473095452583051340) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 7674485122781442850828) (lf 909421) (lf 909421)) (node (lf 3490135) (lf 8560009910810986151962) (lf 3490135) (lf 3490135))) (node (node (lf 3288670245) (lf 13690847308) (lf 3288670245) (lf 3288670245)) (node (lf 101553901283135817486237712) (lf 9150666042126304673878) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587536) (lf 990910674673270796) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 810742499986800684) (lf 8560226086891635212320) (lf 810742499986800684) (lf 810742499986800684)))))) (node (node (node (node (node (lf 548899) (lf 94566926155820) (lf 792723698397610020) (lf 548899)) (node (lf 7046897705) (lf 125358016593996) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353741) (lf 9371954915616207143002) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085497268139327664) (lf 666610814203101198) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13624254603) (lf 119855827861558) (lf 120959432949820) (lf 13624254603)) (node (lf 837768498751226002) (lf 8486421107193269551156) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043033) (lf 1130507970007253012) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 7969669061156398088212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 810731505810817156) (lf 1117010363385823237) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 1035953265466703926) (lf 4094124085) (lf 4094124085)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 6789095455934860443670) (lf 3211559) (lf 3211559))) (node (node (lf 1279055281669701644) (lf 9371783753541599313964) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 5973286981) (lf 9372062994310682837068) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 6493920523659648335884) (lf 909355) (lf 909355)) (node (lf 3277145) (lf 7010510430214329516058) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 12483338298) (lf 7674674288259443916838) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 16107044948) (lf 11611234443) (lf 11611234443)) (node (lf 14430134467) (lf 9372026978707803340900) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 8559964868217642598414) (lf 2023635) (lf 2023635))) (node (node (lf 918813498284261508) (lf 1026922978548154426) (lf 990910678431367236) (lf 918813498284261508)) (node (lf 828761849185206420) (lf 9150548929844295155764) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832853195) (lf 1022424877619511318) (lf 14832853195) (lf 14832853195)) (node (lf 892989) (lf 720657308266528788) (lf 892989) (lf 892989))) (node (node (lf 2214797335) (lf 1035953267547095140) (lf 2214797335) (lf 2214797335)) (node (lf 12819308705) (lf 1116994970223018042) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 8560009908611962896406) (lf 3522871) (lf 3522871))) (node (node (lf 270353) (lf 9371927868729675431980) (lf 270353) (lf 270353)) (node (lf 5302231115) (lf 1117015860944044110) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 5903651734897633214476) (lf 2056395) (lf 2056395)) (node (lf 3506533) (lf 936833390257602586) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 15301910628) (lf 972874282441343024) (lf 1630343)) (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 1022424876948422668) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 7674566188674247294990) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 1144026464598868044) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 139653010899158) (lf 138003474497562) (lf 139653010899158) (lf 139653010899158)) (node (lf 3416479) (lf 7674638249566820237332) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 102266124582956) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 14764761148) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162439) (lf 882787994900594710) (lf 3162439) (lf 3162439))) (node (node (lf 88255274414891845003001860) (lf 126455917625396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301387) (lf 1144034160575987796) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 7969714092754625363980) (lf 16175177901) (lf 16175177901)) (node (lf 3424627) (lf 6789140497428692369440) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1187973) (lf 98961281417221) (lf 1044936275599523896) (lf 1187973)) (node (lf 132503030833321) (lf 981883680853508148) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 137998239236110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7674701296663068655630) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 125351037140997) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399003) (lf 125351037141046) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272225) (lf 1022413883442593828) (lf 15101272225) (lf 15101272225)) (node (lf 3211543) (lf 7674701299961603538964) (lf 3211543) (lf 3211543))) (node (node (lf 119859250946186) (lf 8264952087519248678956) (lf 119859250946186) (lf 119859250946186)) (node (lf 98531217785703672605851654) (lf 8486466156383682871372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 1022435876628267088) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293521) (lf 990910675344359446) (lf 3293521) (lf 3293521))) (node (node (lf 10847144912192706764806) (lf 112162668904506) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8707854109071898083468) (lf 8265123247394833252438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161841) (lf 972854491232043020) (lf 7584161841) (lf 7584161841)) (node (lf 3539325) (lf 1044923081459990560) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 1008900883457245228) (lf 7969822192339821985828) (lf 1335429)) (node (lf 15637749927) (lf 688206) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353681) (lf 9150666044325327929434) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 5682272792713718054926) (lf 974899) (lf 974899))) (node (node (lf 11476885643) (lf 126452897726518) (lf 1044949469739221052) (lf 11476885643)) (node (lf 31339638464533) (lf 98961684283444) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 1022431474555158548) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641107641) (lf 6493947549655459119124) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98966248267908) (lf 1026940570868416602) (lf 98966248267908) (lf 98966248267908)) (node (lf 4094074925) (lf 1144040757645852726) (lf 4094074925) (lf 4094074925)) (node (lf 130307766132933) (lf 1022418282294476848) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 7305604289999667413014) (lf 3457325) (lf 3457325))) (node (node (lf 2214780943) (lf 9371864818334892130348) (lf 2214780943) (lf 2214780943)) (node (lf 7047159881) (lf 136347495596110) (lf 7047159881) (lf 7047159881)) (node (lf 13355938164704931299370) (lf 7231790286609372577804) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3391835) (lf 7010555466210603302938) (lf 3391835) (lf 3391835)))) (node (node (node (lf 565253) (lf 1089614) (lf 120957419618342) (lf 565253)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 981902380672499858) (lf 9372063008604333998182) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 693632411967373326) (lf 2056371) (lf 2056371))) (node (node (lf 1171471) (lf 112159246368844) (lf 990910679236673616) (lf 1171471)) (node (lf 1098977826827436180) (lf 8486511179185817124916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698504347) (lf 124809334931478) (lf 14698504347) (lf 14698504347)) (node (lf 17114783935) (lf 7969714097152671875092) (lf 17114783935) (lf 17114783935))) (node (node (lf 3825410069) (lf 1080989263955099748) (lf 3825410069) (lf 3825410069)) (node (lf 12752191664) (lf 9371909862027747311674) (lf 12752191664) (lf 12752191664)) (node (lf 135805324288167) (lf 1044959920468590648) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359035) (lf 747680005542428694) (lf 3359035) (lf 3359035))) (node (node (lf 123156108083344) (lf 9371972904725949218860) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698520779) (lf 1144040757645852750) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 693631312455745548) (lf 1941613) (lf 1941613)) (node (lf 3506535) (lf 7231979445490303877146) (lf 3506535) (lf 3506535)))) (node (node (node (lf 204817) (lf 15436144742) (lf 7969876242132420296752) (lf 204817)) (node (lf 792728653582860428) (lf 126459138850916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104419557713690646) (lf 1022435872064864268) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712114357) (lf 738668408241160206) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219409) (lf 131950455947342) (lf 5436219409) (lf 5436219409)) (node (lf 94300641405253634983526424) (lf 1008908577555300406) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17047486678) (lf 1022413883174158368) (lf 17047486678) (lf 17047486678)) (node (lf 3178761) (lf 7010591491709087449108) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 119858310889516) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 981896874993238092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 138004279394364) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375437) (lf 120956345876502) (lf 3375437) (lf 3375437))) (node (node (lf 125905692598437) (lf 12482723894) (lf 125905692598437) (lf 125905692598437)) (node (lf 121510062301381) (lf 1117015860944044116) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994217999302828) (lf 7674584201973245181964) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3375481) (lf 792721499374354464) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253521) (lf 1008905281637974068) (lf 7969876246530466807864) (lf 1253521)) (node (lf 16174686377) (lf 1144013269854765108) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 1022435872199081998) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 990900779202691086) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 131950455947348) (lf 14161191059) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 1008923970718318646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890896033) (lf 1022424878559035428) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 7674728321559367811092) (lf 3490077) (lf 3490077))) (node (node (lf 2214813709) (lf 837764092583657516) (lf 2214813709) (lf 2214813709)) (node (lf 127008023044291) (lf 8486484170782192386124) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803241) (lf 1044959922616074328) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424597) (lf 6789122479731647971354) (lf 3424597) (lf 3424597))) (node (node (lf 126455112851590) (lf 119859250413626) (lf 126455112851590) (lf 126455112851590)) (node (lf 12322920480632667160590) (lf 9371954913417183887446) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192074449) (lf 990896381021896716) (lf 132507192074449) (lf 132507192074449)) (node (lf 3441023) (lf 990896382364074016) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335431) (lf 1116987274514333740) (lf 972867685371576356) (lf 1335431)) (node (lf 12416589993) (lf 15435874382) (lf 12416589993) (lf 12416589993)) (node (lf 1080987069898653840) (lf 8855464099248444571744) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13651122103079349665842) (lf 6789077437138304417806) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3020038157) (lf 136348502523958) (lf 7969885257028256448574) (lf 3020038157)) (node (lf 93091568007182266614972436) (lf 1144013269854961716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867454455960) (lf 1022401787874983958) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521802424) (lf 7674539170375017906196) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118207768879251) (lf 1080983766396960858) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 8412634134196832010298) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 1022431476434206768) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260721) (lf 6493974572352735019030) (lf 3260721) (lf 3260721))) (node (node (lf 4228079639) (lf 963864884029325356) (lf 4228079639) (lf 4228079639)) (node (lf 15638012103) (lf 1144031961552699470) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 990873291277369356) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 828746997858500634) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1613957) (lf 14362001413) (lf 990906278371524646) (lf 1613957)) (node (lf 33538393350157) (lf 139652339056726) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308436063486623812) (lf 1022399588180606988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 7674539167076483022862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9664848006) (lf 981896878013235276) (lf 9664848006) (lf 9664848006)) (node (lf 31339772698647) (lf 8855464075059188760628) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034196186) (lf 1022413882771505178) (lf 15034196186) (lf 15034196186)) (node (lf 1040497) (lf 738671706776043540) (lf 1040497) (lf 1040497))) (node (node (lf 5973155865) (lf 1080990363466727526) (lf 5973155865) (lf 5973155865)) (node (lf 12349472928) (lf 9150566947541339553850) (lf 12349472928) (lf 12349472928)) (node (lf 9076870068535266394310) (lf 138001863180348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506491) (lf 7010555464011580047382) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 12080037940) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1008923970718318676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 893029) (lf 990876589812301836) (lf 893029) (lf 893029)) (node (lf 3391851) (lf 990896381961420826) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598041) (lf 16644087928) (lf 990906279042613296) (lf 598041)) (node (lf 1062944631225090188) (lf 131956831289446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384967) (lf 1022399588314824718) (lf 14564384967) (lf 14564384967)) (node (lf 8121147495) (lf 7010555459613533536270) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940559) (lf 117656670355540) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 981896874993221686) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 1022424878290599968) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 8560117993903508357140) (lf 3293449) (lf 3293449))) (node (node (lf 3959644179) (lf 136350985551916) (lf 3959644179) (lf 3959644179)) (node (lf 918844288368394372) (lf 1144026463994495052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 1022431477776384068) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408207) (lf 990896381692985366) (lf 3408207) (lf 3408207))) (node (node (lf 8412526037914533249156) (lf 14362001462) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 1117018059967332436) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 7674638245168773726220) (lf 7449927759) (lf 7449927759)) (node (lf 3187075) (lf 828750296393383968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646745) (lf 1080962874132037637) (lf 1044956072177893432) (lf 1646745)) (node (lf 3691421747) (lf 8043618184630142189620) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 1022401787740766228) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 5682272796012252938260) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 139647037456468) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 1144031961552699446) (lf 102816351084699) (lf 102816351084699)) (node (lf 843875) (lf 124809335046180) (lf 843875) (lf 843875)) (node (lf 3490079) (lf 7969930269934786052116) (lf 3490079) (lf 3490079))) (node (node (lf 4093861901) (lf 7527109346167288709164) (lf 4093861901) (lf 4093861901)) (node (lf 1035945575462789254) (lf 9150593979034708475980) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150634525732254580904) (lf 5903597691702104670220) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408215) (lf 7674566195271317061658) (lf 3408215) (lf 3408215))) (node (node (lf 3288670247) (lf 131953878499386) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 8855473100950141190230) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 7969930265536739541004) (lf 132507057856689) (lf 132507057856689)) (node (lf 3244417) (lf 7969885240535582031904) (lf 3244417) (lf 3244417))))) (node (node (node (node (lf 1597579) (lf 12080685108) (lf 7674737337554715590692) (lf 1597579)) (node (lf 1400875) (lf 14362001492) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7305586271203111387150) (lf 2007251) (lf 2007251))) (node (node (lf 112709673787531) (lf 102263507550266) (lf 990910678028714046) (lf 112709673787531)) (node (lf 101716973625493) (lf 1116991671688134708) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619118106) (lf 1022413882503069718) (lf 190221619118106) (lf 190221619118106)) (node (lf 2089211) (lf 6051252713483388846100) (lf 2089211) (lf 2089211))) (node (node (lf 117657945956486) (lf 1026943869269082208) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523341879) (lf 1116994970222968890) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 124806918275128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 7231844335302459260950) (lf 3473717) (lf 3473717))) (node (node (lf 1288063580436119574) (lf 8265105209906579554348) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 14564335817) (lf 1117012562409111630) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 675616913946230796) (lf 1958091) (lf 1958091)) (node (lf 3375461) (lf 990893083426488346) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 14630838362) (lf 855780690384879664) (lf 581639)) (node (lf 90673421238057828838834188) (lf 131956025983066) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486509076) (lf 1022408384273760268) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131093) (lf 6789122473134578204686) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214731791) (lf 1080976069681348684) (lf 2214731791) (lf 2214731791)) (node (lf 34638307581975) (lf 9150620987438333214772) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101288663) (lf 1022425977399590938) (lf 15101288663) (lf 15101288663)) (node (lf 925793) (lf 6789149498030877360148) (lf 925793) (lf 925793))) (node (node (lf 14563877015) (lf 1144046255808168048) (lf 14563877015) (lf 14563877015)) (node (lf 14161584323) (lf 8855446063959214129210) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 138002668585020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 828744798835245078) (lf 3178821) (lf 3178821))) (node (node (lf 55528894308389) (lf 117659824472116) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531386436) (lf 1117010363385823316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 892973) (lf 6789122472035066576908) (lf 892973) (lf 892973)) (node (lf 3408241) (lf 990906277566218266) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1187975) (lf 17046757502) (lf 891813885987225656) (lf 1187975)) (node (lf 1369155862660481040) (lf 139654083887216) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 135804250415255) (lf 1022408384407977998) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 990893082621181966) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 123151745449989) (lf 11879587985) (lf 11879587985)) (node (lf 16711622825) (lf 117653516173366) (lf 16711622825) (lf 16711622825)) (node (lf 15101305049) (lf 124809335013408) (lf 15101305049) (lf 15101305049)) (node (lf 3195157) (lf 936830091722719252) (lf 3195157) (lf 3195157))) (node (node (lf 120409073868939) (lf 7527082324569524437036) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878649892996) (lf 1080976068271833164) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835915977) (lf 1022431477910601798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178833) (lf 8560181045397803286550) (lf 3178833) (lf 3178833))) (node (node (lf 56628540153895) (lf 15435874358) (lf 56628540153895) (lf 56628540153895)) (node (lf 8117504253868195217548) (lf 1144040757645852756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 7969822179145682452492) (lf 17114718439) (lf 17114718439)) (node (lf 3416479) (lf 882793492458733600) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812062219) (lf 9060335670) (lf 120959030247484) (lf 1812062219)) (node (lf 12148170915) (lf 9371783757939645825076) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297449857048) (lf 1022413882368851988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8120901689) (lf 6789077440436839301140) (lf 8120901689) (lf 8120901689))) (node (node (lf 5704458261) (lf 1026938371845161046) (lf 5704458261) (lf 5704458261)) (node (lf 1126002723126591642) (lf 1035951066443415606) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892579) (lf 124805710315558) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 8560262109091584475156) (lf 3227941) (lf 3227941))) (node (node (lf 4093812749) (lf 8264979109117012951084) (lf 4093812749) (lf 4093812749)) (node (lf 5436416071) (lf 9150621000632472748108) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 990869992742436876) (lf 893027) (lf 893027)) (node (lf 3539287) (lf 738675005310926874) (lf 3539287) (lf 3539287))) (node (node (lf 3825541157) (lf 13690896460) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461298454544) (lf 9372026971011221946454) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587504) (lf 1044956069225103372) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 94567060127788) (lf 990910676015448096) (lf 94567060127788) (lf 94567060127788)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963864887317676076) (lf 828752495416639524) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 131955086458956) (lf 11342766245) (lf 11342766245)) (node (lf 123709085556881) (lf 8855464095949909688410) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 7010429358823966933006) (lf 974965) (lf 974965))) (node (node (lf 10403045515) (lf 123154362794038) (lf 120959567183932) (lf 10403045515)) (node (lf 1482805) (lf 8855355988668131672116) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 1022424877485293588) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775325369) (lf 990874391325884436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83572884127876) (lf 1144031962157006934) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124077) (lf 1117018059967332406) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280644) (lf 1022435873809694758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 693636810013884438) (lf 3260711) (lf 3260711))) (node (node (lf 2214813719) (lf 8265060173910305767468) (lf 2214813719) (lf 2214813719)) (node (lf 7047028805) (lf 119852807913550) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 6789068428839538032652) (lf 811083) (lf 811083)) (node (lf 3293529) (lf 7969741122048971030554) (lf 3293529) (lf 3293529)))) (node (node (node (lf 106501) (lf 12483354682) (lf 990893084231794726) (lf 106501)) (node (lf 12550758563) (lf 16643981396) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 9372063007504822370404) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 5903651735997144842254) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 1026922978682372154) (lf 1044956072983199812) (lf 7527046280383705464964)) (node (lf 1098979476296319140) (lf 8265123228703135580212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853147) (lf 1022425977131155478) (lf 14832853147) (lf 14832853147)) (node (lf 208914994790460) (lf 7010483405318030360596) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 3825410071) (lf 1035953267681312868) (lf 3825410071) (lf 3825410071)) (node (lf 12819243169) (lf 1144016568389894202) (lf 12819243169) (lf 12819243169)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 6789140491931134230550) (lf 3227961) (lf 3227961))) (node (node (lf 794657) (lf 8855446056262632734764) (lf 794657) (lf 794657)) (node (lf 6107537483) (lf 1080989262411497550) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 6125012663782550487052) (lf 2056363) (lf 2056363)) (node (lf 3408231) (lf 972862187813437466) (lf 3408231) (lf 3408231)))) (node (node (node (lf 204805) (lf 15301927012) (lf 120958090706992) (lf 204805)) (node (lf 130304007577765) (lf 131956428636256) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419557713788998) (lf 1130511268005314572) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564533) (lf 7969714093854136991758) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 9060384846) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813353) (lf 918836583665713206) (lf 31339772813353) (lf 31339772813353)) (node (lf 15034171606) (lf 1044959918455324698) (lf 15034171606) (lf 15034171606)) (node (lf 3449251) (lf 990888684977258516) (lf 3449251) (lf 3449251))) (node (node (lf 14563942553) (lf 11543363628) (lf 14563942553) (lf 14563942553)) (node (lf 55531042086981) (lf 9372026955618059157562) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 15235514428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 891795194289553430) (lf 3211591) (lf 3211591))) (node (node (lf 99517413499043) (lf 131953475846196) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724082829) (lf 1026943867054456916) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 990879888347234316) (lf 15906676941) (lf 15906676941)) (node (lf 3473779) (lf 738678303845810208) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1253509) (lf 981883680853491717) (lf 7674701319752812838968) (lf 1253509)) (node (lf 11879686289) (lf 1008905279020384308) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1022424877082640398) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 7969849201842958352398) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 125353251864660) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455804051498) (lf 126450682986550) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101206689) (lf 1022418281489170468) (lf 15101206689) (lf 15101206689)) (node (lf 3277079) (lf 7969849205141493235732) (lf 3277079) (lf 3277079))) (node (node (lf 981886983751221386) (lf 8855247897879028072492) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821732469624815622) (lf 8855401037858544992332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 124809335406672) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342673) (lf 1044956069896192022) (lf 3342673) (lf 3342673))) (node (node (lf 92370185240710) (lf 12482887738) (lf 92370185240710) (lf 92370185240710)) (node (lf 61028331806791) (lf 8855419057754612645974) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129454063665) (lf 120955674787852) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359103) (lf 7231979448788838760480) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 1008900883591462956) (lf 990893084097576996) (lf 1597573)) (node (lf 11879653541) (lf 14362001486) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898653896) (lf 9372026973210245202010) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 811091) (lf 5903633721598635327502) (lf 811091) (lf 811091))) (node (node (lf 13624369291) (lf 131948911968261) (lf 120960775290940) (lf 13624369291)) (node (lf 33538661720085) (lf 981883680853704756) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570648) (lf 1022435872601735188) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136904835801273) (lf 6789095454835348815892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 1035947770123173978) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1144046255204073526) (lf 4094074925) (lf 4094074925)) (node (lf 134705812644037) (lf 124806381404208) (lf 134705812644037) (lf 134705812644037)) (node (lf 3506477) (lf 7674539171474529533974) (lf 3506477) (lf 3506477))) (node (node (lf 4228128791) (lf 981879282807193644) (lf 4228128791) (lf 4228128791)) (node (lf 13490512069) (lf 139646433132622) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 7305577262904345001996) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 7674638252865355120666) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155205) (lf 1105998) (lf 7674701309857208188966) (lf 1155205)) (node (lf 24741897609229) (lf 125358687682646) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 9372063014101892137072) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 7010456380421731205134) (lf 1859795) (lf 1859795))) (node (node (lf 5301739535) (lf 112159112200268) (lf 1044956073788506192) (lf 5301739535)) (node (lf 1098979476296204436) (lf 8855446060660679245876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224362949183415074970) (lf 138003474464790) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114718399) (lf 990879888884105236) (lf 17114718399) (lf 17114718399))) (node (node (lf 5972893717) (lf 1117018060974129252) (lf 5972893717) (lf 5972893717)) (node (lf 12752191648) (lf 8265123232001670463546) (lf 12752191648) (lf 12752191648)) (node (lf 128108608413863) (lf 124807320944700) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 7674593214670058078230) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 9371981911925203976236) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 1117024657037197390) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 7010456379322219577356) (lf 7584194661) (lf 7584194661)) (node (lf 3260777) (lf 7305766421785276301338) (lf 3260777) (lf 3260777)))) (node (node (node (lf 335889) (lf 16107044869) (lf 990899681972748336) (lf 335889)) (node (lf 1062946280693907620) (lf 131956697071716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419007622332438) (lf 124809334849548) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 747675607495917582) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 136347495546885) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 1026922976333217846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17047437526) (lf 1022418281220735008) (lf 17047437526) (lf 17047437526)) (node (lf 3211529) (lf 7674674278363839266836) (lf 3211529) (lf 3211529))) (node (node (lf 483355) (lf 123156845821996) (lf 483355) (lf 483355)) (node (lf 97926681115943860034904068) (lf 1035940071326990412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751488355205353373736) (lf 1022424880303865918) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440973) (lf 1044917583901851670) (lf 3440973) (lf 3440973))) (node (node (lf 125906229502117) (lf 13690830902) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 1144037459110920276) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 747674507984289804) (lf 7584211047) (lf 7584211047)) (node (lf 3408249) (lf 7674638256163890004000) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384593) (lf 1026919677798285317) (lf 990899682509619256) (lf 1384593)) (node (lf 16174686353) (lf 7527109350565335220276) (lf 16174686353) (lf 16174686353)) (node (lf 48934106603545) (lf 124809334865934) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 990906276760911886) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 136348502523988) (lf 10403111059) (lf 10403111059)) (node (lf 11584834533905444192282) (lf 1035945568885194806) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622460577) (lf 1130511269615927332) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 990899680093700116) (lf 3522845) (lf 3522845))) (node (node (lf 4093911067) (lf 94563637575724) (lf 4093911067) (lf 4093911067)) (node (lf 963880284776317062) (lf 8855419052257054507084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063176) (lf 127558584336488) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473749) (lf 720660606801412122) (lf 3473749) (lf 3473749))) (node (node (lf 126455045701766) (lf 123157785346106) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 8486529212276024311894) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 990899679556829196) (lf 132507192074417) (lf 132507192074417)) (node (lf 3473791) (lf 8560145022098342395936) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 120957285400612) (lf 1597575)) (node (lf 15637815465) (lf 16107044942) (lf 15637815465) (lf 15637815465)) (node (lf 1080987069898621072) (lf 9371972933313251541088) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023669) (lf 675618013457858574) (lf 2023669) (lf 2023669))) (node (node (lf 5167521805) (lf 139646903238710) (lf 990900782423916606) (lf 5167521805)) (node (lf 93091568025196665124454420) (lf 963869282075836468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 1022405086409916438) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 7969687075554907602964) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 83573018345606) (lf 1117012563281772634) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228341815) (lf 102260219166778) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229124) (lf 1022435874480783408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 6789122477532624715798) (lf 3309873) (lf 3309873))) (node (node (lf 4228079631) (lf 1116987273641623596) (lf 4228079631) (lf 4228079631)) (node (lf 14027399365) (lf 1026940568519524430) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 8559955859918876213260) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 7010591495007622332442) (lf 3318163) (lf 3318163)))) (node (node (node (lf 122887) (lf 14362386518) (lf 990910676418101286) (lf 122887)) (node (lf 33538124849165) (lf 123159932829786) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308436063486623764) (lf 1022401787203895308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 7969687072256372719630) (lf 2007157) (lf 2007157))) (node (node (lf 9597698182) (lf 1008918473160097799) (lf 9597698182) (lf 9597698182)) (node (lf 34638307680295) (lf 9150611980239078457396) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160135155916) (lf 124804905009178) (lf 123160135155916) (lf 123160135155916)) (node (lf 1040481) (lf 7010501419716539875348) (lf 1040481) (lf 1040481))) (node (node (lf 10268893333) (lf 1144040758250029158) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 9371927876426256826426) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 124807857881148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 7674638250666331865110) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1026938369496236116) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 8559982881516640485388) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 990899680496353306) (lf 3441003) (lf 3441003)))) (node (node (node (lf 598057) (lf 16644104312) (lf 990910677089189936) (lf 598057)) (node (lf 1062946280693858444) (lf 136354877866086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16577667287) (lf 1022401787338113038) (lf 16577667287) (lf 16577667287)) (node (lf 8121147479) (lf 7674638246268285353998) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 117656804573268) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 1035940071326974006) (lf 16711622837) (lf 16711622837)) (node (lf 6510288929) (lf 1022425977802244128) (lf 6510288929) (lf 6510288929)) (node (lf 3326217) (lf 855765297222090772) (lf 3326217) (lf 3326217))) (node (node (lf 3959644171) (lf 139649520484396) (lf 3959644171) (lf 3959644171)) (node (lf 8412634141899923931268) (lf 1008918473160163404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 1022435875822960708) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440975) (lf 8560145016600784257046) (lf 3440975) (lf 3440975))) (node (node (lf 8412526040113556504708) (lf 14630469686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 1144039658134208596) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 990888684440387596) (lf 8523735119) (lf 8523735119)) (node (lf 3219847) (lf 7231952427191074488352) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646761) (lf 1144013270325116980) (lf 882809985133166652) (lf 1646761)) (node (lf 3959857203) (lf 8264979113515059462196) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 1022405086275698708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147497) (lf 5903633724897170210836) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161240211) (lf 981902372551442437) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 1008926169741606966) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 811075) (lf 1044959919126413348) (lf 811075) (lf 811075)) (node (lf 3522847) (lf 990906277163565076) (lf 3522847) (lf 3522847))) (node (node (lf 2214764557) (lf 837764094328520748) (lf 2214764557) (lf 2214764557)) (node (lf 1035945575395639430) (lf 8855464088253328293964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579047833768) (lf 639588116927201292) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424599) (lf 7969714100451206758426) (lf 3424599) (lf 3424599))) (node (node (lf 3825541159) (lf 136351925076026) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192781) (lf 9150621006130030886998) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 990906276626694156) (lf 132507057660081) (lf 132507057660081)) (node (lf 11543814188) (lf 990900780410650656) (lf 11543814188) (lf 11543814188))))) (node (node (node (node (lf 1335443) (lf 442373) (lf 990906278237306916) (lf 1335443)) (node (lf 3959791659) (lf 14630469716) (lf 3959791659) (lf 3959791659)) (node (lf 6107603027) (lf 9372026976508780085344) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7674521152677973508110) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835723) (lf 981886982408585274) (lf 1044956072580546622) (lf 112711552835723)) (node (lf 134702591025317) (lf 1144013269855010868) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558295504352788506) (lf 1022418280549646358) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2056411) (lf 6125039689778361270292) (lf 2056411) (lf 2056411))) (node (node (lf 117657878806662) (lf 1026943869403299936) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325179) (lf 1144016568389845050) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 138001057808440) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7674566193072293806102) (lf 3522869) (lf 3522869))) (node (node (lf 1288063580436119566) (lf 9150548925446248644652) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 15638077641) (lf 1144034160575987790) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 7010438364923710062604) (lf 1958059) (lf 1958059)) (node (lf 3391845) (lf 855768595756974106) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1171591) (lf 15033475168) (lf 882802288551755824) (lf 1171591)) (node (lf 97318390292645) (lf 136354072559706) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 1022413881831981068) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 720654009731645454) (lf 958565) (lf 958565))) (node (node (lf 3288473615) (lf 1080976069815566412) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 9371981916323250487348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114603739) (lf 1022431474957811738) (lf 17114603739) (lf 17114603739)) (node (lf 1729451534196801632) (lf 7010510426915794632724) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 10805780629) (lf 1144050653854679160) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 9150593969139103825978) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 118753900298300) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 7674674279463350894614) (lf 3195205) (lf 3195205))) (node (node (lf 55528894341157) (lf 119858847760436) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 1144031961552699476) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 720652910220017676) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 8560226083593100328986) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 98964972421172) (lf 936849882932019256) (lf 1253511)) (node (lf 1369155862660448272) (lf 139654620758136) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134423) (lf 1022413881966198798) (lf 14430134423) (lf 14430134423)) (node (lf 8523800631) (lf 855761998687207438) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 123154228576340) (lf 14027071633) (lf 14027071633)) (node (lf 16711622809) (lf 119852807864374) (lf 16711622809) (lf 16711622809)) (node (lf 15101305041) (lf 138003474546720) (lf 15101305041) (lf 15101305041)) (node (lf 3277077) (lf 972858889278554132) (lf 3277077) (lf 3277077))) (node (node (lf 102264984453258) (lf 810742496161595436) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 1117004865827668044) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1022435875957178438) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211601) (lf 7969930271034297679894) (lf 3211601) (lf 3211601))) (node (node (lf 10846928731713944436742) (lf 16107044918) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707800064226900869260) (lf 1117024657037197396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654084813030) (lf 990893082486964236) (lf 139654084813030) (lf 139654084813030)) (node (lf 3441021) (lf 936836688792485920) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9597722763) (lf 8926167094) (lf 1044939574134423612) (lf 9597722763)) (node (lf 12148170899) (lf 918833285265195060) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 1022418280415428628) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 675621311992741908) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5704687637) (lf 1035945571099918422) (lf 5704687637) (lf 5704687637)) (node (lf 9224227823600260169882) (lf 1080987063388209206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 137999849848870) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 1044956069761974292) (lf 3260709) (lf 3260709))) (node (node (lf 1279055281669750804) (lf 8412553061706957799468) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 5973286983) (lf 9371981929517390020684) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 5682263784414951669772) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 7010501423015074758682) (lf 3178841) (lf 3178841))) (node (node (lf 7046766629) (lf 117661435084876) (lf 7046766629) (lf 7046766629)) (node (lf 101553901350691461164236816) (lf 8412724223781565628506) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8892402629997261095088) (lf 5534689832924518449166) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 837764097616855084) (lf 1044956070567280672) (lf 837764097616855084) (lf 837764097616855084)))))) (node (node (node (node (node (lf 1138821) (lf 981879285692973100) (lf 7010591500505180471332) (lf 1138821)) (node (lf 11879653543) (lf 136353133035596) (lf 11879653543) (lf 11879653543)) (node (lf 132505178579089) (lf 9371972930014716657754) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 7674512145478718750734) (lf 958547) (lf 958547))) (node (node (lf 11476787339) (lf 125351036895237) (lf 972891874627551292) (lf 11476787339)) (node (lf 33538930286629) (lf 9150503893848021368884) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930329) (lf 1130511268542185492) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238745) (lf 5903651739295679725588) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 810731505810817156) (lf 1026940568519524357) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124077) (lf 1144039658134208566) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280612) (lf 124809335062566) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 7010456384819777716246) (lf 3309863) (lf 3309863))) (node (node (lf 2214813711) (lf 8855355984270085161004) (lf 2214813711) (lf 2214813711)) (node (lf 5973352521) (lf 123151745450062) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 666609714691473420) (lf 811051) (lf 811051)) (node (lf 3342681) (lf 990883187821690906) (lf 3342681) (lf 3342681)))) (node (node (node (lf 172037) (lf 13691297868) (lf 855775192826740774) (lf 172037)) (node (lf 12550758539) (lf 17046683732) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 6493947546356924235790) (lf 2056419) (lf 2056419))) (node (node (lf 918828891447050372) (lf 1116994971095728186) (lf 990906280519008326) (lf 918828891447050372)) (node (lf 1098979476296319124) (lf 8855419039062914973748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439131) (lf 1022431474689376278) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 7231844334202947633172) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 1080989262411497477) (lf 5972893719) (lf 5972893719)) (node (lf 12416589985) (lf 8265105217603160948794) (lf 12416589985) (lf 12416589985)) (node (lf 131407277777063) (lf 1022435875017654328) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 738672806287671318) (lf 3277113) (lf 3277113))) (node (node (lf 15100813465) (lf 9150593961442522431532) (lf 15100813465) (lf 15100813465)) (node (lf 6107553867) (lf 1144039658134208590) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 6493947545257412608012) (lf 1663147) (lf 1663147)) (node (lf 3424615) (lf 120956614311962) (lf 3424615) (lf 3424615)))) (node (node (node (lf 335877) (lf 15435874309) (lf 1044931877553012784) (lf 335877)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104419557713788950) (lf 1022425976460066828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852433461) (lf 990879888481452046) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 125351037091845) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136309) (lf 102259816349750) (lf 66524279136309) (lf 66524279136309)) (node (lf 139653010899158) (lf 1022407286104293408) (lf 139653010899158) (lf 139653010899158)) (node (lf 3514795) (lf 8560081965106489327636) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 11543412780) (lf 14564139161) (lf 14564139161)) (node (lf 97926090784102505085681668) (lf 9372062984415078187066) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 16846127164) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227975) (lf 936831191234347030) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565667) (lf 136351522422836) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1035951066443415636) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 8560009903114404757516) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 990882088712699936) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384581) (lf 981883683739484212) (lf 7969849224932702535736) (lf 1384581)) (node (lf 16174686381) (lf 1080962874132054068) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348821) (lf 1022425976594284558) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 990896381156114446) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 126452763508820) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051482) (lf 136347495596086) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709890961617) (lf 124805576097828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326231) (lf 990896381558767636) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 9150395803058917769260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768226848774) (lf 9371909871923351961676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 1044959922079203408) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375445) (lf 6125039693076896153626) (lf 3375445) (lf 3375445))) (node (node (lf 1035920284480454790) (lf 12482936890) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 9150566962934502342742) (lf 44535523106831) (lf 44535523106831)) (node (lf 7583965233) (lf 1044912086343712780) (lf 7583965233) (lf 7583965233)) (node (lf 3383707) (lf 7674701306558673305632) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 1035922481355735084) (lf 855774093315112996) (lf 1138823)) (node (lf 12416524453) (lf 14630469710) (lf 12416524453) (lf 12416524453)) (node (lf 1008921229187940496) (lf 9372063002007264231514) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811059) (lf 6124994650483552600078) (lf 811059) (lf 811059))) (node (node (lf 7453250302387237781643) (lf 131950455947318) (lf 127558113624124) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 1008905279020580916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117012018962432152) (lf 124809334915092) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933528) (lf 693635710502256660) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5838921751) (lf 1080983764853276677) (lf 5838921751) (lf 5838921751)) (node (lf 499765) (lf 1144050653250650166) (lf 499765) (lf 499765)) (node (lf 134705812644005) (lf 138000520937520) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211569) (lf 7969687076654419230742) (lf 3211569) (lf 3211569))) (node (node (lf 4228128783) (lf 1116987273641574444) (lf 4228128783) (lf 4228128783)) (node (lf 14027399367) (lf 981902372551442510) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 7674512144379207122956) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 990888685379911706) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1220741) (lf 688133) (lf 7969849215037097885734) (lf 1220741)) (node (lf 33538393350181) (lf 131955757547606) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 1022395190134030348) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 7231817309306648477710) (lf 1859763) (lf 1859763))) (node (node (lf 79174434898054) (lf 963882479503720524) (lf 1044956074325377112) (lf 79174434898054)) (node (lf 34638441930791) (lf 9371954894725486215220) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709890977997) (lf 1044959918186889238) (lf 123709890977997) (lf 123709890977997)) (node (lf 1148555360443678910) (lf 8560009907512451268628) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3825475609) (lf 1144039658604183652) (lf 3825475609) (lf 3825475609)) (node (lf 12752126112) (lf 8412697184591615311930) (lf 12752126112) (lf 12752126112)) (node (lf 131407143297191) (lf 138001460478012) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 990883187553255446) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 9372026947921477763116) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1144046255204073550) (lf 14698504387) (lf 14698504387)) (node (lf 925805) (lf 7674539165976971395084) (lf 925805) (lf 925805)) (node (lf 3309929) (lf 7674701303260138422298) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598033) (lf 16107217008) (lf 7674737344151785357360) (lf 598033)) (node (lf 8707655931444491223180) (lf 136354743648356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564384979) (lf 1044959917515800588) (lf 14564384979) (lf 14564384979)) (node (lf 136355885383860) (lf 7305658328797149446158) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10805715087) (lf 136348502523982) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 1035930175722176566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 124805307662368) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 7969822183543728963604) (lf 3227913) (lf 3227913))) (node (node (lf 745499) (lf 125355869110316) (lf 745499) (lf 745499)) (node (lf 125907840311491) (lf 1080976068271784012) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 972881979761164350) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457357) (lf 7674701301061115166742) (lf 3457357) (lf 3457357))) (node (node (lf 6641602578041397330052) (lf 639030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 1035953265466703956) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 7969741114352389636108) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 990888685782564896) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646737) (lf 1026919680013271092) (lf 990906279579484216) (lf 1646737)) (node (lf 1080961228892078224) (lf 837768491972378676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 1044959917650018318) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 990910674807488526) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 139646903238740) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 1080981565829988406) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013430876934635680) (lf 1022425978070679588) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408159) (lf 7674737328758622568468) (lf 3408159) (lf 3408159))) (node (node (lf 1812111373) (lf 1116987273641377836) (lf 1812111373) (lf 1812111373)) (node (lf 1035937878814244998) (lf 9371927886321861476428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063144) (lf 5460875833932270125068) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490133) (lf 7010483408616565243930) (lf 3490133) (lf 3490133))) (node (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 9150611998930776129622) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191877809) (lf 7674737324360576057356) (lf 132507191877809) (lf 132507191877809)) (node (lf 3506559) (lf 7969876233336327274528) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 1144008872278605868) (lf 990896382632509476) (lf 1204363)) (node (lf 15637881001) (lf 16643981390) (lf 15637881001) (lf 15637881001)) (node (lf 8855446076609772716176) (lf 8855473106447699329120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 7010438366023221690382) (lf 2056437) (lf 2056437))) (node (node (lf 5167751181) (lf 139647037456438) (lf 7969930293024530235454) (lf 5167751181)) (node (lf 101716973740197) (lf 1035926877187506228) (lf 101716973740197) (lf 101716973740197)) (node (lf 190221619183690) (lf 1022407285433204758) (lf 190221619183690) (lf 190221619183690)) (node (lf 1121531562716496056) (lf 990876590349172756) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 963853893275631750) (lf 1117012563415990362) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 1008908577555464250) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229092) (lf 124809335144496) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 720658407778156566) (lf 3375413) (lf 3375413))) (node (node (lf 4228046863) (lf 1144008871808499756) (lf 4228046863) (lf 4228046863)) (node (lf 14564270277) (lf 1035947767908483150) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 5682272791614206427148) (lf 1958115) (lf 1958115)) (node (lf 3490145) (lf 7231952423892539605018) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 14362402902) (lf 828759092486406192) (lf 188423)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974708232082422267924) (lf 1022405085738827788) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 990876589946519566) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 1035940073407561804) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 9371972909123995729972) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832845004) (lf 1130507970409906202) (lf 14832845004) (lf 14832845004)) (node (lf 991345) (lf 7674584206371291693076) (lf 991345) (lf 991345))) (node (node (lf 10805780631) (lf 1144046255204073477) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 138001997414460) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 990888685111476246) (lf 3350935) (lf 3350935))) (node (node (lf 8338730055520019054755) (lf 12080234548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 1035945568885194836) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 6125039685380314759180) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 990900780007997466) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605869320014184452) (lf 17046683653) (lf 1044956071641022512) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (node (lf 14564384919) (lf 1022405085873045518) (lf 14564384919) (lf 14564384919)) (node (lf 8121147447) (lf 990888684574605326) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 119855693643860) (lf 11879456909) (lf 11879456909)) (node (lf 136901614280873) (lf 1117004865827602486) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510223393) (lf 1022431475360464928) (lf 6510223393) (lf 6510223393)) (node (lf 3195149) (lf 882786895388966932) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 810742494550982700) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 1026932871938080844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 124809335308356) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457359) (lf 990899680227917846) (lf 3457359) (lf 3457359))) (node (node (lf 8412526040113757855876) (lf 15033172022) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130306960629901) (lf 1080990361923141716) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 8560081960708442816524) (lf 16175194343) (lf 16175194343)) (node (lf 3375485) (lf 7969822190140798730272) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7379454317793767374980) (lf 112159246352438) (lf 936853181466918972) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 8412553066105004310580) (lf 3959873587) (lf 3959873587)) (node (lf 103972048106303450790821912) (lf 1022407285298987028) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121032793) (lf 6051207677487115059220) (lf 8121032793) (lf 8121032793))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1035947767908483126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 811043) (lf 1022413883576811558) (lf 811043) (lf 811043)) (node (lf 3178789) (lf 8560226080294565445652) (lf 3178789) (lf 3178789))) (node (node (lf 4093911061) (lf 7896044227642150830124) (lf 4093911061) (lf 4093911061)) (node (lf 1646665) (lf 9371972922318135263308) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 7010402336126691033100) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473751) (lf 990879889286758426) (lf 3473751) (lf 3473751))) (node (node (lf 7046766631) (lf 139650460008506) (lf 7046766631) (lf 7046766631)) (node (lf 101553310987325458780586000) (lf 9371981935014948159574) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 8560226075896518934540) (lf 132506789224625) (lf 132506789224625)) (node (lf 810742499852582956) (lf 990906277968871456) (lf 810742499852582956) (lf 810742499852582956))))) (node (node (node (node (lf 1597587) (lf 1089590) (lf 792724797909237798) (lf 1597587)) (node (lf 11611234467) (lf 15033172052) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 9150621013826612281444) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 7969669057857863204878) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 1008908580172857402) (lf 990900782826569796) (lf 112711552868493)) (node (lf 134702591025301) (lf 8265105214304626065460) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558295504352788506) (lf 124804636573718) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2056379) (lf 6493974571253223391252) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 17047216314) (lf 1026922976333430842) (lf 17047216314) (lf 17047216314)) (node (lf 57731273252903) (lf 1022421581366280248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 7969714098252183502870) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 8265123224305089069100) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 1026943867054456910) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7969669056758351577100) (lf 1859787) (lf 1859787)) (node (lf 3424613) (lf 882790193923850266) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 15033491552) (lf 891809487940714544) (lf 1237127)) (node (lf 97318390292621) (lf 139652607492186) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106587207) (lf 1022418279878557708) (lf 48934106587207) (lf 48934106587207)) (node (lf 958549) (lf 7010483402019495477262) (lf 958549) (lf 958549))) (node (node (lf 5435957263) (lf 1117004866834595916) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407757334) (lf 9150666023434607001652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114603735) (lf 1022435873004388378) (lf 17114603735) (lf 17114603735)) (node (lf 3195139) (lf 6789194534027151147028) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 98967589650476) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 9371954898024021098554) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 124809065988156) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260741) (lf 990893083158052886) (lf 3260741) (lf 3260741))) (node (node (lf 88253503491431971867082756) (lf 123157382692916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124496039062568972) (lf 1080983764853276756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177957) (lf 7010483400919983849484) (lf 16175177957) (lf 16175177957)) (node (lf 3359091) (lf 990910675612794906) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384583) (lf 837768495663366196) (lf 972878680487854136) (lf 1384583)) (node (lf 11216124826914660876304) (lf 837768490630168628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430036119) (lf 1022418280012775438) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 936826793187835918) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 123151745449991) (lf 14027202705) (lf 14027202705)) (node (lf 1116994424494424216) (lf 123151745400886) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101304993) (lf 1044959918857977888) (lf 15101304993) (lf 15101304993)) (node (lf 3326229) (lf 120956211658772) (lf 3326229) (lf 3326229))) (node (node (lf 119857170497674) (lf 7896017206044386557996) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630687948871) (lf 1144026463994544204) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 124809335324742) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244369) (lf 990906277297782806) (lf 3244369) (lf 3244369))) (node (node (lf 10847144904496058220550) (lf 16643981366) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132620) (lf 1144046255204073556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 855760899175579660) (lf 1974385) (lf 1974385)) (node (lf 3473789) (lf 972865486348320800) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10403029131) (lf 9060384822) (lf 936856480001851452) (lf 10403029131)) (node (lf 12550824099) (lf 8043699249423435006004) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 124804502355988) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643491687329514818043960) (lf 7010438369321756573716) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83418980840614172431630340) (lf 1080981565829988357) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504365) (lf 1117015860944044086) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 1022424878693253158) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 5903651740395191353366) (lf 3309861) (lf 3309861))) (node (node (lf 1279055281669750796) (lf 8855274919476792344620) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 7047028807) (lf 9150666036628746534988) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 5903624713299868942348) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 990882088310046746) (lf 3211609) (lf 3211609))) (node (node (lf 3825606697) (lf 119860458373196) (lf 3825606697) (lf 3825606697)) (node (lf 123709085556937) (lf 8855446081551400173658) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 5682263785514463297550) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 837764097751072812) (lf 747687702123823140) (lf 837764097751072812) (lf 837764097751072812)))))))
set_option maxRecDepth 524288 in
private def p32798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13225cfc68d0bee15ac270869b173e352e42d8d338d6a20fa5cfcb9f00ed33a6392871099a3121c640c40b00ed1c863e8872097fb19143e1c7d10f86184a3c0c7c90f012aa632f8445226e14823aec75d0daf1f5436b4a77828a25f606d807690e312c445285990bf617e430b861f0d2221c416a826712fa00c40198d4b19d2140c699497d8d3e246e41188e5860e0c0c3fb487181be185c30f869104262ff4347869b00ee216c35a84e1107d12c645286270c3e166430b8aa90962157c2fd85f90a2a1a4428b821301be00cc03b801304260b5413381ce896322942cc84b110e2084c2b585fa914b187c2cc86170ad217e4451c39b0d1d21c6554919309622aa42d285990d3e17fc2fd868d11ca21c406c825105aa0c244be8a7690e30b5443890e111460c0c4374871914a0c0c43848e59a82246c4228d4121c244640198c811a6610c4472491b8d360374205832f19a2246c26a8c14925f037403b44b1a3222aa430b861f0d2215ac2b4869309621a6c136892f0d6a465426d8d4689632aa42cc85ff0962067c19951919552185c30f86910ad615a418485990d3e2294451919100ee17fc06e833295532ff42af8aa897fb187c30b868f028e1a42554c59917fa17fc16e861f0c2e1a4c24381450282099c34d862b0c2e0a9c554806500e21a7c0eb919b060625f6186897c95532adc35a8aa8a33718ac30b82a71a3a33446408d3b19d2135c1458aa897fb0b7430f86170d221a4c2fb8b9f828a0cca258c6170c3e1a442b4856b0d261a745cf80dd0816101c2588cdc92371ad448d4b9f8d3624bc35a84e123292426485890900ed246e189869d0d3e2cdc48d891d17fa01dc2038b9f16e20e9c2dc919982ae43a28cbc7670869465648d891d00ed464e42288432305464645288a32305463e02b81c1231b1be4366518b88f61b4602b86d10f05461e8c386cea3130ff43c091878f921d7a37dc7c90df524be497893100ed46160a3807682c71a7434f816182c6005c0b0518384da09ac03b518185d21cd424f517fa2da12b42d48429084e088c10f8022a2970a0413f914aa2fb09dc0ab90c309321cd639a87390f2545ee34d866b0bb61aba160c66305811dd63e88774a2bb457435747598f321d628bcc147042645de06f8076a2eb1ce439a47a98f7a1ea28b9c277062a0b928b8d1470b5144e62799138a2df0344058516d8b3e18b425642c1821e0b028b5c35f0a4145a677381771fd545361cc8076a1671a7c85882fb216609fc140914ca2cf1b4402b50b18d3e169c112822721611c963e487248e531e543945165829e12628b1c41f088d45862968572a2bf17042fc515d8c4a0bd28adc14305bd1f6631f8a9a8d871b0c3ec5155a2aa1dd23c4c7e70f11456634f822702b60bea3cbc06f00e606aa363c6c70f2d455e076811c891b119c2234489891201cc24651558fa21faa8a9c2df0665148e27985228f63082c102851683cf13ec27f81e68c1b1e243d884970c1a162a8a8c6a50b161f5c3f387b08e1b1d443cc870c8f231b1c3c8478b8fb61e2a8a6c3b12299453e0468159229b0ebc011514b875a0ea4011441388261e2a8a4c01f02bd451e27e84ff00451d3e3ef85b18f7a1d3a1dec5b107e20e8c04b83bca28b172488551438b8a16a28a0c4f90b8e442a89fc7d10f4d44f62ce858d049944ee2ce859905e91ece3d9858aa2730d7c29151378f521ef43bb513589361ede2c5878f0f7a1eda899c267049944c609d8114a25f106c222512d877a1d2e3c487e70e9544ae3c487e70fad045e05a80b3002e01ac08b512980820792893c2cd00ae1c9c368c7b90da1449619b836e855b00c410281af03a50a8e151861d0559448e020820703c9448607580e90c65447e13c82f4a23b00bc325810aa23713942ff4455889e11543195119805e04fc03b452f89f614bc2d45117835e07440e7864d054d44560d781d0a2270a9c151864b0c9a08442b9510d80864432888d10b0b521a740b3510f840e0814126510d867a0db2885c69f044216a2884c041041201da081c0e702050b260ff82c8a20f05740af82f1220b12ac2d4510381ce04fc0815101875616a287fc38f082943f6021839300ed43ee16f855103a53fe62f185e71ff143e601690f781ce0a6c08150f58142028c879c5c90499028601680a08df31f5437c50ef840a43ba878c323064e40ea877c041035e07a2876c041040e07aa3a1c7d30e8543ae1ff8076a1d3439424d82e70f121824364c6c921cf1f5c35250e58e561ccc36486c70fae1e4424c849b0c0e15f435250e38442094c12682fb00fe035c05146c5837a0c2c36250e185b60b7403b50df8cba0c6c35450dd873a01da86dd0d90d4a1f5c364872b0f7e0b942c38612a1b315ec2bf861305ca435e3e187d10e5d1c2607281088d8b0d14321809709e214243cf86c50e121d3485f8589077d4356035848aa1a71f9c39544138d861fa2206c40d00de104a868c69f04420be285fc5bd217d42f627886450b6e42f2867c2790555433627c8514a1971a741d584aca1930c1410e82e8a18f0b5415350c5872e1a3a861c15705d94306087819a8e5b1f6c39650bf812e08ea85ec1bd0a1142ee1cc85748f671f6c3d950b9883a125a85bc15705d142d63f387e4a16712b431882faa16312b42138429004515be1d1835f07d115b62b680750add) (ReplayFast.packedGroup 6 0x1cdc3a047878e6e1e1a3b2c7370ec91d2639b87488f2b1e543d747158f2a1c52383c7950e0d1bfe3ca86fe8d7f1f5435f473d8faa1cf2380c7d30e01184e3e386128dab1f1430946d38f7e184a2c5c7b50b15015e36a80568d9b1b4c02b46cb8d9a015a360c6cb00ad001636080048d7f1afc002450789e2141a284c4f10a111b162de86c4a35700f48d55131807e44c28a8c69b22a1202e34d880aa2df00f48b747a789f61e9a8e2c20522511ec627c87b0a24b010c8925157807e455a88fc69f223d44561029114a20700bc8814103805e040a87cc13f21f107a602081e883db01040f6437180860dc21bac04306e90dbe021836e86db010c1b6437380860dca357c69b0d5d07ae02081ea83a300c40e842fd8d3e0bf2256c69d0959029e01680a6814700b405141b789fe06da1a0c4fd068104260178108820b00bc08240b5807a02d229dc4fb0a751c260178708823300fc08c411d807e047208dc03f023502ce01e80b2816300f405840a5805a0292054c02d0151041e0178106822b00fc08a410b805e042a28bc4f90a2d14e627d85388a6f13ec29b453589f614d2299c4fb0a65073e01881ce83af00c40eb41d38062074a0eac03103a90d56019835486a700cc1a9435980660d621abc03306ad0d6e019835a85eb1a7c17a42f78d3e0bda17cc69f05f10bee34f82fa8a3313e428c451b89f2146a8c3c031230d130e2df84c2a2db1a748b641e78082079a8e1c3072383055c87290b6a37f032c1bd8cfca37b043c51740af815e021c04485a8a37712f40b051b9894a058219fc37109fa0cfc31951b79b3239d40b78efea36b18cc07b808ea367168411382250c6646c621184250045421e8438fdd09a23f7a843c4d709aa421a047c5a10b3e023c8a351afa03e40dc1598f30a35b1864310868ea357022405851a98c92157c34751a78b6e06f411b50c58cb21aa234cc4ff0b42074c12745158c92431428a46978d2e185434c51a58d121a1c0a451a398c613ba8d0cdeb1dce05d47f5519f884a4642631c48518c546760b481751b6546462418462a30f017c00981d29e37121425284ee9bdb390478d81911ee1246e7bb8f210322391a401c00f0022057a3f2ceed1f6a05bc6f64059805e00c4456881b0066130c42184b100b2246c4019187037a4544411885906321f928c3c0330986210c320915100b200b401885b3103e09cc3fa882310b2099c1278317230d200e40d80330986210c25880591236207c8c882730626200c41151918066130c42182730c820c4c02c802d006216cc3fa882304ce093c8c3c21b11ad246e01680311152246a873c12b224d200e10e82e50e571cac3f390e688a3186c228869280b301640f2c64b04f2200a02cc031005a461c01984c300b2454440f81e50fea216440d8843037a0c6c3f2c031201d0166018802d230e207c02c81e583ca0c3440d41e5861e1fda02cc0330986210c033800b00b207946a0831d10b2212432e83130ba2439c3f387e50d51439e31e85b321cd463631e85b30d49350627d8d40a30f099c110824ea2a3199440547bda00a3c9c1598ffe8e371c6c385c7bd0e15435e1d390b89d3b05bc6584db99ed23a7c0b78db89b6f3d9c6db816f1d3935062aa86670f4d34ee2aa8d378bae17ea676c41f0931321e643907c8eaf1ef43ab4c878a0641d2622c8e71b7a05bc7b648e782d205d46d548d785ca1b26364872a900700bc018880291830a0c31948b789da06aa3d0c28f0f421ef438d48ad85aa0a8a454c26704a9226e2ce85fe9133435c3094871837a339a434c1f11a11202e2ec86ae8f4f175c29a460d8cd211f434744c389f2130a2ccc7a70fa21d52261c6490abe1452258c4c3005a00c4438853d096216942cc85f7049e1834201869b101616cc01780310c56185c434880385aa0aa2306c5550d3a1a6c34f860d0b6a14f4278869d0d361a7c31e8c45100521a631e84f10d3621a418681bd0d4a218428348018f7a1e82306c8c1116e226440088b10ba208742d9863d060e22a41d386c90c191666261802d006621c42aa853d096213c434e869b0b46166434f85ff07ba16cc31e8267190e200a405c8170d6a202a434c8750d6a21a2401c89b100622b447788e711ae0c1c10e85d1074a4542643c827188b18f42d9802f005a00c401984f10c56185c1a28505188a321c676879f0fa21f743528235051a0aac3fb4d1d8ba21482367c7c90d9e015a67ec3fb1943461c02b48a580ae46340df48618f3e1f443ee47ff827201da261c4b110e221843ff85990bfe229434e869b0c3e185c136918321c21a4c2418487098525f653b897d0d251b863e986e098c7121c03b497d828625f23ffc5990ffe17fa5cfc5d30cc245ac3d282b90f831f6c3e086128fff00f40218041007e15ac2808b9f0ffe34ec68e8c6319fa34dc65082b310f70f9c43d47ff802618ac34f861704ce074415287fe973f1a34314803f0086187c23182d504ce20dc5cf91a11a8234dc2218ca0973f1a7c4124861896221c42b58501114a187c2d2869f0c2e17dc5cf86932322467c00982d503a609348ce87ffa3421ffc1868860a3430c0c18387f8a33b18a401f861f0086118c6a08d37233a32828cfc61f0c2e4384349519d888620da36dc7d50db5466e181897aa32b25a41818982a3270e0c23d4b9f973e4646205869d0d36)) (q (ReplayFast.packedGroup 6 0x198432b8c26a3d3199c29d51658ba249fc3f590de8b03182c2c084cc9817192490d4c058c8218fc54c4bbf8cce4a3a302c46b17bd160630584b309b627742c08c0d1732489c3f587e90e321b0c3028bbe975b19a494746078c82482a302c6050d62302a302c63f0cd24a3c5538273061e03f435282910b660b0c60286490d251606259860b09b627742c08607083a18145d683a723d2277425984db0c16160420e87910fde489c5ef46058cd24a3c302879117122a461d391e88c0b1f843f78bdf21be489c2bc920b152116064ee91650f1a1e443f087ef0b0218145d6cbaf0d622eb2302c9dd22ca1e443f7922714b51606334928f0c0a4a2486f92270b022a4413986410f854a269448ac0a51b2854913c5d521bd1816302865d0cc22b04614830f0d4a16cc6118649244d182e25984df09b612fc3058a3aa50f199494752658b721a92305c60b13b94986087844788d6111a5a1c27724c92ca623584328c17182c943928d24e649848b2878d0eea1f445a18b2116524a4e087846b22c54a36331865717f14a1e930831d22f645943c7928d250e1c2c30a8625223e0bdc197821b0442089c12b815f01ce0aac0dc89510b760c4411b460b8cca4a3c930860aa52316e48ee460ba2ca1e4c3c891750fc24a340a79253250e45ec189860b138a09cc32086130af61a92305c60b0cc60b9c594528f8c960b54349528d863a45ec35792872517167488f528797e61e343c887750fc24a1c944c2730c821f0c2bd920aa50f2fcc5488aa115724a16087835f08992fce330866317e54a0e13c82faa5030c34352527f89e619843e1527d84f20bda93dc30f158130b635a86b91859306e60d86b90d62307260dcc2d0d6a306a93cc22705f149de184925ca2e7087418391728fa3055c13b87d0a4eb04748ab80ef05ed49ce31b863f17b949c636987d6a4df09dc160526d80ea01c42495257a4ae2cea935c2d5065549a69088446a4cf043c331848d88361232932c27314f11f463e884990b0e47fa863c64b218d498e2d38250a4c3107c20e8bb8a4bf09dc173525da1ca0b9a92dc13b0235496618a89f2a4af1ae45a1525581aa0f72929c30f061229e2928c5c503a1493e10481eaa49b01b403881aaa277185430e913b0d5d492e52286b914b14926187831112c945c60a181ab00da0b7a674c15b02b20bc48b8425f99d2097a923c06b082d49160a682e6a48709e41535241826e045291fc1cd247b171c28d523b8b8a0d5a91cc27505d548de20d8432a46b088417a523384f218ca650cca107f148c604380b4a45f088488f522d81020282915c14300ed14e63338538a4531bac0bf52278aa21a3a912c33b06a545568aa84468e731ce43af522386ba1112910c53d0d1d486600c82828f630d142da8643083610cc3b6876710021dc428284450a7a0d7429945398aa214cc29c858d0f62486290fc0fd061e10e490ec6a50ede1f8290dc6670aa21a3c348846505b611141ae85330a72163490cd129035e145a90bc33706d948562da84670c86106c1a28433077616c43b652138c7a16cc3c788010a0e06e415152118ef2184a907c4850ab61a3a906c20b2251482e18786a4a4130d1c39b8056a40f0e441c9868ea40b18e428252038d861dca28ac5650a2948062e2835121992bf658686b515f947fe3c88612a3230d148c851fd81da47ee09c8114a3f3007c1b751f7835243828fac2170ae11eae11082fa8eb3085c2ba43eb874e107c3d287ab0f161d643bc849f07d6064422651f3883e11ac85c91f1888a47be3ba878ca3db1c5436651eb827e041a8f4c14f0935479e8ee849aa3cb021405a51e3a242041a8f0c6cd0e2a097287dc5b521f546468c88cd0a3bf073415251dda2561a928edc5bb0d49476608886e10d81445e334807109061a5c88b8692a3af02148b751d5810a02c28e9c4e90d2d474623286968adf0fbc2b751cf81a602ca8e6c4530921472e20f91c9874a125a8e3c20d03ad470e10a8570a37f0e9c24b519f84ca098403b5191886645fe3b5878c8f6f10741d387b7093145f60768114a2d71b3438a825ea2bb085488bc6490ae143ee1a28504a1ef036c0d550f5842a15d2871c0d10165347619b837099a30e9485c4b9f89e62e7a554c03b237d239e34e917e9153083c87d47e78d3e438a3edc21d238502be01e80ae8d3313e434c47d589e62aa23e9c40919a11f4618a917c8f9f00c488b47c9805a43d228ac4f90a291f1e32f916a8f8b1a6c8ae456f8ba615ba089c113233d114631184508f7f05dc47347b989e634723dac5c311511ebe3349190822f00fc08b47ad8442443a3cec13f21ed141627885048a4313cc29041c1805207020e1c029038506fe01481be869300ac1a4434780560d1a1a5c02b069502660128098822300dc08840ff804e03fa0efc03903bd078601c81e083bb00e40ee434d80560d320f1c03903c50d8e01d836286cb00ec1b2436180760d821b3c03b06cd1ba63ed86e88ed31f6c3b447998fb61e72369c7e70da51dc63f387708e7f1ee439f47058f721c1237ec7b90df91d863dc87ac8e271ee438947478f721d8239cc7c90e8d1c8e39c87228e3b1ce438e46f58e721bd2376c7390dd91de63cc87788edf1e643b747518f321d42379c7990de51bae3cc86ea8f3f1f443e747198fa21c623b5c7d10ed51d063e8879e8e6f) (ReplayFast.packedGroup 6 0x304a9f1d0d30e2d4f8600b80a2a7bf140c66953dd8e7e1b929edc0c722d54f6601d803719492ede26a8cde976b13e427d8bb70a822ed29ebc6210c5a13ec27e836f08c54f569ea86770cf2349a9eacd2b0cf635aa9e5ccdb1aca134c6b453c7a78e4f2a9e9c4f909fe08440e953d199a610c466c53cf84d217fa9e6c4f909fa0d5a34cc06300da036406f8698a797335c2688cd8a79313ec27e845306e14f1e26a84d71ac54f161e5839506a94f0e13182170bf54f061598c94a74f00bc9d353bf99ea32441458d2aa77b04fc08553bb872a03641e68416a7731fa439682e6a76f13e427d806100be15c29dacc4d02ea323a9d9cce50a0634829d8cd670bce34629d7c0d9081d4eb62b485f89147188430c839d1145481e3108619240d4eae10781d2a753081c0f44aa987ce2aa29d3c0e700fe451a9d2c4f909f64e8e03980710ae14e863c9917505cd4e7e1d3849a980312b4600539d873a17dc06f8414a2c30e4c8b046d18da211d28b0c20b22c14e6e19b8356a73311d41a593978e7e1e0a9cac53103d14e4e10481e8a723035c0504dcd9b9a0aec6cd49c18c8218f44e0538f84fe089417a538d8a764834299538b8a360844866538987ea0fcc4fc53879ef637240b78eb2a70b17241294fffa01e3ffc15d8f26a707056c93c53638cca4d8a9c0c0dd01be0cba9bfc0d701be0f7292ac0dd24a94df62e0840701aa0f7a9bdc0cf23a94de62fa85ef0b514dde20f849ea6eb18041938696a6e7438403b856b0d2d4dc62eb85550bf14ab630081b925594dbe2ec9362a5234a448e5536d863a45ea301d1830c03180c2c68600a6d7170420185f88f8f13cc3e35369832e38f29b3c631094212a485882fca6cb17841f45363863a1aba9b0c01d2251151e0fe8546a6bf04e408d535d838a4cfa9adc4a921654d6603f82f88daf1b5c38753578a9e175c2fc535590021e3a9a9c21103ad4d461cc835aa69f09cc369534d8aa21a529a5c5bf0abe145c14d8696a6930d7c3ea5347843a0b929a2c62505494cfe13c933ea687043c1af8f44a6830eac8ac83e107b20364050533fa19e0a9409f8104a67b07342e3824ca677095412881c50446008a951c69f25454ce62b5805900ed4cde20a855506e54cd607780f1266522de06e88b6a6671a1c3408632a6634484994532f81e203bc319532d8862038c07f51e98b1a166c1ee43e38ae247a42bb43db87c6164c1ed43d787ae0f242d4532b84fe089417d5329827a0412993c51f03bd4c9601280c50d814c8e292836e8be316542d383de8bd717c42f585a8837706ec1a553218b7e15ca3a4c4e70bfd1bde326851a8dcf1d24373454b88620cd41a34547807200a40d6854703be1c0437b86c10a96070298fc07109214c7606c8414a6370e4c1b953198b1a166c1ef4993a63211c42378992a6332654233899ca31f05142484bf58a7e2fd22a3c0290a8e14fc8c753178d1a15d298ac5930b4e0932989c2d106514c461e283d10b514c3e09680e308860442986c01500ed4c2e1e680d90036028a984c7a90da94c1e13e82dea60b03cc31953038366074a980c50f03a54bfe0738104a5fb3a940bd8fd8a5f714441ab52f987960d4a97bc45f06d94bd603f80a2a5e7022c0af52f186de153c20852ef83c21c0437b4d1d866e34742a88356a5db17dc19852eb8a1a0d5a974c07d019a02c2973c08125cb036405152e3841a074a970c20f03a14536019914ca5bf14441ad52dd84ee436a96dc0bd01763f32968c0c9017e38e2825c3870702412a958c3871acd4a366ae8d050a3e35aa3cac7950a992f0e20f841b1785487e320921ea403194c86d4d1d871a34728dec1ad037d301612181d096cb32441468cf496b743349008d1c954319a434f82790c960bec2d08632940b050408547e7828a122c305c06f035516062c084a50c164b4426f84af0976296c4ee928d0cba1fac3f486c3140a2a843f38c050d4a15ec2dc8b6516b62a1420d92b0954327740bb816d061e0c4496d827905022a8408e8109021e39ca502c9dd251a1fbc37987e90d860c6c8de92dd0fce301435285b914091f9e13c87e70d4a18fc51152dd93ba0c3c188817125b609e41408aa1023a04240878e74a5b70bec1108950a5b3302c61452d785020bea85fc311217d4b4652286b525a14b5606a80a8a5a704dc08d52d18c16296a967c0cf01654b3603f815e9c7f064471f52cb8e320a42963c0fd0521182e96384bd0c154b26139927ea5130c74960448d88ce106c246864701fa4a22963c31d258e129496052c7a58a1312932c63f24c9476e18891daa58b130425952c3883649828edc63f23b54b0617b82f90c4a167435752bf8b6a261a95ec3a5077d4aee07e8438a57303d4215801b02bd2ee695c8bb908e22fe295cc46f08ce2f723aec75d01314ade0768118a443119491052b580d60412959c1bd0c8a141a958c2730f854abe35a8bc8a55b14f428352ab8afe1a92954c15705d54a9e18189c4a54b06f41474b75883a12624c3c3450a1122ee0e682aa8fcf16ac2dc85b30b7622ec4c38b75039a1f9a8ded1bd03354a8e13c91b3223d4a862ed853aa53f1c4439282cea3bf19348ef529d8606497294dc47d175949de0ab9276a53319bc31952978c9a433294ac6490a71125e2c28496a50319042dd9280a51310d490dc7690ee5482e03e8022984f))) (q (q (ReplayFast.packedGroup 6 0x1440f78009003a007c6868d0f0d060e4c344868d272a4484821901f1d8207c480192fb207a10c48fc88a9050a4cb436f87870a9611da9cac52d03d14c1e16e85308a97007c21e836c8a6352649ca8ec1009a3cc40f7800929463f2c0a190f1260e14c480f81f7208e43f406781971ca114c60268f3103de00746868d0f03d214c42a5539583de00746868d0f027e448416f9459272a407aa51c04d29363cc2a4cc04d03de186c30e949905be01ac09f814301ee52747e554a1803e0db2a4fd129203d5276a3a91d51ca1526e0ba94631ba1526630d86151a1a343c14b864d200607c40fe901f22c2411aa4bc39306dd525602a81ef066a0d841b283470a3a0fbc2b9839d208106ee02a8051265a10c40dd5493a07a52461cc8356a91f4bec81e548d87260dc2a45c67708ed520e2f083fca8ff05bc6e8946781aa1f3e1e980a28a9718cc07a81931f11144e0a3868d073e123a156c39306d901360728ec101da3e240f782ad206e04e42a582df009a40f4a4290f10a26033ca3f451383de004400e9453229a0e3482381fd03ee400c80f81d303d2144c29c4747802200241ca892e809b343c68681ef055a40dc09c854b28ce410c16f867301ca3b0402a8051086201343e78476809b522c81f82ad206e152c09c81ef29063f2c0728ec11a1e3434a33904301da3e2402a804d002e004400487830e8e05bc6e880d52866028c87e838f076a411c82085e109a20ff2a45c2ad206e04e42a581ef29063f2c0728ec11a1e3434a33904308620b7c33980ed1f1201540288017066a1f3c23b877f0e7a05bc1a38dd129130ed43aec0d501450ab60728ec101da3e24156813729090ab6101904703de00740fa901f03d214b481f801f03f6400c6868d0f0a564cbc15692fb207a0cd4142851d01ca3b0402a805101c21d74821843101fe1b643a1948786ca1f3e21e811a8ebb007c0fd90030406411c6868d0f03de00740fa901f03d214ac99782ad25f640f4325850f0586039407787cf045614b481f8ec101da3e241cf875d290b05a47e5548381ca3b04a40c0ed02d23e22a33c2df0d0a1a2c997475d8022002403b85772866033c06e85df1ba2394482083e70eb9152e09c854b01e234346879481203e07c4a339002a90307bc9b0547781aa0282a33c2970cde046a2a5c1ef003a152c82381f728ed152e14280e51d82015402881ef01c2005c6868d0f28ce4cbc326864b0a9615caa3ec0b11ca1519e14280e51d8203b47c480ef03de00440048615054e04e4a3e807728ce3f2c06790f128ff0654728546782721184a33547d80aa014407080170a9701bc1c9839d073e0e6481f9041208640f421880ff0dba1cfc2a5947b876a0ee40518dd0a8f303c400e932f052e4c02a3bc1e9203d51d60c581871e6203b47c4547388620d4c81e5471866e0e341a9546f879a103aa36c37b06c151ae10b8076a8d3157c2df85faa8cf0614a32c11b1e61518e0c59461a5d23942a2fc07d019a028aa2ec3cd0145516e0728118a8b307d40f890370536400aa2bc07f0f9151560739426a8a700240088076800f001c0078076a887510c0825451a242041214bc29d052e18caa27c06b00de124aa26c39b01ba103aa25c7c10f4a148aa24c39b288f114c1b65445820e510e88e9120a8830f4c1a9520980760cd4904543f852e074aa1ec2170ae550ee04080830b5150e61cd813b08ae122a97dc39925f550de19a851f06c54f3e2e193cea86b03340505433805a035403b475d870202fc1dc80790eba0fe2a18c37700de1cec2a583b5014502661188098a85f01ac03984150b82103aa16c4df03550ab628782aca85711740788118a85303b489854278282041286ac06f21a9070e0f881ad0385509620a840f0b820f8290bc38d242d437606f90dca84700ac1c19166a5f30e5497c4d7d853e4ef23dfc7bf1afa05b46c34cb5996a05e40b68c34a843093412980d70145507e2d084f909fe2dec051806d01ae074c1265407888632ba887d10f03d14fae65f84d3197931f66a4816d19892dee2d08b7a979f502c6728d1b051a31f25bfc0bb18d12dee129941504a12de663a812d19b12ad62a28bce956713ec55993eb068a2dfc29f8b7a956715242a08b79068a2f5a558c4f909f62ac455a85451565500ea018d590702359a434d40710d233d2a0ec28d2379506e09881291919506603e80b0996b32d40b58c4097f3168431784f909fe1864128824d274e2fe2a0bd1670cfa1c9c167541589f213fc97154138282124aa08c0cb017a31a2a07c39706ad2fe615381d297eb13e427d8bf917ea2fba55fc13501ca041255dcabf157550361598a60a817502c63f828718ed502e144828b19cd50261e780a2a80f07f40fb8ce0a80b00ac0148ceaa8070e241c28d52914b06b44525401a80205dc0b68c72a80331fc0b48cb4a7ff03040648c4897770f4c1ac4bb5976a2eea9fbd3f7188205d463f53f782ee4fda9fec00f00b6028a9fdc29b27c94fe69f08104a7ef05e461853f5a7ea34640f98d08a7eb08040fb8cf6a7930e449e44b89991a134c6454b4f974a2d3c1a28b88a7e732242218c70a7e3177c8fa53ef827a042a9f6c17d0dd61cca9f5c4f909f62f745eccbd30a7e2f629f4cb5d16b215045ab53e781ce042255fc53f157d4f9627c84ff275530469f28c110a92305a9f2c5410a8a) (ReplayFast.packedGroup 6 0x4ccc24941c38db200dc013804d003a007c6868d0f086251cc81e83cb06ae4104280850d018a0e1c31986cb0df2070c2954737802e004406a80a30dfa410c218903d07a6411237ec39f03751b7e7e5816902ea3e246e880ed28c63cc236dc0d9079e4b9c3e44473886251cc1e9903c81273b0436f86e51e62024c9834255816e032497a83cf2081024e76086df0dca3cc40f190031a1a343c39b8f8901ea03cc822809328a6095482193330db5095606e9041016e048401b8027009a038400f838722ce1b7407f828b206e1344368843d088640fc26f84a506e20c8c8bd84c681273b040f186df0dca3cc439d8dd1208a048401b9003004e0134070801d00d605140a19043206e0a8c14580ff0dba1bf404981bf237a000c80f8255272a40fa12ac37d2531024e026801f0126025c8b39423070e40f482083cb09d60d54540841708e6157c543424b8496165412a473b8242400c02680e1002e004400e943301aa02840a1822b206e0a2c07f86dd0dfa46f4a4f47378dca3cc4090804d002e00440b78dd1208a50cc06a80a101460f3ca3f8145028608ac1da9041207a410c81b904b05164cb436e86fd0e7e06fc00183468dcb00440768f8902d205bc7e58dd1026e50ca36fc06f06ee0e4c1ce839f073240fc8209043207a04b436c850f1e611b661cf9043073240f41c9903f066a0e74820837700de005c22187870e8651b4298c3e728f9143e013804d002e03b47c4816f1ba24ba40518e51076a1b920f1cec1004e013400b801103c63cc40768f890a1e14c47e581370db21b7c0b78dd1208a50cc06a92e901460f3ca3f83931ca20ed4820903d207e1b9605f92088dbf04dc00f8d0d1a1e4bec81e84312086411499a839f0db713a424946d99a1a343c096812b208640dca3c845b0a2514c676081e30a5b52047984529a8c23742287c1e31e62007c1bb86e5207e1b6c81e8383208611641b641e3803e14c481f86db207a078c1c18381208651248204425828a0374a2941e38a6240fc0f18393003e511a0f1c531207e1b6c81e83931d82410c21881e30a02109428790370a52140421883930242038400f852d069a1cec39e87370dc21dfc36f932d06da10f408882c708ed14b61c98017003e0ed40518dd107724bc482045298862048401b8027009a004405b80570e6e14b41a6450f803a073c2808393024200dc013804d0022143c02b8737069a0ed4294852da60e01aca1980dd1ba20ee48204529802e002487e80a3028637440ba8fca8a1f0e4c004801f1a1a343c05b90fd02863f2c06080c91ba24104120932326224bc2212c1e30a1e14047608531207e1b6c81e8431024200dc013804d002e0024142827d039a4cb415386dd0e7e459c1a680b7076a43f405281431ba203047e541e38a6240fc36d903d07263b040908037021a009c026801d03a60a1413e932d0db21b743809167084a444c28e852d203e46bc0f14425801202dc87e801d03a60e4c00f8d0d1a1e0b642b98529052e10941b645319d82007c37285312086523c8fcc443024200dc013804d002e007419a843125324cb414281d30a020d2c39d873d0e8647e43655299888600dc02680170db21b743a1916723f30d8405b80ad28f914c637285311d82043400e8d0d1a1e0e7c36d903d25324d840e991f90dcd4a6608680110012007405b929900ed4d8619a839f024200dc0868027009a0074360874326c2514c9ee81e9235e1a3424981a9260d4f761cf851d0aa20d9421e848ea6c3043494cc1470dcf44a48d746e586f21b6c81e45319d82048401b8027009a14c4821839f0db640f494c90370dca1b9c82284db091219cc89346e7802e004400480b700ee05147e580bb28f91b9619a839f006e01340708011001210f408886e70dc61b9428e873d22ce02dc03b814508fe120c7e58573018203242808dd120820d241da93aea5330e7c01b804d01c2051ca298513016e10f48ec46e782221b9c1b251f984fa0e7c00b8011001200743468513053a15cc8d892988db7007c97d4531803a007ca47930f0dc61b6c0908531265a140414281d28f0f048401b804d002e0e741cc9041207a4c94a188dd08a970644728453188620cd498793dd06950136026903703de07d49b0901e83770514a194055894a12ca028c5110ae501360268f31003e34346878531207e06ec142827d0a9647e4760945905564bec81e8051208611542894051866a01540288787265a10c428086dd0e7e0d2aa2cc1bb03de007414e900303e2527a8fcc54b037609f40f7801d1a1a343c075829f28b218cc295d01f0a5607a23c3c44300aa014499684310db21b7436f87430e7e1e1c23a84770ce652522a5c01d23f114e600b80a0837707bc00e854b294614c481f804d1e6201540f7801d003e343468794a52086110c0dd85010a7207a480f81f120064bec81e833529263b04218834b0e761d0c370836503b64c3aa49c13f22421a0c16f539980aa01449cc5397a72e11d229cc04d1e6207bc29c94988377013479881ef003a007c6868d0f03a6400c0f8901f03d2147429591211d8206eca4954a5828e1a3416f41bb866a015422183650e8a1b6c39e81baa947013479881ef003a47e4344949985be04fc0a18ec1260f526c7e551f983de152a298c1ef003a14c42a5d04703ee527a298d3070a6219cc0268f3100aa)) (q (ReplayFast.packedGroup 6 0x3ec7a183811e8e0e0c7a484e11e9a03ec7a183831e920de47a2845309113d3607d8f4306f23d141c18f49070a3d341c08f4706ee412c0358483266d412e07d8f43070a3d341c18f490d1a0e047a3939d066640fe06e81aaa07b03641e792f49a3b05140d54d0f828a22da39fc01506ad03ee07d8f4506f63d1c1be8f490e7e139c7a54a81806603641e68077002a0d5239fc0fb1e8a0dfc7a6837b1e8e0df47a483770e7e0d6c207806b0926157c206473f81f63d141bd873f1e8d24be10a90dc8f2b3c5c0c38e148f0f023404585a88eff037c10a85f704dd1d1e06e841681f71d1c07d473b81b2517207dc377066e03eca208f4a81f70ddc7a383871e920e247a68d9b1e961dfc68e80fb0e763c5a3bfc38708a63d223adc27b00451d1ea38873f87963d2a39dc16b02ea3c1473e8f4b28aa3d241c1837d070e3d0c7a28f47066e4be237fc15900451b9e09b892e868f4e5c1a346e58cda202a36fc69f24651b762c485830eae1ea41f485e10a411b6e06880ae87770e8c1dd46d98c0e09cc93846c18c36188c34946bf871e0dba305c4ad0842132a2a5c279218d14c62aa8696869b0d341ec4529863a44ea0e3c1c7036d143e09b942b256e12b2075c13d020a4bfc07584ac884b006c00f842702ba12b21fcc0d506cf01fc05043618b8208542fb914d07b10d362e480a107b509562eb8532840b188c30d868e83c70d7c2a087d48387459c3c1847880a701d4038848a809b014c038804d087a0954a32407b8b7e145a026c04d207e0954798845f00f5038633e828b154501ee00f805300ea152c026c2551e6203bc078805300e201d400f8d0d1a1e01341be837906fe410c81e904726664bac0f1404d8386095479880e51d8203b47c4805300da005c026901f040a05a40b78fcb208a3744a3f86db207a41042878431084a410a026c05300da005ca3e805300da005c0268531208214a4a3a8fca809b0954798803b038603947608027009a01ec00183610e861b0405d80bf1f9614a4820407b8076070c12a8f3101ca3b0401380ed1f12014c036804d002e01ec1b383610a3e0cd4823903d0422085c801903701c21b3437f834d07f10386029806d002e02fc05c860a80f7095479880ed1f1201ec01d81c301ca3b04013805300da013407080170e8a1d0c35f86c1066a02fc05c903d0c174104a2e8dd08387095479880e51d82014c03880751a1a343c096812b208640dc0e1932f0d16115c24740f581ea4c122a5c36d207d14a6029807100da0d2a280c5c50a2d11ce12085a886c7000c0e0425584aa3f2c029807100da50b4822434d851646f411580a084ab014c0368185293a3e22049d3110145014e02980e701ca3e247988093030a3f2a07fc39100ed024e029813d0126514c0738f8901ca3cc4067854a8127014c0728f3100de039c7c48017032251f2029c0171d8209540768f890a020d8c8218053086240f4a3f904480a71404239825501da3e24049904706c6410c1c580531d82009c02680e1002e0074372816f00de3744822875d25d21f3c1da8e51207a00d48b386cb0dba1cf41a680fe8a03095407684779f125214760447384aa3b0437284730a524102239c0731d8209540768f8902de374405b92e91ca202ec7e5834b89ca06aa12acf31006e024c823836320860e2c0298ec1004e013400e8473207e110c12a8fcb069640f423b80b7019e03743608e5120821d0c1f383670a3e527a1a5c3632086110c04990470716014c7608431066a47e4801850306961cf43bf948a88ef024c823836320860e2c0298ec1009a007c30590410e8e0e540a190370cfa411427583cb28e6105c1aa84770bbe14043ca87848c17024c82383632086014c76080170c161b646e887cf20891b66049904706c6410c01b838b00a60134070801d0db24c92305c0370716009c0268017208a1f3c6e880c522ce1e0c0d584cf0cee11e212ad04720860e2c00b81750c1609546e89045074201bc3e744739e62005c239806f071e0e34820903d28f614a41b190431d8210c401b8093208e0e2c0298027009a00748b386cb0dba1cf4996834d869a0a14280850303a6400a294c0c50e7511ce79880370126411c1b190430716014c76094a1087a09542948fca84ab009c0268017003e05a40ba860b1f123744822904104aa11cc26986d08a533cc476090450dbe3e240b781910a511b7e79886e72076065c36f46e7a372129426f86e1863a132236cc6e1022244a436c46dfa6f63942305c1751ba24114296c0d928110d8e76083631f9614b4a4d8ec086c7014c04990471d82009c0268011001200740a2836320820e2436f8f31006e138c3058077016e033c3668e510e52065c87890370cf21b9c166460b828a182a39dc0bf0a511cde1c8814508a6138c24546df9d8210960768f8907f2051406a904509d206aa029cec102423cc40768f8900a60fe60b78dd086c70e6c21241c38d0a070a029cec1025a410c0948fcb0096014c08f8093208e005c008801d01aa50cc1c88397073640fc81e90410a6252241b187430eb617841fc4363866a50dc1b1901f0a3a07a236cc137028646ba295c28b059d116e00b80b083c74cbc0e1c45b091d03ee27481450925024e0f190031d823434687809301f603f436f87371ba205bc7c4904501da03d40798f310db2070c82184e9028a) (q (ReplayFast.packedGroup 6 0x306e33986b718352bd68f78af5165a54245654af58c761ac457a8b012402300a57ac6b70c7645ec57a8d4f2403107418492dc95eb18ec57a8afb083a0c2490055098ca653ee3588b3e8ca745ec59c86530ee653eca83c6b7167553ee20e86e524c22c9a6a7c67317fe1b942448d4f17c547be33984b323de09dc35b86b116762cfc3728489164e11aca7d51ef95960c2483d5163821e053c8b191ef0931430e10581ea91330c5413b841d02ae52c424f85890b0a2264861534fa69e1f5a908c78b16ea052c9604d4f84ee11ac20d86570c760c549308d4f242152c618a827702ae52c2a82c13d03551d7603f875caa0711ac76e53b98baa053418c93b90d5150d604b83450b6e20042d8870b21f60f0411c853d07da50d2a80c78702b9465e31d841b08d61b4c8cb49878b6a261c87d81b90a7a44f42fd54fda1a61e6a85bc157216e1ccc8ba87910fc653f2a7ac31101fa53d2a7fc267065d53f6352857d28b553ee259909aa9f31674128443581fa10d2866c5bf219910d63ee876b086953de2e18250a9eb0bdc9f38ede97432ffc5568ba1134a435c89592809a7b18ec20d846b0caa34f43e154f38f122dd2954d0d3255153c694b94890bfd53be0378352a9db05a476e54eb806200bc15542e58e5a0b92209c413237d4f8e1cb8492953f4f8ca044a8fa1ae2c5a172c2e50f81111654f8a8f1556106c2358655088953a67338f5303163faaa73c39506b552a63c394a8a9cb05ec6d154afa95e0f829a7c657269d538e2ed8532a9c3115424454b3819e02ba8c8c41d23213f6e20d94b29b7b36f47ee83b91fb511161af8444a9bf100c2e084af29bb0eac1ef54db84860a8aa6cd43b014d52de3eb8789292a10743ee876b0fbe16c4a5b54d780da15caa5bd4b72579535604b8de4a1b709dc31f90daa9a70e2c0e1460f8c7e106ca2c42e58b0e183c17250db8836436a1a4c503069153460b78dc49eb714fc7ad54cf868a0eeaa66c6670a65436e33190daa9970104021853aa5bb195c96e54c9804e00ac21c54c784e20bf2a2cc4f328b1531603593e0a987448408440058e0e0012460c01f00422302a60c4311ff552fe2108632a97b11fc0a44b2988362ca2329c63b0ca53b5e7ed81751dad52ee00b81048ddb1bb40be54b980e601c42bb449d8f121272a5bc16f0871516632f87c28ca713cc3299458a96b176c3358534a96711ac21a54b18f1a1e4c3e191750b0e0bb21f5c35f07d61f1aa57c5930b4e094aa55c031005a092a28bc6f72956145aa56c01b003e0572223c655088d52ae1cc835282cf007c0b354a981ea059a45dc64d1175529e83783b91bb944062e091008b7b3f3c72b818b1e6d08e604b85bd0471529615182a7041a19340e854a39dbe37940ba8fe0a94305ec7f0549f827e4bfaa4ec1711ed5526e110928287ab3b147c7816f1ba90f1e1e383d50b51525620e9494a93305dc0bc8d94a92b0e9424e5493a876028aa47c4bb02bd522ea10807f04a5522606b80a8a90b16342cd83d886730ce41ac54818cce14d2a3fce611fc2062c7a5514980364522a3ec01f021151ee7e78ec502d23e3aa3cc141020d51d606c8366a8e704ec08c547180de0dbaa32c5451841518e046807f07bd518607a815ea8bb41c4768843120d9516e20e849ca83b09fca0e82fca7170d4c9c585752199516620e87c0a7bb198c279835f27ba184c15d87790899148e3d48522a89b415476284312099512e03f80a6a5c309e4a2580e7219e4b84153544b84f24cfc0e88071041e0414153544984ce511e2e185fea68b18549a25441a3ca02d4043c08705f550fe9af811b026a0a9aa1cc1b9228950de5ae809713291946328865d15cd50d612b8600a28b16cc31e8506a1d70eac8a24405880a43aaa18c5c328470884126541fa83a4caa9c2c6650d5d4b8e2e4938525c60942a0ec019003a057a8f3c3a523cd4d66053808126b132062048c80a81309d41809244a68f09d417f9346956b152455a53dd89e6512a99cc569267133a634f8ce89e9b00cc7a6434787060d1a904c37924112fe62c78bf8a3e719548f952618cc649828d9c69f23650cfe021833e915300c445453c380d64bfa91bc63f246d4e6e2c7941ea697192c9a5535b89424d6a5adc5c516b54b0e33192c2a323190c8c8511780e6445a97cc5db25f12a061ca8a808dcf00fc373409981860262212c3af08494e5e0f8941ca72b170c9e148b7827a22da993c1f7264d4c5e10b9316a41f199c9074c2d8d7630b29c6c397091d01461088050a0970844825530184224c029b0c20f287d4d5e09a945aa66f1384a1c5335842e5292996c4ed289946f60f891bc8d33163c34c4b7b8b1e2dea3e3c5d30f8d4c8e2df9356a5ef0e3c97b4c05841a301296dc0bf25b54b4606592d0822719a408947b98cb21ee23cec02f0f394c3603e9434a60f04f497f438d871a4e6a982c397279948fe326923e8963164425851c5835e4712892c38d224944560189114a5f319ac9c6475b84fa1d6a978c31d0f894bae20986a8a5bf0e7c24951858426461294cc20d039d48ce09f92328a030d4c2808356a52f03640545271871e0dca028c39900a148ce6be9450a3f3073c94b81d0838307dc28181ad0381444e324851681a7034c8ea50dd87324b7a825c51103a53d36201840b261a0d4a7a2c5c30bf93d0e06b836681f7) (ReplayFast.packedGroup 6 0x547c32586bb2a5954be29f87c6aa5b291ca95c4bd147954a686b95278f221f8418486a4a4d309dc087866324d10fae32f83eaaa4b037c20855238c962892a90c64b14b1547e3258a5caa3b43ec5eec8610d49293e39686c325560ba2510c64b0c9a293c5ee864d144107161788ce9291607148a7551b8be616a2a8cc4df2165545e013802b0875545635c8ba0a96352443004bdd8c9a1ac452886150c9a1adc5ee52eb895e432a5eec9d9149a078c405831d13dd2f669758cec97af2c1c0f18b4097a32f445ee854117ad2ad655a8bd8893f52c424f546b80e601c42b88696959f1924567522384ce48562af8600845b08b41df43ef87de0e8c90a4acf8bb2199456751f399a24d5495f517984ce53da567c5bf0abe51a48d485150bf245e43484acd873a51aa563c20714bf06d4894479f958e106c3588ad108d618dc32a90d7074e1e3c3c691f310021dac3ba879f06be0d3c56780f9244614f42a7867f159a0b0c8a292130516297a452c1f11149544e08d81150cd24cbaa88c13d0205543e14082fcaa1b029ca25822705f5542e00b806b020d1e8618587a0901b4a0418681bd101a1f72a84c41f237d53ee7a18600a9431704a854be384c62f8a1a4c385069150760ba94a0a6c30894a0e51018d3a440254fc65b153d4afe32192bea1f7190c87d52b38b6e4aca98bc39f262d42e60d993608db3190436c4b6180da15da3d0c5b7256606f43d049998b8217ea148c5411845078e5b086b9174212f4184863b2a1e2664a7d86b103c618ec85c933d0521266618486b103c618eca87830916ee16cc4cc52c784ce4b1aa7dc6b103c61adc31d94fb17012dbe2da934e8523078c358829115112d860f1863b0d722e84a848b6f097e0c24a87950d16c1543e2dc899896df54240f1863b0d622dbca7dc5b90612266635289990fad4b1e19985ff05a24b1a85cc99b13151f0e20e84970d4a15ec2be87c30f1a42e24ccd0d324890a4618a829085c3100c1ef83db26320ea4a48936a83c70b8435c81e285c318ec35b82e12a120c2425f84bd062a266c86d899929f62f92a85c4030bfd0b86a8584af06120b82a86c31521b50b861708315063e41eaa85c2e102c20c540a68309063e3e72a84c63b0cae22621b0c5c10bf20d842ff499b8b76266a9a0c0732681541e0da81eca9f7100ca7ac5d92891538e1068332a44719ac91194e2a9e750ec1339390a7bb0c54176533d84ce48fc0e6933d227a1ed4111873b28914d3e1a2934ea71701ac207534f87de0eea9a0c06b0821491613b831524894c0e10f9128a5cf05dc742441388262a7a972c5c304ce169c2cd83b104a24b94a2452c785a63202949c5c324c12596182830112c94986133824b227a09349739448953f17543544291953e18ec13b8290a45342fc19952119bb23f4c0b58f92a40348a439950bf80da01ac16f42458c02144c277423d847a09142d44fdb863e0cba6a7c31f0655350e89183329a7b100c30045378bae14da601c5570cde175c1b4853297ff0c7c1964ba183c6275a5adc41d0cae11ac8b141e383c62ffc5ad831d0d622e846014bff96b627b45ff81e3062618ec9004c178c764b1a5adc6b103c62d6c18e8a4896b72d6c26081e30626353c4f64bff965a12cc0b08309029a3e9a148c2c701fa0c041484ba1892a132259cc65725252a96077811c933f170c2fd499b860e1b248b9494d843e412a406c719051d078e0f189d6888b476c0a794f30fad0d3e31d8fda83c711140f18b5b09660d3c91a862510160a0430e922f21a20884339914902be01fc046894d0b1a176c128825304c20994981880d271601cc3cb82df065920362c6880c929b078c5ad834f04421f12406d31907c20e5420a444583c60d3c5ad92350c4a202c138922f0cae130435b917b182d0d3e0f18b5b069e12cc960814b0c7619cc35b8445101a122459c899f16ea1e343c887e123b6258c4cd8273061e34f2406c6e5174111161a7934f17fd0d3e1a781e316b64b0425284c122f61adc522880b0c4a25348ed87dd0eea53d4222434f83c62d6c89d92c125ba06e488f859504364e3c970827929d612949659383101a008c1a7894d23b61f7c38590bf14010d3e1a79340901b016c02e880d06ce06ac97f83112945267e5528d43133d2ffe0f1911f0b3a2d6c357866d16722ffc35b921117d21dcc9304bff8d6e2ffa9cac21322314d3e0f18b5b0dca28d451592110ee64b0a99fc06b04dd4b7613c82ab01ce4cfa6a1c30d2502350c9a752c7858e09cc18792c6a5970a040ac82f6a32f465c30351ef828606aa8cbd2cb0fb9424e1339430982f305c5f48aad01fa13cc8cb43c187da0f025f1c20f227a4e524c3c267130d2ce620e841b17c52a3e00e815c8ca70c6c56542b7a44e2c5a0f1c9d703c60c5415b45238d6e291224bc7dd0fae1f0c3c48496888f174c9ee42b783c62b2ca7d8523165a1074a8386530dca0adc59384470ee61e2c54745238982148c5934af5a65e0472291c41b1596195c31d917b16722c5c2e9835f27ba498415a85230eed078e3398af503c62d6c260848921262bac235909b094a05347d850938982353e18490db14552d6e3588a488fab0c2486d41e395ea19cc6a78b390d622cfc2608489164e106c23586b721362cec25c880b0c2a2c5c2e9835f03c61f548498b370a7a2d6a6a7d17b29f5))))) (q (q (q (ReplayFast.packedGroup 6 0x140c805443b892a2f0c8f891ca86d323bc24a836909ca10ea1b4c60306d2133221dc4090816460c884833288670d1420e867708661db42d8917e84ab16cc2a08b7d17b610741a2867708661db43b588010b621f7495f898704aa4af2122ca21045a15044d3824516e628841168541134e09145d58a21045a15044d38651048a2df45ed8345181216cc31a83a30cee12ec5fb92370eda1dac40085b10fba4afc4c383bf04ab1a9411a89ac848b1d347538245134e28fa122c5d7048a19445698a210c2a269c11684bb08762cac0f18af2848b194456985d7134e08b4510861b0c2a091433a8677097614bc25682550f622e4a297c61d0b4e0bea122c65115a6193430a85d70a7a14cc1c6861d0a5e165417a8a21068a269c11686790cee091412a8a18848b12ec83690a309c20c8c190824484ab08b433b86791442152426d82548a5f185429e87a70bae14cc30b84ab0a5e2b1c2fd41c5838a48ba753c9a7144d30069bf8c009797169c1ec46518e9a14f45e586511ce308b45108549134e296a600c6190c2e16a41ee943b047e02825e5ca21045a15044d38a5696e71ae460c4b119c8e138c7374aff83c62d123a6c9a7045a545435c8bcc887711ac32a87b0885b0c8417a4255944208b42a0853d07460d142da8635085a1a943ef87dd0b621dac1df8b11246e0952216c3a314420d142da8635085a0efc3a6876b087648dc12a84df02ee3fba216ca21068a0ed4326817b02e605e4216835906b6007c039810509be3aaa216c6190c2e185421692331faa4c1c7cb442d89be3a9a14fc63514420d142da90fb0f461d44a6783a3077e1dbc1da864d16e64d44216829f15fe10e2216c635144243ec3d1876f068a2bfc21d429f845a19ec216906d053e3bb25b9d0a5071a0d641ad90a9003601bc1f380b11ce12c4651085b30c6a08b458887410fba1a941a2867702f610ea588ca21068a08b431a90fb0cee10ec588817b21012c465108345162213a407c817b1dad2c46510834515ff05ec8414255934e19341c6861509762fec12a8bf695a72cf457f822d16e627ec5d08bcb097a2c440f18ad2979727ec57f89e3174728842d9863502ae549c5ba4b738d7208b259ec9a714112bfe4d3936d1411269e358822c8f7315043dc42378476030c11b49a188e22e824ceccd123221e3c33b8995900243ea328c5d726d50f062ea89e486733d0ca5842978b920f62116c22d0d6a192c14b422d8c9608b414bc99514b908b6116864b2a520a5c1e08ba30c9654a4116829706720f064ce83c1153e192c32884bb244e2bc2328c5d50d5228842d9864b0c6a197457c865d0ca225bc1888be6878326841e090e893430c4ca8f85c1095e100c30d92eb07560f7c1ec864d134253eca56949093431704257840325d6518c1d583df223e4e442ce94a087830c4c2ea8a210b6613c432586350c3a0e9c1e089f5144a254c1838be68783447c17b821b029644d214bc22d0782547c20185c10c96099ca2482970c0254842ce859b0bae06a41288051013a137c1a643c1aa52192c5d18339a44e2bfa116ca210b66547c3258635045a2f2c5b983450672099c4d0951d0d4a14f43ef88010b624afc0dc87b5227a02441e08f449343192c116951f0672099c2e18309167a526c110943104a20a7497a80d506650ce6116864b134e2f2c5108b73068a16cc32686350c3612e418891db012e379484194b728960ce4600422daa5208b43258ae7244e2e2a116d529144216cc3258635045a1db43c787df23b61a94972926113122684a918171292949864ca951f0b86099c14b926103520a74a55949b1a9d52ae0b092f504420942972d51f0c3654c42e18267052e4b940d4943525ea09442ce911aa86b137c25642978c9a192c30d86190c2e18542e1826729560ccc14b82d105a6548489e8c81081217eca658572845b54a41164a0793be0c5c4fa422d8b62200451085b32a3e18d45038345257e54cc1169434aa6718d4510951f1002261ca98c64b131e489c4b749878b86261a116c589045950d61889434a2ff0d142d992bd296e1a940b9817b292a45fca914a078c96281aa94c7ed0fd254c4a9442e986320ba2a98c6c3144216cc31a86a52a62200451085b32a3e18d4a9985c304ce52ac956926103720a740e48507066614f40d385fb190216749fe8250aa67192c1888952aa632004188864b0c6a2884a8f85b30806254c956c267255a5482a94c64b148d43062188ed4932b26543258a470c96289432589df21821304a948a2109e2192c31a92691461430686090e98c9628f2860c99d0c962884a8f861510164dbc18985b313ea2f061d38ae182ae43024cec64b142d265657086350c96547c30a880b062612fc5e0899526de27d24cac7db132a2674a96896e9783192ca8f8615097a202c18984bf26de2f02570c64b2a3e43a457052c78b864b1a874c5c3033e176442a8853258d2f9e8ee90d697832f9c5e08b330faa2be2860c30921d12b86a8f861510160c4c25e84bf0c962b845128a31147a435c0a787930dea066c5c8c10f13bd2b865c58b9b172210740a784990f261bd48608ae0aa5b198c44c5523883a0d1421c55218b8644f42ff4c87990e403aa8fd51f0d665482a8fc64b2a3e285a934c41b08ce49a2a8fd5232a3e54a6325852913e9548e51085b30c6a548ca94864b14b2) (ReplayFast.packedGroup 6 0x465653d9194a26716842c7913294f70c341838a7aa57b13e427d821725794afe6208d31077234e295ec3990ae5324e2d9951c98ab324c62a818b19613a7674e8c74a55b0e7c4ce52a3840e079a93cc06f00da2672937c5970b1e17fa22cc39d0bf50d561e6835486e313ec27e845906e13386670850319fd21c61868870935b26c42a089aca4c31354667428fa4c215044f8828f135949864d88b47051f0c341474bdb97b615045f05239a7be331a91bc17718fa5154648521382e23522900c6930ad9420e35b9082a3bf1adc5f0443f9a7234fc2678ccf019204c435281c30fba10fca2c51cb87ba12da8decc7b086234428bfc4f909f601bc0368570a2bf13ec27e9496985713ec8af85490a7e30aa8afc4f909f651946125139841a074238dc1bd135d0a3e13a8645043a06f48d3871b051d44d667985031aad44562cf84f90b1e13f41ca83df06b14426349839f238543ce9ea8a58a1d30e7c2b850c985120a2c80a50a9873610525e6cbcd148d428e1ce899ca1072b0c07e8be0a0d741ac26b84d5215541ce35c86bb14b141ae7fd84d11fed2af65618ab70a822af2805c5950b3a17ea7f7c1bf29d64a8a7eac6b1185b1acc52c4c1b983630b45234bcd97422f323dbc4f30ba61eda374c39b1902124a0bec6e902f93e5e345845491bb2e8446e4f458ade16643e34eed8ad215ac03b4ed78f8e27c2753c06100ba122a738c5db0cd6532a604c3e71c41300619086ae97ef1554a664bdd841244a25e1d1470d3a06fc319842726ba008a5dec0a30152170ca1d40ff808603fa5d7c31b13bd2eaea1584ac974741ec6f5817b1dcd0c161828097240243225c9c139256d2dce8418edf086242325a6c3a509352cf6109826e967316ec18886a4966b0c549374b2b85e20cba58ec1751bbd2bce05891d524f12b4e35a8a46932b26543f64a21871e0dc24d3c2750c82235a3a9c65f0ea50c0618081512471267627d84f90ae5261e3ef88012565182618385bb043a1ccc3f081510d4a182417548ef8b6a18f435248bb8cb61aa23e5c53b0a6a0cf415647b3842e0b7a3d8c1bf238a44a410482a48f3f08440e8479b84fe089417e478b9cfa062c70147719cb2062c79d47538ba644e23a8c6470e9b03f414a46fb82124f9c96b46758bb24bc2328c5b90c0d162e07e8ea28aef526c13c88bb293e477a14ec07f0045095634e94be848b174c1af84f30b161ecc89f875326ca1f1a116c1bf006200bc15441c5837e09e4a7581c4837f08b414e86b9174215dc0df82550489192e25e8b30848b091414e822d03c60afe25e89ea837f0a74116857703c61adc51081bf021e2ce44ce87770ee61dec3b888010f161da439187cb21ae0d3c07c864b057e095458c464b858619e4a1c82a2857f1854122880b0626176411681bf0caa0a742358a210c6a0afc33f81d90a7a15049b58535169915de11686b7048a18544ee936f048a12f44ea822d0d6e27740df829d0f3e2e8c14e449f844243ca0dfc29d048a08b430a81bf0d7212fc5d041bf8d6e28bc4e981e326de27a2000c1f904b21c4437d86cf000206fa212c1ad25de46f21d6c03911490ce62ec915e853b08b435c829c85430c2446b429d853a287a14fc5c9295d0a765058245097a28741d38245097e0954116863513ce286c4e881570caa107c24f41c5838a526a12ac529048b269c5138635045a288412a8345048a43ec3d1876f16521d4435c8ba10cea0a7c4d38b93097645fc5ce42558cea08b435b8245134e193432583ad06722e041848311168a26bc2e48221245e526c586825504a610941264255934e08b435b86b91742091451081b9053a0a848a292130f361dc412a8c0d21ae2eba212c26104860c8415192ff00e605042bb90af0cf641ca19cc675045a1ae45d0864d0c96187459e85c106720b8421286511e864e4404082fa8ca3100c2e094a10c0216742cd85d705f60f641b3839929ad109620182672a42512404e809f0c02166c2eb805106990eb63d88b3d0cea08b435c8ba10c9a170420182e125d20ce421283ad2112398484283e70e99109611686b9174228842d982450c6a11fc1a18bdd0a090ce611686b91742100c33a89a71442193431a861b0ca2109423f83392922099c30043398b820b84201842525d60ce423f47b1845a1adc4d38a210b6618d435287dd0eea1ae45d08b0d04aa30345f38bae8f4f078c18389708ceb19d44d38a090c6a08b45108345048a43ec3d1876f16521ae45d087a7134e12ec51947a7896e19d611686b917421adc51085b3134e18d42578675181a2ebc5f383090b022d1233ac22d0d722e8425789a70e9a19d451f474d934e286233ac635045a269c51085b30d722e8420190d70f1e1e4440087e1255a476c4aa4651880616cc3288b35163a2f9c86b83110f1e260c40092ac8ca30c2451f8be714310eb6326838d0806170430e941f0ca219d4a508c010b4e0eb488f82fb02be0c8407394a48ceb16742eb91e905f64524a3883668ca35124133949b0bae18048a4949684ab12ec96182548a5f0c4c46b4495829a0baa23fc5c1080610ee1d584af07b110ce11f939086d302448f442558d6e2fea122ce710ca214f44d3822d1442193431a8615048a09542eb87a7299614cc569835d071a10cc47786b90cea19e433b8bcd06d2069c16992c7222a10ec5de847f20d6)) (q (ReplayFast.packedGroup 6 0x1dc0e88141054a2f3c535428f8c3213ec58584f9160e076c31784ff161e1504147879904ce09ac4b881d1061a0a945354799961e1adc586471b8c4213e427d861922121a42148c291199919fe64a819118ad021601784ff09fa021407380228b9b16bc2d98c22856b055c92e422d84ee087446b41358b9a08b40ed862f0c320ad464f8135157e0a9a09ac13513910ad609a81db1a36188431784f909f613fc30c82b319f607a4877820b054a35243488abc826b13ec27f813503da33ea09ac1db1a360a1427c84ff0566327c15a811500e204d40e9940a856b0a140ed8d1b09f213ec27f84fd01ca502c9e981d31a9201d428f836f1a6908b615a885b045a0c243d089f6885b3264657851f194908b630c81db0c5e0a9411685a1039210b45fc82fb061227da216c1db0c421864133826514b61aec35b8a4914ba318c3494291a7823322147cd1b1a9219ec4d6839f1a7d076e0ed82911a920a3c2168327246e337a216c1db052235242c7828f08ca0b0c2cb85a109f213ec2fd8d190e360b541688c1b085a09340dc87a71846296431e91450f321f345868c270cfd1e9e27093b0885b13e427f81d119ea08bc21689ae8e37076c1488d191a92163c2d089aa85231c6c147814703b6165c317858f0c321e9c1098a8105aa53ac14885f904da0e6c42d80769503084c147814705be296c2c7828f03b6165c2fc826d00b20e6c42d90e08f4f1c6c2c781db0b2e17ec52d471b8bbe13e427d8a5714b614fc528442d8d6e26c2147c28f14b61c6c0ed86190c421a3c1478291085a306c0ed85a10c5e163c6a482f510b60c8468c87a713574f9467a824d045e25523d3c62f0b420bd419082fb0b2e167c2c7861905a653ac16887a119d2101412880d9295510b630c862103b61a3c14782910b4218bc21693b08e37076c30c86210d1e0a3c1488d6b17ae342438d8d59279a01cc03a8377072a0b7c6b382850f4e33d40148d4913064ec41938cdf0262032418883ac93072c3452c8aff17bd1e9e14881db27f632446a4921302ee05ec6628cdf189e35b403f94668e37076c30c86210d1e0a3c1488d6b0e364fec648843123be2f7a38dc1db0c321884347828f052235ac2d0858f0e3604fc3d3824d064e4bfc63e8cde914b278418a89f68f4f186431081db0d1e0a3c1488d4906221e9a147c6190c42076c34782c30b2e168431784f90b1e13fc27e85f90bf6095c135832104ce037c17a81d1130629249b5840906b230ac155828f1ab21c6c6b5428f89f213ec4528abd051e2e7a4c1c4ff09f2076c2c785970bf609ac13381d10c5e168419082f5064e18642fc86210d1e260c5db89ab114a324c11a8c61173e46541698a8113062edc281923909aa3552649d2611a7d318661b84d518952ede5db8d6a9857216c88c4c2998c2356a612cc2519a90a4661584f909f629641488c288713324c1c583891ac5324e9588d6a98ef13e427e93c498c3359c28f8d02984b332428f8cde97b70e141c58d5497af13ec27f9392973f2f5c6124b659aa2140c6774ad199e210c463b4a7b9886312c2188c30914b13e427d8bdb17a91e862d0862f09f213fc30c92e105f51c6e6a4862f0c320aac5b28c9108622a7234cd3d118e916b691c8cde8883190c649443fa37a34520edc1db18c20b549e984f909f611048fa839d276e45fc10b93a5229a1a6434685a10b1e093421f91951a1a34e467385e718461c6c560443f8b1e167c2d0862f05ea0bec1918f1b09de515c8e541db88824edc8bf8217274a453463082d527a6501427c84fb23ea481c1ce83770d321a3433984ff03d214f42d0862f06420c9c17a87a103b633ec15ac30f1391076e31785a105ea13e427d803903b62c1c5858a6b15a216b431e82750606339c69a81f1087d076e27c84fb114a308455b81db0b5e190415a48a58c7a16b42e681db0569173627d8a56856b00e431785a105ea173433082b50a42356c6ae8cef19aa34d43d28131019229ec361860711490ad631785a105ea0ad44d4c9f70606272215ac0391a5a0ad421f47a189f213ec614893918462c345608b43168a191418185b319f634d40ed843e8883318434684fb09fe085c0f4853d0b1e1e8422082dd04da4ce2220c6210c5a13e427d803f0086225c498893508c62344482835f1a02357465284410c7a2e7a3d0c85b18c215a434c85970b1e17fc205885921c11a66630868d09f6085c27c87a105aa0b749e98a49257a0e748fa84f914a2216442d869900ee03744c147a198c214f416185a109f2163c16a832127a609349b28c1516022abc4d482730c8a1e829b2cc6105aa4f4c19182dd0d1a13ec27c93c713060e748fa8a5110b21a62937c2170c4213e427d861923ea25f493752bd98c20b549e9868d0b4218bc2c793c7064e0bd412691951a7e134469c498399e2135466346999392216c0de93730d3225523d3c9b113061e9c4cb4c6189f613e42b68217214615cc1cf839306ee177c95e84ff03d2165c2d0862f0b1e51242ff879f064e0c849e382f518c24afe188830913053186a028ccf1a7e34e46738cfb1a6a04c4064803903e2015c67e876507ce0ff4630930d257d4d1e95994fd268d4d7606b92f1800e02828c9c43123254bbe1cf89ac9d3b3a74975c17502d631ca972c217214526b610a899c935713e427d89ad13554b0e27c84ff2271) (q (ReplayFast.packedGroup 6 0x5bc6204bb7986205cc63f4b0b89f20e324bec00312fa4f34037807328591d16316862108c6357c3a28d689503000c27d912500062a042a1800309f213f45dd84f909fa52445858bb700ea4f325dbccc10c5a167c256814f1ada13ec27f8b970a3e2ea60f48d06974b000c5cfc4f909fa2eea585c4f909fa2c2c1ac835507a63592586c69314d12c2e27d912507ce2a0651083d31abd29a62cb84f90b1e13ec2b689ad0bfd288627c84fd06b10d5627c84fd072a0d524bed1152799224609b92b6822300fc07681108a87000c2a1887b872a4f32438c0dd1a39150e438800309f221ec1c688910a86235e3cb93cc8a87165c01a84f90b1e13f426f84e3279a0d64a48806106ee44541da85f9022203b46388caf194a329c6548027025a17841f380bf0a8522462cb86210c5a13e42c784fd021a4f341ac9491260a01bc0398377076a118ca1685f91abe35948d68035017e0f9c4488c8d1ad6009c09085e10a852246086874490f7000c982887a911713e427e949090f7000c383c7072799150e27c84fb174a2ea42a18ca08e0f0e6466f8cd919ae18842cb858f0c321c1a438c003010b039c04247459ada32ac33b844317e91c3e55f8462810b4f3403981048007355c001808509be334a383c68f0bf21c1633b85e114b11c0e310862d0dc700fc021846283cf00f4905408f8736122a001c003190a0214669813d03ce1b8c2528cb903560354067808f18ca0644651470181aa06aa371c003190a021466981e70b3e03aa042c003190a2afc042437f879e12e21b8cba1143d02166518003190a06140c58cb9010a3192165c39b28250a7627c84fb18210a3ea5d80a083bb049415981dd059a1c1439341e78966355a0f0c3cf252d021601e808481cb13ec27e8a20811f04f4017803f01ca023c06781aa81f311d44d08478800721ec07c81e11a22000c69086210b2e163c30c828f1aad03e63808c4301aa000c69080f90c4218bc27c84ff0c3249340d581e7026e051467f82a71946355434981d3056619ec165428f89d613a46a98d550d2617fc2f3867b14b107860018d21025613ec27f887b03c24ea467f411189fe13f4016829c8007000c0888cd28007000c06e84e523dd0446088800302ea310c81e8d56822332e40b88d308007000c37c802717ae33fc01c828f111634440f9837119a604a46a985e7022247821b8c88b1a220c8c2cb85a11aa618bc2c785ff1a620bd42f3830913e50a3e6a984f909fe032c05f80c51a2231946218c0511ae34c4675822b272d04461bb870e80072f5c67f837119460484383802700720dfc36581110006354a088c0cb01920a3c688400386e20dfc6518cff0e061d14088839b071e0e746aa8d511ab2110c993851f00060d92088ccff06e2328c0908707004e00e4371837f0d961884317862709f618640888d5527ae0cfc6a88871261d044667f837119460484383802700721b8c1bf86cb028e044421e84e1091504460718121022221c615d8d4d06422244688437f89f613f41bb870f10e222546ac837f06de354244ac2170d1a428a438c3770c4218bc31384fb0c3235541be93d710e11c3e27c84fb0e1e354a448c0c70646334a387c38728063554346943c86e333fc387888b1a2207cc1b88d530196179c12e437199fe222c68881f302721c3c27c84fb239e0dc46328d59017a0e749f8825c86e30dc4381874509fa4bdc6a8851f264e000ca43488b864e21ee66981771a611c1e27c84ff03e207cc6758d11180a310c380c17b1a610a3e1938cd283c32a0444a82c30c42186414781e10e021a444458d590b2e13e42c784fb11222c24582851f0f3235442fc838f23050b2e67582c30c5e1864165470199d60b0c310862f0c32051409e869505973214154828b14d1078610a86210c320784039806500ba25f44ce41e189f213ec0f091c315fe17dc01e80431aa6319443d8d5083c30b0c165828f19d606b4a0280db03ea188427c84fb0c3201a41ce8393073e354c6a88d550d2613442b685df0e02310c0f080bf283231920f0c0390d9a070c67e870703c11c0601c932516161c040e18cfd03c30d7c0f04aff842a036c27c858f09f6267499c91c28597085406d862109f2163c27d861906ee26748e186930bee05146a9837b1aa2010c99c428f81b607d416181d90072165c27c84ff00624b0c1068c05282a26ac6218285027a00941658727051e2bfc87e8b0b224e0ddc13383e29617031405c8d5318ca00f44974aff804a07d416180390c4218646ac86910a3e222c6a8807706ee0e3c8b380c51aa50a3e161828f09f62c2255ec07d016e02c21b8c37717b60dfc1b88d5095030abc1928d4c935718bc30c82a72829225644a8673135a0e7c33d8d54911713ec0308043111626b46a8851f1ab1235e03e9390912b19e46ac4871867e35420eec1f5056607723e6c0bb018e31723d3c20b21451e662a0853f14b119fe33f8185030e314a147c2670e35076e15d8c9c826b04d414781db0f311e8635d8b0083b7188430c81db0d221a4c1cf889709f22c1c2d0862f0b1e13ec19981450f4e1e842b847a78b2e163c2ff80dd26711e6614784f9026a2c1c0ed85970b4218bc2c786190f3217ec2ff90a30f43084412682a512e221c4535428f826a225444b81db0c4218bc27c84ff0c320a3c34886930e3608542b4826704da) (ReplayFast.packedGroup 6 0x2b4423a928d06ca35aa2d6c62f0c320aa427c84fb15c62b945308355277d11d6001843113424fcc5784095809e012c04780c3018a015c66b8d13064e34946b186210c32304434981350cf62b4a027c08f0186031402b804f19ae344c19386210c3211d41c8808f018a013c0618d13017231a49518d03007a015c66b8145194e165c27c858f1a4a0acc57f8d67012a1a442fc86790f322c1223ac08f017203140278c69007a015c66b81450186344c1938475073e2bfa23ac08f0186031468992a31852025604780c50186344c9518d03194e000c1a1859f0b1e0f7427d8d250566025456a43658a062c0a027c04b016e347402740e180060d0c2818ce127660acc64b404f8736023c06180b900ae02dc001834309f213ec62b8ccb007a07a404292a3199230940279185006216b4491404f99be325431084fb0c32333434882b30cf22c22025c08f00961384062805709c6335a025c6210b2e18b42c784fb09fa012c23184bf026a07a41b7915f240e30aa025c08f00ae0384382804f06ca012c2728c9486cb139466c404f80060d0c2cf858f09ba0f82025c4cf0186015c025804f000613e427d84e51996335404292a3066a110c612836516c62fb43a183450efa11d2382c08f018a015c66b84df1ac9038627d84fd06e9023e619808f00ae30dc05b84e5189202fc61791d501c230d2269c38f27ad023e0478c4700ae30dc27d84fd0f2e0dba070c0b7032202cc617408f89a6015c61b808f1892032c61e92a318761c1407084df18991c166188c3300060d0c3178619028605144d58c3f14f630e4154828b2819038602b8c37016e06aa047c08f185e134c0698bb71869023e2698c3300ae30dc05f80bd189230f404780e10e0a3132070c085189e30c4310862f0c3201cc0a1814527ae26ac61f82a90d2a312c0708c388e0b015c61b80b72859023e05f8c4900ae30dc272843d0886312c0a2808e89a7015c61b80b7189a0e2609e942c869704f41a540578182015c05d8c2f239e4ffa02bc057157a2dfa02bc4ff00ae13ec9d480bb157a0e2463581e918ce000c02b808518de13fc27c8c0518b2140c31084fb0c32316c28f84d30d1e307a269c0850cee31ba1fbc67d183d0e2605d8abd03d2319c0018057010a31bc27f84f9180a3164281802d016e13ec1cd933718a64a8c62d851f124a461462f82b316050d56001834316ca147c67041e989f613f435f4085873a2fe202bc7cd25d2327a001c003260a000c27c84fd2922015a03ec6210c322c3202bc0030e0a13e427e8bbb00ae02140fb807d03d20d545eb8c7902ea30ea03ec05703d24fec5eb886880af07a4001870506aa13e427e805700fa2eec09f8c4b25fe05ac65f407d80ae000c38284f909fa32341ac83d31712312a02bc0030e0a31dc1aa819f278e000c27c84fd0e0e000c3828c7706aa01f4382800318ee0e240f4808516160fdc269835502620b0c5cf8ba510f6240c02b876502d6310c644949f1975310e63b8c43027e520c65e4c43991631cc1fe83e70bca31448eb8c7a9207134c1aa8131058621ec02b876512052e7e382800318ee0e240f480851616134c1aa813109f213f401380570eca2e245dd8903800631dca418c4887ef134c1aa81310586000c63b84f909fa4f341ac807307a64ffc43d80570eca0fdc624816b02ea32f243dc027005200946528c3089a72f5c649407d816e2dfc9ff807d0f9d02162698085189d134e0018b9f0e0907a6001870509f213f40f4887b09a62eec62744d380061c140f4887b0c42186434a8355188631dc1c484f909fa0d641c683b507a6311c6258c49187e00ec33e84d30192240c55f8c31004e33aa481cc470076312c310862d08c630cc2218903038507a62d084f90b1e13ec27f81ef03d2080c0fe81f719ca33e488781d083d307bc27d84ff1a5607d40f48d0890f721ec042c355000605d40b58c91010a331243dc87b06aa310c001870518ee0e245c483550182009400184f902d60e3463b84f909fa4f341ac8073076a32f4675803b27b22afc6444ceb80ae1d94a414cbd99164bfc65e4b8982ea0d5243dc35500061c1463b887b02ea2e22585cb0b000521ee1aa80030e0a31dc9e6807325fe05ac9f54705800621ec3824cd38cf6291a65cc2172299329661c93fb187d15266608169191d151627c84fb0a9215144924ca3998205b46a2488b980a0a92382c7051116000a64fc0c7018230f264ec131024632a2649c03b00723402642cbdb1abd310e0988bc5825e349a5bfc0c916fd2aee5e3854117892ae66b594071ac1076e67c81db1a3d2ac627c84ff249a074a46bc4fb15622aec3cc854915711c1e1da835886ab0d5400188d710f61c1a510c2172231235e00188d70006310c26f8a20985717e47ea4a21a60a13e427e8a21292230aa510c0cf2832288263fc5e1276128862c7859f14411c162c785970bf246b46b28d6d0e0a35a263ecfd502692aee27d8abb156131c619186ae98cb1344523429d853a291a630c1370355310e43d8002985731bc2c785970bf246b4635870518d1309e33b8a58982318842cb83250d5d2fe627c84fb0bee470a5fac4bf035528861ef8a2097b735a42218caa8873106c21c497d8bbe15c22a1c5ff0ad90d56001854312fa2a041aa8707a60a1c1a540ccb1186e05cc667497d950225f25dbcbb702e2)))) (q (q (ReplayFast.packedGroup 6 0x74a033c00900ee461410a869080cb16fc2af911280c7002401f87fe80b342646f583b9212100ce31f91dd28b500c62e085d7080200b62ab85f8801752241974009903e00cc004863d1336002c01680310d6e1fd43da884e8017002c429403380b2208a004c059104600240f280310066216442186f7247e207c2c685ab0b7e1fd44458277109e0c1c35b885310624e1431f852e80b32044004402f9b4600366cb818b1ae1002e34a80098232018c116881f11ca0194004811500c6002c25f8069001a0dbc017805900ce20ac4138849106a146c1af810f108615c47ad406380b2213a017c82b00c601a402c83b508222394016800d0062019c42783f1005e09bc3fa86bb107a12fc005836d106a21241af8def203608c4827402f80c601a402c83b50822213c1f8802f053a1adc429429d853a210c1a28830805f206c017803100664064775828d20fd1df62d383dc845b1aec41e400b80160034034881325f101660f2802d006200cc3da8119098601642c6822d10ea1fdc43793630c7a21744cd885e845b01642c6802d00621ed43be81e5045a0c343fe9363102d1df640f802d00621ed43fa80330986210c0188067001644a40de864104e6019400481150f7a0b0c406411990a6206c033806511ca0b7c03488dd097e123c187877d058e04623bec02f10fa22043be9502823300240328119005e3b2479d80fd10fa043c46948dd8d722372472c1e510b122c645884d109aa3aa2458cef309ae3aaa456c17502d2369a453c6452549222e10e87f490cf2dbc3a590d6902712fc1b64497851a0a2c6ec41e58d6607921a7c0fd069d07960f2883088ff175c5fb41e5903e213c24b86b10d6a0792116c02f006222b447241e58c7e00cc429883d0986016423f88430b56170c41383450fea1c14116881b03ca208a408c02f0062201e0df90ce892f204c03280630066019c03486b1092e244443389150986016448485c10b8622c43628806892f204c24b82731035125e409881b083a1ac432e863f092e4a04429888b10220a7449484f10b661b62445d28100b2170c3fa44978cba125a409c63f0d2a204c2dd822d037e00bc01890cf0d62229a409c6b1005a00c452c87b5102521ee139842c90c318fc2dc91dd19a11f362ca83dc8efb03f442e451b8c92146a3b2c1bf0e870b543484707883a104a28dc0310066171428d442f8c8e197413986d3085e0a5214ec03100660a72116c317060e08b2382d28110c242f234ac02f006222b233ec6670aaa1a3a2d6c67b0cf242ba24cc03723b111d63588ad2885b13c45fe43f79d56370c0b78f74871316e48f343659f860a347e943639ede38fc78c4355a74212621a5cead29a23dda1a4cff129823ab214ec64924790a466c38ea302d63a3a0f3c12f1d9d076e13a86470b720c0c36482e681cb140c1b18348811f022405a407d940a06fca28404f847e48b2025c057009e3254025807d011e314c01e945f261a039464d80cb194e0f3c65540e58c4213e427d8619042a0c9c13386fd2401023e02780bf017a329c0428c9a80fb01f402b804f192a012c0478ca7017e032c6298c9b261a32bc3108619064e099c34880e1a0e60a72047c07d00960dfc655804f811e013c272804b009e076c94b83cf261a0254025804f03b64a5c1e780b70142005c070808f09f213fc602808525463474269932901ca0d9423a8d2883b7023c05b8d1d03b60384027808f0096188431784f909fe186426980e51ad2357c5ed81e7180a021415286951ada4fbc2d68bb483cf023c07080b70b1e1684126862f0c3254141538ab083b7013c1bf804a81c3023c02784e5016e47ba04acd17017a31b203ec04f09ca023a027c08f009602dc04a80e100fa076c00183430c5a1684317858f009e517c07b91ef064610ec17a816081c3000c1a1859f0b1e0f64a2f8d65017e31b203ec08f09be023c05b81ab01c2023c05b85970b1e01cc038814503ce01f42fc826e83cf05140398c1104ce1c6c03e813527aa30b2070c04b016e506407040958096023c04a81e7016e005c2c7859f00060d0c051838907b1079e09e862f09f213fc30c804f020e222c0704095811e012c04a804f03b70c9c070d41118ba02fc6894095a7f6023c02580b70b42005c19387c8811f012c02b809500ae012c04780e1002e14b466d40e180ae32c4025804f0cfd023e02b808f19ae012c81e8cda811f012c02b808e812b335c047c0bf157a315a027c02d09fe13f40f3404b811e012c02780c300ae332c05b9505018602e462e80b718f605bc8ea8cb2809f025402784d301ca023c05c8057016e000c1a184f909f6021407092a3064e325462b8cd919be309466a844317da48e48ea93fb1d39038604a8085009e134c072804b00ae02dc95180e103b6188430c8695052233320edd2a30c42021430c869509a603940ed93d509f213ec5828b0915e20d5455c429189f6336466f8c250cfa2c220edc34b135503869518621010a186434a84d301ca0a440ed80e125864f54523826720e5038631086190d2a13e427d8475195232bc21680e107ed11d631086190d2a1c1423a41dba5460c940ed470580060d0c27c82b31a02342467084430cfa2fba269c6210c5a134c23145ad800613e45688431134232449f9850317dd11d669382b31a090d9600186190c421a5427c84fb0b5a) (ReplayFast.packedGroup 6 0x5c1414a9f84e62b2a4cbc041041601da376c6ed0f2512560d2814d27da1252481c1d726a60b6c34b4165a4320592464c76f155521b648188c8908f211c97e8dbe908f21b40bb8846924f29141f88a10921f190c283490785aa4d14151807d251d23fe3338570846b08d447cc503129d23d6037807504dd238e47185e70bc63ef2471cf8d0bc23e42464d0110462378211dca9d132e08ec5924653863626ca18bca490ca60c5c4eb48c793ee0c6c4e548a180360084114474d8e9a135426b90968e9b3fa42688fe68e2f17543548a9f0ede197457646d38da61c5c3a6488d958a09cc536488794e609cc564487984e625aa439d00f20b20a2c76a486d963a3b52432c27b03a1218e0d481a710c62d8c24284ed0c05218e0d481a715e22d8c204937490af102c20487d925da1a5a428c06d225121360e882d129c5211e75281791b11210603992468553084410b82a8838f087c0e3433b87320cec1ab483d8426083c1254839853a09ec8944833879a0d4a417c0d90482024ea1d809281f3049c1be844301f120a62f380cb07f9207627c86490c651fb63ff922123211fae19587a3841a0a723c1c6670aa21924348476f8ba243123b6c9a70bfd1d9e1ce84168ec316fc2ff43a987520d023a0c0a70152005c95a454d863a4542290c31d25164d8a284c66908fa46a223dc6650d2510de03f815c86e719243474293821e455486f404781ae09ba022c8510a120114023847b10ae211c01580030d36199442086490d1e1a44232848508fa0b541b98293106620bc32f84f30056000c013863f083610dc3b687670f521b4c13886330a4221e413988628a430094015802706be1f1c7748d8d244a17841e68eee88f7215c42384bf105212f429e883307d620e2149d12128f1011e4238857008e14f4149855f097e232442388ff07d612f44874293918e12fc25e88f907d6241a023c665108e011c49388e3097e12f49b788f9120e2284443865f109d011e33286490d1e1a4424382db109a130c2df85d9107a17e2022c82910a2142442380450526221c91387eb11c6196431f80470ba2196401480270e3244fc290853d0d2e0b0c16a8b7f10d90a4e443865909e60d7c47c929b097621b4483864104e6238c024c41d23fe435a023c02b004e119423e88f9083644bc90d8436808b21443598847052614242678045244e2072022c35f0ba2196402480470fda1fac3d487750a4215343b08783008a043c40e4045808a0124226844b083611ea149c8330c9211f4334929b0d2646a416186b30052009c44688730c8209cc1498717216a489a284c851105e16cc31e85090f461dbc3a087dd0056009c43284bb087220ca432cb6f0056009c3528439061e23d494d886496ff09cc1494b6f883a53220e5c26700ca157c0e586010fa62c0c16e86968a1300a4015863d0a112d9685383b91be10026004926e8dd300243744b6380123bb2594c009178503fe00480fe959f002456746038012180a586c0092a312c2e00492c6880b00242024b0380123202373c0090dcd1d6e004875a95ff00248c2492f801224ba578c00926e52b96004936695c700249ad4ad5801246c2569c00923ed2b460048ce8959b00248d94abd801246d2559c009233d2ac600491a294f700246314a77801229da3e9c0090fa52986004914a9357002485848e78012239a4d3c0092305268600490b2925300248a749238012451a48ac00921f9008e004802280ef002403b49119baa414c1dc904c921318943494007837e0c941919307218e217c151862504f609f49478691028a08442b4855f0f3e170c484800702b92426004805b01aa52b499d46cd8e521b32481c233045e372a1d9c08d076523960f5924f04161a5a46ec4f10c8a09cc3e046298c5a188c314861b15e9234e004839b22ed077e0a281de81cb07f407241dd83ea077244cc2791fdd222e18189a6875b00a41d648818cb62f62406c641101921f631f8be6909f18fc44c46ff8cc6213a045c08b0dfd0a961f882a48f970fb463f463b8b361f2a212c63b165107c60f8842490eb190ca9143eb8ba60faa437c2790539217e0df92428dbf06fc36f42ab837e0aaa153c1bf054d193e0df864e90bb06fc9804859827e050434b48538f0e441a170c5c105c1213e20f9162909318fc85b4843837e50fa326c1bf25b9145e3268516907b10247a6483580564822418cab3000520ae004839f042a29da413c2431e850dc61b88a4690470c24922481f830e388240dc18f032e3c7240bc1f323da096230ac6150c36118a409c043007e1084408c66908c51ffe668935521f51bfe00482250dfd1ff60a094130ffa19a424547fd8282510ca0942a9837e0aa23fbc45724b504e609c81150236118499740318b8211fc6a084fb096234ec9b88031158e44349bc47f58ab234da3ecc00921c11bde0048acc8a8f07cc01b81270716151c8b541df8f2e1242002c039000a077a366c025018a1b3234ac07f094a057a2ccc5210b320fa22d5c0090c461a3c3608217245514be31b86410fb1146e84a8e6707ce426203ec14100f90a961d185cf07d108ee5ea928105fe087413a81bd0c8a16dc3ef87dd0fae1c2c38c90d304760a540b782ea82cf006c0b3429d837e0a92116c0bd018635ea092c127024a41c20f2c1bf04fa0aaa08cc07f291d01a612582510362)) (q (ReplayFast.packedGroup 6 0xcbc19680d715fd246e48d84db1b062c74a2f8bab1a3e028c00b9473103d2eae6c1891b09b62c742708485090e340c19985131afd246e25c84890cca1a6c262916d00fa177c86a8daf1b06332c48d945f014602a46b98bab0446020c1238d8b8d5a16a26c1c4e30fcd355e7a38e5f03223e8a681d3fd15665222680ce571e6e06447c74c738bce355a58ecd031a023f82033c0d700cd031663188e3030a2c742f380c4963b318c63985e3163931160b681691dc130ce8718362818303042f18c32908302cc62944918736138442084908eb345ec3ac8330985b31142f18c2c9aff362c6c14d199a2e179c6b24c679bda319c0c381851c31314e5d28d8d1a3235fc6294d8b8bce362a6d7c39b082d2c7658e88e29b47177c27d84f921d21f2a5d5c6af06c6166c09d8baa9b1b179c5d24d8b8bc2415a6c1d0530bc642b26bfc187030a179c70e4d198bce2fe25d2cba51a32061c0c28e109a3338e40c88f1297f33c7472181911ee52c760c28f6086972fe41a5491b9f763bd40b48ff6903f346458e881f123535ce2f3947a9a27064c731455d8aba01da3e5d3b10f96178c6894d679dea37d40b78fba98c73fe46314d61831a063c70a4d5b9e42065c7234d599bd205d47714d35a08a34d47e74d579baa41140b98f8e814b01fc052477d8b2a1df268ad3051aa1343613c950c9a07340c6f2816b1f4d340e0b68d029993343466448ad9a2a22b40b58d829aab3ea4770816f1bcd354e0b481751b5d35462c7859f07b135362c7859f07c1219643282a699c333847f14d39844e008a3e6c2f714c21f3417c486590ca0a8a69bcff7211205e46fa4d3582f23752698c4a50969248e317862d1245349e0b88f769a4b1d6c1534d2199760a3414490009a3701d468d4d1f80de01ac2474d1b80e2123a68ccb1d1e21322e6458ff697f3467474b816b1b250fd60a382de85230fd41488bf929ca3a1a68ac8ad1d1534466d481751d193436a4c8de702ea3b8261ac075263d30c674e8c3725d630c40b48c349a0705e46d94d019b8a05cc7bb4cbd996a336a61dcc3b031e32f267fc1751be133f62c785a104a533d611f82470b5133be2c785a104a133ae7fe8dfb02f2423a674c34d0145339676d81691f45338e7fe908f02ee3bf2670cfcb0bca3f7266bc59324c533562c694f8999733546658eac99ab528c0bc81771b25332ea0e8dc499933f8c757817b1b8d331634d80f52a0132fe0b78dc0997b05d46bd4cbba00640dc1458ec088e73cec82c82bb20410926124847287e70fcc523436586ca3a6c75082871d4532ce65d8cb31db60a2c8084cbb99660a241438eb699674024766828d20b932be01d8039006a393a654c027005600946c54ca7831a062c73141f1856607c261ec003049630f46868d19046a338a64fce49193e3c8a652c3912399327e0cb8fec9937114c29d4c97992e41947a782b32059325e64b8f3d055e3cb264bc2b10576408a5fbc2b1057640921b1cbf706c52f2e2ca8bca924703dc49148c189fa2302649c1931ed9322e7e785e51ff931fe01b8c7e98cf38bc0c58f0897df387440d8f4e818f031c633436386c62fbc71281971dfd316663380cb18b13226010836c990308bc4a74c7f807200d47074c7b98f23c941468f3a86cb0d94144828b1f8931e6144828b1e4d31de01a8e208fa3107c3e84c739f9a3e340c28f3498df31bc7c581971e0131be0ca81911e6531766378c5c8717080c1c541e797ae079a637cc6f030e06146fe4c6f9cea06447004bf797de2fdc0c7818d1c1531ae0e482d1054503162f08f388183375c2f08dd2817702ec06280c098d331a472140c5818a02fc6b940c19b8202e472140bb8182032405d8d7898d3206c7f34c67a5b64b4472a4c639f9a17847e84c459d8e17847614c3b988a30ec6fe4c5f8d6e1aec5234aed95da1aa24c7c5df1faa1adc49e498993120fc44c74c5b83fe04ac62d41218252048262ecdff1d0e062c7394c5ba53e0962493c5df2712249c5004c59817a390a62bc5751ce201da629ce3318a3062c7864c498462253a47cc23111f1048609681211e3d311e09181311d0531160c5818f1cfd310e0c68e22987f062c0c78f5487170e2ca0b4c3b831a381261cc45f023930ce2f38df6985f177c60d4c2d8bce3bda615c327053a3014121801928ed1fae16887ea9853163c2cf83dc984b370c0b98f7496a30a2414690068a5707ec29542938cb60a4a3dfc31b13990fd614881790f7d0fce52c83f507e62d4260fc66f08c52ff671e8f6d03223c5a5fcc17102e635fa148cc4505212fde7838f6f031638b25f7cbef032a06240c98e0c97df0d8c0c381851c2d2d961f68b65213d2fb62e9934890af107c8f895088fa7215c204840b0fa61f64135833097cf191c95d4bdb8286037437b45c789f2171c2d44bd98362073a5ebc12d026204cc7504bc381b20e54a37441181be17dc1ce8410977747141058838976f27741638a58976b01c499f4ba59c4e3da40c58f00973f3a04754818b1c0d2e2680b906905163b9a5bfc41b0cc64a123e0c35f0f821dcc8974b6f9d223dbc0ba8dac848b1b741224b259fd63b9c0b48fb2850700641414b1d821a246c0c2818b1c6d2bb632e86590cb62bb2578cfb909ae3dd243cc27510f12a7e13a8a9e959305bc0b58ea4958b05340a78b2c955705340d283048507) (q (ReplayFast.packedGroup 6 0x135477647158d6a1ae44d84563990e403c6248dde84b71c5412d45618ac6158403b4da79dd23fa47748f75032a39126b8ce351f62065c78746db8bea17bc36d40b99ae202f405c8da69ae3389c0618d709def063c0ca8f76843f3354a34821e932f0e644cb487f90fe043c46a4ef38d121a0c3194eef89a23c72776c4d11ee538560c381851c293ba67748fb1030e3992775c4d71f713ba60c4818f1c693b8626a8cda9d9b08848bc4ec78bae3b0e02886009d7f0b545ff4df7863e53fa443cdf7110d3ae60bc8da092c70c3c188896292f70c44184897a9c331e741994d5b9c32356ca744eb786120c3c53a4eb18d2e1a4c32493509d5b4f9c6654aad955e1acc5564ea79d4e0c348cd4ea794ea0c1c4b14e9d8486348274dc2491d07036494b922d2621376e1698076843f099c2e187b504a220f410f81d292ff01cc035841492cb25944bf830b14f1373e06c92f496c301bc5b04d399a72296a6cfcddb1b3e0acc6e74e81a0be40a41598f48871704cc1c54e739ce611c42338a309ce728942378a1a9cdf4a3c31290c69cc7099c65d4e55872a0e3c1a04dd38b76374a729cffb1ec6062c737495986222562727c4d51ad12dee9cd807f16f539267908ff508863fea721c6b1148d37f616c8dfc9c7f2d8c3474e39880e100403b4e3380e64e2a39fc5690e7d38c684684d51fc138b698885fe9bd73b9c7d9816f1bd534e618c89f281ef03dc3cd8d3905f938a635c86b517c138962cb858f14d217e2711c5d9288d38760ca81971e21386e7818e2903163daa70cce19031a062c7334e199ea6063c7104e1782824f8a708c39f07361802703c5c11c0d09a601f803d10060d8a131c26304d201da707c5930b3617fa706c5c10bfd382e1e185fe9c0f47a42ff4dfd85ae01da6fdd2af17bd37de13b827514c537c68ed918d129d21ae43580fd18b9374e2d9894e951f00645474aab86262aaa637c31328111cfe2af873f16c5231e18a88c68b4731bc6e945918b22168c1ee4b55948e2e845aa4def9bde38c40c58f0a9bdf061c0c28e1a801b05a40064ded81aa3472291c523148d37a607692cc84f7493c13d41e78252079a295c12b0a55344606a8d109bcf04f43804c478252311a419c3951065205e01c88168a8f00a42a34745a35a1d12000c029000116662e985989baf19048cb4dd39ca638440c98e268f431acc3d04c9f8632231a621cc9f187e310a6e5d0bf06cd371e35d8dc38d6629226dcc03b006a39aa6d5c6490ace1a426cdc0dd08292f3652386b11799363e2b393509a8f0ac41578f2e940f281c52e4cff99fe3bc2693cd471a4e3ab40b68e969a4f351c0bb8d269a8f3b7c7f081691f4d330e6a3816d198509ee8e281ed04f60a726c5c2ef063d34861068d209af73d0c6654d599dbe3b441438eb89aa7009c8734d2190ca075a68fce091af605bc71b41b5803206d43e44d1ba1a248b417c4d11a7c24ca265fc0e7259932ee16a833298772acc9c848ad9b5606146cd400d82ea0032420cd1102d605a46c247e7847e179c456423f847e3a4c6a98f72847f08fc6a9816b1b1d08fe65f8ea883bf077ca2a823e8eb7397c0c58f468eb3348465d45f197b216a2294c75b0555077e0ef8529047e17c468f83668be31f9c25e823f03be01fc0b0815f01e60c7491a44918b92442c0b041df8fce08fc25e914909c2124426d83db281e1f9c11f84bd09c2124426d83db0686000c1cb931902c217c4401852903be1a6c2e2848f0b52051c530831d1a3e346c2ef8331246a09ba248c491047e46ec3f341df89c6077a248c5df0a521f9c271831d0eb2136c248823f285247944204759a2f60e7c87a875890830c744208c3b23411f9e2448529847e1f9c25e8161047e356403f87e709b6138425e86650d3614a43458d8b1a2a51826dac5e10bce411a6c5c5290d1a362a294c23f0fce12f427084db1ab236d403f86651a2a1a6c294868728c114a633285290d2136d63f38d8b097a356411f869b0cca217c343807f2896057c9cd80f49b1708fc3f384e109b6356497a80d71afd35663f384e309b6332a420cc9f0bc231a23f3c8410fcd2eae13f80228fcf08fc3f3831d23722eac6d787e7063a43546da8665047e1a6c68a84371b16192407a4baba1aa36d497a823e8fcf3a9c6da87e70cca08fc26286af094a3564a428397175536d6262823f0fce36362528cca9b1701fc67494ad281d356686a92f4923735647f3423f923608fc27084db1b163634355869b1a2a01f26c6c23f1b16050426d84e109c6246c6c68db525d24e341ed4db5a6ae0d8a6c6c69b0cca4e142cb807c9b1708fc6c592e909b6138c92d881e9b1708fc2718290847f08fc420c5df21aa42a211fcd8d25d2496c3f3823f0e37314c1908362847f1f9c48d8daf1b1a122486a80530d36177c420871b04de172411f8d8b065936be1d584c49b1b122492d866521aa3a9c48d87e71b1a144c3ec839723d21abc19080c49b1b1f9c24486650d36177c420871b00fa0a42420c7e724b6435442048ad915a36e23e1c63f0f8534866908ebf050e3ac255ec6190c5e18b455e4c558cfe31526b9c16f02e2379262cce9902f636d2063c0c718b1314616a829c97f32fe46b9818718a135ce71981851c39344e6898f0d1c66065c7d74d139ae6344c70e4d73832a06447a74d039ca23e240c88f309757) (ReplayFast.packedGroup 6 0xcac926879701aa1ab468e8c61013a12d40518e1f0032020c04091290b8e074c949874703e1027619980d503560174264832b18c234743568797249a08ac749869b02c2027449184b31c3e36dc77b87c9260607c49dd8eea83e33b4c2ba851d18be494c5db81f09def09041e38eeb98be494c5db8f329da716b46bf8a589b6f058470f833301aa06ac02e809d1246172408f92e91a3a08ac34d8e2313320f344178db71cea34047698e971c6e3efc7bf8fb51f0e432405e8f249da7053c78e4e939bce4ef41994b899d2619ec5c44ed1802e04225eccbd92286075a6ecc1b522513616929847313b925966c28dd88ac734e44b285629d9f12d44ac8de49c8f3bdc7234e8d9b6a422c2f190409ccf3f545c04479870e462423c4a079d1a2f323b1c763062d151e8249031202e42747a98e67213602f42a347638d72281a12dc5e704b61d8a749cecf0cee3b4a6f9ce931e79366633b90629b03088491644739b3211cc7a082b3204d0fde6c083f682d7135c26a8df302d63baa4c1cfd513053b2e33486c108c5381ea5084030bae226c7034ebb92c61c541858ac29d430a2c4d94b898cf23bea587cb0f0d722c02557caaf0d722b0c5038b889137165444d4e8d8d723a3274fc4970e293a3635a8a5c9c0f18042e18e0700a2093a6d4c4d709aa05a47dc4d9581ae3a7a6c2cd8502e605ec7464d859b0a05c46d44c5998b205c40b98d949b3311cc15882af1e55365e6cc817902da365a6cccd9902e63bfa74fc04f29253a268b4907a8a73042c084806b0a712abe557831717112fde5fb8d471e7d024e06c80929b773a7c7448dba9d3f05b40bc8da89d2b39ec75d82bb1d953a4e750817729393a260b98f6a8efb01443be4db7836a4832623d3d30491048662381209877167c713432998760ca2672cce51b6d081610284629ceb3b7c83090c91e6537966f28f271f4d387e8308ed102e23e6a6d2d0ab1dea10c48504bc99dfa42bc21890a491bf2e845e448db948e2e8446d88df1e8d36469738f4a8243048470f81271ce936066c08d9102d63a526c0c17502d236c2672cce51b0205ac7444ce582ea05a46d24bd79d3e3da20f3ce9319c904be0f38bd7025d3d6e7ad8fde9d67009c0148eb292b30c3c4ac4eb59fbe3ad47d24eab870e462a097cfd7025604bc75544818906120403b4edd9fb23e740b48ed48abb156c2ae4de39f4a378c0b78edc9d473d84751812d1fbd3dce1c383812101393601c80351c993d8609881291db933966728fdc9eb753b47d24aaf948e1ac45574f55996a333a7a4cf4924693d3e02f805d05bd3ad60b58de29bc337847d1816b1fb93a86746816d1d412d465a88eb5050e3b2a76dcfa31db605bc6f04497892e08c49c34e9f82e23a7a6e0c1731b813d3685c82fa836b06bc0da4f2d9e5a417a7a4d0b928453aa610881ce9d3314942ee4e939d3205b40bb8e929d333dcc0b88ea8988b3a646224f47870e1b4279ecf931d9205a47e94f399c0605a47154f3580fe332a23cc38708f13cce5b989b8902f02f440b4f2d9dba0a2c809404f81ae013c1eb4f2782de3b7a77cc13d23c517c67608dd102de3e22034c5c900d117169a982110b8a17c26efc13d288932860b78ef897cf429c2218f5e88534f9c084842921952e9e11094ff21a21d748bc4ac38d6a2b0a4b3c31112cd0dee1bd8ca092b30c244ac4ac38d722b0a551c30f061226d24c8d093283e074a4b4c311061e25a24afcba715262d4c4c886c517190da6053950b015106063ee87e10ed61bac5f3818106860da2369c6370c822a8a122c35f04891276331849c8c270c3c188895e8af71f8432086070af6184a323c64706161b4a1efc4030b820f7a6e6cdcd1bbd3b5e3bf869692c30c4418789608e1b14f476b42398e1a08e2369c4f1037a1b4a386c70d077907c67a59061205607c480a4f2587060eb2591c1bf1bfa1a4a3fac63f0c6e2c8a3a9c6b11301112603b89a70fe90ae620d835f0cbe1f7c3ee87a90eea183c3e38753057214f48e884488dbb1b743c74447883609cc3238446977f06fc5df920f1976121c5594f23981a1adc6074a6f861e0c245374f1d861e0c245394857883e19541af91bf10ae1e3c3d486770f8d0a961af82a48db3040c42345858cc61b6224ec641061e1a9436c87d70b0a127278dc55f00ca2a6c34b41838772060a2ccc35f0b313c6620d93089e13199c324934c908321047844f138152028474183d7078e170404183d899ff33fc7fa4eaf8bae19c274cce9902da05c47574e999d3205dc7bc4c459f5231147f14ca5828232922a4c54919b53c36a008cce96771acc59d4b6f861216bc31f86a495932dbc5648dbf02d23622785ce2719e93c267508dbb02de3daa781d4db05213c0606b824325e13bb665d8a04836f089413f81b68b27164c2cd85f89dd306fc1538e878c4a1a42732c61b0c461a422b1c563207538d67ce8ed502de377a6eccdd91d9205bc7c94e278d3a164c2cd83ab29252f765ee8d429c3f311c0908eaa9c3b06c442e4e0184ce267a57ac1bf15e937267008ea49853000c1a18c289b0f2b942564a9b841e073a24bcd87092e3722238c1931cce3d4c0c88fb28327387471b81931c4111be237847108ce2a8a237ca9508de2a6a700ce01032a3a1a6b8cd711c3e3d440c88e649c3f064c0ca8e1e9893000c1a18d4c9363)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac5e640b381f61c2404e80b904ce0994a82841701664ba434e8c1b18aa0d8c3568f0a816703ec05c82652a0a105c5028267016630920b5cc25210e05ac4d884d11b8102ce07d95050e1202e40598363064241cc75b8a470cf611be3b88fd2882f4f9c07d43c39cd230fc7f640fb81f611bc05c80db18c20c9c192924d078645ec0f58d668787306c07dc09d08de02e406d8c61078603ec1938325249a1e5c1339489245a256420b85d91822440220bc0a10032073ca4485c10d3a1d640f083d31c4a36542eb85ed03d614645e684730ec61ae46438b0481f7162c05c846f064e0f0c4b280db1a3a3184192924d0f2e1e1c8bd80b31b3615d407d8c59082e178468947879836162e05c846f064e0f0c4b280db1a3a3184192924d04ce162c8bd895903d6378c239867b13bd162e05c826708de0f0c19289590ec638d224ac26718350f0e8dc846f0172036c6308495017211bc192907307863adc83d4495951e0c9c192924d04ce25640e7906120f6281c8bd81ed1a8e40547508ede88df02e404e83d708de1254693858b081a079c97484c109121e1c19088de8f0f37cc6328f5b20e63ada2c5c09d01720f5c2378c1b092b349c34e8267291207842e081e712b23c346ca85d9179a38a456184d70b1511be05c809d07ae3d0c133830a87af363414840b98f0e02e449193bd0f0e02e424a90bf08de4c34050801723f625641eb86e5179911be05c8fdb0f0e01d424a8d2708de388c185407580e601d416f48df98be237c6d34abd9e7238f252fcf05031638aa24ac09d094a02e47ed84c10929148e8358522892b12545518e3106e1253671c8dce831b06340c48f0491cf3f647a081851f391e1e05c93bd0172281c85f91ef013a0a448f784c1094a2e4c8ea8d5b0646332a05cc0b9061741cc29140b986661e5c9268787013a353c34e85d9017203540d5805d061611bc7118e1f25a90c2e34e916d1c4e2ef42e088e71c3d02e6195809d1a9e1e1c19984c10f2e25342ec86ab0172226c7129101097103ee4b28de318ca3b6a05cd2cf09464b4c3cb918f249a1a7481f805d023e04f4a178e33157a16a41e58a5f017225645ec8de306160dc205cc9650bbe08ac05c8aa30be102e60ff80fb0172030c05e8d6f02e235d207dcc7f195245ac5518de31aea03ec1c181911f3d253619587970d5625344ac8de5027a2f0c81f8e0e929b17647118cd70b8638044a680dd284910361e7840c91bf29645dc88de988f02d4a8580b28417082c52f4bc3a2da1a74256861b29851e1e04e8d4f06661e5c3c38d9b098252b41b68891231e493454784a522524be42ba8d7f14b2494c4ee8e811b3229644ee867b1d011e1e04e8d4f098252b4199879706da463ca88924d151e1294255869d0bb24be4624903f01ba1e1ca178e331c3e2f0c2fd8c47154639d2624c601264217fa3c3c797151e1a7481f80dd285e38cca1285fb189244044a687870451397672e8f4103223e723acd16d1c4e182a24bcc651a2511be1e793ae8617264c237830b092e1d626bbc1911aed319633d8c649aeb380c6ba816f1c553a4e2e094dc9d172f347148edf01fa2b0a6d8cb731c522f326d4c5ff0c02175c2b94d859b5222c25ebca270632279a23bc47717ae05b40bb8e8a944307fc0fc90048dcb06945fe45c581ce10da04ec09d0b8a0c9c109851d027e0b7a2e2ca21013a036c63084c90b8a45ec37290ed1acf317c6c24a7981b65412510c32d0b8b02742e281611441171604e832502c229e42e24c35976a042a612ceb5176f30940bc816d1b6129e604e832525d21c24259887982c2207a372c09d02c221e453c8aaf098a1b942644aaf864a0a4253cc87907c202740b08a21065a099c4ac8a790d361d8c6974a7984ce09b40508019253202a42e0943b096630445574a21864a07c243cc09d04da5414133853902c217162598b1c892b30d41fa43c398be277418a9256813b12541e1809d02c245c41484495a77a0f0a1f0c5d909910f567009449073a28821e1c09d07aa0f0c2e2849502c20ccc195896501ba0c4c1f044958b8a0f0c1ea809d06660cac24a80dd09921ab470645c59da60f0a2d1c5a30bce344a1e1c3c3176e0f5404e849582c23b3a20bca590cf635c21e1c3c306661e5c5db83d5013a0cac1898d9b02c225941f0c16112b217c476d85e714f10f0e1998d1d0f2e4934264869b176e0f5404e85d9133217044ce85ff02c225944ac85f11bc619ec5238de5078617142d4821b138e4e1c4b2849710f20a2c24a898087ab02740b084c907c212d420b8e9306960f5406e8e231acd3a4e7698417813a0f8425a84c902c22edc1a583d50f2e3a4c20b8d679ace179c9298de49d270d2c3cb840f1c452edea82833294f327745db8b43154e0ad453c43e19d2602742e4816119aa335c25983d51bca0f844a6899f18b2178c9294e939d263b4e035810a9d271c242e484c90d3602740b0950506621ab42598c49015e207a4a6c24b129a09421e3c13906c5027604e8e93099205841e3892307af1a6c1978d270d5a42fc91680a907ae256478643c78d360ccc19586ad249a51dc00c81cf01aa48b496a8d1d12b212cc6a283c71ce9387e9168999133a3c4a6dbc1711ee9171e0a7814d1661027604e85c7124703548f745c79d2614760b081f18966349a04ec22b1d26132434d81610666) (ReplayFast.packedGroup 6 0xa6416a93ee87e71684317832305e90a666608c4d02de323a0d8c051013a0a640d883f308ba455a0d8c051053202740d883f3837e1a6c55f81391a4e0a9c31292c515e906c62ba81b08533027402881bf05321a7c55f813910bd0a6604e83f3082e0a6404e83f300a206fc55f813905460a9c13e811500d6162c0548243092d162e04e8abf0fee0fcc20b8d27079e03ec5e64497813a01440df813911bd105e076843687e706c455f8290836346e455f8cca813b02740d885d90d360fcc06b8bbd0b8253ca1f9c1b1013a0fcc2ec84171c1a1a6c25c8d2701721d0220bc1b10d36027497483f30bb2105c40f43f380a217642ba83f30bb2125c1338f428aeb01fc2ec869b02c205742e284ab04fa0aac4138e9b092d14d65238ba11575146600889b0836306c404e80510532146413c949b05f616740408e832722226a14cc69d09660a6228fc0d7009e2ef228cc09d25d206c418f8362882f03641e78bbc8533330c66e41b1813a0a6402881b10c9a527c413833283631b84028880710be083c13c869f037e0b4c2658455179a41ac0d8894c853302748dc92e9063e356a057c51f11f9027628c809d015e30ca0d8c6b90d6a24f2057caff013a527c196409d8a3209b41338aff00a206fc190809d0d361aac356912105322c743e29427184a06c433d85f5015e291c25984c10dca0c444c9429980a206fc34d86ab22420c74356832104da099c8ea8575198a162c20b8161295a2a3c2df8ceb1a6e130489191390a6a0dd414c906b09ae385c7e38dc51fe208d47f04299948e25ec33c8e5920b60f9c508409d8a320c8457f8051037e247458e87c5160a0a6404e81b11c2e53842c884b8836330940b58cd2813b09ac13385f50efe1c4c8fc81b1013a12ca582c0510a320c8414e8279063d24761908051037e039c2ba81630b16105c675891d05322c3c8358a470cf219dc838491d9b160a7228cc32f160a2c7457f84b9096617041d5869d123a2e241ee8e170a312e2657f8b05163a014425c840708020ccc09f82d128a6041248ec6ab24660cca2a0ca47123a150448f4b0f88aa132a582caff293e0cca57fc29115e3015466545758aea46e2568d03f0bfd2b0e5618111157e1522561cabf0e71259e2cb858f12ce17ea4cec06100be26724d8c05d0209259e97285fe92bb1764624491ba05e3d44159906688c312a495c437b87ce0dea047c5d90b8248c4047445d88c2117436f48e78bda546a46fc31f06611d862ec8760878f0f1c198481ba4b227723b1c5c11c1616a21cac26d0b3a16544d385610bf20e5486647278d6a2c3a38acc5f13b91c4e1e584b886f3319c1c183791bde3fca36dc7270e2609722fecdf919423efa04ec69d09464de203dc69d2209014603d80510c5e168404e82fb0db651d42cb858f1e8613ec27c836700da01bc2b985fd01361f2c2c046db80a2027431785a105ea0c7460d85238b2e44cc13393d3133d026e0018343289651d46a8405180a201ec04e8a07063a434468d809b26b10ca605494892451026e037805b00d6026c06a90bf0651125e2ff94470b82512a1f9c69f28ea373c110931080a30154185809d00f601441fc80d51b021d748498675099212ac88085d707f2099c3ae80d500fe0fcc761834c87e71c040a2875d2a220f345e68db1061e2b0a028c05100f602741f9831d065a42fc03a8f4f06ce48d419780f315fe1a5420a852287e7306c028c07b013a0fcc18e805087e753fc6e5832c80a3027403d857507e6424c133805121f20cca1f9cf4324520d9a028c09d00f601fc84982670b860ccc2648be3217e3d3c1fa84ab15a24bd42eb83f30c02014467443f3879a2f340d283491c5101ee03d862f07e602742d082fa80f70fcc04e928900f6306a125ccd50496335c8a081d2811f023c2d4407b80f60fcc944809c80f70fcc04e86db00f629e409e8107207e0a0444d82fa80f702741f9932b1d9a1b6c92681cf225245c424b82f70ec6187413690e318c2347403d4497813a0fcc9268797064a125c373813711364b5c08a449787e602747668325265649340e79171179a4b3c40d407b979a25946b8867b092e3aec56187150bee11cc9c381bd00f62c1240dcebb1a063a7c56146db87e60a449de83f3052228146128709013a3b3434f83330f8a19ec523816b0db63aec37247c59b7648423c3ce1b0f0e38ec0c88f148f0f061c0c28e128eb34fdc61b8ccf02f631d2046c08d0956057a39cd3b519b51b8625284c88b5b0c3c188895c8aeb129437043f380aa027475695110f2e49343ac878710360c9c06d8d1d183645ec137857504421f146cd93190e721dc41f985ad171205ec6ee47398e72418240dc81b013922c606e90fe90371d8c3c3c31d18351d667569511013a3b343ac878704da475c6308ba31036065e7a581971cc1206e4b1830f0d72259a3c3c7590ec63ab23b8cef502f637d23b1d24d22b60caa3acc09d1d9a3ab4a88831d1d763a2a39cd08d18ca42222c5c5ed0be6214a20bc5ef0bea214a0bac91b173e206c63481751af10fee39c83fa831b239c0c68c931e2d08a64d88af081f7079c8438d85116213446db40b98b861764a4980d9279d02ce2f18c26813b03ec05980b9186a027420b80fb016614e405c826d2a0a2c742518a050d3a25647aa81090972007400b85c1045216a49bc85d90a33)) (q (ReplayFast.packedGroup 6 0x163c2cb85fb00121f2c52c862127aa31c460d424d875a0394033800909f213ec126856c87431dfc67b81ff19f1093609e85970b1e2b4211ac067274e30a469840e5875a019c00485970b1e03941658489096617fc2608c1a81cb165c2d084f90b1e0e842fd833327f6093421f81e1046a30f407286f8887f16842c7824d0b2e17ec27c87cb278e304c4d283110a050e8600484f909f60e842b643f38012165c2c785fb0cfe0cbc60d83d5863a46e21d6c58f00ce002400183430b3e18bc25c805500a219fc153925523dd019e26e80668743259c199406789b6019a19fc1c102690b5e00484f909f62ad446f41c180123f52033c4df00cd026e1ba83a080cf019c61488950135039600484fb09f215b438981790166313a04dc6e100cf019c55f8067274e0b5c2678009000600ac31085970c5e189c27c858f09f613fc30c804b07e6026c60280d7075a0a74951849707aa17e49ea87c90d96042c084853900e6005c11580a303820ed421e833f1572235c072830f19cd0f560048a6900e6042a1d6c067274e026c2cb858f075a17e400486210b2e0c843578c7c875b019c9d3809b01ae04fc27c80090b2e13ec2b683d5051d026e2d0858f10d24fec126930d18a9019e03381110cfd019e33f804b01360b5c00485970b4218bc27c858f09f613fc2528067180a3d0c155822b087e17e42918bcf221e235c45183ac8a473d0c3178321246a058221fc62f0556002427c84fb0a4615b2033c00900060d0c2cb84f90b1e13ec2ff856d0f9622bc46f8067087e02cc69f81771919237e00484f909f62f42457c00909f613e42cb858f0bfe15b46a488a399be05dc6484895894a12da434c0090b2e13e42c784fb0bfe15b43e590f2900f017402d81aa89d313a468e45038006339c2818d488f931f2410181f719f11f2669581f51a111f162d0858f049a000c1a184f91a8a345c6b68cf3226a32023bfc1f503e6342a3a1c2d51d4d08d667e800309f208d237cc00309f2310467388f91a911a667278cda8383000c01588690d96070c37c8cf11a0a07046b54575800613e445788d5068a23ea1d6cce7075a33ea2b1c4af27f10fce64e8574826704cc5e28cd885af000c1c083831ac5026ea0d8b7880cf000c1a1869880130fcc0048067028a40fc03383f305ae29e42c785970bfe026c16a80090c4218bc27c84fb0c321f14348409b85ae019c1f98de701350b5e0048067028a0fcc87b862f07e600240338ded00060d0c2c784ff19de026c15382ab0d1a0b5c8fc409b99de165c2c785ff00ce00241f98003068618842d0862f09f213ec27f861903aa49348748da30d220c8c17a93850ac5019e004809b140a019c31086190efe02143a1477f80123bb404d473d9946336a22ecd4519b605dc647409b80121d64033867f28ea0e6c1f985970c5e4c7404d82ab054e209c44a899e8137019c3ac867f0a4651d2033c09b0c421864033869105aa1dfa04dc3f300060d0c2cf87590cfe01fc02a8ce91aa2026c06b8cbb16f5019e39e83f300060d0c2cf858f00ce0f7425c845d1979019e0048141073e1a3431085970c5e13e42c784fb0c321dfc28c80670bfe1f1614e821121d11dfe50280088e7b1d64004868d0c5e0a9c00493c907e618b439e84570f5e19fc3bf80551a291dfe004839f0c42165c2c7861927fa517c03385ff22fe4bd405180172262315239ed3d307e6000c1a185a10b1e1cf46a885492916512a39ec4c5094a19fa11accc7199e30dc11a8cde8e271dfc66c40098c42186434980090b230b549de40098c42186434985910e2601bc02d80dd001246b2389c3f30c4218648f786928b2313ec39e87130e72152408884d324e2036404d8d690c4218643478693114602141f985a10b1e09349e98dfd1dc2000c470859111ed1cf638987390a92026c001834300fe167c67486210b2e186434793cf22fd1c4e1f9858b80aa19fa099c13302623332072c6f90e7a03922baccd9024e325224bc039006e32621f9c3f30b1615d426d8497197915d631086190d261c4c09f8575251e040a3bfcc4b02f234fa389c58b07e61d622c5c58b08ba15d22c5c003068618842cb84f90b1e18642c584db2792121c24284e11aa24ff4a2f80670bfe35946af8c6d1a320f9c5a7458b8b1615d62d085750c5e0bea2c5c6190c421a4c2ba85a10c5e0bd4190858a8b2310c49f9458b87e6164403f852d0c421864347862f0efe431c9e945758c3215d431084db0d26162c389477f8b2e16842c785ff22fe1f22389c71307e619fe7869401196205c463a45758e2615d41f9800306861dfc2708d5128be15246608abf0cfd1dfe310859709f213ec30c868f09de1a4c1ce8217010a03648fa94a127fa44642a447138aea46e404d80030686171403f83f30b2213846a8862f218e4e6a2c8c6210b2e13e427d86190d1e13bc349839d010a373ca5091f48aeb0fcc2ba8cbd09b61642370ccb51501164661886190c421a4c2c5d28f277915d61f991b9092f1ce422ec6210c325154a4f869287e7000c1a186210b3e18b430c84df09c613948d686931aa2085c0a183f308ba0354688875d28be2454a1a8cc11aca35a46478d5f18da10c41f38b8502a22c5222ec4e3235a1864310869307e6137c22e8161097a0c9c317930700060d0c27c84ff19de1e7c155832312b234b45b98bd688bb) (ReplayFast.packedGroup 6 0xc4c7ea81da846b517c25b84a50b0204cc62e8fd52105080ea2f813318a5076e0f48e6715822f7c5a2814d03b507a635b8a5c8383046c1b1413f8b021f9ca2f813e826b04d425b84a50521059630e8908826b04d40d984b7097a165425d81651fb506ce123948882cb12dc252945f02c904d6a2f84b70d3a129425084bd0976128c09a81c117fe000c2ce945f0ce60b54779811105ba0a0c09080a3014e508406b822b03664714454804503ce11dc2f39253157a3dcc40b8f81030e3f220e0c59d096e12940b2c2f905f618743128aa50d260c84091413f8266048a09ac0031b2a53648858fda8267046ca62811c8247314c2c0411180061a2409c40e58572476a071c8630fa503865528842815f13946cd409584ee4f72042c2791651019e1448c5a809318fc0244057909a0752025c61b0b5500ee6bd8d26801303cc0b24003801200ec030805d00ae124c001403b80ce012c6b6800300ae00ec2cb858f010a17e42fd839b04d629da042c00901c1012e02b80850007019c6b480570076000c01583430c5e13e404a8d4d015e35b407193ef157e0a140258cab006e0e2c61587c527f634a2071c0671ad2000c6478431051e35b41a18d4d0012165c27c84ff1332301433b913517a502be001834300ce354401d8009027d0256033803b012a02bc6888111189902be03380e3189a35a40018c8f08620a3c6b68009015e19dca1b40e3851e00ec96a80af8b2e380204ac06700ae00ec07280952a0a323a04ac067012a31340bd8d44812b002427d84f90ada177c00180671ad20e0c01d802b25aa517c688822b04ce31b404a8c8f1a2e00d4096916b03fe259c69440578076019c0018343015e35b4071805709ca3542071c4e30075015e0338057189a038c088c067022200ea071c0671ad200ec0018c8f08620b5c1dc84e51ac902be03380030686048c0718d51015d048e00484fb09f215b401d84ed073e3892057c0670006015c62680e31aca0ee40338057189a00ec0578111a60e33040b98d44815f019c6268d690006323c14c8431025a05ec05740e389ca00ea057c00909f613e426784fd16b22d5c5ae86390b661a943ef87a9015e0d74a4687b9097e04d2057c0671ad200ec0018d5f066a0d1c21e88911909015e033803b1a221d746478cc102e2019c6a2403b80ae0174030803b0012124c0574085801249b4091405780ce336c02b80850076002400183430912513c936843d01c601dc1cd8d510221038e0018067024635b41c2802b09f613fc08f8141028e04ec6478d291956038c101849905662ea2088c03b0012019ca278cdb049a5154088412380124ab2088c06719450216033803b001213ec27c80850d3214d2042c08500ce35b2042c06700760024001834309f213ec27e856d02220ed46a88401010a4b943d3836f0d3204cc1d08a4717422f1c5c38123066a20d41af8057068e3362091cd5d0cf6348a088c0670076002408892e50d32291c0338d690cf634a2088c03b0012019c9e58b5509f613e427e8cdb1ad2359402b8131022252341c99161087a26b4a1e8d070efe236a088c067000600ec0048a471742336c1dc8c4d0c4218b40918bb308c60444660818725d231b2091c0671586321201dc12300761384057c703001226740218041007e019c27d8d6d1a0e357c64280ae80770024091899d0b2e163c2fc812300ce000c1a18d51007608d2091c1e909c207a401dc06719b60cfc6b680031aca0e0402b8009005618842cb84f90b1e13fc9e485f90382357c2f081350076296425f86af0cf234a49af832119562f743e28d1702464fd49f2884d045645aa19fc0090b2e13e42c784fb25de150a16bc00909f213ec9f4424d80ce09342a4428f801213ec27c856d00ce000c6b48d6d191e10c416b41e983d212f414780671a8a336c39e8179197e31320f4c06709de07a41478abf09a6102400480030686165c31784f90b1e13ec27f84cd22da527c97f93e700e20a742b98b0b23f10a3e033845c849b4bd439c41e980ce13bc0f4824d00ce13bc19f84bf001213ec27c856d03d219fc8ab8744849b002427d84f90ada019c55f8744846b00fc0218009133a1c0c2ba8ab909f20a3c11a4067875a09344038066875b137c126c067001e093429680670dc20b2e2528802849b09340048067133a01841d6941305960fca1d6c009133a010c01f84f909f61c0c9e388f70a822ae2147c545106224b2126c00900ce018426d84dd1c4a08d401e803f0012263c25e880318a908d63818009133a010c01f84f909f6240449589330f322ae209fd24d21450396004927880cf0394033800900a10396072813f00ce0c9c004862f053a4b0c6088494827f08d40728009075a019c2d0862f09f213fc028813f053a3014370824d05ea46e2126c3d5049904fe0728213075a04fc11a8067001218842cb828f03c21b846988e39087d0a3e1d693fb046a019c0728cfd04ce103211ac067001201441d6828f01ca18bc27c84ff046a1b84602829d001218842cb858f0bf210fe6008c1a875b019c07282cb801218bc27c84ff00a21d6460282aa851f03940338009135a1e5c27d84f901ca00244d6807300de02142b680670b1608d4133828f0dc109360f480090596188431684a50e1e131a072c3ad01ca04f4033903f049a0eb40728067001210fc3cb9412887f))) (q (q (ReplayFast.packedGroup 6 0x27dc99e8309231a294211ac95504ce4cf48498601037214f48a28a5083d307a452d4203801605d42578a3f253612bc0a782350a1227041018b750f261e448ba87e1047608e44d486a5231a15fc55b8301168108ee4b48df08473099c4c882db0665080e10185b317a908d652d814f0b5e080c5ba87910fc2181c4e44203829e2e3454e81f3a73e44ac3034175801612bc2664133862a1f52091c7c3164103961908696814f16542ce85f8801704cc005402b84f200aca2080a7199102a63c482d6814f16042f0817480af0c24188898080570aa485d400b81ca002c02b91b9096e00ac133860121ba4a4a015c02b07ae029c054801b29dd00ae091838b0055048e091824d26964d420e5c003078d015e072800b096e12ec0e5805704ce424c86e860080af12dc25284a100ae048c02b832882470424085801f0245072e25b84a5001603940f981cb075907ce11d81f326a20efa0f9ce6f242a3c6ca448aaf0f35076ea2482671d8e424a09fc16505f9048e039835281cb03940058343096e12ec091813f068616bc35986b717c2076c5d88b4717060eec3a78b6e827f29649398fd517be2e045a28bfb0b720c2490e84248247002c072813f096e128425d869d2372048c69c81f3040619241ac835b003601bc3e782908407000c34b8139046907ce1cc8353003e047411a4123801612dc34e823907324d4486e8e6f06a61434285801f1182048c08e868302922acc62982032462093a09fc4b70d3a000c0f941238522522410140e5801612dc252858101ca048c35b86b303b6079a072c581096e129425d8299047603941cc83530036007c08e813f0d6645bc5af8c5d1cde03f454442998b0212dc25284bb0d66160411d80e507320d4c00d801f023a04fc14c916f07e231745c680fd1cde2a4a11dc0030d3e07ce126839926a214441a9801f120e0422005c00b026712f425b4117a1c62abc71e8e2b26ae3852063c7c71471002e1ae800a80c7053c1c4400b896e045c03184cf094a12842ef800b04565124133859d0bae180498d8133252608ec1998df721de031c9af949b0df632bc0908c5d06f22e94013817702e245ac0f98f668267099c30094490bae4c6c2ce8df704ce08aca4d90931d9a1bec8e2945f08ee04cc7518abd06f2317401388171f9238547c0400b80160da41c5c38b257d0da602b861306522afc1b493bd188e1e1c5db8d970cf62e42015c31f0741002e015831f0742002c1eb43a1957e0632015c0570bbe0ca455f8369021604249de8c4700e2047c00e828101762fe43c38c67225200ac1c08c7f184a0e8433d8a8707fa2b5c3af82c50d9d0ca619483d680af000c93e86df04f24cac33882fb2646015a1c5c31106121d4a02bc05711360c8414e4117822e0d7625d84b68477517c91890e329ed045e03181171bee12dc08b8ebf12b2130c11d84a506ba15541c5435d8d2e18049de835c8477130c4e085b90d4a1f5c85a87df0f5212941df853d0aaa0edc4af83b904750efe126860106bb52241484117896e12941ae8116877311045f887c71841045e2618117075b424c13382211e9a0cca08bc3ad0986045c1c58311061e256a1c5c9c107161efc4fc87170fd21b0c8c68b39129d045e08b83ad8aaa19f412686010c3a522455782f6822f19cc2678045022e0ae6188830f127d045e2dc84c313821a943eb90b5076e257c08b83ad0c3a0e8208bc8e50ce61c249af8133022e210409782b9047e0fdc67280bb03ea23c475543ad898627042dc86a50fae42d43ef85b1096219cc2ef83ac876f0edc2ea85d114250ede57690df0ca627444a086c513b10eb6001818d07420c4c31294c303ce0a44a2f8c67076e0eb43b7871714250ae63ef88010d2e14f487d8b0717e20ae461043ad80060e8431294c305223d6c09086bd0122517c3f983bf18ba1e048c943a1a88254346ab8c671b7a0ee4456435d8962130c1ae438b96a62d9c5be8ad916ee2d7c5bf920323190d76001949b120e4cac02b433fa1be275216bc14f19da4e7c24d83a516910a3e20f849c850b197c122413596624ee45cc40c58ba22202031c28f050a0a3c09a8063157e12dc25284bd0d66031414c86b703b50a668718bf8851f018c09a824d8b221a5a09ac135049a0a1625b84bd0b02260a126c063047212da123c6a7193d08e625280e4826b018c25b84bd097612dc252869726be04d40728d39046b0c7c564945f06c504d625b84a50b02039662285e103cd018e03180e5026a12dc25d84bd094a08d411c8fd5184a091c52c860517f5091e35b8b8317622d1c1f883091bc108e63a0923f16c252e42b14235957e042c08493bd00d6005c05180b11faa2fe43c38c250cf629640edcb8307e22ec209ac4b7097a048e25b84a5157e04d413c949b05f648c410d8fd50b02048c5fc86b704ae26245c181db1761039603184b7097a039475f93bd17fd039600184b7097a12842528abf097604d436f82792936199c3418cbb22b245bc2c08bf90d6628641f88b5f16ce2b644c580e516f9076e1888238826b12dc2528abf0216042403580170162048c37d82211769018e25b84bb026a12dc25284bd00c60f5ca2f81db130604cc101836329120c8478141dba9363432031c4b70946129434e83d7046a000ca2f81db065a0cbc1b182172912035c67a813900c617742a9864e83b7) (ReplayFast.packedGroup 6 0x154e2a989f30ac61aec58b85af09822cb475b887c8aa719944f981df0d261a5c31a86490a7a154c2b1c6bb143d154e2a986bb164d154e331810f08361aec53a8b370b5e09cc278887b11ba1b543ee871f10020af448782870d4914e629d9287061a0c742a9929b0a71154e186831d0a9327b42a2c6bb13e515062ed8c9a861b14ec33285350642099c136826b159e0c34297c1bf250e2194348814116c50e4653d845d09122ac2186c2670a6a14ec56791c7063a0c94190839121da09ac13685410a5e2afc186452f84da14ec29a83210d2e2d8c3328693064a469429d8321063a0c9429a839113e2099c2ec869b0a5e455c0d9452f898226d429789ea8a83120492d830d936a150418689428a831ef44f781bd12850e46135826d0bb21554a40847f0a62350c1c88481191114ee29a831d064a15040d890e3093a12f427d8878885f19ac2ec869b296a14ec31d855706da228421745438d7227b22a0c31d07f914e60ef89f289f72afc25f849d0a710ff64fa86b713e50a7e13285db0d3643fca9284bf093a443490b83bf047a0a7a103c20709f506ce1928d27155e013e1fe804f036514e68ab8d268a6b0c7441283090626208413b8e71008600fc42582b51076130441b9343105914be4e5894304e6198418687c313cd14b626f849c8a470a3c08e451f8a9a014228bc6c30c0d14460ef928684ab19a412a450d88ba13ba05ac16102a1022691880890169142e581876c8a0713cc32f8f190f8d13fe14d8105003e145a27ec6b913bd13ee8e2883889f31acc4fb44ed84ee26ca0f4cfd503d1054618481511f4d120e0df866905aa4a3c348848316c5134e300851306651286708895c886b18fc21a8650893b136c22e449b8d66229224cc45d090e121427389a70c061a3419944978d6228fa0f1c5c303c512562dc85b316d1124e28484cc8067055c31f827506061a9401987d70b124aa2248c66915aa0c02244ced706650226044811e88ef176405c94f0882301b410694aa859b1044072425f83fe097c16643b38bee058c8a4816107662cac21f445d89ba002a22acfd51e4501ee076917d23f6445a001c00300f510fe00185ea885f000c47340938006024a212c0030ec502e600180b88803000ca59409d800602720d8c0030361013e001804e87fb000c6ca43f38006377a1eec0031df10f560018f12878f000c77943bf800633d21ddc0031d050ee60018e2c876f000c2484249800609221d0c003105d04e60018138847b000c11e438b80061ff203ec00300f90dee0018bbc86f3000c7cb4255800609521b4c0032a250d7600194a886b7000ca61433f800643aa194c00324650c0600186de8553000ca1d42998006511207ac00301e90a3e001932e849f000c998424d80064cca122c003262108ee00191208407000c22a41e38006442a0c0c0032221048e0018852823f000c2d44045800618ca015c2d105a62c0a005c02b008a048c005811f097e12bc4ea8a29026627aa08fc4af143900ae022812300160c748bd84af097e287408f8a0f00560ce429e89d5147228a40bacb7f226e1f1a015c02b0b0205d435b8af8823f0c748bd928726c615342ce85810b5e047c0ba8ae915ee298c20d830f01fa181c0c087dd0296531c3074175947216bc0ba8607137905d63ee877516fe28a208fcb8f15ba2e5c546841b09e61612047c9dd16b62962022c123097e053c0058045011e047ca7a81e3273e1e443f082030c1205d2101c7f5167226044bb897516b625aa08fc4bf029e047c0f1c9e5142e273c0f18a0a823f4e7c3c99175023e277409ac6b713bd047e41189f513d22d6c4f3408f800612fc34d831d22f6023c2ec833929ea528428f811f0a5e053c09a939f0f221f8459c817592a625044a38b5b129104d60a781350b76251208fd11f24fa1df4326408f8b0212fc18e917b00560c748bd823a8057447c93e922f065a0cbc93a85950b4e527c7a1802b07b901160018123097e053c34d800b095e0ed43399287048a05840ba85df0b8217648a88acf067200c4a7a808f275a528448190c3263601144ac8e4d134e147c1908f7b1f423e4c7d18e2b023e02ec0fd837a82eb4a1c25f8245029e05d4189881b22f616bc101417582ea09342bf85af0d4647044f9424d829e4e7c3c887e1074e2b8430389b482eb29bc0ba857f0b5e470458c4245863a15348bd8581047716bc0a7820382ea4e7c3c787910fc2181c4d983a71376270c331824482eb053c09aca0d136e0a3c4e741238246080c00584af1faa1ac451e814f026a1e443f78175175e1dbc5738b09088a175ca24896e82eb489c50b4135a73e2dd45c54123801605d4101843d095e4a6c11d91b90ce60ed426781230bbe0c7c1238135029e05344f541359ede3ec47d781a1034611e2091c1231e3a221c35989dd0cba04d2091c14f0d66494c4ee90e50cba208c5a1812284774a6c257823b0d661604284823912c228746f887dd0fae1c6485a824d0baa0cfa126cb95151a2b744c684f1037a10bc382423ba53612bc0a786b30b02142411c823b16ea11143c8894f0fc21fbc2d98df10c0e16b4913895684772704505814f0baa4e7c3c887e10fde2ce486f896c846b17049b842038016080c2578a3e8407080c0f48a27088a053c5ba878f10021e443f082350f1a1c6452e89c9182e278211ac23512aa)) (q (ReplayFast.packedGroup 6 0x14d426f800f002212f40af803d007e11c228bc5d9023d0106008800f0082175c8c3833f02be526a284c043007a110c0c58e6a8a0300f401f8e528083010c020854f0a6d13b632e888e89af233c358853511a112de1e387b28917108434e84898cd2207223cc0f317560572217c66114a50f2613a84ec86ab055c20f8277062a0f8c3508354877f349c1d9c82719950eae6348ca717dd0e461c7931c848f091c452433d819e5412147d24125a619b4147433b8a2e1e92172c27918a10b860769240822b04dc55f811504fa0a9a166c32b2702376a14fc4ef0406144a134c5252635006e00d833d19d1098e34692de84af06ac257815f02c203cc91a423d8352069c03b42398bee13ba08bccd10f1a1dac8f9828d10e9004e23e86690026183430d86e30d2e045c300840908161f6208bc23908fa004c34b82130cd2183430d86e305ba11745818116847311f40098697064e004c2728600846b16e40e5c9c10d49004e25d800b096e08d423e85090ad2004c2aa856b10c64a6c11c850d07664a5c2058b030fb2072c55f834a846b11f400984bf10c6143418f80e283973b2c090c14928fa0dba009c00b0a1214f423e8813097e048401f86690086118c20c8555002622ac45c88b30cb2104c18d8876802711f400584bf0a1214f44098121007e19a40218463083215540098313039647243c7879110021fbc3b788e921f624920e5c90b121a23644ca876e802711f4009881304d1004e23e8813007e010c76584df0025048646188f312321ffc4984013807a00fc191880308e1002e00984b125d2095c25d8121047e002c2af8403046a1434277803f001e010c02d880307921854050823d075a0c7c0e5423584ae004c0058403046a12c406a84df04c652145e594a104ce0f52131c55f224a1cfc19d81370f5d095e12b84af047e133212bc5c1080608fc09084cd0876004c27780d50016069c39f423d8bda0efa090c0130016100c2e0847d090e04841d5843b095e1cfc9be80d709a5048611f847d099902ee33280531015004e005855f05c219cc257823d047e137c201850d0a32100c01e80bb007e04841da85df099e1334401843d002508fe33285d91016014ca50423d8016157c26d82e080270fdc23c823e8017004c4318d3d0806164c00583df0b820f640308015047a444c1ab423d80ba017c0308f00802734f4201859300160f7c2e083d909de121c242801300be0054a078f0100c9004e69e8403001613bc243848504c6164c1ef85c107b2035c53d820d22260d5c00d93908017004c34b8d3d0806099c16e800a8027100c2e085f91a7a121c24282670c0609ac11e8015002614649ae91e906ae019477481ce847b12142438d3d0b8217e4109868b26ba47a430182d5002a004c54d8500801734f42e085f9047a1a5c005821300c20054009935d05aa47a478d8356847b0c9c8e941178d2e0c9c27740c789ae3c7a029c0c7022e4a1c12b823d094614d425e832109821ab4029411784ae08f434d84a50d5a045c55f81b2822f08f434d8257064a0c7429d90e3098212f425286ad009e0a7c244814d022e062c7b6429f8b121aec75b423d84ae08f4255832521c6207c55f8d26847b0c94063825721c61ab4260831d0a6a12f429d8321053e10bc0ef947f0b12014e86a80530cca1a6c0df8691073e122c0a082a3047a14bc5da429f89824a1c34b86c1273a12b4835915728fe0c0c4df4257859a0c4c19283210a6a14ec14f80c7072209dc50e8a350c7e127425f8a290cc6106c12b81df090e12144d38a3a84af283c12b92870d2e15b427789bd0a7a099c1f6830314760b9486c85cf0ac50e462c583910d7628ea1c8c7db02ae199413b925d0606152442786630cc20e4410392870d7628bc2a08a528a9326e44a385491445162e133826d04d614bc2c5815704ee1f6c94e893e8b17099c136826b0a5e2b3c4a589c1133510be260925a818f10bc06384bd18bd1626929826712b113f635c89be89131e54782442f818e0c9425e81d98362492a063c2cd018e28f435c84bf1469031e166829f0a760c74189848904ce13f4398872f0f521c8413b8a3d1452195c0878b35057a076433c842f018e283a27ed1731295122651d86b714790f8e33187d0860f0c0c183893e87231aec4e242cd8a760a7c13b831324ed0a7e29d831309fa0a7c166907304ce0e443ed86b912dd0e4635c8af8859b13f429d8313059a099c4eb84bf13aa274c4e7894102ae107c1d3821d060e4602166c9dd053e04d2129c5c904a50a7e29a8321064a1a6c3328489072227744eb8539093a1a4c34b84ef0ada1ab43248215059a0ffc2e48571053e0f8c8e28ac704a709141294549a50e0994130848103bd0e46133826d04d60e444eb448989fa133c26284cf0a7614d4190832509121aec4ee448984ce09b413584810912152227ec4bd09fa27742bac6bb13ad15264eb8941060e421a27ec53b0a6a0c84189826704da09ac27e8acf0a5e374c4a0821d111626ca27ec4bd09fa275a29dc31d09f6272a297cacf0cca14ba27dc53506420c74192853b061a13ec2a4849d0ada14e44f9456d891213ba2a9c6bb13d914e623e81de89f714e4186853b0cca14d4190831d064a0c4c13282610aa629ec22e86930d2e2ac4324892f073a13ec9d145638f7617a227dc4fb053e052497c801d0211) (q (ReplayFast.packedGroup 6 0x279401889eb0cca03944f683ef07ee08fc4f789e313ce33443f68791037e1f844da811704690fbe4f383ef0fae1e2401890d713d50fbe07289ed13e614e4332928f136a16bc30340e58a8a00c44f589e721ae1e34267915107ee27bc43389e30b8213141f78d3b08fe155422980e487df279c1fb89ef0c8600c44f5841d13e217042ec9151139613ec96485ff136a101c24140318aa627cc1fb89ef0b121ab425e89ed13ca130429d89e7139627a41f7926713c61ddc01889990f521c322a9c4bd0aa5162625e89ed22a215122b8c695108d15b620d84f30cbe1f022b1cf6f02e23a92285c0f5086d1126700839d289100b601685d7089201b4285402d8bae1024016456189b61804277826d04d6016a2aec89b0a92402a23cc26d0825003600684788a1b0034286423d801a08f2166c00d059914b6006852c890700342414491801a1242015c00d0055126600684988a170034285449d801a127222ec00d08b9153e0068b22872b00341ca4549801a2f6a29bc00d0ab912060068480889300342244535801a2efa297c00d0ac114a60068d868a4b00349ca4519801a38fa284c00d1c7103de00680f68a03003469244ed801a14a226ec00d0f99038e00680e289b7003443144d7801a32e2025c00d0095022e006808a89ab003446941bb801a06ea249c00d105510ae00686f6883300343744413801a2d8a042c00d0109071600681c4880b003430143f7801a2b3a1dfc00d16190d860068360871300342024353801a2c0a165c00d2865060600686fc82eb0034497415f801a2b92063c00d113103160068ae2814700348a6409d801a2b5203bc00d15a501860068acc80bf0034559405d801a2ac202dc00d14f5010e0068a60808300344d5403f801a269a01ec00d134100be0068928804700340114015801a01da008c00d0fb1003e00784d51ddd003e0638f5c801b003c02e805b001a06ac01e803f0a6a0d8c1658d5a801f352c006c09d0022003c00684db002a05740af4015805e1a7c05193fd00c2017402d805f25e2172400684db09c2149404e801500821464693880309520bbc21d824d06ae444c40e83bf0d0a0cca017c0a300b636049fe806100ba017c97885c9001a1384292809d005e010c008800f002a00f401f83630082200c046818108760d5c94a85dc8147003426d809d00ba00440828cca801b003421e8525099a003404e8043007e028c25285011c92142428c8d908147027401e803f07ed003604e803d007e028c40f800d0a4a028c01e809d007e207c02084db06c60c4c0178043018a19a47658463083205d449d88cb09da104c4894175814600f404e803f103e137438d40a38a4a00bc40184bb0145057e28c8d26813b017402d8011001e005427184df09ca05d40af835317ea10ac04e83891ce21a6c017805d00b600f401f805f00c2168c6bf83230d56315c2b8816510390276017809d12010e26007801102be00f401f805308e10d4e007801102be00f401f804108e2010c01f83231d9613320bac4e509be138c25e84bb018a0104017805b0086003c00a803f00c214bc1a98c3b19d20d5c94a81751196223c499810f071105d626b85e10d6624d44798175112d0d4e00a806106a60f6c91d94dc86a700bc00a806106a6124c45e86b31185124e297849307e2135a297c043007e2f9c85544d78d662342249c519005e010c01e803f11d6232c4478da5021e30245b2409d887a0044007803d007e057c26684d708e20c7404e40c5805e028e48086b3120902760a7814d11390106017898f008224ea017c02f018a138c062802f09be0044007809d02ba14ba04ec09d002a0184062800b06a61464249805b001e028c2a58ecd16e60c4418787f88a5f005403080c5013a002c1a985190926003c02d80a3007a00fc2fe8d1f0fca10c474b81911d09135e021803f1f7e3edc2218f108927031404e8013008611fc01f88d5118a23a443f838986be3d6204ec09d00831ac442a402f805e200c017805d00b6004400784a50952031425d80410016028c08283d680830044017800f02ba14bc01e803f28fe0c441878389138e20541808ecd212619c402093fc87131ac404e40c59a660276297885a805f14bc02d800f007a00fc29b809d12420d8c06280a31186153c40c881f012e003448c814f005d031602d852f013a14dc490800f00160314050805d0022041414840c5807a00fc02e805f0a5e0d8c18f949b04ce454a04ec537013a2214062800b0d62224a062c537013a221401e803f06c614bc02d800f014621dc2a787fb103e1ac4188800d1126220c249814f071218f4444409d8a6e031401f803d06c60c4c021809d08fe247c3b787e90e5a208c44f852f0992132c21086690a32287c180886a818b00fc01e80c507ef207c006c03f007a12ec02d800f002a018426d84af0a320d4c0518c5d18ce0fdc006843110fe46da062c65d007a00fc1b18313018a002c26b86b1122e1c1c47640c5807a00fc1b18313001e016c051854f018a1ac42978549117e004c26640c58d6203122a7c52f1d9a0c7a062c043102a202423f8013029e203c06288048a930c44297883b10aa053c1c484930c7a211229bc52f0d6a216a297c525007e017402d81ab013a0044007803d0a9a057441283090dca20fa292c00f097a00440af803d007e149429a83628a4b) (ReplayFast.packedGroup 6 0xbd491a8ac7035634742398bb50d2e258c2fb8c9709a2246a07fc2e107d503c6298847f028a03fa077c32704ce157c690401d840e119400e845b051200b40c982ae803b06540c98327064a34bc1fe82c708220fa410691c508e64b4c920801d01e203bc0e9929904ce12241854411937e271c35a86bb08222722163c2c709f911960ca8327064a4164551845b83260c9c19282a70c4a112c503880b0615112e1938ee9092639ba157c9bf060e1aec13389c4832b0c941938193055e06541e0885f0636112c133851f12d1112e185844b08a7371c52d444ba2760ac633282b108f50656225819508e5112e89190ed271e45ec463419581b60b849208f93002e02c40ca8e5887fb0c9c192811507fa11ca20ec1650c3a1894158c4930d210abe1588207064e0c9420e8289055e31e48e28472883b064c19383250782217c32989c9137e1ae435d89c7082345444e243c1862a00b2103c207055f04dc129c19321ed081e192832707820abc2088207064a320c1938ac70326036c68e8ee500a21a5c0b282f512b23adc13384d1238a43b4771852704a61d9a208c325064e0abc1928411271e448a208c32521da45ec12343fd864e081a1e0cec91daa0ac473e42af9d2a0abc75e82b31cfd0abe15882af1cf1064e192832701b60f04271819315e614b49c7912307fa0b84208818f061e0c444ab8267246a27740b286b7138d063e5fb818e882314b40cbc19720f50ff617b8281248211c20c9c3c11546064a1f7d2d302c211c20c9c52d064a41ec29681a70782042c06d81931036099c123869b097a17640b08de507ab48b41ea41938a5a126c25f84bd21c64b4c0b0819287d70bdc140924087d32d4443943dd8a5a41ea1e9cfd513510f0619283c10a5a0c9c08a90e308e10f062968327034e0c9497f82a310be209c0b084bd048e2e8a1d1c49b10350ce635b814f029a2cca19bc2471cb909f624285650d2d05a692486b312d104164328105003a44e40b4401b866e006a0c4d2e9163a0624067845b2651063e8188bf71ea60acc834418d9bf205cc846418982da37946b981731b2505be742816f1b4105b674b8db302f637920b4c27d053903e616894e3053902de9858832809f13ac81f402583120dc4339816d031a063c7838037009e379ca828a791b5a02dc06e80cf1f16009468980f91ae2049c1c38169087a19a40e183f303fe0b547ca416983120dc40c6804f01f2132c09e911d250e19941ee40f98f2e0e2a027c16d031e3c1c0c68797249a0dc43398e9106724ba449181bb1f2a35c40b4804f1f5a03e4221878515d61ca4159852b1f0647147be404f81aa06249748169098a1e5c92681bb124630ec34b86c104d212b4027832a867305b47488dad02f63e720c7c18d0f2e493455f92d3026e06ac16583a2831b05b40c68abf03e506367b7836325d236b40bc8f9c82db063c19c8ac9157e06340b9816d1b7d0ce60c78339157e4b4c09b81ab0747033c1d143398672033ca8283c11b1205c471a43c182e638d219cc33902e6397219ccd771b39063e0a692e9031e0ce4926879701aa0b2c09b81691a3639745938acb02e2043c73f4339a5d2063c0f9c3c11db9063e55f8de706c5062634f869d03e505a619c836308ae369c1d1816907d206240c78dff1c6e287c25c843107a638ba1f4c36308ae369c6e48a1f0862391c25c83d31ee20654720416986720e8c1b184571b4e2c940b48dc9143e12e421883d31fc905a61f48169030e38121f4c339164a0e8c1b184571b4e3a4450f84b908620f4c7d543c18ac605b40bb8e9087470a4419cc3710f2e49340638a1f067211c425984b908420e8c06a81bb07a6346c6b883c1062e430483a43a388e212cc2108797018e0e8c8f78d1d078238d418b816505ed0f0633483c10a9e3ada1d1c4710966108433480c701b60e8c1e0926b1d6d0f0618090d112c50e8e71a835d94920cfe18d89d686730dc43cb924d018e318409b86e701aa0d5c25984b9067e0ce426e81bf1d6e38d45248319022d0d5e5d18d1f1bca06546d9817b1d2d0cfe3cb813706e212cc19c864906ae007e00f924086731a741b441f3958a32da063c0c7148a19b42608a351422053c9cf879322ea4dbc4eb882313d9031e26085af067219b451a802d029e0c740638a1103e626fa19cc5af0612130451a8a1110fa287a02ec05b08ba0172186c52d00790a1e21e810f22ae31ec73d82871ced071619f81c4857f13ac22e4293940a4fbc286423f930e4a02072c2212916507c20881d28113053c5a6402d81ca150c072867307fa0c344f1811713d2039431b802d0b86250c14989eb06224a42016c0e5047e1ac44fb85d90d3606fc08b89e501120afc4f8802d0cd6069c25e8523093a0d7440f42bf822e27a407289cb021e0c344f1865507460d7c2e982bf07da16641f486770eaa1dd422542bf81ca1ac44fb85d9022e27a42fc853d07d60afa186c11713d2039433986b107fa27dc20185d90672272ca50853d061a45ec25e89e513e20fac4f5434f829e33b211fc9b5047e0a4e25e89f70d62039211fc9e513d6045c4f480e5074e053c9bb878d0ed60d3c4f3411781ca1ae435889ed097e27da072c9f501ca279c11f89f3002627a420d803113ee0f044e58293063e119408b423f806213e208bc4db01c61432072c9f5006227dc35a89ec8063))))) (q (q (q (ReplayFast.packedGroup 6 0x2a140a782d7061e03f43764183833e0a643ee87d70fc21dac3c486eb19a20a840c1830f05060fc454641838c7e067c84483f1151a2e3c07e8182854318fc5538be5061e03f477a8183830610e214cd2650ca20a0c4e283f10bce29bc00e9363283e35fca26904b22790a0e77a877102e21d747dd423593f62874044878f0f221d5c3f08651152e2a2c54a82a51531026e149866525aa026c4fd8a1d01121e443f0828305420a6411a81a9002236ac11e42a182fe08d214cc56504690a0e92485ad07e21dc204dd2d5003a0a4c141809b24921dc42f38d7f289a15949a8409b8526007414192d516e60e640bf809b22923792141c1a90cca00447588da5289a179c9248b72806f00dc63b425d89b6004c16e82db04ba0d4c289850c84bb0b741a9856082bf057c18042518506003211cc6b1138d05fe3328372820b069c0d4801d0a5e1802039c07100e623fc42c40c389ca014205dcf8f0bce3eea05cc317004902969a894e70c01026616a8039066603bc00384db00d20c7c42f8279027a0bec81f889a80f300e465d40698a9a0fdc8a88313014a067c0348079005a053418483051282253c395882280f301a41da80a500f2136c8a883230072170c71192930172094406e8e1d1a3a11ea034c54d00d200b203cc5d9007226640529151064600e4300932d0d2d01a68a883130176041413b806913fa130493b89fe80d302ec0828277014a136c8a88323033e199418985d90a9a0fdc01c85df0b8226642ff8d3b0ad615a486180dd0dce3474947814d15460b9c8d787330dd61bcc0bf819d0122030c03c806926a61ef451080990dae0972082d15106260fdc4e989d9098216cc4e78bc113a902ee05284db22a20c4c33285d907ee00e4258843d017627344ec85c11b5e18f42d985ff023e037468e821b251e0f2415040bb814a10f496984db0cca17642a68039021e02ec2e084c50bfe037468e928f029a2a8c78284a51e9502ee05284db07ee0412052c3f701760b8c25e84c1064a02944fe89cd020b280c500863d09e249a44fd40a585c612f40528a11014a0b8c33284bd017600e4258832b128a170c7118e6304720a62052c3250072029465d8333020a0c1a052c35906da0b8c25e83a1014a14f42208a1e814b0db41d0835905c6130433284bd017617641fb8039096218044cf91cf1c66046ca7383e900de287c1f18345014a319a1f4d3af07c71d9414cce3305320f5a1c7c42706810db617184c1097a02ec2ec80390aaa53346a08601071e0db4207802110a10e861ac85b505c6130431e86a50fbe1f5c2d8875721a64d3c1d0856f14350e86192882313b50d6617184c1097a17641fb803906b2253c2e1899f1a7614f45208a2d1e8a292a1acc2e3097a0fdc520832b864a2aac8a843258a9a00b2171c03906660cac2a682e301760fdc16182d5020a0c941ac8a6d111a25cc4068b1286b30e8447783590fae18443c491c8874321841fb8b1e86b32184538880d12e90c964438b2f14e620344bc42e38a9a00e419282e28657153401c832599760ccc4ac810585ba176401c810485c702ec8a8831305c6055c19290e524be2732171ca1d01760fdc24a82e30c7e1a943ef85b1145228dc25f8a0f146a4d3c4ff42e38176454418983f705c60c9450e90db13a90c962dc83a523310b8e4e68a0313fe18f41f141059c46267c08280d9085502ee01c85d90b8217fc20389990ad200441994039817600e2147c31f01dd094e30e8e86830b06142688e44847f050c20e42398d3611da05cc69b0171087e0058e06820b0b5408242078312347a0fec66d0a8106ce34d828e80ab14b402a41938bb23802090c4e51161044e27382be81df03bc195410584ce087a064c3a10775029e432855f1dd100e600e826d04d6029c01c805b08ba08e434b40a784d609b400e80a700ba00e601c84ca81370d6404d40a785ba00e41358353099500e6135826704da007400984830cd21204089801105ba146401c8509071e18543848104807319a4136826b0902044c16e85190c3a004460190ed0ad20c848d482670906240c009843d003a029c17a8121007208a43a6908705c6045a01cc673062e1d0c83b8fd920f2403c813907d0262032401481fd0072534a090c4c9094a4ef401d4113803a0cb4135826d09021a5c2f984130bda12c40908113024609b413584810d2e104c36081210f5e2afc25885ed03650486135826d09021a5c20985310ad2120c00e845f0241041625c803a81df007419640db8b820f6200ec32504a6081c8a88267020a00740c980db064e541468e86970a7a03bc2af823f14ca0d741f4423f8d6a2c1c535823f12e1081e082820684a7064c00e82530e2910462ba881a8563299435d8a6684a70c94193841122f60ac43248253083b0514a354411803a064c1f543fd8d6a2b021f5c7a113b9041600e819301b60c9c19283fd020a0fac40586252a0a0a9a082c26b04ce0c9c225813d020a00fa1fec1bf003a064c193841105620ff457e4411803a064c38a43fd803a064c19382b10f410fae3938e4316010b1e1878652855f0c24188896a820b11e434b8397098604120cac17509aa1a5a00ec01d027a094a00ec01d064e217c0ca8207832601420cac327083a065400e832710be081c19282f505ee03fc56392f3094a063a103c32501fe064c06d83270502) (ReplayFast.packedGroup 6 0x217c09e807881ff0b5407f80dd00f103fe07484130d2d03a613c80e9218e09e407482a7028e0aac107841881d30504074841904f222dc07c40e9916e01e2071c2130f4502ce0a18042811b177c4bf4075840e05b40c8816e809f39442f38e5e80870074191804f011a0fe406a875d0e0201fc12b80e3008601d426b8d3c80eb0c8c027808d07f21d7438080d500fe095c07180430b9208ac03a801d01660b2c27180a306a23d240b08a8f082e12f40e991290746151a021c5c908760a5c5e5816100860bd2071c04f011a1c043ae840301660e22046c323011a03a481f80e3018503a600e808d0aba01d41918233009e54440b1860101d2136c8a8811101fe25a41638ba3032f225425283e1084903fe8a884db099212940cb40e9811a00743d98600818330b4060817b1d19023610480b3009e0c8c00e80ff013607e4074808c8137139481f408d841203fc059804f2a220c8c046917b26c608c40d4805b0a5a139425f84bd2632026a118d03f00aa4c6449380f58ee24222046c20901fe371c10480b301fe013c0b1801d035208f429684e51afe135c34486830ab615941ed80f50bba172c046811f05e6018423083c6841302cc16f41f982c60584a5691b9095235fc12884b681ff013c17080b32a220c8c00e80ff041209649c781f904610966547912904632a6c136420999aa4e140748d3923722e8a07fd24924a603a69c7824a80eb4dec027c04f25d2013c06a80ff09ae03a4059854905960c8c491801d041208c403a913d25aa137ca4242318646013c06a80ff01d2346c5518549064607a434483a31a5e43c483b83690bce099a104c04f01aa03a41918d1b1246082455183a307b90826191804f01aa03fc26b854901d202cc165892305be4e142b2852d0b36074c00c8ce881ff013c07480d50646346c491801d09ca03fc11884bd041108c606a83231a36248c07f8e8d1a720f7207fd3bd01fd08261918e8d04b501d69c2807481ff494c616817111c503a60278923003a03a43008d3d06a64b54107929281d3013c49184db0f65013e191801d277a03a4119855d05f225646f2804f0c023b6c10b933505be378c26d91510173134405c40e981d2037406780b3064600741048edb0be209642f3932b21a203fc0fc89dd153637341188ffe84132a8c86880ff0b464922074c32301d208248688aa281d34ef4191801d01d2379402782598be238d476d85e7103503a60d5832301d214b46f242098646007412c8959009e03a457983568167082405982db0185082616d924d041e007410483f90eba4c5489e83b7097a07a2104c01d06460824135820f05b6085c41e82e101863a34136c9dd1b9a3ffc136823184622542136d03b1e620aec80f426b85b6085c926820f00da0074135883d249250b40618d7e84d700741fc875d28ae4c5489e83b7044212f41e940b385b6085c926806d064600740598d1b04d6494c2968d7e84d74ba41358c3b286a108431484bd066d09ae12d833911c5096e40d85c71f3902ce16f8217217e0c8c00e883d04b202cc8f5870901d2005c02680b104b6099e40d8e5c84b736d42f1908a84b3256492480ff15e6168a11ac353207d08ce66a899f0a925122059cde50be213a46f180b31aa907e6191938f225106d6864900d051a41820c6cbfb0d6a2fa2074d10323d603a417b4179a90a0d82094c69b0a2d00fe098812904ce09ac00e803b028200fc26a8397073e164c0bc80db291105e6098801d04ce04a401d9455163904c6094826704d609b401c801d036213bc2fa840308124a5c2f78353031a1494098810102f1063600e803a82f30cb458e8163024504c600e8039036204a4277840304ce4a5c9f38b1c8253007401c81098a5a06c2033c039066100a6098803d195a019c0848029036a48d49178f210c3a18941ad8d908213019c00e8d5a80cf019c084801d03f10426033803d05de05647a581291b42209c190829d0211019e01481791d0a00f47a58d911e42019c0c6417982f200f4117d30722060cca0bcc17910be0c8c0fccd911e4105e601e93071e4205e40fc8e19093d07e601e93c325e905e675c8f4a826300f47a592e91b4204a60bd81791d0a4c1c7904029807a3cdc7a58029046636841fc8f21045e3ca470c8d90805300f40ad8f4b03f23c84014813102523d8ca2a8e8480533d2c79b803d02b607e47908037005200f40ad8f4b066607e69839477031a3a12014cf4b1b2205e43ce8da11e5251d401481f91ebe179c9ed838728aa3d8a033cf371c42009c11580d506461d7479f812b00ce08d440b8dd91e5d08d61bb81bb1ec60e1c1c18f5f079a3d5a033d24d1e963cdc71080bd0456019c33d84e31ec506d67a5822b1e6e388405e93071d0a0a0c06a875d046a172412d8f3f02560a240ff82590e221c94164818f036a44a43d68aa284b73d2c710822b017a050c491825b17c6085c1078f651e52178c14689c484b7133c1da82cb07120ddc7af825b105108d69838e8505063d4c91794ad046a005c2808143245e058438084bd048d0a0e0c68f4a846b3d2c21b818d82f636820c1c18d1f7d02a6358927a8137067c149809b046a060c4fe841b050602a45a58a7f16d616bc07e835f243e3bd477883430bc24c6c5e440a993fa16bc0548a8314fa053c16b865f06be1b743db40a98c0e02a43eb428396da)) (q (ReplayFast.packedGroup 6 0x9e48ac8084813b1a7409c4091a13642442188ee6808301043cd852905fa0ebc1d880238502008a040cd270a16332a03ac13d1bce43dca7b4037806e1f544ef4037862a277a013c1b51ab1006e09a89828027226c0408432800312fc25d80270036004c0008037007e14b451f8a1914ba2a4431b81d10f22356c23887e109ca058459c8e0f12aa2e9c0ed8296806f12ec25f801b00261ac451e8a1715221e443f7809c8003006c00984bf097602dc01b80ab0036004c01384bf0a5a12ec000881f02c251fc030830f04722722000c14f006e0c4c00d803f0026009c25f852d0976067c27284e306460414300853d00ea02b4548878f0f261e4440086f50fc21fbc0cd81250122507c906809d0d6218dc4f08a51167202ec2d991450a0a40e483786070702000205dc67b056640d204eca5d244e277a048c16102a2045a03ac323029e01d40b08fbf1f36054433d8b1a80eb0c8c0a780ab007e177ca0f920d01220c4403a8d011f7e3c447cd8f87017a049c33d82b304bd024684690610cf6285a03ac30f00ea1ac404e8a9280eb02744e34037803600fc00980270a5a12ec21e84cf00ea02440a781d1006e395c0fc8e3702c2398418780bb033e13942718323162239b40928e5b070e032c33d81ff119a070a05dc061136d01d600d852d097601d425d84bf0036004c05b4075862600fc548814f03a21e4c71b86f502c20674730819f02ee0ccc03091031c11006e00d807508fa1434334928f0a5a074401384bf097602ea03ac4bf03d1006e0d481a709c613942968027097e12ec0f48669251e02cc9f78ecb0d2e0e4c29b836f2292006c03a40bb9ab6207c0b080bb017e3b2c74c8696825b473c96784ee82474dec0c4410d8312207a05fc69f05e24f9c0918cca81771a7c16e82db06520e2440f8dcf1995009e55f8026816f125c51e40278a5a02ec0a58189004e38240b88e60804f02ec0a580270122117c22b852d097602fc272834b143a02dc0c38348817f02fc7788171210902fe1f3816e8177117c29684bb01763edc6f480ed248233fa05dc4570a5a02ec05f84ef05c23eea05fc4bb08ae009c29684e5017e0d2c7df8e97143a02dc2188fb4817f139429684bb1bd2332a05dc0270122115c29683ed07ce0f94277801d017e02ec2f3937b1cad02fe296845709de04dc00e819f004e043425f84bb017e19cc0d486b10c6e115430081051c1e066429e8c070de21bbc2d988010d8648142838b39068606e44d18179252502fe296845709de067c013810d097e12ec05f81990dea1fc460790df15f102fe08684bb0026287494d8199154e1bbc18780fd02f9024625f84bb173a1acc3588b9900262e6a013c45f08ae14b425d84cf02da4ba46f4809109ca04dc06a801d017e053c7df8e371f6e3a5c7dd8f8f0176009c0968aa903de08040518fc082df3bd40b89088817f024400e84e5097605b46f492e908be115c296843d099e053c7df8e371f6e3eec05d8fb506fa02fc1f3816e812314b40b692e908be36e425d8de90122115c21e84cf0a1a0fb40a78f771f7e3edc74b81a103460df401380b71f6a10c419a86d1068e4e641d28b4d0b6a44b20b6c52d19960b84296814f02d906ae13e81aa84634acc4ec407180e2349a112c6db059d08766878696837b06f49a3417f8a7a05fa109c06913ba16bc10e84bd0676084a10ec06913ba0c3c32085af03622752109c31d22f610f40ef8adf15f61f1ca97853d02fe2762108c27506320b9a0dec1bd0b6e191410e82ff04ea1cc439788010e161c6485e91a7046e229c14a838503fe354a107c5ff0e920afa0b7c33502dd0826a53906c840f14fc28141ab8ace08f20cbc21709424c5a09ac207041204d41aa81ab0d6e065c016936d14a9065e1038209026a043c33186b7032e285a104cc5f03561adca95420798be06ac35b84bf146107e62968e2083a347940c441b1829e477467641ab8bbe07a2023c243008d0226044874b0779065e1d3841f0b5e0d7c1428777089905be1fd946c8263063c4e74123848a373a080d47725aa006492882a881d3044c20640e3816603ba045d24123f60cca038c291079e079a030c06100f200ac286807120d60dc2038c02b00c200fc44d827905f6143434f819680db3a140c58e0880c300fc03c82790056226c17d8601037e1a7ca2a82a7028e4b7c24e829e805701b4030827900e20a9c01584ca80e3038c13c80e900e203e404592ff077d03a6074813d046903a607180e90d3e04c4015845d06a603bc199803d020217bc2fa81228263018403684ca811709e404540ff85a60b4400a40e380c201b4266408ba49a03e2036c06104f20c749b7867524fa03bc3f593810c46169c169802b002a395404584c480c309e403082fb00da0b4407c809da60e217a036c13101fe0d4c81f81b080c304c413c81bf0b4e089c1108225013a018406f80e3072a00540e88e55053a0aac011832101ce49f2030c2790b3a165409881ab08b2018406e832302de0052030c59d04f204c42ca81bf00c206ac22c866f040e01b40fc42078b3a1a7c11083bb04f2165422c82f101fe14248058333287a081c27f82aa840f0a6c14841f984f204c407c8014835704c40d58353207e0cba0d5c13100da4c4c0d5802b01dd05be2ce8595053a08442fd413181d20b4c42f813d02620cca07fc0ff05b2) (q (ReplayFast.packedGroup 6 0x12ec0b08167176904be3848eb3226204bc0bc83eb06ca3cb40d181a5143e03f47648e03058a00d40e1837d18723b6203dc321007201ec3c1866901da44c43498697003a3a7442e8a8f07ae507a0a2cdc71489040e72581871ef5031e1b2846f0f160a2c63d818b1c9501260a292e90206090c09f822104ca098401c805306420074063804902ca1a5c17d8de9197e05240ca89150a1a3b2c265404980b60122063c14525d2040c121813f04420994130803900a60c8400e815f018e01261f581790902496c502804906ca0a1c0bb8c5c818f014c01c801d0642040c1308265027e08840a2815f02f2090c0b282fb018e05a6252802682bf017402d830d097605a40ca4145820604fc110826504c200e40298321003a05140b286c105f6057c02e819502ce12ec0b4d1570df605220b3c2210d3e507c9a092e3091213320afc22102ca0bec37d8af0828b040c09f826504c2014c00e848100b6088426386fb07ad04fe029831e820700e40298168818f0c84413807f01ce057443793e6808f083402340ab871a3c248924049831a1acc35d8bea80130024332915122f6012405586bb145e294c50a8a2308ce106c31f856d17da09d429e8765138902ae0048043018e02ac51540c780862842055c04322f6290c00480ab0a22077c0248043137e09d43208a1f040e140c0bf8a408093002402184c500921aec0168665001245ec8a889dd02be160402081d122ae356c6c180b311ca063a024c049005a010c8a880090cca057c0638a2b137e043c1878103094a455c0ce8f528207002433286af0b3a454402182fd004a2a940ce40c795d6084c15840ab8086454452240498012010c2624009818e45ec081800913e213cc26091510d762cc458c80bd13ba2d0c3308049164100268a884c1001228ec08180bd13ba206c5a18077a54e0ad2004c6650982040c06380bd027e45440eb80ef00124b3c00e814500ee05842d140778156048430a400981de04fc08184c10cca45ec021869b065e01dc0b3800906f21d349ce86bf0409075e08191510086075a063c043018d04fe22b86650982040c0b0804309662afc077928f0166349a081c1dd08ae1994357859d22a245ec03d8103027d077626086650d5e16748bd804322764b0417a91e5229218c40ee84b301de05146ad41dd8d1e525c23141998332114a0cec1dd07d602f40bc8199033a1aec2d78beb0cc609cc3208a1f0c0e106c3ee842d24fe1dd460a8c0b1831067605e817907d630745fd819d0cc612346fd41dd898a075c05e92c101de479425280b328fd075e1e0841083330cfc18d86a7033105c683d8ee702e23eca043c0870161071659f86bb1689070635a8b3a836b00fc60d41ad828a03ba0d0c02d145e288ca968a3a833b0fac08786bb0319066635a89e0832f179c7af901d206641bc0d681dc828b138c4388197028a43dc30080b305aa0c2a0cbc14504c505f6034816f01de0c7c76681d70abe087490a40e5863a4cac926801d0496073c059817d1bca009c072896282fb0c746e3858082f30394556416f85aa02ca056c3011d5e071204fc217043e100c04f80ad09dd05b62e1806100563b34a4d85ff03b61d74296948482a303bc059832e82970c740214147837e1a7c13c8202822f2ff470a8a5e811302249b740e58d760ff203bc01d1865018e5d78a5c808712fc8bd804300c6277403b84bd147614b45f980e50a42285451789c52a12107c13987910af5039640d816101c901de25f917b0086018c52c84bd00ee28ea072c5c71f6501de5298a1510ae28ba031c0e50a5a12fc8bd807722a20cc49af806306c604b48e781970c01018e4058063237503964058063097a14b425f92cf07dd01de00e8117097a45448bd84bf00ee274c4e789db13aa215c4ef407780ee0f0425f80e4824f14b46934117808601dc25f881b01cb127425e80e522ae4d5c59240e5a1c605841b140778a5a12f404486af0b3a447c96082f501de45248818f350019010e8bd84bf0bbe077c09a8665097a4e14296858d0b3a045c021801d09de037c09b8011167a447c868851507fe0392021c32f026a177c2968117097e077c25e92d322f64d840f68665099e01dc0218693037e063c4e982131365010e8bd823f270a167488f804280ef12fc0ef8135270a163433286490a2a01dc23d4117826a177c29684bf03be049c27784bd02c2199408b917b028e0b740e04147866204de34b8693073a4572093c4bd02c212fc0ef811709ca007496985a2822f04b4967845c820747f4a8791fa8197414479b844320a9025e030810281130c74031c62505ee19b48ab8625011219ac0778665026a018c04b801d05ea157425e852d13ba45241ba810f1eb2294c1af8a14812f19b48ab8089093a189404b8d5a8113199418586650111018e031866d0c4a0c7491a8948812f48c48f282fc80c7049c336806314550226065805080c719b403189fd0112045c51740898bb200fca504063824e19b451586650cda022425e822b0da628a4309806281130c741da822b0cd619b431280cb01c209eca8684bd01120c4404b8dcc81132b6c577808915d1049e33290730cca032c2678050822f199409a40cb863a447c015889b003a018205fc6bb0d6a296a05ec2d501dd02ee1b58c1e816f176402985fe815b0e7c0a3801481571a4c2a4868e810b) (ReplayFast.packedGroup 6 0xee0168371007606f4034403b9d6e26fc0818b3f007611d4108871d153e2b2c50f8b17041a489c0dc87e900ca1b0c8c68b3684232b2c3f882b682073adc4df8103149106f675b89bf0b5e09d450f80fd16de375c3eb82c321a631bc0774103829a190418c86b308ea1ac410891750fc61fc4328876f042a197410b8103021e04645b888b5037a261210bc09515f5085635485790d49084e115896929a9083e82285e721110836187875082fb08c44a0401b8bbe006a072c5df01c900160be8004813f027c002403b8bbe00ea103c499000905b60b68004807f00fc00240ad815a00120ccc5df0331036e06d8004812f025c0024095812a001205bc0b7000901d603a80048027004c00242059b520012101c20f000908062ae800483fb0974002402b80560012094c129000902c6058800480cf019c002406180c20012084c10900090296052800480d301a40024105820a0012078c0f1000907e6a6f8004814f029c0024099813200120bcc5df02f107de22480048327064c00241e383c600120fac5df0721002e005800483df398c002407380e6001203cc0790009076e0ed800483db0eb400241e987be0012090c5df024102be2ef80ae83bf257400241dd887e0012047c08f0009075e749800483a30f8400240e98bbe03a20e2c89b0009070e2ef8d9a83830f5400241b59c0200120d1ce0f000906867668004833b45e4002405f80be00120cdd447000906562ef8746831b177c5da418b89b600120c3d215000905fe911800482eb424c002406580ca0012003c0070009059ea7a800482bf402c002415786f600120aac4050009054e9498004829f2f8c002414ba6fa00120a4c80b0009051e3da8004828b12c4002413fa236001209dc55f000904de2ac80048267155c002412f8aaa001208ec5d9000904662e18004821f170400241038b7e001207cc56b000903b62b4800481c3177c2ee40df8bbe105206bc403000903462058004818f102400240bf8c020012044c089017d02d601f80b4817f0014024c0490269008e13f80228177310c1e140b5826a0012058c4db0a1902a621180ba812b00fc69d408f807e1d8203dc11306fd01de1d7838e80e700fc269405f8b820ee2019c03301dd00160028a2280bb00c405e4033808e0cca018c04719750016002805d14b5001602f8a5900120c744ee8073098200c40198009062628bc13b863f08ce499c3319269021e1dcc3bd858709e613d427b872d0ed21c8c04a951705820af40a9815503ea0012039c05f14b200244ee831d0c7e068402f8a590012277418e803100120c4c13b807300ee28ea039c66505aa1d949438bbb03fa28ec217884e80bf1ae4019405d8d6a00ce02f805d099a0174517841b00be00cc7ea8073148a18fc03d89c50037152c16a830d260e006a03dc9dd0cb609cc8b2857b14a61de46058a4d09e216cc2c24073805a017c019863f063201cc184814d149e1fa445d85830af21b24174405f80ba01ec522805f097a2f9203dca4500f6017c4ee81330c9501ee0a58a4480bf29140a58073148a010c189834f0f221f84016863f0612017a039c05d145d017e95588488067017c606805d17f624dc49c807b0066053c222834f135e1e3c3c988010dea03840398279245e526c2bb941f13ba0c4c023864d184617343d8810f0dfe066c79b81b91e5e11a423681a322d607dc4874073981a02d45a2403380be30345608033168a01745fd8073011d01ee2968a4480bf01745fd8a4500be01ec4ee80e1021e14b4014407b958201745fd841b148a0c3c07e807b14b211ac21a8b81095e10a476f407b80be01ce56080fd061e01745fd8a4513ba01cc4d782210df614b476f4073883609cc331857b0ef216ec3238585184613cc96c405f80ba2fec5a2813313b900ce0ab8033060609d42bf857d05d61cd4a2d401b8666006c077405d80022912029c61f0d25012618e8008806f289401b8a30808f00fc0298047003704fc00e801b00922ed4190803904f203e40ca850d10be4a6c0299455061a133200dc0490072007400d850d01be017413c80f904dd006e029801b009200e45da88f5028e123a02ec13500a6260a024c05303d2017413282610072014c190801d00910176029804680b7217c18f40498a6a017402d831f026e0654737857700e5011e05f8144807707040e24039807e00e409a8053008e012452c803b23ae007424e80a928fd012601c8047007603b4000811c808f014c0da403b807200ec38481350642007401f8aaf1a4e37cc52c80d708ba19e409d8c45042a0e7c00a403b803a00ec502845d021900ee00e812680730074024803b0072011c08b92e9093a2c72023c039007600743848126807300ec024803900a60c8400e817900be1c241488df325d22af402383650206061c1458e8e80bf00ec024801d022e034497480b11da22aba01dc07b00a6132c03d9157003a127419093e7018e121c242805f0075031e34b814902ea143203dc0490072014c190801d0cd201ec08c91d727ce0154063847d0a1a52f434b80df0a6e04da063c1790766031a08cd0e3022d01ee19080490072014c00e870900f6046423e850d02ca1a5c06f821504de1eac18f41198522349c1bf8457210e051203dc0ed23ae0c842288709087a012401c867300a60074898917d02ca01ec097850d0232)))) (q (q (ReplayFast.packedGroup 6 0x2c401d80ee81630c4c055c03f01de0cbc0a88201223d00ee0b78134802b0054189803b007e0cc4296800126be0434000852d001602c201dc03b0269027e8e7836280770c4c00a852d018e00ec04480d680770c4c05e803b01120c6c00a80011466027c320830f0a5a16bc0d88a3f0082002c8ab91e501560eaa01dc08906360004519809f0076154452b8a19088e289a01dc52d002a0c4c0448001013e0c6c4e0830f14a228cc2d981b1147e01048ab91e500750056189801501e705bc07740d78d662782031c4e302de06ac34b40158002139426f81a9034e00741898089010a034c02083f9112204d40fc80bf038a018c06b8015223e1ac410990c30166063c4a040d78f7e2822069c089037103460c6938325964e441eb80bd020d032e01f8201064647bc88f90be818f07f403340bb805600fc03081c505f64c1c05d911e816313bc28980be812335fc05f400b81621394048800b008e32ec11740b189ca14b40588ccb043e373a058c13509ca0344063803301fe440a048c00101a61394296804f80662e4c6ad400d807e0cc2005c04701a613842968ccb1b9e002c0068ce30d2e178c8fe85bc801b14b46659475009e373c1e2816307a2047c000807f08c21cec1348341001a0f1c0194073800202c404880730a1902c629680a5a8aa13ba048c0910a5a00040b1846109de50a42de85e319c60934343868105de0202048c52d25d2034c04840a3810a0d9a048cd350bce34da03bc0430371016602c875d09762244983804509be138c2728135003a069c0d4816f0d2e14dc98d80770122179c07a40919222032c4fe40779b1e028a02cc1a9003a01dc02284e309ca12ec25e92d3026a012c0b7943502ca016203bc045026a01be00e806f09c6139425d84bd25a605bc0b286c1286a01662d391ab05f60c7c2d1404580460c3401184e509be12ec25e8009008a00fc0d1850f024602ec238404581d600740d1402389c6139405884df097612f434e93070eba12a401f81a70352041405f864f014a00540118671008a362c123809100b227ea011c1a909ca00fc05f81a702b6041405284bb002a4c6c03b84bd09c602c4254869d0c9e008c338804480fb39bc0044057826a00b2021c08900d212fc021802d023a1a6c0b08009037e14b4355852300fa138c2728323007e059c0d481a7017e04b40e08015218604cc157805701e619ec09b407d82c2035c03e8d2681af13bc06880d702ae2c7201bd45d006d04de79f8e5b03223e6a099cf4b1f4e06447304037841227ea00ac13702660052016c4bd098201a41b88089005a1ae401b412b80d2076208dc327040103360668116801f003c5fc822903220612079cd9f02e63e147cc82b31e1d033e1918148819307fc11240bb8646016a05cc67b00ad02b6034851100920022055c5e1017501ae067806b023603746898d831ae202e4035811b019e360c6b880dd1a260224268835d0049021605a808500a2022404282210a5a000405581350232067426684ab015a030c3ae81db07b102b6110819d010a0ccc85f814f07ea4bd406b850c81570224054c30d0371021609a949b0152056404286230442447c02380890aee0464056802b02ea02fc030816d0cde07243cb85728153526c054885f197e04d40d040a98442447c191813500c1027e32989c8809f01fc11082410b8a0024a5684ec809b002401f81190f2e4934026804f1246083415182a7039a18ac10281bd0191013e0268009007e04649268797033e06740a38cd50436169411181cd0802013c1f680dd0dce343c07f820d0a020a9ca5682710c4a01d40a48193062615cc0548371005a053417687330d8e39cc26c4075863e091c72e83090059013e01f8cd50335013601f813d00ea40fc2ce819a8077358404f4009801202cc02682110012013401d804f1b0605842608dc6809f00240268797249a02cc01d94ad151e058409a804f0d2e130423d82ad0c924be44be404f809a371a01ac0c1026a013c7548673006a02ac2f38ec11ba2410c81b900302560e1c0fd86cd0a5502ae8208cb310da24fa026c04d0076058425e831e81431a5c09a80be809b038c004c0a1009a00ec0b084a5001200cc881849b1d110026021800900a10286026806c813f4da478b406d807e0cba026c03b02c201341eb910300650136026803b02c60584255806d04921ab418f404d807610dc07985c502c21294023803300da44f402680ab026a014404f8152809b00ec2e2843719c606d42f18aa3009901b601d92e9082e171421b8161094a011ca3a80a100da02fa050c03b00fe02840358161006610dc07984a902c612da036cce3028a322c0bb806c828b013467085e50eb502ae0b08163078e1a2434184a70101024e99a80be80f701a40a280930992166c03d860a807702ac55182150a5a00ec11582910e12281408b91cf210d08ae0558aa3042a14b401d92e9022e1fdc03d908680a7185c029414b8346052a10fc13501ad02ae055852d042b2a8c7d3814d005902ae0598051041a007455180ef01561a6c35583f3043e085476d85e70be1085600e80d525d2318410a421f8f2e070a055c0b3051d007e34b80ab2922007c765421d9e763e4c0c88e58842f00746c18d1d08ae033c10acd030bce355a108c051041b01a414741bd823a0a3a0dcc4c900021332081d3bd0065) (ReplayFast.packedGroup 6 0x4340018027001100a60078043163a01140dc4027801e026400a401f80560052007c00f005204d400f829300ba003c00f8001005214b409a8027015a00b40dc4027a60e029200fc135001e00a40178027003e00940238072803f04d4007801f004f0004013402f801e000409a8027024e003a016c135001e14b40008d8300b201bc0d4804b219500a600784e5001e044c0058d27005a002401480d91b021bea016c00f005e2afc016402f8016044c693402d801e002c09a802925d200c41b14029801e002c0898b1c801f003c09a4023800600240df8115013a06e200dc61f0036014a007c00f0052007e02e80088037509c259869d0475003e00780f300060c7c09e911d0d361994127400f801e05bc077800f000600240b7802d003e016a007c00f00361294016401b805a00bc2658421004600bc2658ccb001e006c0fa808d22fa2042017c01f0059008e665802d001e12a400d80d90736037a00dc00f004600b434e803305aa002401282ef008e0f1c00d400f9a4e00b425c800f00e100b6011802d003a000c926816f0012058415381651dd2343c0c084b318e61dc2016c51d005301246e34023804600a40f8805519964ba46f4947e8053008c001800902c239bc68782168047008c00f84ca804f000c6c1807c8047008c001879702de00241538027094a070c10b8164804f1e5c00e81c3041d008e334869d0046009c014802502b2011c0458ccb25d251fa014c009037e0202013c4a50047349c14880e9001e079a00fc4c10159006e6318177185900565038011826a076401f802d001206fc0b08797249a06cc026801101de006c355833d2a0a04f46f380dd02aa02dc0ef8bbb021e4a8425a8ca50266005409b401b801204d40ec8011009a49340168161023a1a6c15188650202023c4b28d0f0966379400ac0b9030500469268797026a00fc06783230cd60b340ef400f801e0b5400c8032801f003c252801907da0024502802500721fdc0088c5325d21f9a008c0bf0d1a00ca007c4a500321a741f6801503b200fc05f8187038a03b402e800903da00cc00786fb002204444b180cd052100562528019002a1a741f68dc3001f00cc0b580fb1afa04e4974800e8033006400a84ca8033005400c800300122eb400a8a068033000c18f81ac802b130405680568007000c09a8003010a00541fc8025064600644378051018601dc29681d700450066012801505de000c04480190176014200cc025002a0bbc0018085008e02242728105017e02ec9a94015811202a401280030646011c044805104f2217c17d813d207e30bc0e24003804a0c8c023869f00064cac00280150d2e094c7328d8305f619a4550859d0442057c40e81d50e6e14cca8382190902281400c4015800a000c012832300524fbc00a80191a3a03940b28d8105f500560128323005e006c001803d0946001409d84b9021e00543fb8c61003e495200ac089002a00940028003265648340148323259e4fbc097813b01f2074c0ba80270a7a087401a80371ba6072c3ef880113920a2c3de817c806f374c35a81cb143e1f5c07e90b5119100d67478e7d0322380a017c005008100a600d80c5000600140448aa10995006e04480050991006606a80e4800b0094001932b0ce60c8c02384e30352018c0c581650d2e021c17d820b0a5a1394000822125a61e7c0cb8d0080070094191804701120bc49bd8005034e138c0d4806303161a5c29b88e509ca034c07080030036544402c85c907f2240c0db82b9006900160128323008e49343cb803b05ca544400281c3003203040dd869680331a7c012804706460bbc926803b05ca544402080050cd21e5c04480290d82207402a801912f900a634f844f04990016012804100760b940028323008e02240ba83f905de1a7ca88937b05c20bc42648055005e12a40b48029006e1a5c6878090806f0194339824d03ba007c09281d7006d010604484ca806f00dc0208dd5208a05ec7624041845a032201dc797249a00140128323008e0224983805b03a6073c324824b03761a4c33484ca800b4c1c0128323008e022402d8005036e49340f580550031009e4b486b512c50066013801901ba02440bc812e803305e40784005835e0064010802505e20bbc191869f249a1e5ca0f800528ee1d740dd80d51876071c124869700aa5244a4280af03b9001692680250646022402d80471b8e0012012c04101e60cbc020803b011200fc9c78025223e48bc113849101a2131a012c03f004a00540279235050203bc88185711d11013e0c68f430db1010605a832f026a00ec06580ee807714b40128001007600748eb804e8077009400091570a5a02ac02091d51ab600ec05e8134808306a4197403b804a47540009157001614b400a81a709c602cc05080d302b612ac020834d242e265c01d404180b2034a01dc51b02610096012852d0082034a012d27d002a022434f8025034a00ec02084c71fd6014433483f3031211c46f580d518c100ee93e80e324fa027c01f8051002a0094868803b00ce024c3a6409fa4fa434400a809f003a07cc0c6810a813f49f402890d1002a027c01d80b3249a1e5c81f8d0f02420654373813d0d8205941e583a901ed027e00a8025034a49f407180ef0e9a4cd4631403b83c22b2455f809e802b00ec189806d002a02240cc403b8626)) (q (ReplayFast.packedGroup 4 0x7bc004819d03da01ec0bf401180260074941800f002e010c0348010802f005c00e801b0522004c9418023259e01d200bc013003a4a0c00d800f003e4b54a3b810f010604a400b82af257e0c6c18f81710a5a00642594017801e004c00f92d5021e51dc0418129002e4904986801d25060c7c19b401f803a006c00780271a4d0076009801b001e002417d8281003a4c340018d270212081c0f0803f0066022c05f8117266a03ec4b1401d8012006c00182908027006c00785a50b3a007400f80130521007e00e801f0b4e167400781e303de002200ec01f0036169c2ce800f0056078c00e402b805600b60018008805700ac007818a8057003c926811b014d007e007803f0056014400f81c4805700ac007803f0b3a165409f402b801e00fc2ce8595003600ac1018d26803b0024635859d001e00740fb823c803b003c02640138776004a00dc01d0a5a006a013c05d0211006e00e801b001e042403c81028037007400795050f2e000c00481bf004e00b4034801b07162eb418f806a805b000c00a40278006009a014c2d50029009e0b78014803b00a40138de7001e010c014813d003a026c00081a301d61332015c00f03b100a60138abf25d2207a013c00f004e2afc014810d027a0074a82903f029500a6007804303f206e2013c029157e) (q (ReplayFast.packedGroup 3 0x240008028801b003c006400b801602140078119000a009403082ef02c60004019803f284602548fe84c9099612a4245825506f20f1c9d58615017e008435f400b801e01840008051001e0014012806105e20bbc0b18001006600fc11780551996512ca3a805f017e074425483c6800314b4007806d063e0004002800f012e0504005850c80030004002800f007e0ccc0308ccb03fa42fc0514001801e00fc002800b017e1434000851317fd001600880052936003c0098043003614b418f824702e10016009801b0a5a349c0098011001200140424013802600b400780110026526c0264013801e076400881190026) (ReplayFast.packedGroup 2 0x80030112002a001c0030003003c0028001008604aa000c001000b00240068005001e0b5400380ee801b00140b08005001a01fc00284ab2372003c00a81e90089003600294ad095646e4007803f0012057407381e50a02050c04d80bf25f6036c02c80148003002c18f800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32798 : (runProg 6 (evenMask 217) (s32798,get4 s32798 0) p32798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h23 h46 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h111 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32798 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4142,Z7501,(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R (R Z5251 u23 23) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2068,Z5820,Z2068,Z2068⟩,⟨(R Z2910 u128 128),Z6886,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4334 u91 91),(R Z7743 u94 94),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z5356,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,(R Z6132 u94 94),Z2276,Z2276⟩,⟨Z3086,Z7047,Z3086,Z3086⟩⟩,⟨⟨Z469,Z4608,Z469,Z469⟩,⟨(R u14 Z1506 14),(R Z5493 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z5112,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u4 Z1831 4),Z5704,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z6735,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3727,(R Z7322 u94 94),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4196 u23 23) u87 87) u91 91),(R Z7578 u94 94),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2121 121),Z5856,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z6913 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4397,(R Z7804 u46 46),(R Z275 u78 78)⟩,⟨Z1334,Z5386,Z1334,Z1334⟩,⟨(R u111 Z2322 111),(R Z6196 u94 94),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7071,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4672,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1637 96),(R Z5547 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2634,Z6502,Z2634,Z2634⟩,⟨Z3575,(R Z7198 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5169,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1865,(R Z5734 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2748 117),(R Z6760 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3780,(R Z7355 u94 94),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4229 u23 23) u87 87),(R Z7646 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R (R Z5292 u23 23) u87 87),Z1108,Z1108⟩,⟨Z2193,(R Z5990 u94 94),Z2193,Z2193⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6938,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u4 Z345 4),Z4510,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1367,Z5414,Z1367,Z1367⟩,⟨(R u111 Z2439 111),(R Z6278 u46 46),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3325,(R Z7108 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5058 u23 23) u87 87) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨Z2668,(R Z6552 u94 94),Z2668,Z2668⟩,⟨Z3641,(R Z7248 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z887,(R (R Z5202 u23 23) u87 87),Z887,Z887⟩,⟨(R Z1950 u46 46),(R Z5765 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2782 117),Z6787,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3835,(R Z7393 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4260,(R (R Z7693 u46 46) u94 94),(R u68 Z163 68)⟩,⟨(R u96 Z1219 96),(R (R Z5317 u91 91) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u111 Z2234 111),(R Z6062 u94 94),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3014 57),(R (R Z6997 u46 46) u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z387,(R Z4564 u106 106),Z387,Z387⟩,⟨Z1447,(R (R Z5461 u91 91) u103 103),Z1447,Z1447⟩,⟨(R u111 Z2485 111),Z6350,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3422,(R Z7135 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5080,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1787,Z5672,Z1787,Z1787⟩,⟨Z2704,Z6646,Z2704,Z2704⟩,⟨Z3692,Z7281,Z3692,Z3692⟩⟩,⟨⟨Z941,(R (R (R Z5221 u23 23) u87 87) u91 91),Z941,Z941⟩,⟨Z1975,(R Z5787 u106 106),Z1975,Z1975⟩,⟨(R u64 Z2876 64),(R Z6842 u94 94),(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z3878,(R (R Z7449 u46 46) u94 94),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,Z7516,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5257 u23 23) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2073,Z5831,Z2073,Z2073⟩,⟨(R u57 Z2918 57),(R Z6897 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4348 u91 91),(R (R Z7755 u46 46) u94 94),(R u65 Z214 65)⟩,⟨Z1300,Z5362,Z1300,Z1300⟩,⟨(R Z2289 u106 106),Z6142,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3093,Z7055,Z3093,Z3093⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4626,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5500 u91 91),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2585,Z6442,Z2585,Z2585⟩,⟨Z3530,Z7180,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z708 15),Z5135,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1837 4),(R (R Z5713 u103 103) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z6739,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R Z7333 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4209 u23 23) u87 87) u103 103),(R Z7592 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1070 u87 87),(R (R Z5277 u23 23) u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2128 121),Z5865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z6921,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4470 u103 103),(R Z7828 u46 46),(R Z280 u78 78)⟩,⟨Z1338,Z5397,Z1338,Z1338⟩,⟨(R u111 Z2334 111),Z6214,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7076,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u4 Z557 4),Z4678,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5555,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2647,(R Z6518 u46 46),Z2647,Z2647⟩,⟨Z3586,(R Z7211 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u96 Z804 96),Z5177,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1903 117),(R Z5743 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6768,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3789,(R Z7360 u94 94),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4234 u23 23) u87 87),(R Z7656 u46 46),(R u4 Z151 4)⟩,⟨Z1121,(R (R Z5297 u23 23) u87 87),Z1121,Z1121⟩,⟨Z2213,Z6006,Z2213,Z2213⟩,⟨(R u121 Z2974 121),Z6944,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4537 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1415 u32 32),(R Z5423 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 (R (R Z2451 u79 79) u103 103) 111),Z6298,(R u111 (R (R Z2451 u79 79) u103 103) 111),(R u111 (R (R Z2451 u79 79) u103 103) 111)⟩,⟨Z3341,(R Z7118 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z595,(R (R Z5064 u23 23) u87 87),Z595,Z595⟩,⟨Z1735,(R Z5654 u103 103),Z1735,Z1735⟩,⟨Z2677,(R Z6562 u94 94),Z2677,Z2677⟩,⟨Z3651,(R Z7252 u94 94),Z3651,Z3651⟩⟩,⟨⟨Z901,(R (R Z5207 u23 23) u87 87),Z901,Z901⟩,⟨Z1959,(R Z5770 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2789 117),(R Z6796 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3854,(R Z7413 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4286,(R Z7701 u46 46),(R u68 Z167 68)⟩,⟨Z1224,(R Z5324 u91 91),Z1224,Z1224⟩,⟨Z2244,Z6078,Z2244,Z2244⟩,⟨(R u121 Z3028 121),Z7007,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4572 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u61 61),(R Z5473 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2493,(R Z6364 u94 94),Z2493,Z2493⟩,⟨Z3452,Z7145,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z653 14),Z5087,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1799,Z5681,Z1799,Z1799⟩,⟨Z2709,(R Z6674 u46 46),Z2709,Z2709⟩,⟨Z3708,Z7295,Z3708,Z3708⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5226 u23 23) u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1998 u47 47),Z5798,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2882,Z6850,Z2882,Z2882⟩,⟨Z3882,Z7456,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4174,(R Z7525 u94 94),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5261 u23 23) u87 87) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2079 u103 103),Z5838,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2928 57),Z6905,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z228,(R Z4358 u91 91),(R Z7772 u46 46),Z228⟩,⟨Z1311,(R Z5369 u103 103),Z1311,Z1311⟩,⟨Z2293,Z6162,Z2293,Z2293⟩,⟨(R Z3100 u128 128),Z7059,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z517,Z4634,Z517,Z517⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5524,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2602,Z6462,Z2602,Z2602⟩,⟨Z3547,(R Z7184 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z716 15),(R Z5147 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1853 68),(R Z5722 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z6743,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,Z7341,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7601 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z5282 u23 23) u87 87),Z1088,Z1088⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6925,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4482,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1347,Z5403,Z1347,Z1347⟩,⟨(R (R Z2395 u106 106) u126 126),Z6234,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7083,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4692,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5562,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2659,(R Z6538 u94 94),Z2659,Z2659⟩,⟨Z3594,(R Z7228 u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),Z5191,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),(R Z5751 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6774,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3801,Z7365,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4241 u23 23) u87 87),(R Z7669 u46 46),(R u4 Z155 4)⟩,⟨(R Z1126 u94 94),(R (R Z5302 u23 23) u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,Z6030,Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R Z6972 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4552 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1431 96),(R Z5430 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u64 Z2471 64),(R Z6312 u94 94),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3355,(R Z7124 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5069 u23 23) u87 87),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1750,(R Z5660 u103 103),Z1750,Z1750⟩,⟨Z2694,Z6602,Z2694,Z2694⟩,⟨Z3677,Z7260,Z3677,Z3677⟩⟩,⟨⟨Z913,(R (R (R (R Z5212 u23 23) u87 87) u91 91) u106 106),Z913,Z913⟩,⟨Z1966,(R Z5775 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R Z6819 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3861,Z7432,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4292,(R Z7723 u46 46),(R u68 Z171 68)⟩,⟨Z1235,(R Z5330 u106 106),Z1235,Z1235⟩,⟨Z2254,Z6102,Z2254,Z2254⟩,⟨(R Z3050 u91 91),(R Z7032 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4587 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,(R Z5478 u91 91),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6382,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3464,(R Z7154 u46 46),Z3464,Z3464⟩⟩,⟨⟨(R u14 Z658 14),(R Z5101 u91 91),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1815,Z5687,Z1815,Z1815⟩,⟨Z2715,Z6715,Z2715,Z2715⟩,⟨Z3716,Z7299,Z3716,Z3716⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5230 u23 23) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,Z5806,Z2033,Z2033⟩,⟨Z2897,(R Z6865 u46 46),Z2897,Z2897⟩,⟨Z3886,(R Z7464 u46 46),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4188,Z7540,(R u65 Z29 65)⟩,⟨Z1018,(R (R (R Z5267 u23 23) u87 87) u103 103),Z1018,Z1018⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6909,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z251,Z4374,(R Z7783 u46 46),Z251⟩,⟨Z1322,(R Z5378 u106 106),Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6182,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R Z3104 u128 128),Z7066,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4648,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u15 Z1569 15),(R Z5538 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2609,Z6486,Z2609,Z2609⟩,⟨Z3566,Z7193,Z3566,Z3566⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z5157,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u68 Z1860 68),(R Z5728 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z6749,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3763,Z7348,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4221 u23 23) u87 87),(R Z7639 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R (R Z5287 u23 23) u87 87),Z1100,Z1100⟩,⟨(R Z2161 u46 46),Z5974,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2948 57),Z6934,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4496,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1355,Z5408,Z1355,Z1355⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6262,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7091 u46 46),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4719,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R Z6546 u94 94),Z2663,Z2663⟩,⟨Z3620,Z7236,Z3620,Z3620⟩⟩,⟨⟨Z864,(R (R (R Z5198 u23 23) u87 87) u106 106),Z864,Z864⟩,⟨Z1937,(R Z5757 u106 106),Z1937,Z1937⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6781,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3823,Z7383,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4250 u23 23) u87 87),(R Z7688 u94 94),(R u68 Z159 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5307 u23 23) u87 87),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z6982 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4560 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1436,(R Z5453 u91 91),Z1436,Z1436⟩,⟨(R (R Z2476 u46 46) u47 47),Z6330,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3412,(R Z7130 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z644,Z5074,Z644,Z644⟩,⟨(R Z1763 u106 106),(R Z5667 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2699,Z6622,Z2699,Z2699⟩,⟨Z3686,(R Z7274 u46 46),Z3686,Z3686⟩⟩,⟨⟨Z917,(R (R (R Z5216 u23 23) u87 87) u91 91),Z917,Z917⟩,⟨Z1971,(R Z5780 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2834 117),(R Z6829 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3874,(R Z7444 u94 94),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4325 u91 91) u103 103),(R Z7736 u94 94),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z5336,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z6118,Z2267,Z2267⟩,⟨(R u64 Z3070 64),Z7040,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z440,Z4597,Z440,Z440⟩,⟨(R Z1497 u94 94),(R Z5485 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6406,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,(R Z7163 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z666 14),Z5107,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u4 Z1822 4),Z5698,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6725,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3722,Z7305,Z3722,Z3722⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5247 u23 23) u87 87) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2053,Z5811,Z2053,Z2053⟩,⟨(R Z2906 u128 128),(R Z6874 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z4128,Z7477,Z4128,Z4128⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4150 u106 106),(R Z7502 u94 94),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R (R Z5252 u23 23) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2070,Z5822,Z2070,Z2070⟩,⟨(R Z2911 u128 128),(R Z6891 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4340 u91 91),(R (R Z7744 u46 46) u94 94),(R u65 Z208 65)⟩,⟨(R Z1282 u91 91),Z5358,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2278,Z6136,Z2278,Z2278⟩,⟨Z3087,Z7048,Z3087,Z3087⟩⟩,⟨⟨(R Z487 u78 78),Z4609,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u62 Z1507 62),(R Z5494 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨Z3500,Z7177,Z3500,Z3500⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z5114,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u4 Z1833 4),Z5706,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z6736,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3729,Z7323,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4198 u23 23) u87 87),Z7582,(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2123 121),Z5859,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z6915,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4398,(R Z7808 u46 46),(R Z276 u78 78)⟩,⟨(R Z1335 u94 94),Z5387,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u111 Z2323 111),Z6202,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7072 u94 94),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4674,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1638 96),(R Z5548 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3579,Z7200,Z3579,Z3579⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z5171,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u53 Z1874 53),(R Z5735 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6764,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3782,(R Z7356 u94 94),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4230 u23 23) u87 87),(R Z7647 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R Z5293 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z6940,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4512,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨(R u111 (R Z2448 u103 103) 111),(R Z6280 u46 46),(R u111 (R Z2448 u103 103) 111),(R u111 (R Z2448 u103 103) 111)⟩,⟨Z3331,Z7112,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5059 u23 23) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,Z5581,Z1712,Z1712⟩,⟨Z2670,(R (R Z6553 u46 46) u94 94),Z2670,Z2670⟩,⟨Z3642,(R Z7249 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z888,(R (R Z5203 u23 23) u87 87),Z888,Z888⟩,⟨Z1952,(R Z5767 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2783 117),Z6788,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3837,Z7400,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4269 u103 103),(R Z7695 u94 94),(R u68 Z164 68)⟩,⟨Z1221,(R Z5319 u91 91),Z1221,Z1221⟩,⟨Z2239,(R Z6064 u94 94),Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z7003,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4565 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1450,(R (R Z5467 u91 91) u106 106),Z1450,Z1450⟩,⟨(R u111 Z2487 111),Z6354,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3424,Z7139,Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5081,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨Z2705,Z6654,Z2705,Z2705⟩,⟨Z3694,(R Z7283 u46 46),Z3694,Z3694⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5223 u23 23) u87 87),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1976,Z5789,Z1976,Z1976⟩,⟨(R u64 Z2877 64),(R Z6843 u94 94),(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z3879,(R Z7451 u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4162,Z7517,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z5258 u23 23) u87 87) u103 103) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2076,Z5832,Z2076,Z2076⟩,⟨(R u57 Z2922 57),Z6901,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4352 u91 91),(R Z7757 u94 94),(R u65 Z218 65)⟩,⟨Z1302,(R (R Z5363 u103 103) u106 106),Z1302,Z1302⟩,⟨(R Z2290 u106 106),Z6146,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3094,Z7056,Z3094,Z3094⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4628,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u14 Z1517 14),(R Z5502 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2598,Z6450,Z2598,Z2598⟩,⟨Z3531,Z7181,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z710 15),Z5137,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1838 4),(R (R Z5714 u103 103) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6740,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3735,Z7334,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4210 u23 23) u87 87) u103 103),(R (R Z7593 u46 46) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5278 u23 23) u87 87),Z1076,Z1076⟩,⟨(R Z2131 u106 106),Z5867,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),(R Z6922 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z281,(R Z4472 u103 103),(R Z7833 u46 46),Z281⟩,⟨(R Z1339 u94 94),Z5398,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u111 Z2336 111),(R Z6218 u46 46),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u111 Z3256 111),Z7077,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u4 Z560 4),Z4680,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5558,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2648,Z6526,Z2648,Z2648⟩,⟨Z3589,(R Z7217 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5182,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1905 117),(R Z5746 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R Z6769 u94 94),Z2753,Z2753⟩,⟨Z3791,Z7362,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4236 u23 23) u87 87),Z7662,(R u4 Z152 4)⟩,⟨(R Z1123 u94 94),(R (R Z5298 u23 23) u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2214 u47 47),Z6010,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2976 121),(R Z6949 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4540 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1418,(R Z5424 u91 91),Z1418,Z1418⟩,⟨(R u111 (R (R Z2452 u79 79) u103 103) 111),Z6302,(R u111 (R (R Z2452 u79 79) u103 103) 111),(R u111 (R (R Z2452 u79 79) u103 103) 111)⟩,⟨Z3351,Z7119,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z5065 u23 23) u87 87),Z599,Z599⟩,⟨Z1736,(R Z5655 u103 103),Z1736,Z1736⟩,⟨Z2678,(R Z6564 u94 94),Z2678,Z2678⟩,⟨Z3671,(R (R Z7253 u46 46) u94 94),Z3671,Z3671⟩⟩,⟨⟨Z903,(R (R (R Z5208 u23 23) u87 87) u91 91),Z903,Z903⟩,⟨Z1961,(R Z5771 u106 106),Z1961,Z1961⟩,⟨(R Z2805 u126 126),Z6800,(R Z2805 u126 126),(R Z2805 u126 126)⟩,⟨Z3858,(R Z7424 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4288,Z7707,(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),(R Z5326 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,Z6082,Z2245,Z2245⟩,⟨(R u121 Z3036 121),(R Z7018 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4576 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),(R Z5474 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2495,Z6370,Z2495,Z2495⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z654 14),(R Z5088 u91 91),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1805,Z5682,Z1805,Z1805⟩,⟨Z2710,Z6682,Z2710,Z2710⟩,⟨Z3710,Z7296,Z3710,Z3710⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5227 u23 23) u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2003 u47 47),Z5801,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2891,(R Z6852 u46 46),Z2891,Z2891⟩,⟨Z3883,(R Z7457 u46 46),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4178,(R Z7526 u94 94),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5263 u23 23) u87 87) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2080 u103 103),Z5839,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6906,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4360 u91 91),Z7777,(R u14 Z242 14)⟩,⟨Z1312,(R Z5372 u103 103),Z1312,Z1312⟩,⟨(R Z2294 u106 106),Z6170,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3101 u128 128),Z7062,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z523,Z4636,Z523,Z523⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨Z2606,Z6470,Z2606,Z2606⟩,⟨Z3548,Z7190,Z3548,Z3548⟩⟩,⟨⟨(R u15 Z717 15),(R Z5148 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1854 68),(R Z5724 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R Z6744 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R Z7343 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4217 u23 23) u87 87),(R Z7619 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z5284 u23 23) u87 87),Z1090,Z1090⟩,⟨(R Z2157 u46 46),Z5962,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2945 121),Z6926,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4484,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1349,Z5404,Z1349,Z1349⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6246,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7085 u94 94),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4696,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5563,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2660,(R Z6540 u94 94),Z2660,Z2660⟩,⟨Z3595,Z7229,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5193 u23 23) u87 87) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u103 103),(R Z5754 u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6775 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3803,(R Z7366 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4242 u23 23) u87 87),(R Z7674 u46 46),(R u4 Z156 4)⟩,⟨(R Z1127 u94 94),(R (R Z5303 u23 23) u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u111 Z2220 111),Z6034,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3001 57),Z6973,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4554 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1432 96),(R Z5446 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2472,Z6318,Z2472,Z2472⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z5070 u23 23) u87 87),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1760 u106 106),(R Z5662 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,Z6606,Z2695,Z2695⟩,⟨Z3682,(R Z7261 u46 46),Z3682,Z3682⟩⟩,⟨⟨Z914,(R (R (R Z5213 u23 23) u87 87) u91 91),Z914,Z914⟩,⟨Z1968,(R Z5776 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2818 53),Z6823,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3866,(R Z7434 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4297,(R Z7728 u46 46),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),Z5332,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z6106,Z2259,Z2259⟩,⟨Z3052,Z7037,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z430 65),(R Z4588 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,(R Z5480 u91 91),Z1490,Z1490⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6386 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3465,Z7158,Z3465,Z3465⟩⟩,⟨⟨(R u14 Z660 14),Z5103,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1816 u103 103),Z5690,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2716,Z6716,Z2716,Z2716⟩,⟨Z3718,Z7301,Z3718,Z3718⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5231 u23 23) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2038,Z5807,Z2038,Z2038⟩,⟨Z2898,Z6869,Z2898,Z2898⟩,⟨Z3889,Z7469,Z3889,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4190 u23 23) u87 87),Z7546,(R u65 Z30 65)⟩,⟨Z1023,(R (R (R Z5268 u23 23) u87 87) u106 106),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z5847,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),Z6910,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z258,(R Z4382 u106 106),(R Z7787 u46 46),Z258⟩,⟨Z1328,(R Z5379 u106 106),Z1328,Z1328⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6186,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7068,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4650,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1572 15),(R Z5539 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2611,(R Z6494 u94 94),Z2611,Z2611⟩,⟨Z3568,Z7194,Z3568,Z3568⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5158,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u68 Z1862 68),(R Z5729 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R Z6754 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3775,(R Z7349 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4224 u23 23) u87 87),(R Z7643 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z5288 u23 23) u87 87),Z1101,Z1101⟩,⟨(R Z2162 u46 46),Z5978,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2949 57),Z6935,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4498,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1358,Z5409,Z1358,Z1358⟩,⟨(R u111 Z2428 111),Z6266,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7096,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4720,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z6548 u94 94),Z2665,Z2665⟩,⟨Z3632,(R Z7238 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z879,(R (R Z5199 u23 23) u87 87),Z879,Z879⟩,⟨(R Z1945 u46 46),(R Z5758 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6782,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3827,(R Z7384 u46 46),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4252 u23 23) u87 87),(R Z7690 u94 94),(R u68 Z160 68)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5309 u23 23) u87 87),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R Z6988 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4561 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1438 96),(R (R Z5455 u91 91) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u111 Z2481 111),(R Z6334 u46 46),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3413,(R Z7131 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z645,Z5076,Z645,Z645⟩,⟨(R Z1764 u106 106),(R Z5668 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2700,Z6630,Z2700,Z2700⟩,⟨Z3689,Z7276,Z3689,Z3689⟩⟩,⟨⟨Z926,(R (R (R Z5217 u23 23) u87 87) u91 91),Z926,Z926⟩,⟨Z1972,(R Z5782 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2843 117),Z6834,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3875,(R Z7445 u94 94),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4328 u91 91) u103 103),(R (R Z7737 u46 46) u94 94),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),Z5339,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2268,Z6122,Z2268,Z2268⟩,⟨(R u64 Z3071 64),Z7042,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4600,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1498 u94 94),(R Z5489 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6410 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,Z7165,Z3491,Z3491⟩⟩,⟨⟨(R u14 Z669 14),Z5108,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1825 4),Z5699,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R Z6727 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3724,(R Z7310 u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5248 u23 23) u87 87) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2055,Z5813,Z2055,Z2055⟩,⟨(R Z2907 u128 128),(R Z6879 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨(R Z4132 u91 91),(R Z7479 u46 46),(R Z4132 u91 91),(R Z4132 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4156,(R Z7512 u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R Z5254 u23 23) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2071,Z5824,Z2071,Z2071⟩,⟨(R u57 Z2914 57),Z6892,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4344 u91 91),(R (R Z7750 u46 46) u94 94),(R u65 Z212 65)⟩,⟨Z1288,Z5359,Z1288,Z1288⟩,⟨Z2285,Z6138,Z2285,Z2285⟩,⟨Z3088,(R Z7049 u46 46),Z3088,Z3088⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4620,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u14 Z1508 14),(R Z5496 u91 91),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3503,(R Z7178 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z706 15),Z5131,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1834 4),(R (R Z5709 u103 103) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z6737,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3730,Z7327,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4200 u23 23) u87 87),(R Z7584 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5274 u23 23) u87 87) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z5861,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z6917,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z277,Z4400,(R Z7813 u46 46),Z277⟩,⟨(R Z1336 u94 94),Z5390,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u111 Z2325 111),Z6206,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7073,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u4 Z554 4),Z4676,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1640 96),(R Z5550 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3583,Z7204,Z3583,Z3583⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5174,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u53 Z1879 53),(R Z5739 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z6766,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3786,(R Z7357 u94 94),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4232 u23 23) u87 87),(R (R Z7648 u46 46) u94 94),(R u4 Z149 4)⟩,⟨Z1115,(R (R Z5294 u23 23) u87 87),Z1115,Z1115⟩,⟨(R Z2210 u47 47),Z6000,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2955 57),Z6941,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4516 u103 103) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1396,(R Z5419 u91 91),Z1396,Z1396⟩,⟨(R u111 (R (R Z2449 u79 79) u103 103) 111),Z6286,(R u111 (R (R Z2449 u79 79) u103 103) 111),(R u111 (R (R Z2449 u79 79) u103 103) 111)⟩,⟨Z3333,(R Z7114 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5062 u23 23) u87 87) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1729,Z5583,Z1729,Z1729⟩,⟨Z2671,(R (R Z6554 u46 46) u94 94),Z2671,Z2671⟩,⟨Z3644,(R Z7250 u94 94),Z3644,Z3644⟩⟩,⟨⟨Z895,(R (R Z5204 u23 23) u87 87),Z895,Z895⟩,⟨Z1954,(R Z5768 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z6789 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3839,(R Z7401 u94 94),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4281,Z7699,(R u68 Z165 68)⟩,⟨(R u96 Z1222 96),(R Z5320 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2242,Z6070,Z2242,Z2242⟩,⟨(R u121 Z3026 121),Z7004,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u61 61),(R (R Z5468 u91 91) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u111 Z2489 111),Z6358,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3427,Z7140,Z3427,Z3427⟩⟩,⟨⟨(R Z650 u78 78),Z5084,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1789,Z5676,Z1789,Z1789⟩,⟨Z2706,(R Z6658 u46 46),Z2706,Z2706⟩,⟨Z3696,(R Z7288 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5224 u23 23) u87 87) u103 103),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1983,Z5792,Z1983,Z1983⟩,⟨Z2878,(R (R Z6844 u46 46) u94 94),Z2878,Z2878⟩,⟨Z3880,Z7453,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R Z7518 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5259 u23 23) u87 87) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2077 u103 103),Z5834,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2926 57),Z6902,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4353 u91 91),(R (R Z7759 u46 46) u94 94),(R u65 Z219 65)⟩,⟨Z1305,(R Z5365 u103 103),Z1305,Z1305⟩,⟨(R Z2291 u106 106),Z6150,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3098,Z7057,Z3098,Z3098⟩⟩,⟨⟨Z493,Z4632,Z493,Z493⟩,⟨(R u62 Z1518 62),(R Z5505 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2600,(R Z6454 u94 94),Z2600,Z2600⟩,⟨Z3533,Z7182,Z3533,Z3533⟩⟩,⟨⟨(R u15 Z711 15),(R Z5140 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1848 68),(R (R Z5716 u103 103) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z6741,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,Z7337,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4212 u23 23) u87 87) u103 103),Z7599,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R (R Z5279 u23 23) u87 87),Z1082,Z1082⟩,⟨Z2140,Z5870,Z2140,Z2140⟩,⟨(R u121 Z2942 121),Z6923,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4474 u106 106),(R Z7838 u46 46),(R u15 Z290 15)⟩,⟨(R Z1340 u94 94),Z5399,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2346,(R Z6220 u46 46),Z2346,Z2346⟩,⟨(R u111 Z3257 111),(R Z7078 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u4 Z561 4),Z4684,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5559,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2649,(R Z6534 u94 94),Z2649,Z2649⟩,⟨Z3591,Z7221,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),Z5186,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),(R Z5747 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6770,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3797,Z7363,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4237 u23 23) u87 87),(R Z7663 u46 46),(R u4 Z153 4)⟩,⟨(R Z1124 u94 94),(R (R Z5299 u23 23) u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2215 u47 47),(R Z6014 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2981 121),(R Z6961 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4541 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R Z5425 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 (R (R Z2453 u79 79) u103 103) 111),Z6306,(R u111 (R (R Z2453 u79 79) u103 103) 111),(R u111 (R (R Z2453 u79 79) u103 103) 111)⟩,⟨Z3352,Z7122,Z3352,Z3352⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z5066 u23 23) u87 87),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1738,(R Z5658 u103 103),Z1738,Z1738⟩,⟨Z2692,Z6570,Z2692,Z2692⟩,⟨Z3674,(R Z7255 u94 94),Z3674,Z3674⟩⟩,⟨⟨Z908,(R (R (R Z5210 u23 23) u87 87) u91 91),Z908,Z908⟩,⟨Z1963,(R Z5773 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2807 53),(R Z6808 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3859,Z7428,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4289,(R Z7708 u46 46),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),Z5328,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2246,(R Z6086 u46 46),Z2246,Z2246⟩,⟨(R u121 Z3037 121),(R Z7023 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4580 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1473 u61 61),(R Z5476 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2498,Z6372,Z2498,Z2498⟩,⟨Z3458,(R Z7148 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z5092 u91 91) u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1813 u103 103),Z5683,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2713,(R Z6694 u46 46),Z2713,Z2713⟩,⟨Z3712,(R Z7297 u94 94),Z3712,Z3712⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5228 u23 23) u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨Z2892,(R Z6859 u46 46),Z2892,Z2892⟩,⟨Z3884,Z7459,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4180,(R (R Z7527 u46 46) u94 94),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5264 u23 23) u87 87) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2081 u103 103),Z5842,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2930 121),(R Z6907 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4366 u91 91),(R Z7778 u46 46),(R u14 Z243 14)⟩,⟨Z1313,(R Z5373 u106 106),Z1313,Z1313⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨Z3102,Z7063,Z3102,Z3102⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4638,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u15 Z1565 15),(R (R Z5532 u103 103) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2607,Z6474,Z2607,Z2607⟩,⟨Z3550,Z7191,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z719 15),(R Z5154 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1857 68),(R Z5726 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),Z6746,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,Z7344,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4218 u23 23) u87 87),(R Z7623 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z5285 u23 23) u87 87),Z1093,Z1093⟩,⟨(R Z2159 u46 46),Z5966,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2946,Z6927,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4487,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1352,Z5405,Z1352,Z1352⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6254 u94 94),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7086,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4708,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z5565,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6542 u94 94),Z2661,Z2661⟩,⟨Z3596,Z7232,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5194 u23 23) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5755 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6777,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3805,(R Z7373 u46 46),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4244 u23 23) u87 87),(R Z7678 u46 46),(R u4 Z157 4)⟩,⟨(R Z1128 u94 94),(R (R Z5304 u23 23) u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 Z2221 111),Z6038,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3002 57),Z6976,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4556 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1433 96),(R Z5449 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u64 Z2473 64),Z6322,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3359,(R Z7128 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z5072 u23 23) u87 87),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1761,(R Z5665 u106 106),Z1761,Z1761⟩,⟨Z2697,Z6610,Z2697,Z2697⟩,⟨Z3683,Z7263,Z3683,Z3683⟩⟩,⟨⟨Z915,(R (R (R Z5214 u23 23) u87 87) u91 91),Z915,Z915⟩,⟨Z1969,(R Z5778 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2820 53),(R Z6825 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3868,Z7436,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4310,(R Z7733 u94 94),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),Z5333,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,Z6110,Z2264,Z2264⟩,⟨(R u64 Z3057 64),Z7038,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4589,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),(R Z5481 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6394,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3467,(R Z7159 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u14 Z663 14),(R Z5105 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1817 u103 103),Z5694,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2717,(R Z6721 u94 94),Z2717,Z2717⟩,⟨Z3719,Z7302,Z3719,Z3719⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5232 u23 23) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2044,Z5808,Z2044,Z2044⟩,⟨Z2901,(R Z6870 u46 46),Z2901,Z2901⟩,⟨(R (R Z4122 u23 23) u87 87),(R Z7470 u46 46),(R (R Z4122 u23 23) u87 87),(R (R Z4122 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4193 u23 23) u87 87) u91 91),(R Z7553 u46 46),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2089 57),Z5849,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),Z6911,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z264,Z4392,(R Z7792 u46 46),Z264⟩,⟨Z1329,(R Z5381 u106 106),Z1329,Z1329⟩,⟨(R (R Z2320 u46 46) u61 61),Z6190,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7069,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4652,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1583 96),(R Z5541 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2613,(R Z6496 u94 94),Z2613,Z2613⟩,⟨Z3570,Z7196,Z3570,Z3570⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5162,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u68 Z1863 68),(R Z5731 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),Z6755,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3776,(R Z7353 u94 94),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4226 u23 23) u87 87),(R Z7644 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R (R Z5289 u23 23) u87 87),Z1103,Z1103⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z6936 u94 94),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u4 Z340 4),Z4500,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1364,Z5411,Z1364,Z1364⟩,⟨(R u111 Z2430 111),Z6270,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7098,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4728,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),Z5569,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z6549 u94 94),Z2666,Z2666⟩,⟨Z3633,Z7242,Z3633,Z3633⟩⟩,⟨⟨Z882,(R (R Z5200 u23 23) u87 87),Z882,Z882⟩,⟨(R Z1948 u46 46),(R Z5760 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6783 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3830,Z7386,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4254 u91 91),(R Z7691 u94 94),(R u68 Z161 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5311 u23 23) u87 87),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u111 Z2228 111),Z6054,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3012 57),(R Z6992 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4562 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1439 96),(R (R Z5456 u91 91) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u111 Z2482 111),(R Z6336 u46 46),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3417,(R Z7132 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5077 u103 103),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1765,(R Z5669 u106 106),Z1765,Z1765⟩,⟨Z2701,Z6634,Z2701,Z2701⟩,⟨Z3690,Z7278,Z3690,Z3690⟩⟩,⟨⟨(R Z938 u23 23),(R (R (R Z5218 u23 23) u87 87) u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1973,(R Z5783 u106 106),Z1973,Z1973⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z6835 u46 46),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3876,(R Z7447 u94 94),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4330 u91 91) u106 106),(R Z7739 u94 94),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R Z5352 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,Z6126,Z2274,Z2274⟩,⟨Z3072,(R Z7043 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z459 14),Z4604,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1499,(R Z5490 u91 91),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6412 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,(R Z7168 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z5109,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u4 Z1827 4),Z5701,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z6732,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,Z7311,Z3725,Z3725⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5249 u23 23) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2056,Z5817,Z2056,Z2056⟩,⟨Z2908,Z6884,Z2908,Z2908⟩,⟨Z4134,(R Z7484 u46 46),Z4134,Z4134⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4158,Z7513,(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z5255 u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2072,Z5827,Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z6895,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4345 u91 91),(R Z7754 u94 94),(R u65 Z213 65)⟩,⟨Z1299,Z5360,Z1299,Z1299⟩,⟨Z2287,Z6140,Z2287,Z2287⟩,⟨Z3092,Z7053,Z3092,Z3092⟩⟩,⟨⟨(R Z490 u106 106),Z4625,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u62 Z1509 62),(R Z5498 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2582,(R Z6434 u46 46),Z2582,Z2582⟩,⟨Z3505,Z7179,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z707 15),Z5134,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1836 4),(R (R Z5710 u103 103) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z6738 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3732,(R Z7328 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4206 u23 23) u87 87),(R Z7588 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),Z5863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z6920,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4410,(R Z7819 u46 46),(R Z279 u78 78)⟩,⟨(R Z1337 u94 94),Z5393,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2328,Z6210,Z2328,Z2328⟩,⟨Z3211,Z7074,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),Z4677,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1649 96),Z5552,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2646,Z6514,Z2646,Z2646⟩,⟨Z3585,(R Z7205 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u96 Z803 96),Z5175,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1885 53),(R Z5742 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),Z6767,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3787,(R (R Z7358 u46 46) u94 94),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4233 u23 23) u87 87),(R Z7650 u94 94),(R u4 Z150 4)⟩,⟨Z1118,(R (R Z5295 u23 23) u87 87),Z1118,Z1118⟩,⟨(R Z2212 u47 47),Z6002,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2956 57),(R Z6942 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4529 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1398,(R (R Z5420 u91 91) u103 103),Z1398,Z1398⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6294,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3337,Z7116,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1734,Z5585,Z1734,Z1734⟩,⟨Z2672,(R (R Z6556 u46 46) u94 94),Z2672,Z2672⟩,⟨Z3645,(R Z7251 u94 94),Z3645,Z3645⟩⟩,⟨⟨Z897,(R (R Z5205 u23 23) u87 87),Z897,Z897⟩,⟨Z1957,(R Z5769 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2786 117),Z6791,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3840,(R Z7407 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4282,Z7700,(R u68 Z166 68)⟩,⟨(R u96 Z1223 96),(R Z5323 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2243,Z6074,Z2243,Z2243⟩,⟨(R u121 Z3027 121),(R Z7005 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4570 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u61 61),(R (R Z5470 u91 91) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2491,(R Z6362 u94 94),Z2491,Z2491⟩,⟨Z3430,(R Z7141 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R Z651 u79 79),Z5085,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1790,Z5679,Z1790,Z1790⟩,⟨Z2707,Z6666,Z2707,Z2707⟩,⟨Z3707,Z7294,Z3707,Z3707⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5225 u23 23) u87 87) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1984,Z5793,Z1984,Z1984⟩,⟨(R u64 Z2879 64),(R Z6846 u94 94),(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3881,Z7455,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4172,(R Z7522 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5260 u23 23) u87 87) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2078 u103 103),Z5836,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2927 57),Z6904,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z225,(R Z4356 u91 91),(R (R Z7764 u46 46) u94 94),Z225⟩,⟨Z1310,(R Z5366 u103 103),Z1310,Z1310⟩,⟨(R Z2292 u106 106),(R Z6154 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3099 u128 128),(R Z7058 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4633,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z5507 u91 91),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2601,(R Z6456 u94 94),Z2601,Z2601⟩,⟨Z3546,Z7183,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z713 15),(R Z5145 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1851 68),(R Z5717 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z6742,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R Z7339 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4213 u23 23) u87 87) u106 106),Z7600,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R Z5281 u23 23) u87 87),Z1087,Z1087⟩,⟨Z2145,Z5954,Z2145,Z2145⟩,⟨(R u121 Z2943 121),Z6924,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4480,(R Z7844 u46 46),(R (R Z328 u79 79) u87 87)⟩,⟨Z1346,Z5402,Z1346,Z1346⟩,⟨Z2376,Z6226,Z2376,Z2376⟩,⟨(R Z3259 u128 128),Z7080,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4690,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5560,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2658,(R Z6536 u94 94),Z2658,Z2658⟩,⟨Z3593,(R Z7223 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),Z5189,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z5749 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6773,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3799,Z7364,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4238 u23 23) u87 87),Z7667,(R u4 Z154 4)⟩,⟨Z1125,(R (R Z5300 u23 23) u87 87),Z1125,Z1125⟩,⟨(R u111 Z2216 111),Z6022,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6964,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4544 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),(R Z5426 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R Z6310 u94 94),Z2454,Z2454⟩,⟨Z3353,Z7123,Z3353,Z3353⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z5067 u23 23) u87 87),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1744,(R Z5659 u103 103),Z1744,Z1744⟩,⟨Z2693,Z6581,Z2693,Z2693⟩,⟨Z3675,Z7259,Z3675,Z3675⟩⟩,⟨⟨Z911,(R (R (R (R Z5211 u23 23) u87 87) u91 91) u103 103),Z911,Z911⟩,⟨Z1965,(R Z5774 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2809 53),Z6813,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3860,(R Z7430 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4290,(R Z7719 u46 46),(R u68 Z170 68)⟩,⟨(R Z1231 u87 87),(R Z5329 u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨(R u121 Z3039 121),(R Z7027 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4586 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R Z5477 u91 91),Z1485,Z1485⟩,⟨(R Z2506 u128 128),Z6374,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3462,Z7152,Z3462,Z3462⟩⟩,⟨⟨(R u14 Z657 14),(R Z5099 u91 91),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1814 u103 103),Z5686,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2714,Z6713,Z2714,Z2714⟩,⟨Z3713,Z7298,Z3713,Z3713⟩⟩,⟨⟨Z970,(R (R Z5229 u23 23) u87 87),Z970,Z970⟩,⟨Z2032,Z5804,Z2032,Z2032⟩,⟨Z2895,Z6863,Z2895,Z2895⟩,⟨Z3885,Z7463,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4186,(R Z7535 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5265 u23 23) u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2082,Z5843,Z2082,Z2082⟩,⟨(R u121 Z2931 121),Z6908,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4368 u91 91),Z7782,(R u14 Z248 14)⟩,⟨Z1316,(R Z5377 u106 106),Z1316,Z1316⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6178,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R Z3103 u128 128),(R Z7064 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4640,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1566,(R Z5535 u103 103),Z1566,Z1566⟩,⟨Z2608,(R Z6478 u46 46),Z2608,Z2608⟩,⟨Z3563,(R Z7192 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z722 15),(R Z5156 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1859 68),(R Z5727 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z6748,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3762,Z7345,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4220 u23 23) u87 87),(R Z7633 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z5286 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2160,Z5970,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6928 u46 46),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨Z1353,Z5407,Z1353,Z1353⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6260,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7089,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4717,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z6544 u94 94),Z2662,Z2662⟩,⟨Z3613,(R Z7234 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z859,(R (R (R Z5197 u23 23) u87 87) u103 103),Z859,Z859⟩,⟨Z1925,(R Z5756 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2760 53),Z6780,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3806,(R Z7379 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4249 u23 23) u87 87),(R Z7683 u46 46),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z5306 u23 23) u87 87),Z1182,Z1182⟩,⟨(R u111 Z2222 111),Z6042,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3003 57),(R Z6978 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4558 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1435,(R Z5451 u91 91),Z1435,Z1435⟩,⟨(R u64 Z2474 64),Z6326,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3373,(R Z7129 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z615 15),(R Z5073 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1762 u106 106),(R Z5666 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2698,(R Z6614 u46 46),Z2698,Z2698⟩,⟨Z3684,(R Z7268 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z916,(R (R (R Z5215 u23 23) u87 87) u91 91),Z916,Z916⟩,⟨Z1970,(R Z5779 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2833 117),Z6827,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3873,Z7439,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4324 u91 91),(R Z7735 u94 94),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),Z5334,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2266,Z6114,Z2266,Z2266⟩,⟨(R u64 Z3069 64),Z7039,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z436,Z4596,Z436,Z436⟩,⟨(R Z1496 u94 94),(R Z5483 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6402,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3488,Z7161,Z3488,Z3488⟩⟩,⟨⟨(R u14 Z664 14),Z5106,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨Z2718,Z6722,Z2718,Z2718⟩,⟨Z3721,(R Z7303 u46 46),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5234 u23 23) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2052,Z5810,Z2052,Z2052⟩,⟨Z2904,Z6872,Z2904,Z2904⟩,⟨Z4126,(R Z7475 u46 46),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4194 u23 23) u87 87) u91 91),(R Z7568 u94 94),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5270 u23 23) u87 87) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),Z5854,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z6912,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z270,Z4396,(R Z7799 u46 46),Z270⟩,⟨Z1330,Z5383,Z1330,Z1330⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6194 u94 94),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7070,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,Z4656,Z546,Z546⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5545 u106 106),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2623,Z6498,Z2623,Z2623⟩,⟨Z3574,Z7197,Z3574,Z3574⟩⟩,⟨⟨Z758,Z5165,Z758,Z758⟩,⟨(R u68 Z1864 68),(R Z5732 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z6759,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3778,(R Z7354 u94 94),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4228 u23 23) u87 87),(R Z7645 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R Z5291 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2191,Z5986,Z2191,Z2191⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6937,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u4 Z341 4),Z4504,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1366,Z5412,Z1366,Z1366⟩,⟨(R u111 Z2433 111),Z6274,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3319,Z7107,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5057 u23 23) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),Z5571,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z6550 u94 94),Z2667,Z2667⟩,⟨Z3637,(R Z7244 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z885,(R (R Z5201 u23 23) u87 87),Z885,Z885⟩,⟨(R Z1949 u46 46),(R Z5764 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2780 117),Z6784,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3833,(R Z7388 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4258,(R Z7692 u94 94),(R u68 Z162 68)⟩,⟨(R Z1208 u32 32),(R Z5313 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2233 111),Z6058,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3013 57),(R Z6995 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4563 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1444 u91 91),(R (R Z5457 u91 91) u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u111 Z2484 111),Z6342,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3420,(R (R Z7133 u46 46) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5079,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1782,(R Z5671 u106 106),Z1782,Z1782⟩,⟨Z2703,(R Z6638 u46 46),Z2703,Z2703⟩,⟨Z3691,(R Z7279 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5219 u23 23) u87 87) u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1974,(R Z5785 u106 106),Z1974,Z1974⟩,⟨Z2859,(R Z6839 u94 94),Z2859,Z2859⟩,⟨Z3877,(R Z7448 u94 94),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4332 u91 91) u106 106),(R Z7742 u94 94),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z5355,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,(R Z6130 u94 94),Z2275,Z2275⟩,⟨Z3076,Z7044,Z3076,Z3076⟩⟩,⟨⟨Z464,Z4605,Z464,Z464⟩,⟨Z1505,(R Z5491 u91 91),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6418,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z7173,Z3495,Z3495⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z5111,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u4 Z1828 4),Z5702,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z6733,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,(R Z7316 u46 46),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5250 u23 23) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2067,Z5819,Z2067,Z2067⟩,⟨(R Z2909 u128 128),Z6885,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z4136,(R Z7491 u94 94),Z4136,Z4136⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32798 ok32798)
